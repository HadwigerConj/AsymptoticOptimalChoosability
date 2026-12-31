import AsymptoticHadwiger.ConnectSample
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}

open AHC.Path Real
open scoped Classical

def hood (G : SimpleGraph ℕ) (W : Names) (i : ℕ) := W.filter (G.Adj i)

structure Region (d : Data) (W : Names) (h : ℝ) : Prop where
  sub : W ⊆ d.O
  ne : W.Nonempty
  deg : ∀ i ∈ W, h ≤ ((hood d.G W i).card:ℝ)
  connected : ∀ Z ⊆ W, (Z.card:ℝ) ≤ h → Joined d.G (W \ Z)

theorem Region.robust (r : Region d W h) (lt : b < h) : Robust d.G W b := by
  intro A t
  have j := r.connected (W ∩ A) inter_subset_left
    ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (t.trans lt.le))
  rw [show W \ (W ∩ A) = W \ A by ext; simp] at j
  refine ⟨j,fun i m => ?_⟩
  obtain ⟨x,xh,xn⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (t.trans_lt (lt.trans_le (r.deg i m))))
  obtain ⟨xw,e⟩ := mem_filter.mp xh
  exact ⟨x,mem_sdiff.mpr ⟨xw,xn⟩,e⟩

structure Meets (d : Data) (W : Names) (D : Finset Names) (P : Names) : Prop where
  sub : P ⊆ W
  joined : Joined d.G P
  dom : Dominates d.G W P
  hit : ∀ T ∈ D, (T ∩ P).Nonempty

theorem Meets.adjoin {P : Names} (p : Meets d W D P) (s : S ⊆ W) :
    Meets d W D (P ∪ S) := by
  refine ⟨union_subset p.sub s,?_,?_,?_⟩
  · induction S using Finset.induction_on with
    | empty => simpa using p.joined
    | insert v S _ ih =>
      obtain ⟨i,m,e⟩ := p.dom v (s (mem_insert_self _ _))
      rw [union_insert]
      exact .add (ih ((subset_insert _ _).trans s)) (mem_union_left _ m) e
  · intro v m
    obtain ⟨i,t,e⟩ := p.dom v m
    exact ⟨i,mem_union_left _ t,e⟩
  intro T m
  exact (p.hit T m).mono (inter_subset_inter Subset.rfl subset_union_left)

theorem Availability.sample (f : Availability d q y a b k)
    (r : Region d W h) (large : ∀ T ∈ D, T ⊆ W ∧ h ≤ T.card)
    (rate : 0 < g) (margin : W.card * g + b ≤ h)
    (time : (D.card + (W.card:ℝ)) * exp (-(n*g)) < 1)
    (init : Ready d q y a 1 B) (space : B.card + 3*n ≤ k) :
    ∃ P, Meets d W D P ∧ P.card ≤ 3*n ∧ Ready d q y a 1 (B ∪ P) ∧ Disjoint B P := by
  have lt : b < h := by
    have w : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr r.ne)
    linarith only [margin,mul_pos w rate]
  let E := D ∪ W.image (hood d.G W)
  have t : (E.card:ℝ) ≤ D.card + (W.card:ℝ) := by
    exact_mod_cast (card_union_le D (W.image (hood d.G W))).trans (Nat.add_le_add_left card_image_le _)
  have s (T) (m : T ∈ E) : T ⊆ W ∧ W.card * g + b ≤ T.card := by
    rcases mem_union.mp m with u|u
    · exact ⟨(large T u).1,margin.trans (large T u).2⟩
    obtain ⟨i,iW,rfl⟩ := mem_image.mp u
    exact ⟨filter_subset _ _,margin.trans (r.deg i iW)⟩
  obtain ⟨S,w,ds,sz,j,hit⟩ := f.hit_family r.ne r.sub rate s init (by omega)
    ((mul_le_mul_of_nonneg_right t (exp_pos _).le).trans_lt time)
  have dom : Dominates d.G W S := by
    intro i m
    obtain ⟨x,xm⟩ := hit _ (mem_union_right _ (mem_image_of_mem (hood d.G W) m))
    exact ⟨x,(mem_inter.mp xm).2,(mem_filter.mp (mem_inter.mp xm).1).2.symm⟩
  obtain ⟨P,p,wP,v,l,good,dis⟩ := f.connect w r.sub r.ne (r.robust lt) dom ds j (by omega)
  refine ⟨P,⟨p,v,?_,?_⟩,by omega,good,dis⟩
  · intro i m
    obtain ⟨x,mx,u⟩ := dom i m
    exact ⟨x,wP mx,u⟩
  intro T m
  exact (hit T (mem_union_left _ m)).mono (inter_subset_inter Subset.rfl wP)
end
end AHC.State.Sample
