import AsymptoticHadwiger.MissObstruction
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}


theorem after_delete (S Z : Names) : (S.card:ℝ) ≤ (S \ Z).card + (Z.card:ℝ) := by
  have sub : S ⊆ S \ Z ∪ Z := by simp
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem Region.delete (r : Region d W a) (pos : 0 < h) (loss : h + (Z.card:ℝ) ≤ a) :
    Region d (W \ Z) h := by
  have deg (i) (m : i ∈ W) : h ≤ ((hood d.G (W \ Z) i).card:ℝ) := by
    have eq : hood d.G (W \ Z) i = hood d.G W i \ Z := by
      ext x; simp [hood]; tauto
    rw [eq]
    linarith only [after_delete (hood d.G W i) Z,r.deg i m,loss]
  refine ⟨sdiff_subset.trans r.sub,?_,fun i m => deg i (mem_sdiff.mp m).1,?_⟩
  · obtain ⟨x,m⟩ := r.ne
    exact (card_pos.mp (Nat.cast_pos.mp (pos.trans_le (deg x m)))).mono (filter_subset _ _)
  intro T s l
  rw [show (W \ Z) \ T = W \ (W ∩ Z ∪ T) by ext; simp; tauto]
  apply r.connected _ (union_subset inter_subset_left (s.trans sdiff_subset))
  have c : ((W ∩ Z ∪ T).card:ℝ) ≤ Z.card + (T.card:ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right
      (card_le_card (show W ∩ Z ⊆ Z from inter_subset_right)) T.card)
  linarith only [loss,c,l]

def exceptions (d : Data) (q y : ℝ) (P : Names) :=
  P.biUnion (shared d q y)

theorem exceptions_size (v : Extremal p F U d) (ny : 0 ≤ y) (s : P ⊆ d.O) :
    ((exceptions d p.q y P).card:ℝ) ≤ P.card * (y * (p.R * p.ρ))^2 := by
  have g := sum_le_sum (s := P) fun i m => shared_size v ny (s m)
  rw [← Nat.cast_sum,sum_const,nsmul_eq_mul] at g
  exact (Nat.cast_le.mpr card_biUnion_le).trans g

theorem avoids (n : x ∉ exceptions d q y P) (lab : i ∈ d.A)
    (m : ∃ u ∈ P, u ∈ exceptional d q y i) : x ∉ exceptional d q y i := by
  obtain ⟨u,b,r⟩ := m
  exact fun e => n (mem_biUnion.mpr ⟨u,b,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨lab,r⟩,e⟩⟩)
end
end AHC.State.Sample
