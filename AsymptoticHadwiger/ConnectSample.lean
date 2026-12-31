import AsymptoticHadwiger.SampleBridge
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}

open AHC.Path
variable {C : Names}

theorem Availability.grow (h : Availability d q y a b k)
    (s : S ⊆ W) (sub : W ⊆ d.O)
    (r : Robust d.G W b) (dom : Dominates d.G W S) (bs : Disjoint B S)
    (c : C ⊆ W) (bc : Disjoint B C) (jc : Joined d.G C)
    (left : (S ∩ C).Nonempty) (initial : Ready d q y a 1 (B ∪ (S ∪ C)))
    (todo : (S \ C).card ≤ n) (space : B.card + (S ∪ C).card + 2*n ≤ k) :
    ∃ P ⊆ W, S ⊆ P ∧ Joined d.G P ∧ P.card ≤ (S ∪ C).card + 2*n ∧
      Ready d q y a 1 (B ∪ P) ∧ Disjoint B P := by
  induction n generalizing C with
  | zero =>
    have t : S ⊆ C := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    rw [union_eq_right.mpr t] at initial ⊢
    exact ⟨C,c,t,jc,by simp,initial,bc⟩
  | succ n ih =>
    by_cases t : S ⊆ C
    · rw [union_eq_right.mpr t] at initial ⊢
      exact ⟨C,c,t,jc,by omega,initial,bc⟩
    have right : (S \ C).Nonempty := nonempty_iff_ne_empty.mpr
      (fun z => t (sdiff_eq_empty_iff_subset.mp z))
    have small := (card_union_le B (S ∪ C)).trans (show B.card + (S ∪ C).card ≤ k by omega)
    obtain ⟨P,w,cp,j,lt,sz,safe,dis⟩ := h.bridge s c sub r dom initial small jc left right
    have ne : (S ∩ P).Nonempty := left.mono (inter_subset_inter Subset.rfl cp)
    obtain ⟨T,t,st,jt,card,final,dt⟩ := ih w (dis bc bs) j ne safe (by omega) (by omega)
    exact ⟨T,t,st,jt,by omega,final,dt⟩

theorem Availability.connect (h : Availability d q y a b k)
    (s : S ⊆ W) (sub : W ⊆ d.O) (nw : W.Nonempty)
    (r : Robust d.G W b) (dom : Dominates d.G W S) (bs : Disjoint B S)
    (initial : Ready d q y a 1 (B ∪ S)) (space : B.card + 3*S.card ≤ k) :
    ∃ P ⊆ W, S ⊆ P ∧ Joined d.G P ∧ P.card ≤ 3*S.card ∧
      Ready d q y a 1 (B ∪ P) ∧ Disjoint B P := by
  obtain ⟨i,m⟩ := nw
  obtain ⟨v,t,_⟩ := dom _ m
  have eq := union_eq_left.mpr (singleton_subset_iff.mpr t)
  have u := h.grow s sub r dom bs (singleton_subset_iff.mpr (s t))
    (bs.mono_right (singleton_subset_iff.mpr t)) (.single v)
    ⟨v,mem_inter.mpr ⟨t,mem_singleton_self _⟩⟩ (by rwa [eq])
    (card_le_card (show S \ {v} ⊆ S from sdiff_subset)) (by rw [eq]; omega)
  rw [eq] at u
  simpa only [show S.card + 2*S.card = 3*S.card by omega] using u
end
end AHC.State.Sample
