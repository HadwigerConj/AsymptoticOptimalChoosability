import AsymptoticHadwiger.RefineParts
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


theorem pieces_finite (v : Extremal p F U d) (test : TestBounds p y z)
    (f : Availability d p.q y a b k) (na : 0 ≤ a) (nb : 0 ≤ b) (ng : 0 ≤ g)
    (cap : ⌊1/p.β⌋₊ + 1 ≤ k) (sub : W ⊆ d.O)
    (bg : b < h/2) (gg : g < h/2) (cost : ((⌊1/p.β⌋₊:ℝ)+1)*g ≤ h/2) :
    ∃ S ⊆ W, ((W \ S).card:ℝ) ≤ ((⌊1/p.β⌋₊:ℝ)+1)*(b+h+g) ∧
      ∃ D : Finset Names, D.card ≤ ⌊1/p.β⌋₊ ∧ StrongParts d.G S D (h/2) g := by
  obtain ⟨C,s,src,thin⟩ := peel d.G W h
  have e := thin_bound v test f na nb (by linarith only [bg,nb] : 0 < h) cap
    (sdiff_subset.trans sub) thin
  rw [mul_add _ (b+h)]
  by_cases ne : C.Nonempty
  · have r : Parts d.G (C \ ∅) {C} := by simpa using Parts.single ne d.G
    obtain ⟨P,loss,D,size,ok⟩ := r.refine v test f na ng cap (s.trans sub) src bg gg cost
      (n:=⌊1/p.β⌋₊) (by rw [card_singleton]) (by simpa using ng)
    refine ⟨C \ P,sdiff_subset.trans s,?_,D,size,ok⟩
    have inc : W \ (C \ P) ⊆ (W \ C) ∪ P := by
      intro x m
      simp at m ⊢
      tauto
    exact le_trans (show ((W \ (C \ P)).card:ℝ) ≤ (W \ C).card + (P.card:ℝ) by
      exact_mod_cast (card_le_card inc).trans (card_union_le _ _)) (add_le_add e.le loss)
  refine ⟨C,s,e.le.trans (le_add_of_nonneg_right (by positivity)),∅,by simp,?_⟩
  rw [not_nonempty_iff_eq_empty.mp ne]
  exact ⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩
end
end AHC.State.Sample
