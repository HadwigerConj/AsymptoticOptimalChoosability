import AsymptoticHadwiger.DegreeEstimates

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

variable {ξ : ℝ}

/-- The quantitative estimate required for connected sets promoted
because they have more than (1+ξ)t neighbours in the upper set. -/
theorem Family.heavy [Fintype V] (h : Family G (A ∪ B) P)
    (off : Disjoint A B) (minor : HadAtMost G t) (ht : 0 < t)
    (pos : 0 < ξ) (small : ξ ≤ 1) (hl : 1 ≤ log (t:ℝ))
    (many : ∀ a ∈ A, (1+ξ)*t < (links G P B a).card) :
    (A.card:ℝ) ≤ 12/ξ*log t*B.card := by
  have low (a : V) (m : a ∈ A) :
      ξ*t ≤ (excess t (links G P B a).card:ℝ) := by
    have p := many a m
    have l : (t:ℝ) ≤ (links G P B a).card := by
      apply le_trans _ p.le
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    unfold excess
    rw [Nat.cast_min,Nat.cast_sub (Nat.cast_le.mp l)]
    exact le_min (mul_le_of_le_one_left (Nat.cast_nonneg _) small) (by linarith)
  have z := Nat.cast_le (α:=ℝ) |>.mpr (h.bipartite off minor ht)
  rw [Nat.cast_sum,Nat.cast_mul] at z
  have sum := (sum_le_sum low).trans (z.trans
    (mul_le_mul_of_nonneg_right (budget_estimate ht hl) (Nat.cast_nonneg _)))
  rw [sum_const,nsmul_eq_mul] at sum
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ξ*t by positivity)
  exact sum.trans (le_of_eq (by field_simp))
end
end AHC.Levels
