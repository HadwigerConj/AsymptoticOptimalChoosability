import AsymptoticHadwiger.CoinBlock

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
variable [DecidableEq V] {U W : Finset V} {w r : V → ℝ} {θ : ℝ}

/-- Total weight selected by one random set inside a test. -/
def picked (U : Finset V) (w : V → ℝ) (H : Finset V) :=
  ∑ v ∈ U, w v * flag (v ∈ H)

theorem picked_eq (U : Finset V) (w : V → ℝ) (H : Finset V) :
    picked U w H = ∑ v ∈ U ∩ H, w v := by
  rw [show U ∩ H = U.filter (· ∈ H) by ext; simp,sum_filter]
  simp [picked,flag]

omit [DecidableEq V] in
theorem picked_nn (m : ∀ v ∈ U, 0 ≤ w v) (H : Finset V) : 0 ≤ picked U w H :=
  sum_nonneg fun v h => mul_nonneg (m v h) (flag_nn _)

theorem picked_off (U : Finset V) (w : V → ℝ) (H : Finset V) :
    (∑ v ∈ U \ H, w v) = (∑ v ∈ U, w v) - picked U w H := by
  rw [picked_eq,eq_sub_iff_add_eq]
  have h : U \ H = U \ (U ∩ H) := by ext; simp
  rw [h,sum_sdiff inter_subset_left]

theorem exp_neg_quad {x : ℝ} (n : 0 ≤ x) : exp (-x) ≤ 1-x+x^2 := by
  rcases le_total x 1 with a|a
  · simpa only [neg_sq,sub_eq_add_neg] using
      (quadratic (by rwa [abs_neg,abs_of_nonneg n] : |-x| ≤ 1))
  have b := exp_le_one_iff.mpr (neg_nonpos.mpr n)
  nlinarith only [b,mul_le_mul_of_nonneg_left a n]

/-- A one-sided estimate for a single selection. It applies to
every subset W of the test, including the vertices missed by earlier draws. -/
def Saving (I : Finset α) (p : α → ℝ) (X : Finset α → Finset V)
    (U : Finset V) (θ : ℝ) (r : V → ℝ) :=
  ∀ W ⊆ U, ∀ w : V → ℝ, (∀ v ∈ W, 0 ≤ w v ∧ w v ≤ 2) →
    avg I p (fun S => exp (-(θ * picked W w (X S)))) ≤
      1 - θ*(∑ v ∈ W, w v*r v)

variable {X : Finset α → Finset V}

theorem Saving.remove (a : Saving I p X U θ r) (z : 0 ≤ θ)
    (sub : W ⊆ U) (m : ∀ v ∈ W, 0 ≤ w v ∧ w v ≤ 2) :
    avg I p (fun S => exp (θ * ∑ v ∈ W \ X S, w v)) ≤
      exp (θ * ∑ v ∈ W, w v*exp (-(r v))) := by
  simp only [picked_off,mul_sub]
  simp only [sub_eq_add_neg,exp_add,avg_mul]
  apply (mul_le_mul_of_nonneg_left (a W sub w m) (exp_pos _).le).trans
  have b : 1-θ*(∑ v ∈ W, w v*r v) ≤ exp (-(θ*(∑ v ∈ W, w v*r v))) :=
    (by linarith only [add_one_le_exp (-(θ*(∑ v ∈ W, w v*r v)))])
  apply (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,← sub_eq_add_neg,← mul_sub,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ z
  refine sum_le_sum fun v h => ?_
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-(r v))) (m v h).1]

end
end AHC.Coin
