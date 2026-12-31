import AsymptoticHadwiger.RoundMoments
import AsymptoticHadwiger.RoundFinishSize

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

def logTests (t : ℕ) := (t:ℝ)^(1-9*u.r i/500)

theorem rate_pos : 0 < 1-u.r i/100 := by linarith only [u.r_le i]

theorem reserve_rate : ∀ᶠ t : ℕ in atTop,
    1 ≤ u.rate i t ∧ log t ≤ u.rate i t ∧ u.logTests i t ≤ u.rate i t ∧
    4*u.rate i t ≤ u.tilt i t*u.tolerance i t ∧
    4*u.rate i t ≤ ((u.roundSlack i t)^2/32)*t := by
  have p := u.r_pos i
  have g : 1-u.r i/100 < -(u.r i/200) + (-(3*u.r i/1000)+1) := by linarith only [p]
  have l : 1-u.r i/100 < -(3*u.r i/1000) + (-(3*u.r i/1000)+1) := by linarith only [p]
  filter_upwards [term_bound (show (0:ℝ)<1/4 by norm_num) g,
    term_bound (show (0:ℝ)<1/128 by norm_num) l,Levels.log_gap zero_lt_one zero_lt_one
      (u.rate_pos i),eventually_gt_atTop (0:ℕ)] with t a b c ht
  have low : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have pt := zero_lt_one.trans_le low
  rw [rpow_zero,one_mul,one_mul,one_mul] at c
  rw [rpow_add pt,rpow_add pt,rpow_one] at a b
  unfold rate logTests tilt tolerance roundSlack
  exact ⟨one_le_rpow low (u.rate_pos i).le,c,rpow_le_rpow_of_exponent_le low
    (by linarith only [p]),by linarith only [a],by linarith only [b]⟩

/-- One list test, one neighbour test and a family for each partition. -/
theorem group_failure {z K : ℝ} (p : 0 < t) (l : 1 ≤ z) (lg : log t ≤ z)
    (size : K ≤ z) :
    2*exp (-(4*z)) + t*(exp K*exp (-(4*z))) ≤ exp (-z) := by
  have a : 2 ≤ exp z := by linarith only [l,add_one_le_exp z]
  have b : (t:ℝ) ≤ exp z := (log_le_iff_le_exp (by positivity)).mp lg
  have y := mul_le_mul b (exp_monotone size) (exp_pos _).le (exp_pos _).le
  have w : exp z+exp z*exp z ≤ exp (3*z) := by
    rw [show 3*z = z+z+z by ring,exp_add,exp_add]
    have e := (exp_pos z).le
    linarith only [mul_le_mul_of_nonneg_right a e,
      mul_le_mul_of_nonneg_left a (mul_nonneg e e),e]
  have r := mul_le_mul_of_nonneg_right (show 2+t*exp K ≤ exp (3*z) from
    (add_le_add a y).trans w) (exp_pos (-(4*z))).le
  rw [← exp_add,show 3*z+ -(4*z) = -z by ring] at r
  linarith only [r]

end
end AHC.Schedule
