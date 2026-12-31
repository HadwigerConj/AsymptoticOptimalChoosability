import AsymptoticHadwiger.WindowPreparation

namespace AHC.Schedule
open Finset Coin Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n j : ℕ} {a B : ℝ}

theorem part_budget {e : ℝ} (p : 0 < B) (h : 0 < a) (s : 0 < e) :
    ∀ᶠ t : ℕ in atTop, 3*t*exp (B*(log t)^3) * (2*exp (-(e*(t:ℝ)^a))) ≤ 1/2 := by
  let K := log 12 + 1 + B
  have z : 0 ≤ log 12 := log_nonneg (by norm_num)
  have k : 0 < K := by unfold K; positivity
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have sm := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) h).def (div_pos s k)
  filter_upwards [lim.eventually sm,Records.log_times.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with t b l ht
  change 1 ≤ log (t:ℝ) at l
  have lp := zero_lt_one.trans_le l
  change ‖(log (t:ℝ))^((3:ℕ):ℝ)‖ ≤ _ * ‖(t:ℝ)^a‖ at b
  rw [rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ k] at b
  have big : log t ≤ (log t)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ l (by decide : 1 ≤ 3)
  have y := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) l) z
  have w : log (12*t*exp (B*(log t)^3)*exp (-(e*(t:ℝ)^a))) ≤ log 1 := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_exp,log_exp,log_one]
    unfold K at b
    linarith only [b,big,y]
  linarith only [(log_le_log_iff (by positivity) zero_lt_one).mp w]

variable {u} (A : u.Timing)

def Timing.tolerance := A.ω/(A.M+1:ℝ)

theorem Timing.tolerance_pos : 0 < A.tolerance := by
  have := A.pos
  unfold tolerance
  positivity

theorem Timing.tolerance_le : A.tolerance ≤ 1 :=
  (div_le_self A.pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans A.tiny

theorem Timing.cost (t : ℕ) : ((A.M:ℝ)+1)*(A.tolerance*t) = A.ω*t := by
  unfold tolerance
  field_simp

theorem Timing.afford (p : 0 < B) : ∀ᶠ t : ℕ in atTop,
    3*t*exp (B*(log t)^3) * (2*exp (-(A.tolerance^2/32)*t)) ≤ 1/2 := by
  have := A.tolerance_pos
  simpa only [rpow_one,neg_mul] using
    part_budget p zero_lt_one (show 0 < A.tolerance^2/32 by positivity)

end
end AHC.Schedule
