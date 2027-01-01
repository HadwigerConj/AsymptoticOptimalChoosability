import AsymptoticHadwiger.ErrorParameters

/-! Polynomial errors in the weighted part of Section 17. -/
namespace AHC.Quantitative
open Real
noncomputable section

variable {t x : ℝ}

theorem weighted_threshold (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ t) :
    2000 * x^52 ≤ log t := by
  have p : 1 ≤ x := by linarith
  have q : 2000 ≤ x^2 := by nlinarith
  calc
    _ ≤ x^2*x^52 := mul_le_mul_of_nonneg_right q (by positivity)
    _ = x^54 := by rw [← pow_add]
    _ ≤ x^1000 := pow_le_pow_right₀ p (by decide)
    _ ≤ tower 2 (x^1000) := bottom _ _
    _ ≤ _ := tower_log h

/-- The error comparison immediately following (17.1). -/
theorem weighted_error (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ t) :
    exp (x^50) * t ^ (-((1/x)^2/1000)) ≤ exp (-(x^50)) := by
  have px : 0 < x := by linarith
  have pt : 0 < t := (exp_pos _).trans_le h
  rw [rpow_def_of_pos pt, ← exp_add, exp_le_exp]
  have a := weighted_threshold hx h
  have m : 0 ≤ (1/x)^2/1000 := by positivity
  have e : 2000*x^52*((1/x)^2/1000) = 2*x^50 := by
    field_simp
    ring
  linarith only [e,mul_le_mul_of_nonneg_right a m]

/-- Uniformly covers any coefficient and any exponent gap in the stated ranges. -/
theorem power_error {A g : ℝ} (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ t)
    (a : A ≤ exp (x^50)) (b : (1/x)^2/1000 ≤ g) :
    A * t ^ (-g) ≤ exp (-(x^50)) := by
  have p : 1 ≤ t := (one_le_pow₀ (by linarith : 1 ≤ x)).trans ((bottom _ _).trans h)
  refine le_trans ?_ (weighted_error hx h)
  exact mul_le_mul a (Real.rpow_le_rpow_of_exponent_le p (neg_le_neg b))
    (Real.rpow_nonneg (zero_le_one.trans p) _) (exp_pos _).le

/-- The exponential remainder can pay any fixed power of s κ, uniformly in
the allowed range of κ. Here x = 1/s. -/
theorem error_vs_slack {κ : ℝ} {m : ℕ} (hx : 1200 ≤ x) (large : 11*(m:ℝ) ≤ x)
    (lo : (1/x)^10 ≤ κ) : exp (-(x^50)) ≤ (1/x*κ)^m := by
  have p : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have z : (m:ℝ)*(11*log x) ≤ x^50 := by
    calc
      _ = (11*(m:ℝ))*log x := by ring
      _ ≤ x*x := mul_le_mul large (log_le_self p.le) (log_nonneg one) p.le
      _ = x^2 := by ring
      _ ≤ x^50 := pow_le_pow_right₀ one (by decide)
  calc
    _ ≤ exp (-((m:ℝ)*(11*log x))) := exp_le_exp.mpr (neg_le_neg z)
    _ = (1/x*(1/x)^10)^m := by
      rw [← mul_neg,exp_nat_mul,exp_neg,show (11:ℝ)*log x = (↑(11:ℕ):ℝ)*log x by norm_num,
        exp_nat_mul,exp_log p,one_div,inv_pow,← pow_succ', inv_pow, inv_pow]
    _ ≤ _ := by gcongr

end
end AHC.Quantitative
