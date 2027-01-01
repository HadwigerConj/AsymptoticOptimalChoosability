import AsymptoticHadwiger.ErrorSize

/-! Absorption of powers of log t, including a variable exponent. -/
namespace AHC.Quantitative.Budget
open Real
noncomputable section

variable {H a b g v : ℝ} {n m k : ℕ} {t : ℕ} (B : Budget H t)
include B

theorem large : (10:ℝ)^30 ≤ log (log t) :=
  B.base.trans ((le_self_pow₀ (by linarith only [B.base] : 1 ≤ H)
    (by decide : (1000000:ℕ) ≠ 0)).trans B.room)

theorem pos : 0 < t := Nat.cast_pos.mp (zero_lt_one.trans B.time)
theorem two : 2 ≤ t := by exact_mod_cast B.time
theorem log_pos : 0 < log (t:ℝ) := Real.log_pos B.time
theorem log_le : log (log t) ≤ log t := log_le_self B.log_pos.le
theorem log_one : 1 ≤ log (t:ℝ) := by linarith only [B.large,B.log_le]

theorem upper (s : Size H a n) (l : n ≤ 1000000 := by decide) :
    a ≤ log (log t) := (s.mono l).upper.trans B.room

theorem lower (s : Size H a n) (l : n ≤ 1000000 := by decide) :
    1/log (log t) ≤ a :=
  by simpa only [one_div_one_div] using
    one_div_le_one_div_of_le s.recip.pos (B.upper s.recip l)

theorem log_four : 10 * (log (log t))^4 ≤ log t :=
  (exp_four (show 1200 ≤ log (log t) by linarith only [B.large])).trans_eq (exp_log B.log_pos)

theorem power (c : a ≤ log (log t)) (gap : 1/log (log t) ≤ g) :
    a ≤ (t:ℝ)^g := by
  have p := B.log_pos
  have h : 1 ≤ log (log t) := by linarith only [B.large]
  have z := zero_lt_one.trans_le h
  have l := mul_le_mul_of_nonneg_left gap p.le
  have k : log (log t) ≤ log t * (1/log (log t)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ z,← sq]
    linarith only [B.log_four,pow_le_pow_right₀ h (by decide : 2 ≤ 4),sq_nonneg (log (log t))]
  rw [rpow_def_of_pos (zero_lt_one.trans B.time)]
  exact c.trans ((k.trans l).trans (by linarith only [add_one_le_exp (log t*g)]))

theorem polylog (c : 0 < b) (price : 1/b ≤ log (log t))
    (degree : a ≤ log (log t)) (gap : 1/log (log t) ≤ g) :
    (log t)^a ≤ b*(t:ℝ)^g := by
  have p := B.log_pos
  have h : 1 ≤ log (log t) := by linarith only [B.large]
  have z := zero_lt_one.trans_le h
  have v := zero_lt_one.trans B.time
  apply (log_le_log_iff (rpow_pos_of_pos p _) (mul_pos c (rpow_pos_of_pos v _))).mp
  rw [log_mul c.ne' (rpow_pos_of_pos v _).ne',log_rpow p,log_rpow v]
  have d := (log_le_self (one_div_pos.mpr c).le).trans price
  rw [one_div,log_inv] at d
  have q : (log (log t))^2 + log (log t) ≤ 1/log (log t)*log t := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ z]
    linarith only [B.log_four,pow_le_pow_right₀ h (by decide : 3 ≤ 4),
      pow_le_pow_right₀ h (by decide : 2 ≤ 4),sq_nonneg (log (log t))]
  linarith only [d,q,mul_le_mul_of_nonneg_right degree z.le,
    mul_le_mul_of_nonneg_right gap p.le]

theorem compare (d : 0 < b) (price : 1/b ≤ log (log t))
    (gap : 1/log (log t) ≤ v-a) : (t:ℝ)^a ≤ b*(t:ℝ)^v := by
  have h := B.power price gap
  rw [rpow_sub (zero_lt_one.trans B.time)] at h
  exact (div_le_div_iff₀ d (rpow_pos_of_pos (zero_lt_one.trans B.time) _)).mp h
    |>.trans_eq (mul_comm _ _) |>.trans' (le_of_eq (one_mul _).symm)

theorem log_gap (d : 0 < b) (p : 0 < g) (price : b/g ≤ log (log t))
    (gap : 1/log (log t) ≤ v-a) : b*(t:ℝ)^a*log t ≤ g*(t:ℝ)^v := by
  have pos := zero_lt_one.trans B.time
  have h := B.polylog (div_pos p d) (by rw [one_div_div]; exact price)
    (show 1 ≤ log (log t) by linarith only [B.large]) gap
  rw [rpow_one,rpow_sub pos] at h
  field_simp at h
  linarith only [h]

end
end AHC.Quantitative.Budget
