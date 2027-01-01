import AsymptoticHadwiger.ErrorSchedule
import AsymptoticHadwiger.RoundFinishSize

/-! Uniform estimates across the growing family of scales. -/
namespace AHC.Quantitative
open Real
noncomputable section

variable {x : ℝ} {u : Schedule} {t : ℕ}

/-- The largest window and the reciprocals of all shares have a common
bound. The number of scales need not be fixed as x increases. -/
theorem Parameters.window (h : Parameters x u) (hx : (10:ℝ)^30 ≤ x) :
    (u.L:ℝ)*u.maxB ≤ exp (x^200) := by
  obtain ⟨l,j,r⟩ := h.level_bounds hx
  have lp : 0 < (u.L:ℝ) := by exact_mod_cast u.length_pos
  have jp : 0 < (u.J:ℝ) := by exact_mod_cast u.width_pos
  have rp : 0 < (u.R:ℝ) := by exact_mod_cast u.growth
  have x1 : 1 ≤ x := by linarith
  have al : (↑(u.L-1):ℝ) ≤ x^154 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans l
  have term : (↑(u.L-1):ℝ) * log u.R ≤ x^166 := by
    calc
      _ ≤ (↑(u.L-1):ℝ) * x^12 := mul_le_mul_of_nonneg_left
        ((log_le_self rp.le).trans r) (Nat.cast_nonneg _)
      _ ≤ x^154 * x^12 := mul_le_mul_of_nonneg_right al (by positivity)
      _ = _ := by ring
  have sum : log u.L + (log u.J + (↑(u.L-1):ℝ) * log u.R) ≤ x^200 := by
    have a := ((log_le_self lp.le).trans l).trans (pow_le_pow_right₀ x1 (by decide : 154 ≤ 166))
    have b := ((log_le_self jp.le).trans j).trans (pow_le_pow_right₀ x1 (by decide : 4 ≤ 166))
    have c : 3*x^166 ≤ x^200 := by
      rw [show x^200 = x^34*x^166 by ring]
      exact mul_le_mul_of_nonneg_right
        ((show 3 ≤ x by linarith).trans (le_self_pow₀ x1 (by decide))) (by positivity)
    linarith only [a,b,c,term]
  unfold Schedule.maxB
  push_cast
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul lp.ne' (by positivity), log_mul jp.ne' (by positivity),log_pow,log_exp]
  exact sum

theorem Parameters.share (h : Parameters x u) (hx : (10:ℝ)^30 ≤ x) (i : Fin u.L) :
    1/u.φ i ≤ exp (x^200) := by
  unfold Schedule.φ
  rw [one_div_one_div]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u.B_max i))
    (Nat.cast_nonneg _)).trans (h.window hx)

theorem Parameters.log_budget (h : Parameters x u) (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) (i : Fin u.L) :
    168/(u.ξ*u.φ i) ≤ log t := by
  have a : 1200 ≤ x := by linarith
  have one : 1 ≤ x := by linarith
  have p := u.pos
  have q := u.φ_pos i
  have z : exp (x^200) ≤ log (log t) :=
    (tower_pow one (by decide : 1 ≤ 4) (by decide : 200 ≤ 1000)).trans (loglog_large ht)
  have d : 1/u.ξ ≤ log (log t) := by
    rw [h.accuracy]
    unfold xi
    rw [one_div_one_div]
    exact (denominator_poly hx).trans
      ((tower_pow one (by decide : 0 ≤ 4) (by decide : 3 ≤ 1000)).trans (loglog_large ht))
  have high := a.trans (loglog_base ht one)
  have ll : 1 ≤ log (log t) := by linarith
  have big : 0 < log t := (exp_pos _).trans_le (tower_log ht)
  calc
    _ = 168*(1/u.ξ)*(1/u.φ i) := by field_simp
    _ ≤ log (log t)*log (log t)*log (log t) :=
      mul_le_mul (mul_le_mul (by linarith only [high]) d (by positivity)
        (zero_le_one.trans ll)) ((h.share hx i).trans z) (by positivity) (by positivity)
    _ = (log (log t))^3 := by ring
    _ ≤ 10*(log (log t))^4 := by
      exact (pow_le_pow_right₀ ll (by decide : 3 ≤ 4)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    _ ≤ exp (log (log t)) := exp_four high
    _ = log t := exp_log big

/-- The last greedy step in the actual list-colouring algorithm, at the
sixfold threshold, simultaneously at every scale. -/
theorem Parameters.final_neighbours (h : Parameters x u) (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) (i : Fin u.L) :
    u.thin (u.steps t)*Levels.limit t ≤ u.ξ*u.share i (u.steps t)*t := by
  have xp : 1 ≤ x := by linarith
  have pos : (0:ℝ) < t := (exp_pos _).trans_le ht
  have l : 1 ≤ log (t:ℝ) :=
    (one_le_pow₀ xp).trans ((bottom _ _).trans (tower_log ht))
  have a := u.pos
  have b := u.φ_pos i
  have z : 168 ≤ u.ξ*u.φ i*log t := (div_le_iff₀' (mul_pos a b)).mp (h.log_budget hx ht i)
  have p := u.unspent_pos (u.steps t)
  have n := Levels.limit_estimate (Nat.cast_pos.mp pos) l
  apply (mul_le_mul (u.speed (zero_lt_one.trans_le l)) n (Nat.cast_nonneg _) (by positivity)).trans
  unfold Schedule.share
  rw [rpow_neg (zero_le_one.trans l),rpow_two]
  field_simp
  linarith only [z]

end
end AHC.Quantitative
