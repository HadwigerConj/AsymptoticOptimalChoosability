import AsymptoticHadwiger.DegreePromotion
import AsymptoticHadwiger.LargePromotion
import AsymptoticHadwiger.RecordPromotion

namespace AHC.Levels
open Finset Filter Real
noncomputable section
open scoped Classical
variable {V ι : Type} {t w k D j : ℕ} {a b d γ ξ C ε : ℝ}

theorem log_gap (pc : 0 < C) (pe : 0 < ε) (gap : a < b) :
    ∀ᶠ t : ℕ in atTop, C*(t:ℝ)^a*log t ≤ ε*(t:ℝ)^b := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop 1 (sub_pos.mpr gap)).def (div_pos pe pc)
  filter_upwards [lim.eventually small,eventually_gt_atTop (0:ℕ)] with t z ht
  have pt : 0 < (t:ℝ) := by positivity
  change ‖(log (t:ℝ))^(1:ℝ)‖ ≤ ε/C * ‖(t:ℝ)^(b-a)‖ at z
  rw [rpow_one,Real.norm_of_nonneg (log_natCast_nonneg _),
    Real.norm_of_nonneg (rpow_nonneg pt.le _),rpow_sub pt] at z
  field_simp at z
  linarith only [z]

theorem degree_small (pe : 0 < ε) (gap : b*w < a) :
    ∀ᶠ t : ℕ in atTop, degreeCost ((t:ℝ)^b) w t ((t:ℝ)^(1+a)) ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),Records.log_times.eventually_ge_atTop 1,
    log_gap (by norm_num : (0:ℝ) < 336) pe gap] with t ht hl z
  have pt : 0 < (t:ℝ) := by positivity
  unfold degreeCost
  rw [← rpow_mul_natCast pt.le,← mul_div_assoc,div_le_iff₀ (by positivity),rpow_add pt,rpow_one]
  have s := limit_estimate ht hl
  linarith only [mul_le_mul_of_nonneg_left s (rpow_nonneg pt.le (b*w)),
    mul_le_mul_of_nonneg_left z pt.le]

theorem large_small (pe : 0 < ε) (px : 0 < ξ) (gap : γ < b*w) :
    ∀ᶠ t : ℕ in atTop, largeRate ((t:ℝ)^γ) ξ t / ((t:ℝ)^b)^w ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),Records.log_times.eventually_ge_atTop 1,
    log_gap (show 0 < 12/ξ+1 by positivity) pe gap] with t ht hl z
  have pt : 0 < (t:ℝ) := by positivity
  change 1 ≤ log (t:ℝ) at hl
  unfold largeRate
  rw [← rpow_mul_natCast pt.le,div_le_iff₀ (by positivity)]
  linarith only [z,mul_le_mul_of_nonneg_left hl (rpow_nonneg pt.le γ)]

theorem record_small (pe : 0 < ε) (pg : 0 < γ) (gap : γ+γ < b*w) :
    ∀ᶠ t : ℕ in atTop, recordRate γ t / ((t:ℝ)^b)^w ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),Records.log_times.eventually_ge_atTop 1,
    log_gap (by norm_num : (0:ℝ) < 338) pe gap] with t ht hl z
  have pt : 0 < (t:ℝ) := by positivity
  change 1 ≤ log (t:ℝ) at hl
  have one : 1 ≤ (t:ℝ)^γ := one_le_rpow (by exact_mod_cast ht) pg.le
  have low := le_mul_of_one_le_right (zero_le_one.trans one) hl
  unfold recordRate
  rw [← rpow_mul_natCast pt.le,div_le_iff₀ (by positivity)]
  rw [rpow_add pt γ γ] at z
  linarith only [z,mul_le_mul_of_nonneg_right low (zero_le_one.trans one),
    mul_le_mul_of_nonneg_right one (zero_le_one.trans one)]
end
end AHC.Levels
