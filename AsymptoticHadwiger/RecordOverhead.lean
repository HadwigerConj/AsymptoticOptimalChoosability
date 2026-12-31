import AsymptoticHadwiger.RecordParameters
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}

open Real Filter
variable {D F K ε : ℝ}



def multiplier (k : ℕ) (K F : ℝ) := |log K| + (4*(k:ℝ)+1)*(|log F|+1)

theorem overhead_log (k : ℕ) (pf : 0 < F) (pk : 0 < K)
    (big : 1 ≤ log (t:ℝ)) (h : 1 ≤ log (log t)) :
    log (K*(F*log t)^entries k t) ≤ multiplier k K F*(log (log t))^2 := by
  have p := zero_lt_one.trans_le big
  have w := zero_lt_one.trans_le h
  have f : log (F*log t) ≤ (|log F|+1)*log (log t) := by
    rw [log_mul pf.ne' (by positivity)]
    linarith only [le_abs_self (log F),
      mul_le_mul_of_nonneg_left h (abs_nonneg (log F))]
  rw [log_mul pk.ne' (by positivity),log_pow]
  have term := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) (entries k t))
  have upper := mul_le_mul_of_nonneg_right (entries_upper k h)
    (show (0:ℝ) ≤ (|log F|+1)*log (log t) by positivity)
  have base := mul_le_mul_of_nonneg_left (one_le_pow₀ h (n:=2)) (abs_nonneg (log K))
  unfold multiplier
  linarith only [term,upper,base,le_abs_self (log K)]

theorem overhead (k : ℕ) (pf : 0 < F) (pk : 0 < K) (pe : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, K*(F*log t)^entries k t ≤ (t:ℝ)^ε := by
  have pm : 0 < multiplier k K F := by unfold multiplier; positivity
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).def
    (div_pos pe pm)
  filter_upwards [log_times.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp log_times).eventually_ge_atTop 1,log_times.eventually small,
    eventually_gt_atTop (0:ℕ)] with t big h z ht
  change 1 ≤ log (t:ℝ) at big
  change 1 ≤ log (log t) at h
  have pos := zero_lt_one.trans_le big
  change ‖(log (log t))^(2:ℝ)‖ ≤ _ * ‖(log t)^(1:ℝ)‖ at z
  rw [rpow_one,Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg pos.le,
    div_mul_eq_mul_div,le_div_iff₀ pm] at z
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  exact (overhead_log k pf pk big h).trans (by linarith only [z])
end
end AHC.Records
