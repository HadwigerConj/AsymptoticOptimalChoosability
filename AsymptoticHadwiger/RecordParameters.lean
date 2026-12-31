import AsymptoticHadwiger.RecordOccurrences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}

open Real Filter
variable {D F K ε : ℝ}


def entries (k t : ℕ) := ⌈4*(k:ℝ)*log (log t)⌉₊

theorem log_times : Tendsto (fun t : ℕ => log t) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem entries_lower (hk : 2 ≤ k) (h : 1 ≤ log (log t)) : 1 ≤ entries k t := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact Nat.ceil_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans_le h))

theorem entries_upper (k : ℕ) (h : 1 ≤ log (log t)) :
    (entries k t:ℝ) ≤ (4*(k:ℝ)+1)*log (log t) := by
  have n := zero_le_one.trans h
  unfold entries
  linarith only [h,Nat.ceil_lt_add_one (show 0 ≤ 4*(k:ℝ)*log (log t) by positivity)]

theorem allowance (k : ℕ) (pd : 0 < D) (pg : 0 < γ) :
    ∀ᶠ t : ℕ in atTop, 2*D*entries k t ≤ (t:ℝ)^γ := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop 1 pg).def
    (show 0 < (1:ℝ)/(2*D*(4*k+1)) by positivity)
  filter_upwards [log_times.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp log_times).eventually_ge_atTop 1,lim.eventually small]
    with t big h step
  change 1 ≤ log (t:ℝ) at big
  change 1 ≤ log (log (t:ℝ)) at h
  change ‖(log (t:ℝ))^(1:ℝ)‖ ≤ _ * ‖(t:ℝ)^γ‖ at step
  rw [rpow_one,Real.norm_of_nonneg (zero_le_one.trans big),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),one_div,
    le_inv_mul_iff₀ (by positivity)] at step
  have le : log (log t) ≤ log (t:ℝ) := by
    linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le big)]
  rw [mul_assoc] at step
  exact (mul_le_mul_of_nonneg_left ((entries_upper k h).trans
    (mul_le_mul_of_nonneg_left le (by positivity))) (by positivity)).trans step

theorem decay (hk : 2 ≤ k) (pc : 0 < C) (pd : 0 < D) :
    ∀ᶠ t : ℕ in atTop, 2*D*C*log t*factor k^entries k t ≤ 1 := by
  filter_upwards [log_times.eventually_ge_atTop 1,log_times.eventually_ge_atTop (2*D*C)]
    with t h large
  change 1 ≤ log (t:ℝ) at h
  change 2*D*C ≤ log (t:ℝ) at large
  have pl := zero_lt_one.trans_le h
  have pk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have p := (factor_range hk).1
  have decay : factor k^entries k t ≤ ((log t)^2)⁻¹ := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_inv,log_pow,Nat.cast_ofNat]
    have le : log (factor k) ≤ -1/(2*k) := by
      have z := log_le_sub_one_of_pos p
      rw [show factor k - 1 = -1/(2*k) by unfold factor; ring] at z
      exact z
    apply (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [show 4*(k:ℝ)*log (log t) ≤ (entries k t:ℝ) from Nat.le_ceil _]
  apply (mul_le_mul_of_nonneg_left decay (by positivity)).trans
  rw [← div_eq_mul_inv,div_le_one (by positivity),pow_two]
  exact mul_le_mul_of_nonneg_right large pl.le
end
end AHC.Records
