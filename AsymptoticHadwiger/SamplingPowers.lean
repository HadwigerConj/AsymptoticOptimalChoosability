import AsymptoticHadwiger.JointSamples
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}


theorem power_gap (hz : 3000 ≤ z) {i j : ℕ} (ij : i < j) {w : ℝ} (hw : w ≤ 3000) :
    w*z^i ≤ z^j := by
  have pz : 1 ≤ z := by linarith
  refine (mul_le_mul_of_nonneg_right (hw.trans hz) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ pz ij

theorem power_large (hz : 3000 ≤ z) {i : ℕ} (hi : 0 < i) : 3000 ≤ z^i := by
  simpa using power_gap hz hi (le_refl (3000:ℝ))

theorem choices (hz : 3000 ≤ z) (h : Extremal p F U d) (ny : 0 ≤ y)
    (hy : y ≤ z^120) (nr : 0 ≤ p.ρ) (hr : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z)
    {j : ℕ} (lo : 1 ≤ j) (hi : j+246 ≤ m) :
    Availability d p.q y z (z^m) ⌊z^j⌋₊ := by
  have pz : 0 < z := by linarith
  have sz := Nat.floor_le (by positivity : 0 ≤ z^j)
  have base : z ≤ z^j := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ z) lo
  have ub : z + (⌊z^j⌋₊:ℝ) ≤ 2*z^j := by linarith
  apply available h ny nr
  calc
    _ ≤ z^j + z^j * (z^120 * (z * z))^2 +
        (z^120 * z * (2*z^j) + z^j * ((z^120)^2 * z * z)) := by gcongr
    _ = z^j + z^(j+244) + (2*z^(j+121) + z^(j+242)) := by
      simp only [pow_add]
      ring
    _ ≤ z^m := by
      linarith only [power_gap hz (show j < m by omega) (by norm_num : (5:ℝ) ≤ 3000),
        power_gap hz (show j+244 < m by omega) (by norm_num : (5:ℝ) ≤ 3000),
        power_gap hz (show j+121 < m by omega) (by norm_num : (5:ℝ) ≤ 3000),
        power_gap hz (show j+242 < m by omega) (by norm_num : (5:ℝ) ≤ 3000)]

theorem tries (hz : 3000 ≤ z) (sw : (W.card:ℝ) ≤ z^1001) (sd : (D.card:ℝ) ≤ z^2000) :
    (D.card + (W.card:ℝ)) * exp (-((⌈z^80⌉₊:ℝ)*(1/z^70))) < 1 := by
  have pz : 0 < z := by linarith
  have h : 1 ≤ z := by linarith
  rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  have step : z^10 ≤ (⌈z^80⌉₊:ℝ)*(1/z^70) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (z^80))
      (by positivity : 0 ≤ 1/z^70))
    exact le_of_eq (by field_simp)
  have small : D.card + (W.card:ℝ) ≤ z^2001 := by
    linarith only [sw,sd,pow_le_pow_right₀ h (by decide : 1001 ≤ 2000),
      power_gap hz (by decide : 2000 < 2001) (by norm_num : (2:ℝ) ≤ 3000)]
  refine small.trans_lt (lt_of_lt_of_le ?_ (exp_le_exp.mpr step))
  rw [← exp_log (by positivity : 0 < z^2001),exp_lt_exp,log_pow]
  norm_num
  linarith only [log_le_sub_one_of_pos pz,
    power_gap hz (by decide : 1 < 10) (by norm_num : (2001:ℝ) ≤ 3000)]

theorem margin (hz : 3000 ≤ z) (sw : (W.card:ℝ) ≤ z^1001) :
    W.card * (1/z^70) + z^400 ≤ z^940 := by
  have pz : 0 < z := by linarith
  have e : z^1001 * (1/z^70) = z^931 := by field_simp
  linarith only [e,mul_le_mul_of_nonneg_right sw (by positivity : 0 ≤ 1/z^70),
    power_gap hz (by decide : 931 < 940) (by norm_num : (2:ℝ) ≤ 3000),
    power_gap hz (by decide : 400 < 940) (by norm_num : (2:ℝ) ≤ 3000)]
end
end AHC.State.Sample
