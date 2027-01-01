import AsymptoticHadwiger.ErrorMixing
import AsymptoticHadwiger.ActivationTolerance

/-! Control of the time and locality parameters. -/
namespace AHC.Quantitative
open Real Schedule
noncomputable section

variable {u : Schedule} {H x : ℝ}

theorem Scales.omega_size (s : Scales H u) : Size H (omega u) 53 :=
  (s.tau.mul (s.count.mul s.max).recip).div (s.num (10^5))

theorem Parameters.reset_size (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x) :
    Size (capital x) ((2:ℝ)^(u.maxB+1)) 1 := by
  have s := p.scales hx
  have x1 : 1 ≤ x := by linarith
  have l : 1 ≤ (u.L:ℝ) := by exact_mod_cast u.length_pos
  have b : 1 ≤ (u.maxB:ℝ) := by exact_mod_cast u.maxB_pos
  have cap : (u.maxB:ℝ) ≤ exp (x^200) :=
    (le_mul_of_one_le_left (zero_le_one.trans b) l).trans (p.window hx)
  have top : 1200 ≤ exp (x^200) := by
    linarith only [hx,le_self_pow₀ x1 (by decide : (200:ℕ) ≠ 0),add_one_le_exp (x^200)]
  apply Size.of_unit s.base (one_le_pow₀ (by norm_num))
  apply le_trans _ (tower_pow x1 (by decide : 3 ≤ 3) (by decide : 200 ≤ 1000))
  change (2:ℝ)^(u.maxB+1) ≤ exp (exp (exp (x^200)))
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (u.maxB:ℝ)+1),cap,b,exp_four top,
    le_self_pow₀ (show 1 ≤ exp (x^200) by linarith) (by decide : (4:ℕ) ≠ 0)]

theorem Parameters.blocks_size (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x) :
    Size (capital x) (blocks u:ℝ) 56 := by
  have s := p.scales hx
  have a := p.reset_size hx
  have b := (s.num 4).div s.omega_size
  have one : 1 ≤ (blocks u:ℝ) := by exact_mod_cast blocks_pos u
  have n := (a.mul b).ceil
  refine ⟨s.base,zero_lt_one.trans_le one,?_,?_⟩
  · apply le_trans _ n.upper
    exact Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (log_le_self b.pos.le) a.pos.le))
  · exact (div_le_self zero_le_one one).trans (one_le_pow₀ a.one)

structure Clock (H : ℝ) {u : Schedule} (A : u.Timing) : Prop where
  error : Size H A.ω 53
  steps : Size H (A.M:ℝ) 70
  width : Size H (A.width:ℝ) 90
  degree : Size H A.exponent 110
  slack : Size H A.tolerance 10000

theorem Parameters.clock (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x) :
    Clock (capital x) (timing u) := by
  have s := p.scales hx
  have n := p.blocks_size hx
  have m : Size (capital x) ((timing u).M:ℝ) 70 := by
    change Size _ (mixingTime u:ℝ) _
    unfold mixingTime
    push_cast
    exact (((((s.num 2).mul (s.max.add (s.num 1))).mul n).add s.max).add
      (s.num 10)).mono (by decide)
  have w : Size (capital x) ((timing u).width:ℝ) 90 := by
    unfold Timing.width
    push_cast
    exact ((((s.num 2).mul m).add ((s.num 4).mul s.max)).add (s.num 10)).mono (by decide)
  refine ⟨s.omega_size,m,w,?_,?_⟩
  · unfold Timing.exponent
    push_cast
    exact ((s.num 3).add (s.b.mul (((s.num 2).mul w).add (s.num 1)))).mono (by decide)
  · exact (s.omega_size.div (m.add (s.num 1))).mono (by decide)

end
end AHC.Quantitative
