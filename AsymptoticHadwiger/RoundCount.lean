import AsymptoticHadwiger.RoundRisk
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace AHC.Matching
open Real Coin
noncomputable section
variable {y q l x : ℝ} {r : ℕ}

def steps (y : ℝ) := ⌈log (y^10) / (1/y^16)⌉₊

theorem step_range (hy : 100 ≤ y) :
    log (y^10) ≤ steps y * (1/y^16) ∧
    steps y * (1/y^16) ≤ log (y^10) + 1/y^16 := by
  have py : 0 < y := by linarith
  have p := near hy (by decide : 0 < 16)
  have nl : 0 ≤ log (y^10) := log_nonneg (by linarith only [large hy (by decide : 0 < 10)])
  constructor
  · exact (div_le_iff₀ p.1).mp (Nat.le_ceil _)
  have z := Nat.ceil_lt_add_one (div_nonneg nl p.1.le)
  have h := mul_lt_mul_of_pos_right z p.1
  rw [add_mul,div_mul_cancel₀ _ p.1.ne',one_mul] at h
  exact h.le

theorem steps_growth (hy : 100 ≤ y) :
    1/y^1000 * exp (steps y * (1/y^16)) ≤ 1/y^200 := by
  have py : 0 < y := by linarith
  have px := near hy (by decide : 0 < 16)
  have b := exp_small px.1.le px.2
  have eq := exp_le_exp.mpr (step_range hy).2
  rw [exp_add,exp_log (by positivity : 0 < y^10)] at eq
  have u : exp (steps y * (1/y^16)) ≤ y^10*3 :=
    eq.trans (mul_le_mul_of_nonneg_left (by linarith only [b,px.2]) (by positivity))
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1/y^1000)).trans ?_
  field_simp
  linarith only [large hy (by decide : 0 < 790),
    gap hy (by decide : 10 < 800) (by norm_num : (3:ℝ) ≤ 100),
    gap hy (by decide : 210 < 1000) (by norm_num : (3:ℝ) ≤ 100)]

theorem steps_error (hy : 100 ≤ y) :
    1 + steps y * (2*(1/y^40)) ≤ 1 + 1/y^10 := by
  have py : 0 < y := by linarith
  have u : steps y * (1/y^16) ≤ y^10 := by
    linarith only [(step_range hy).2,log_le_sub_one_of_pos (by positivity : 0 < y^10),
      (near hy (by decide : 0 < 16)).2]
  have k : (steps y:ℝ) ≤ y^26 := by field_simp at u; linarith only [u]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right k
    (by positivity : 0 ≤ 2*(1/y^40))).trans ?_)
  field_simp
  linarith only [large hy (by decide : 0 < 4),
    gap hy (by decide : 26 < 30) (by norm_num : (2:ℝ) ≤ 100),
    gap hy (by decide : 36 < 40) (by norm_num : (2:ℝ) ≤ 100)]

theorem steps_gain (hy : 100 ≤ y) :
    1-1/y^8 ≤ gain (1-1/y^9) (1/y^16) (steps y) := by
  have py : 0 < y := by linarith
  have e := exp_le_exp.mpr (neg_le_neg (step_range hy).1)
  rw [exp_neg (log _),exp_log (by positivity : 0 < y^10),← one_div] at e
  have a : 1/y^10 ≤ 1/y^9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have b : 2 * (1/y^9) ≤ 1/y^8 := by
    field_simp
    linarith only [hy,gap hy (by decide : 8 < 9) (by norm_num : (2:ℝ) ≤ 100)]
  unfold gain
  linarith only [e,a,b,mul_nonneg (near hy (by decide : 0 < 9)).1.le
    (exp_pos (-(steps y * (1/y^16)))).le]
end
end AHC.Matching
