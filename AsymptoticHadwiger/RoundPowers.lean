import AsymptoticHadwiger.RoundIteration
namespace AHC.Matching
open Real Coin
noncomputable section
variable {y q l x : ℝ} {r : ℕ}

theorem gap (hy : 100 ≤ y) {m n : ℕ} (h : m < n) {a : ℝ} (ha : a ≤ 100) :
    a * y^m ≤ y^n := by
  have py : 0 < y := by linarith
  refine (mul_le_mul_of_nonneg_right (ha.trans hy) (pow_nonneg py.le m)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) h

theorem large (hy : 100 ≤ y) {m : ℕ} (hm : 0 < m) : 100 ≤ y^m := by
  simpa using gap hy hm (le_refl (100:ℝ))

theorem near (hy : 100 ≤ y) {m : ℕ} (hm : 0 < m) :
    0 < 1/y^m ∧ 1/y^m ≤ 1 := by
  have py : 0 < y := by linarith
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [large hy hm])⟩

theorem exp_small (nx : 0 ≤ x) (m : x ≤ 1) : exp x ≤ 1+2*x := by
  have h := quadratic (by rwa [abs_of_nonneg nx])
  nlinarith only [h,mul_le_mul_of_nonneg_left m nx]

theorem duration (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y) :
    r * (1/y^16) ≤ 1/y^10/4 := by
  have py : 0 < y := by linarith
  apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1/y^16)).trans
  field_simp
  linarith only [gap hy (by decide : 11 < 16) (by norm_num : (4:ℝ) ≤ 100),
    large hy (by decide : 0 < 5)]

theorem duration_exp (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y) :
    exp (2*(r*(1/y^16))) ≤ 1+1/y^10 := by
  have py : 0 < y := by linarith
  have d := duration hy hr
  exact (exp_small (by positivity) (by linarith only [d,(near hy (by decide : 0 < 10)).2])).trans
    (by linarith only [d])

theorem duration_two (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y) :
    exp (r*(1/y^16)) ≤ 2 := by
  have py : 0 < y := by linarith
  refine le_trans (exp_le_exp.mpr (le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 2))) ((duration_exp hy hr).trans ?_)
  linarith only [(near hy (by decide : 0 < 10)).2]

theorem rate_limit (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y)
    (_pl : 0 < l) (hl : l ≤ 1+1/y^10) :
    (1-1/y^9) * l * exp (2*(r*(1/y^16))) ≤ 1 := by
  have py : 0 < y := by linarith
  have a := near hy (by decide : 0 < 10)
  have b := near hy (by decide : 0 < 9)
  have ls : l * exp (2*(r*(1/y^16))) ≤ 1+1/y^9 := by
    have z : 3*(1/y^10) ≤ 1/y^9 := by
      field_simp
      linarith only [hy, gap hy (by decide : 9 < 10) (by norm_num : (3:ℝ) ≤ 100)]
    refine (mul_le_mul hl (duration_exp hy hr) (exp_pos _).le (by positivity)).trans ?_
    nlinarith only [z,mul_le_mul_of_nonneg_left a.2 a.1.le]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ls (sub_nonneg.mpr b.2)).trans ?_
  nlinarith only [sq_nonneg (1/y^9)]
end
end AHC.Matching
