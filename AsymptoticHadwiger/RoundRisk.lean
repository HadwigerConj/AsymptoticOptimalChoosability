import AsymptoticHadwiger.RoundPowers
namespace AHC.Matching
open Real Coin
noncomputable section
variable {y q l x : ℝ} {r : ℕ}

theorem variance_coeff (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y) (pq : 0 < q) (hq : q ≤ 1/y^200)
    (pl : 0 < l) (hl : l ≤ 1+1/y^10) :
    (y^90)^2 * (r * (l*q * exp (r*(1/y^16)))) ≤ 1 := by
  have py : 0 < y := by linarith
  have ul : l ≤ 2 := by linarith only [hl,(near hy (by decide : 0 < 10)).2]
  calc
    _ ≤ (y^90)^2 * (y * (2 * (1/y^200) * 2)) := by
      have hh := duration_two hy hr
      gcongr
    _ ≤ 1 := by
      rw [← pow_mul]
      field_simp
      rw [mul_comm]
      exact gap hy (by decide) (by norm_num)

theorem expectation_limit (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y) (pq : 0 < q) (hq : q ≤ 1/y^200)
    (pl : 0 < l) (hl : l ≤ 1+1/y^10) :
    l * exp ((r:ℝ)^2 * (1/y^16*q)) + 1/y^40 ≤ l + 2*(1/y^40) := by
  have py : 0 < y := by linarith
  have ul : l ≤ 2 := by linarith only [hl,(near hy (by decide : 0 < 10)).2]
  have tiny : (r:ℝ)^2 * (1/y^16*q) ≤ 1/y^40/4 := by
    have h := (near hy (by decide : 0 < 16)).2
    calc
      _ ≤ y^2 * (1*(1/y^200)) := by gcongr
      _ ≤ 1/y^40/4 := by
        field_simp
        linarith only [gap hy (by decide : 42 < 200) (by norm_num : (4:ℝ) ≤ 100),
          large hy (by decide : 0 < 158)]
  have e := exp_small (by positivity : 0 ≤ (r:ℝ)^2 * (1/y^16*q))
    (by linarith only [tiny,(near hy (by decide : 0 < 40)).2])
  have b := mul_le_mul ul tiny (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left e pl.le,b]

theorem small_risk (hy : 100 ≤ y) (hr : (r:ℝ) ≤ y) (pr : 1 ≤ r)
    (pq : 0 < q) (hq : q ≤ 1/y^200) (pl : 0 < l) (hl : l ≤ 1+1/y^10) :
    exp (r*(1/y^16)) * risk r l q (1/y^16) (y^90) (1/y^40) ≤
      r * (1/y^16) * (1/y^16) := by
  have py : 0 < y := by linarith
  have ul : l ≤ 2 := by linarith only [hl,(near hy (by decide : 0 < 10)).2]
  have nx : 0 ≤ r * (1/y^16) := by positivity
  have ux : r * (1/y^16) ≤ 1 := by
    linarith only [duration hy hr,(near hy (by decide : 0 < 10)).2]
  have cost : l * exp (r*(1/y^16)) * (r*(1/y^16)) ≤ 4 := by
    exact (mul_le_of_le_one_right (by positivity) ux).trans
      ((mul_le_mul ul (duration_two hy hr) (exp_pos _).le (by norm_num)).trans (by norm_num))
  have shift : y^90 * (1/y^40) = y^50 := by field_simp
  have p : (2:ℝ)^r ≤ exp ((r:ℝ)*1) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _
  have g : y^32 + y + 5 ≤ y^50 := by
    linarith only [gap hy (by decide : 32 < 50) (by norm_num : (3:ℝ) ≤ 100),
      gap hy (by decide : 1 < 50) (by norm_num : (3:ℝ) ≤ 100),
      large hy (by decide : 0 < 50)]
  unfold risk
  rw [shift]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (exp_pos _).le)
    (exp_pos _).le) ?_
  rw [← exp_add,← exp_add]
  refine le_trans (b := exp (-(y^32))) (exp_le_exp.mpr ?_) ?_
  · have b := mul_le_mul (variance_coeff hy hr pq hq pl hl) cost (by positivity) zero_le_one
    linarith only [g,ux,b,hr]
  rw [exp_neg]
  have ir : 1 ≤ (r:ℝ) := by exact_mod_cast pr
  calc
    _ ≤ (y^32)⁻¹ := (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
      (by linarith only [add_one_le_exp (y^32)])
    _ = 1/y^16 * (1/y^16) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) ir) (by positivity)
end
end AHC.Matching
