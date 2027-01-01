import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.RoundErrors

/-! A common bound for failure probabilities in the activation and rounding steps. -/
namespace AHC.Quantitative
open Real Schedule
noncomputable section
variable {H : ℝ} {t : ℕ} {u : Schedule} {a e b : ℝ}

theorem Budget.part_cost (B : Budget H t) (coeff : Size H b 500000)
    (pos : Size H e 100000) (h : 1/log (log t) ≤ a) :
    3*t*exp (b*(log t)^3) * (2*exp (-(e*(t:ℝ)^a))) ≤ 1/2 := by
  let K := 13 + b
  have size : Size H K 500002 := (Size.const B.base (by norm_num : (1:ℝ) ≤ 13)
    (by norm_num)).add coeff
  have p := B.log_pos
  have v := zero_lt_one.trans B.time
  have k := size.pos
  have low := B.polylog (div_pos pos.pos k) (B.upper (pos.div size).recip)
    (show (↑(3:ℕ):ℝ) ≤ log (log t) by norm_num; linarith only [B.large]) h
  rw [rpow_natCast,div_mul_eq_mul_div,le_div_iff₀ k] at low
  have big := le_self_pow₀ B.log_one (by decide : (3:ℕ) ≠ 0)
  have w : log (12*t*exp (b*(log t)^3)*exp (-(e*(t:ℝ)^a))) ≤ log 1 := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_exp,log_exp,Real.log_one]
    unfold K at low
    linarith only [low,big,one_le_pow₀ (n:=3) B.log_one,log_le_self (by norm_num : (0:ℝ) ≤ 12)]
  linarith only [(log_le_log_iff (by positivity) zero_lt_one).mp w]

theorem Scales.round_loss (s : Scales H u) (B : Budget H t) (i : Fin u.L) :
    ∀ h ≤ u.steps t, u.φ i*(log t)^(-2/u.ξ) ≤ u.share i h ∧
      u.lossBound i t h ≤ u.ξ*u.share i h*t/2 := by
  let b := 3*u.r i/1000
  let a := u.ξ^3*u.φ i/3
  have p := u.pos
  have f := u.φ_pos i
  have sa : Size H a 5 := ((s.xi.pow 3).mul (s.share i)).div (s.num 3)
  have sb : Size H b 3 := ((s.num 3).mul (s.ratio i)).div (s.num 1000)
  have w := B.polylog sa.pos (B.upper sa.recip)
    (B.upper ((s.num 1).add ((s.num 2).div s.xi))) (B.lower sb)
  have lp := B.log_pos
  have z : 1 ≤ log (log t) := by linarith only [B.large]
  have pt := zero_lt_one.trans B.time
  intro h d
  have low := mul_le_mul_of_nonneg_left (u.unspent_low z lp d) f.le
  refine ⟨low,(u.loss_le i d).trans ?_⟩
  rw [rpow_add lp,rpow_one] at w
  have steps : (u.steps t:ℝ)*u.ξ^2 ≤ 3/2*log t := by
    linarith only [u.steps_upper z,log_le_sub_one_of_pos lp]
  have q : (u.steps t:ℝ)*(log t)^(2/u.ξ) ≤ u.ξ*u.φ i/2*(t:ℝ)^b := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    unfold a at w
    linarith only [mul_le_mul_of_nonneg_right steps (rpow_nonneg lp.le (2/u.ξ)),w]
  have k : (u.steps t:ℝ)*(t:ℝ)^(-b) ≤ u.ξ*(u.φ i*(log t)^(-2/u.ξ))/2 := by
    rw [neg_div,rpow_neg lp.le,rpow_neg pt.le]
    field_simp
    linarith only [q]
  change (u.steps t:ℝ)*((t:ℝ)^(-b)*t) ≤ u.ξ*(u.φ i*u.unspent h)*t/2
  linarith only [mul_le_mul_of_nonneg_right k pt.le,
    mul_le_mul_of_nonneg_right low (mul_pos p pt).le]

end
end AHC.Quantitative
