import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.ChooseLevels

/-! Promotion costs with a moving number of rules. -/
namespace AHC.Quantitative
open Real Levels Finset
noncomputable section
variable {H a b γ ε : ℝ} {w t : ℕ} {u : Schedule}
variable (s : Scales H u) (B : Budget H t)
include s

theorem allowance_size : Size H (allowance (Fin u.L)) 12 := by
  have o := s.num 1
  have q := o.add (o.add (s.count.add (s.count.add s.count)))
  simpa only [allowance,RuleIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,
    Nat.cast_add,Nat.cast_one] using ((s.num 4).mul (q.add o)).recip

include B

theorem degree (se : Size H ε 12) (gap : 1/log (log t) ≤ a-b*w) :
    degreeCost ((t:ℝ)^b) w t ((t:ℝ)^(1+a)) ≤ ε := by
  have z := B.log_gap (by norm_num : (0:ℝ) < 336) se.pos
    (B.upper ((s.num 336).div se)) gap
  have ht := B.pos
  have hl := B.log_one
  have pt := zero_lt_one.trans B.time
  unfold degreeCost
  rw [← rpow_mul_natCast pt.le,← mul_div_assoc,div_le_iff₀ (by positivity),rpow_add pt,rpow_one]
  have s := limit_estimate ht hl
  linarith only [mul_le_mul_of_nonneg_left s (rpow_nonneg pt.le (b*w)),
    mul_le_mul_of_nonneg_left z pt.le]

theorem large (se : Size H ε 12) (gap : 1/log (log t) ≤ b*w-γ) :
    largeRate ((t:ℝ)^γ) u.ξ t / ((t:ℝ)^b)^w ≤ ε := by
  have cost := ((s.num 12).div s.xi).add (s.num 1)
  have z := B.log_gap cost.pos se.pos (B.upper (cost.div se)) gap
  have hl := B.log_one
  have pt := zero_lt_one.trans B.time
  unfold largeRate
  rw [← rpow_mul_natCast pt.le,div_le_iff₀ (by positivity)]
  linarith only [z,mul_le_mul_of_nonneg_left hl (rpow_nonneg pt.le γ)]

theorem record (se : Size H ε 12) (pg : 0 < γ) (gap : 1/log (log t) ≤ b*w-(γ+γ)) :
    recordRate γ t / ((t:ℝ)^b)^w ≤ ε := by
  have z := B.log_gap (by norm_num : (0:ℝ) < 338) se.pos
    (B.upper ((s.num 338).div se)) gap
  have hl := B.log_one
  have ht := B.pos
  have pt := zero_lt_one.trans B.time
  have one : 1 ≤ (t:ℝ)^γ := one_le_rpow (by exact_mod_cast ht) pg.le
  have low := le_mul_of_one_le_right (zero_le_one.trans one) hl
  unfold recordRate
  rw [← rpow_mul_natCast pt.le,div_le_iff₀ (by positivity)]
  rw [rpow_add pt γ γ] at z
  linarith only [z,mul_le_mul_of_nonneg_right low (zero_le_one.trans one),
    mul_le_mul_of_nonneg_right one (zero_le_one.trans one)]

theorem promotion_gap (i : Fin u.L) :
    1/log (log t) ≤ u.β i-u.b*((4*u.B i+4:ℕ):ℝ) := by
  have one : 1 ≤ (u.B i:ℝ) := by exact_mod_cast u.B_pos i
  have le := le_mul_of_one_le_right u.b_pos.le one
  push_cast
  linarith only [B.lower ((s.beta i).div (s.num 2)),u.balance i,u.β_pos i,le]

end
end AHC.Quantitative
