import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.RoundBounds

/-! The estimates for a single rounding step, uniformly in the scale. -/
namespace AHC.Quantitative.Scales
open Real Schedule
noncomputable section
variable {H : ℝ} {t : ℕ} {u : Schedule}
variable (s : Scales H u) (B : Budget H t) (i : Fin u.L)
include s B

theorem erasure : u.outLimit i t*u.cap i t ≤ u.ξ := by
  have a := B.compare u.pos (B.upper s.xi.recip)
    (show 1/log (log t) ≤ 0-(1-u.c i/4+(-1+u.β i)) by
      unfold Schedule.β
      linarith only [B.lower ((s.c i).div (s.num 10)),u.c_pos i])
  unfold Schedule.outLimit Schedule.cap
  rw [← rpow_add (zero_lt_one.trans B.time)]
  simpa only [rpow_zero,mul_one] using a

theorem second : u.tilt i t*(2*(u.rankSize i t:ℝ)+2*u.capacity i t*u.cap i t) ≤ u.ξ := by
  have p := u.pos
  have y := u.r_pos i
  have h : u.η i ≤ u.r i/10000 := by
    unfold Schedule.η
    linarith only [mul_le_mul_of_nonneg_right u.small.le y.le,y]
  have k : u.β i ≤ u.η i := by
    have d := u.c_small i
    unfold Schedule.α at d
    unfold Schedule.β
    linarith only [d,u.c_pos i]
  have z : 0 ≤ u.η i := (s.eta i).pos.le
  have m := B.lower ((s.ratio i).div (s.num 1000))
  have a := B.compare (by positivity : 0 < u.ξ/8) (B.upper (s.xi.div (s.num 8)).recip)
    (show 1/log (log t) ≤ 0-(-(u.r i/200)+2*u.η i) by linarith only [h,y,m])
  have b := B.compare (by positivity : 0 < u.ξ/4) (B.upper (s.xi.div (s.num 4)).recip)
    (show 1/log (log t) ≤ 0-(-(u.r i/200)+(1+u.η i)+(-1+u.β i)) by linarith only [h,y,k,m])
  have pt := zero_lt_one.trans B.time
  have upper : (u.rankSize i t:ℝ) ≤ 2*(t:ℝ)^(2*u.η i) := by
    unfold Schedule.rankSize
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (t:ℝ)^(2*u.η i) by positivity),
      one_le_rpow B.time.le (show 0 ≤ 2*u.η i by positivity)]
  rw [rpow_add pt,rpow_zero] at a
  rw [rpow_add pt,rpow_add pt,rpow_zero] at b
  unfold Schedule.tilt Schedule.cap Schedule.capacity
  linarith only [a,b,mul_le_mul_of_nonneg_left upper
    (show 0 ≤ (t:ℝ)^(-(u.r i/200)) by positivity)]

theorem reserve :
    1 ≤ u.rate i t ∧ log t ≤ u.rate i t ∧ u.logTests i t ≤ u.rate i t ∧
    4*u.rate i t ≤ u.tilt i t*u.tolerance i t ∧
    4*u.rate i t ≤ ((u.roundSlack i t)^2/32)*t := by
  have p := u.r_pos i
  have m := B.lower ((s.ratio i).div (s.num 1000))
  have a := B.compare (by norm_num : (0:ℝ)<1/4) (B.upper (s.num 4).recip.recip)
    (show 1/log (log t) ≤ -(u.r i/200) + (-(3*u.r i/1000)+1) - (1-u.r i/100) by
      linarith only [m,p])
  have b := B.compare (by norm_num : (0:ℝ)<1/128) (B.upper (s.num 128).recip.recip)
    (show 1/log (log t) ≤ -(3*u.r i/1000) + (-(3*u.r i/1000)+1) - (1-u.r i/100) by
      linarith only [m,p])
  have c := B.polylog zero_lt_one (B.upper (s.num 1).recip) (B.upper (s.num 1))
    (show 1/log (log t) ≤ 1-u.r i/100 by linarith only [m,u.r_le i])
  have pt := zero_lt_one.trans B.time
  rw [rpow_one,one_mul] at c
  rw [rpow_add pt,rpow_add pt,rpow_one] at a b
  unfold Schedule.rate Schedule.logTests Schedule.tilt Schedule.tolerance Schedule.roundSlack
  exact ⟨one_le_rpow B.time.le (u.rate_pos i).le,c,rpow_le_rpow_of_exponent_le B.time.le
    (by linarith only [p]),by linarith only [a],by linarith only [b]⟩

theorem limit_cap : (Levels.limit t:ℝ) ≤ u.capacity i t := by
  have n := B.log_gap (by norm_num : (0:ℝ)<168) zero_lt_one
    (B.upper ((s.num 168).div (s.num 1)))
    (show 1/log (log t) ≤ 1+u.η i-1 by linarith only [B.lower (s.eta i)])
  rw [rpow_one,one_mul] at n
  exact (Levels.limit_estimate B.pos B.log_one).trans n

end
end AHC.Quantitative.Scales
