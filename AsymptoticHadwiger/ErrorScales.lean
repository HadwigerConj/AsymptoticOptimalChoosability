import AsymptoticHadwiger.ErrorBudget
import AsymptoticHadwiger.ErrorShares

/-! Uniform bounds on the scales, including the first scale. -/
namespace AHC.Quantitative
open Real
noncomputable section

structure Scales (H : ℝ) (u : Schedule) : Prop where
  base : 10^30 ≤ H
  xi : Size H u.ξ 1
  count : Size H (u.L:ℝ) 1
  width : Size H (u.J:ℝ) 1
  max : Size H (u.maxB:ℝ) 1
  window : ∀ i, Size H (u.B i:ℝ) 1
  share : ∀ i, Size H (u.φ i) 1
  ratio : ∀ i, Size H (u.r i) 1

variable {x H : ℝ} {u : Schedule}

theorem Parameters.scales (h : Parameters x u) (hx : (10:ℝ)^30 ≤ x) :
    Scales (capital x) u := by
  have p : 1 ≤ x := by linarith
  have large : 10^30 ≤ capital x :=
    hx.trans ((le_self_pow₀ p (by decide)).trans (bottom _ _))
  have top : exp (x^200) ≤ capital x :=
    tower_pow p (by decide : 1 ≤ 3) (by decide : 200 ≤ 1000)
  have L : 1 ≤ (u.L:ℝ) := by exact_mod_cast u.length_pos
  have J : 1 ≤ (u.J:ℝ) := by exact_mod_cast u.width_pos
  have R : 1 ≤ (u.R:ℝ) := by exact_mod_cast u.growth
  have B : 1 ≤ (u.maxB:ℝ) := by exact_mod_cast u.maxB_pos
  have high := (h.window hx).trans top
  have cap := (le_mul_of_one_le_left (zero_le_one.trans B) L).trans high
  refine ⟨large,?_,Size.of_unit large L ((le_mul_of_one_le_right (zero_le_one.trans L) B).trans high),
    Size.of_unit large J ?_,Size.of_unit large B cap,?_,?_,?_⟩
  · rw [h.accuracy]
    apply Size.recip
    apply Size.of_unit large
    · have q : 0 < denominator x := Nat.cast_pos.mp (one_div_pos.mp (xi_pos (by linarith : 1200 ≤ x)))
      exact_mod_cast q
    · exact (denominator_poly hx).trans
        (tower_pow p (by decide : 0 ≤ 3) (by decide : 3 ≤ 1000))
  · exact (Nat.cast_le.mpr ((u.B_min u.first).trans (u.B_max _))).trans cap
  · intro i
    exact Size.of_unit large (by exact_mod_cast u.B_pos i) ((Nat.cast_le.mpr (u.B_max i)).trans cap)
  · intro i
    exact ⟨large,u.φ_pos i,(u.φ_le i).trans (by rw [pow_one]; linarith only [large]),
      by rw [pow_one]; exact (h.share hx i).trans top⟩
  · intro i
    refine ⟨large,u.r_pos i,(u.r_le i).trans (by rw [pow_one]; linarith only [large]),?_⟩
    rw [pow_one,Schedule.r,one_div_div]
    have a : (u.R:ℝ)^(u.L-1) ≤ u.maxB := by
      unfold Schedule.maxB
      push_cast
      exact le_mul_of_one_le_left (by positivity) J
    exact (div_le_self (by positivity) (one_le_pow₀ R)).trans (a.trans cap)

namespace Scales
variable (s : Scales H u) (i : Fin u.L)
include s

theorem num (n : ℝ) (p : 1 ≤ n := by norm_num) (q : n ≤ 10^30 := by norm_num) :
    Size H n 1 := Size.const s.base p q

theorem epsilon : Size H u.ε 2 := s.xi.div (s.num 100)
theorem tau : Size H u.τ 50 := s.xi.pow 50
theorem eta : Size H (u.η i) 3 := ((s.num (10^10)).recip.mul s.xi).mul (s.ratio i)
theorem alpha : Size H (u.α i) 4 := (s.eta i).div (s.num 100)
theorem c : Size H (u.c i) 6 := (s.alpha i).div ((s.num 10).mul s.width)
theorem beta : Size H (u.β i) 7 := (s.c i).div (s.num 1000)
theorem b : Size H u.b 9 := (s.beta u.first).div ((s.num 100).mul (s.window u.first))
theorem rank : Size H (u.K₀:ℝ) 2 := s.xi.recip.ceil

end Scales
end
end AHC.Quantitative
