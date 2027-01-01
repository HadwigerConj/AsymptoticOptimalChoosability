import AsymptoticHadwiger.ErrorParameters
import AsymptoticHadwiger.WindowSpacing

/-! The concrete schedule in Section 17. -/
namespace AHC.Quantitative
open Real
noncomputable section

def betaLast (u : Schedule) := (1/10^10*u.ξ/100)/(10*u.J)/1000

theorem betaLast_pos (u : Schedule) : 0 < betaLast u := by
  have := u.width_pos
  have := u.pos
  unfold betaLast
  positivity

theorem betaLast_le (u : Schedule) : betaLast u ≤ 1 := by
  have pos : 0 < (u.J:ℝ) := by exact_mod_cast u.width_pos
  have one : 1 ≤ (u.J:ℝ) := by exact_mod_cast u.width_pos
  have small := u.small
  unfold betaLast
  field_simp
  linarith

theorem scaled_beta (u : Schedule) (i : Fin u.L) : u.β i = betaLast u * u.r i := by
  unfold Schedule.β Schedule.c Schedule.α Schedule.η betaLast
  ring

structure Parameters (x : ℝ) (u : Schedule) : Prop where
  accuracy : u.ξ = xi x
  ratio : u.R = ⌈1000/(u.ε*betaLast u)⌉₊

variable {x : ℝ} {u : Schedule}

theorem parameters (hx : 1200 ≤ x) : ∃ u : Schedule, Parameters x u := by
  let v : Schedule := ⟨xi x,1,xi_pos hx,xi_small hx,by decide⟩
  have p := v.positive
  have q := betaLast_pos v
  let R := ⌈1000/(v.ε*betaLast v)⌉₊
  have g : 0 < R := Nat.ceil_pos.mpr (by positivity)
  exact ⟨⟨xi x,R,xi_pos hx,xi_small hx,g⟩,rfl,rfl⟩

theorem Parameters.spaced (h : Parameters x u) : u.Spaced := by
  have p := betaLast_pos u
  have e := u.positive
  apply u.spaced_of_ratio p (scaled_beta u)
  have hi : 1000/(u.ε*betaLast u) ≤ (u.R:ℝ) := by rw [h.ratio]; exact Nat.le_ceil _
  have low := (div_le_iff₀ (mul_pos e p)).mp hi
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ p]
  linarith only [low,betaLast_le u]

theorem Parameters.integral (h : Parameters x u) (hx : 1200 ≤ x) :
    ∃ N : ℕ, u.ξ*N = 1 := ⟨denominator x,by rw [h.accuracy]; exact xi_times hx⟩

theorem Parameters.small (h : Parameters x u) (hx : 1200 ≤ x) :
    u.ξ/10000000000 < alpha x := by
  rw [h.accuracy]
  simpa only [show (10:ℝ)^10 = 10000000000 by norm_num] using xi_alpha hx

theorem denominator_poly (hx : (10:ℝ)^30 ≤ x) :
    (denominator x:ℝ) ≤ x^3 := by
  refine (denominator_bounds (by linarith : 1200 ≤ x)).2.trans ?_
  rw [pow_succ' x 2]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx]) (sq_nonneg _)

theorem Parameters.level_bounds (h : Parameters x u) (hx : (10:ℝ)^30 ≤ x) :
    (u.L:ℝ) ≤ x^154 ∧ (u.J:ℝ) ≤ x^4 ∧ (u.R:ℝ) ≤ x^12 := by
  let D := (denominator x:ℝ)
  have x1 : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have dp : 0 < D := one_div_pos.mp (xi_pos (by linarith : 1200 ≤ x))
  have dx : D ≤ x^3 := denominator_poly hx
  have j : 0 < (u.J:ℝ) := by exact_mod_cast u.width_pos
  have a : 100/u.ε = 10000*D := by
    unfold Schedule.ε
    rw [h.accuracy]
    change 100/(1/D/100) = _
    field_simp
    ring
  have b : 10/(u.ε*u.τ) = 1000*D^51 := by
    unfold Schedule.ε Schedule.τ
    rw [h.accuracy]
    change 10/(1/D/100*(1/D)^50) = _
    field_simp
    ring
  have c : 1000/(u.ε*betaLast u) = 10^21*D^2*u.J := by
    unfold Schedule.ε betaLast
    rw [h.accuracy]
    change 1000/(1/D/100*((1/10^10*(1/D)/100)/(10*u.J)/1000)) = _
    field_simp
    ring
  have ceiling {y : ℝ} (hy : 1 ≤ y) : (↑⌈y⌉₊:ℝ) ≤ 2*y := by
    linarith only [hy,Nat.ceil_lt_add_one (zero_le_one.trans hy)]
  have d1 : 1 ≤ D := by
    have y : 0 < denominator x := Nat.cast_pos.mp dp
    change (1:ℝ) ≤ (denominator x:ℝ)
    exact_mod_cast Nat.succ_le_of_lt y
  have ub : (u.J:ℝ) ≤ x^4 := by
    change (↑⌈100/u.ε⌉₊:ℝ) ≤ _
    rw [a]
    refine (ceiling (by linarith only [d1])).trans ?_
    rw [← mul_assoc, pow_succ' x 3]
    exact mul_le_mul (by linarith only [hx]) dx dp.le xp.le
  refine ⟨?_,ub,?_⟩
  · change (↑⌈10/(u.ε*u.τ)⌉₊:ℝ) ≤ _
    rw [b]
    refine (ceiling (by linarith only [one_le_pow₀ d1 (n:=51)])).trans ?_
    calc
      _ ≤ x*(x^3)^51 := by rw [← mul_assoc]; gcongr; linarith only [hx]
      _ = _ := by ring
  · have j1 : 1 ≤ (u.J:ℝ) := by exact_mod_cast u.width_pos
    rw [h.ratio,c]
    have one : 1 ≤ (10:ℝ)^21*D^2*u.J :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by norm_num) (one_le_pow₀ d1)) j1
    refine (ceiling one).trans ?_
    calc
      _ ≤ x^2*(x^3)^2*x^4 := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        exact (show 2*(10:ℝ)^21 ≤ x by linarith only [hx]).trans (le_self_pow₀ x1 (by decide))
      _ = _ := by ring

end
end AHC.Quantitative
