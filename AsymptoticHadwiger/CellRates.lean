import AsymptoticHadwiger.CellSubsets
import AsymptoticHadwiger.TransferScales

namespace AHC.Schedule
open Finset Filter Real Cells
noncomputable section
variable (u : Schedule) (i : Fin u.L)

theorem exponent_pos : 0 < u.α i := by
  have := u.pos
  have := u.r_pos i
  unfold α η
  positivity

theorem exponent_small : 13*u.α i ≤ 1 := by
  unfold α η
  linarith only [mul_le_of_le_one_right u.pos.le (u.r_le i),u.small]

theorem c_pos : 0 < u.c i := by
  have := u.exponent_pos i
  have := u.width_pos
  unfold c
  positivity

theorem c_width : u.c i*u.J = u.α i/10 := by
  have : (0:ℝ) < u.J := by exact_mod_cast u.width_pos
  unfold c
  field_simp

theorem c_small : u.c i ≤ u.α i/10 := by
  rw [← u.c_width i]
  exact le_mul_of_one_le_right (u.c_pos i).le (by exact_mod_cast u.width_pos)

theorem rounding_budget : 1/(u.J:ℝ) + u.ε/16 ≤ u.ε/8 := by
  have j : (0:ℝ) < u.J := by exact_mod_cast u.width_pos
  have h : 100 ≤ (u.J:ℝ)*u.ε := (div_le_iff₀ u.positive).mp (Nat.le_ceil _)
  have b : 1/(u.J:ℝ) ≤ u.ε/100 := (div_le_iff₀ j).mpr (by linarith only [h])
  linarith only [b,u.positive]

theorem term_bound {x y b : ℝ} (p : 0 < b) (l : x < y) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^x ≤ b*(t:ℝ)^y := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually ((tendsto_rpow_atTop (sub_pos.mpr l)).eventually_ge_atTop
    (1/b)),eventually_gt_atTop (0:ℕ)] with t h m
  have ht : 0 < (t:ℝ) := by positivity
  change 1/b ≤ (t:ℝ)^(y-x) at h
  rw [rpow_sub ht,le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ p] at h
  linarith only [h]

theorem cell_cost :
    ∀ᶠ t : ℕ in atTop,
      ((t:ℝ)^(u.c i))^u.J*(t/(t:ℝ)^(u.α i)) + (t:ℝ)^(1+u.β i)/(t:ℝ)^(u.c i) ≤
        u.ε/16*(t:ℝ)^(1-u.c i/4) := by
  have a : u.c i*u.J + (1-u.α i) < 1-u.c i/4 := by
    linarith only [u.c_width i,u.c_small i,u.exponent_pos i]
  have b : 1+u.β i-u.c i < 1-u.c i/4 := by
    unfold β
    linarith only [u.c_pos i]
  have p := div_pos u.positive (by norm_num : (0:ℝ) < 32)
  filter_upwards [term_bound p a,term_bound p b,eventually_gt_atTop (0:ℕ)] with t s z m
  have ht : 0 < (t:ℝ) := by positivity
  rw [rpow_add ht,rpow_sub ht,rpow_one,rpow_mul_natCast ht.le] at s
  rw [rpow_sub ht] at z
  linarith only [s,z]

end
end AHC.Schedule
