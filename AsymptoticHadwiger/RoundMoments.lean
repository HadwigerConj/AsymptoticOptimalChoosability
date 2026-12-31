import AsymptoticHadwiger.RoundErrors

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

def tilt (t : ℕ) := (t:ℝ)^(-(u.r i/200))
def cap (t : ℕ) := (t:ℝ)^(-1+u.β i)
def capacity (t : ℕ) := (t:ℝ)^(1+u.η i)
def rankSize (t : ℕ) := ⌈(t:ℝ)^(2*u.η i)⌉₊
def outLimit (t : ℕ) := (t:ℝ)^(1-u.c i/4)
def rate (t : ℕ) := (t:ℝ)^(1-u.r i/100)

theorem erasure : ∀ᶠ t : ℕ in atTop, u.outLimit i t*u.cap i t ≤ u.ξ := by
  have g : 1-u.c i/4+(-1+u.β i) < 0 := by
    unfold β
    linarith only [u.c_pos i]
  filter_upwards [term_bound u.pos g,eventually_gt_atTop (0:ℕ)] with t b p
  unfold outLimit cap
  rw [← rpow_add (by positivity : 0 < (t:ℝ))]
  simpa only [rpow_zero,mul_one] using b

theorem second_small : ∀ᶠ t : ℕ in atTop,
    u.tilt i t*(2*(u.rankSize i t:ℝ)+2*u.capacity i t*u.cap i t) ≤ u.ξ := by
  have p := u.pos
  have y := u.r_pos i
  have h : u.η i ≤ u.r i/10000 := by
    unfold η
    linarith only [mul_le_mul_of_nonneg_right u.small.le y.le,y]
  have k : u.β i ≤ u.η i := by
    have d := u.c_small i
    unfold α at d
    unfold β
    linarith only [d,u.c_pos i]
  have z : 0 ≤ u.η i := by unfold η; positivity
  have g : -(u.r i/200)+2*u.η i < 0 := by linarith only [h,y]
  have f : -(u.r i/200)+(1+u.η i)+(-1+u.β i) < 0 := by linarith only [h,y,k]
  filter_upwards [term_bound (show 0 < u.ξ/8 by positivity) g,
    term_bound (show 0 < u.ξ/4 by positivity) f,eventually_gt_atTop (0:ℕ)] with t a b ht
  have pt : 0 < (t:ℝ) := by positivity
  have low : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have upper : (u.rankSize i t:ℝ) ≤ 2*(t:ℝ)^(2*u.η i) := by
    unfold rankSize
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (t:ℝ)^(2*u.η i) by positivity),
      one_le_rpow low (show 0 ≤ 2*u.η i by positivity)]
  rw [rpow_add pt,rpow_zero] at a
  rw [rpow_add pt,rpow_add pt,rpow_zero] at b
  unfold tilt cap capacity
  linarith only [a,b,mul_le_mul_of_nonneg_left upper
    (show 0 ≤ (t:ℝ)^(-(u.r i/200)) by positivity)]

end
end AHC.Schedule
