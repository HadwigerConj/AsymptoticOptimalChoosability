import AsymptoticHadwiger.RoundDecay

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

def roundSlack (t : ℕ) := (t:ℝ)^(-(3*u.r i/1000))
def tolerance (t : ℕ) := u.roundSlack i t*t
def lossBound (t h : ℕ) := h*u.tolerance i t

theorem loss_le {t h : ℕ} (b : h ≤ u.steps t) : u.lossBound i t h ≤ u.lossBound i t (u.steps t) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by unfold tolerance roundSlack; positivity)

theorem many_rounds : ∀ᶠ t : ℕ in atTop, ∀ h ≤ u.steps t,
    u.φ i*(log t)^(-2/u.ξ) ≤ u.share i h ∧
    u.lossBound i t h ≤ u.ξ*u.share i h*t/2 := by
  let b := 3*u.r i/1000
  let a := u.ξ^3*u.φ i/3
  have p := u.pos
  have f := u.φ_pos i
  have r := u.r_pos i
  have a0 : 0 < a := by unfold a; positivity
  have b0 : 0 < b := by unfold b; positivity
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have sm := (isLittleO_log_rpow_rpow_atTop (1+2/u.ξ) b0).def a0
  filter_upwards [lim.eventually sm,Records.log_times.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp Records.log_times).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with t w l z ht
  intro h d
  change 1 ≤ log (t:ℝ) at l
  change 1 ≤ log (log (t:ℝ)) at z
  have lp := zero_lt_one.trans_le l
  have pt : 0 < (t:ℝ) := by positivity
  have low := mul_le_mul_of_nonneg_left (u.unspent_low z lp d) f.le
  refine ⟨low,(u.loss_le i d).trans ?_⟩
  change ‖(log (t:ℝ))^(1+2/u.ξ)‖ ≤ a * ‖(t:ℝ)^b‖ at w
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    rpow_add lp,rpow_one] at w
  have s : (u.steps t:ℝ)*u.ξ^2 ≤ 3/2*log t := by
    linarith only [u.steps_upper z,log_le_sub_one_of_pos lp]
  have q : (u.steps t:ℝ)*(log t)^(2/u.ξ) ≤ u.ξ*u.φ i/2*(t:ℝ)^b := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    unfold a at w
    linarith only [mul_le_mul_of_nonneg_right s (rpow_nonneg lp.le (2/u.ξ)),w]
  have k : (u.steps t:ℝ)*(t:ℝ)^(-b) ≤ u.ξ*(u.φ i*(log t)^(-2/u.ξ))/2 := by
    rw [neg_div,rpow_neg lp.le,rpow_neg pt.le]
    field_simp
    linarith only [q]
  change (u.steps t:ℝ)*((t:ℝ)^(-b)*t) ≤ u.ξ*(u.φ i*u.unspent h)*t/2
  linarith only [mul_le_mul_of_nonneg_right k pt.le,
    mul_le_mul_of_nonneg_right low (mul_pos p pt).le]

end
end AHC.Schedule
