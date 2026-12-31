import AsymptoticHadwiger.RoundDecay

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

theorem final_neighbours : ∀ᶠ t : ℕ in atTop,
    u.thin (u.steps t)*Levels.limit t ≤ u.ξ*u.share i (u.steps t)*t := by
  have x := u.pos
  have f := u.φ_pos i
  filter_upwards [Records.log_times.eventually_ge_atTop 1,
    Records.log_times.eventually_ge_atTop (168/(u.ξ*u.φ i)),eventually_gt_atTop (0:ℕ)]
    with t l g ht
  change 1 ≤ log (t:ℝ) at l
  have lp := zero_lt_one.trans_le l
  have z : 168 ≤ u.ξ*u.φ i*log t := (div_le_iff₀' (mul_pos x f)).mp g
  have p := u.unspent_pos (u.steps t)
  have n := Levels.limit_estimate ht l
  apply (mul_le_mul (u.speed lp) n (Nat.cast_nonneg _) (by positivity)).trans
  unfold share
  rw [rpow_neg lp.le,rpow_two]
  field_simp
  linarith only [z]

theorem limit_cap : ∀ᶠ t : ℕ in atTop, (Levels.limit t:ℝ) ≤ (t:ℝ)^(1+u.η i) := by
  have g : 1 < 1+u.η i := by
    have := u.pos
    have := u.r_pos i
    exact lt_add_of_pos_right _ (by unfold η; positivity)
  filter_upwards [Levels.log_gap (by norm_num : (0:ℝ) < 168) zero_lt_one g,
    Records.log_times.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with t n l ht
  rw [rpow_one,one_mul] at n
  exact (Levels.limit_estimate ht l).trans n

end
end AHC.Schedule
