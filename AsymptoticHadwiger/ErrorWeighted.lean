import AsymptoticHadwiger.ErrorCover
import AsymptoticHadwiger.ExtremalTheorem

/-! The finite-precision version of Theorem 3 used in Section 17. -/
namespace AHC.Quantitative
open State Filter

/-- Equation (17.1), simultaneously for all surpluses κ ≥ s^10, with x = 1/s. -/
theorem weighted_finite :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, tower 3 (x^1000) ≤ t →
      ∀ κ : ℝ, (1/x)^10 ≤ κ → MassBound x κ t := by
  filter_upwards [matching_large,eventually_ge_atTop (1200:ℝ)] with x law hx
  intro t h κ lo
  have xp : 0 < x := by linarith
  have hd : 0 < 1/x := by positivity
  have hs : 1/x ≤ 0.01 := (one_div_le_one_div_of_le (by norm_num) hx).trans (by norm_num)
  have he : 0 < κ/2 := half_pos (lt_of_lt_of_le (by positivity) lo)
  have rates := rates_at hx h (law t h) (div_le_div_of_nonneg_right lo (by norm_num))
  have ht := threshold_one hx h
  apply mass_of_value hd hs he rates ht
  exact (eventually_pure.mp (Sample.extremal_bound_of_rates hd hs he rates)) ht

/-- The dual estimate needed for the transfer, with no surplus left to choose. -/
theorem transfer_input :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, tower 6 (x^1000) ≤ t → LocalDual x t := by
  filter_upwards [weighted_finite,eventually_ge_atTop (1200:ℝ)] with x bound hx
  intro t h
  have m := bound t (((height _) (by decide : 3 ≤ 6)).trans h) (kappa x) (kappa_range hx).1
  exact m.dual hx

end AHC.Quantitative
