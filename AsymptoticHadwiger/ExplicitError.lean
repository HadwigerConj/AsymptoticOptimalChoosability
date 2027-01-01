import AsymptoticHadwiger.ErrorSupply
import AsymptoticHadwiger.ErrorLevels
import AsymptoticHadwiger.ErrorWeighted

/-! The explicit error bound in Section 17. -/
namespace AHC
open Filter Quantitative

/-- Equation (17.5) suffices, simultaneously for all graphs and all
sufficiently large x = 1/s. -/
theorem Quantitative.finite :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, tower 6 (x^1000) ≤ t → FiniteBound x t := by
  filter_upwards [transfer_input,eventually_ge_atTop ((10:ℝ)^30)] with x weighted hx
  intro t ht
  obtain ⟨u,p⟩ := parameters (show 1200 ≤ x by linarith)
  exact p.finite_bound hx ht (level_input (p.scales hx) (budget hx ht))
    (cell_input p hx ht (weighted t ht))

/-- Equation (17.6) for the list chromatic number. -/
theorem explicitError : Goals.explicitError :=
  Quantitative.explicit_of_finite Quantitative.finite

/-- Both inequalities in the display, including ordinary colouring. -/
theorem explicit_colour :
    ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), HadAtMost G t →
      G.chromaticNumber ≤ listChromatic G ∧
      (listChromatic G : ℝ) ≤ (2 + 2 / (Real.log^[6] (t : ℝ))^((1 : ℝ)/1000))*t := by
  filter_upwards [explicitError] with t bound
  exact fun V _ G minor => ⟨ordinary_le_list G,bound V G minor⟩

end AHC
