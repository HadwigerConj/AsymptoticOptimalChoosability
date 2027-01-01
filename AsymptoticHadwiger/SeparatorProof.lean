import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.Rounding
import AsymptoticHadwiger.RobustConnectivity

namespace AHC.State.Boundary
open Filter AHC.Path
variable {ε : ℝ}

/-- Lemma 6. Both the exclusion of the paired separator and the resulting
connectivity hold for the same threshold. -/
theorem separator_of_rates (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → NoCut p U d ∧
        ∀ Z : Names, (Z.card:ℝ) ≤ (t:ℝ)^(0.99998:ℝ) → Joined d.G (d.O \ Z) := by
  filter_upwards [rates₀.matching,separator_of_rounding_of_rates δ hd hs he rates₀,
    connectivity_of_rounding_of_rates δ hd hs he rates₀] with t m sep conn
  intro ht p F U d n h high
  exact ⟨sep ht m F U d n h high,conn ht m F U d n h high⟩

theorem separator (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → NoCut p U d ∧
        ∀ Z : Names, (Z.card:ℝ) ≤ (t:ℝ)^(0.99998:ℝ) → Joined d.G (d.O \ Z) :=
  separator_of_rates δ hd hs he (WeightRates.fixed hd he)

end AHC.State.Boundary
