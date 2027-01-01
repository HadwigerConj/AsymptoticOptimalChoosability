import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.SupplyTwinRows
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



open Filter Real

theorem row_rounding_of_rates (hd : 0 < δ) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    1/p.u ≤ p.β^3 ∧ p.β ≤ δ/16 := by
  filter_upwards [rates₀.rows] with t large
  intro ht p
  have tp := zero_lt_one.trans ht
  change 16/δ ≤ (t:ℝ)^(δ^2/25) at large
  change 1/(⌈(t:ℝ)^(6*(δ^2/25))⌉₊:ℝ) ≤ ((t:ℝ)^(-(δ^2/25)))^3 ∧
    (t:ℝ)^(-(δ^2/25)) ≤ δ/16
  rw [rpow_neg tp.le,inv_pow,one_div]
  constructor
  · rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [← rpow_mul_natCast tp.le]
    apply rpow_le_rpow_of_exponent_le ht.le
    push_cast
    nlinarith
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [(div_le_iff₀ hd).mp large]

theorem row_rounding (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    1/p.u ≤ p.β^3 ∧ p.β ≤ δ/16 :=
  row_rounding_of_rates hd (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end
end AHC.State.Sample
