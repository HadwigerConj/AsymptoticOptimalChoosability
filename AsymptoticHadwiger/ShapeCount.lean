import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.SampleShapes
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

open Real Filter

theorem exponent (hd : 0 < δ) (hs : δ ≤ 1/100) :
    8*(δ^2/25) * (⌈6/δ⌉₊:ℝ) + 0.0005 ≤ 0.02 := by
  have a := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6/δ)) hd
  rw [mul_add,mul_div_cancel₀ _ hd.ne',mul_one] at a
  have b := mul_le_mul_of_nonneg_left a.le hd.le
  nlinarith only [b,hs,mul_le_mul_of_nonneg_left hs hd.le]

theorem cost_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ (_ : 1 < (t:ℝ)),
    let k := ⌈6/δ⌉₊
    ∀ X : Finset Names, (X.card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) →
      ((k:ℝ)+1)*(Fintype.card (Code X k) * scale t^600) ≤ scale t^620 := by
  let k := ⌈6/δ⌉₊
  filter_upwards [rates₀.shapes] with t size
  intro ht k' X c
  have tp := zero_lt_one.trans ht
  have g := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) c k) size
    (by positivity) (by positivity)
  rw [← rpow_mul_natCast tp.le,← rpow_add tp] at g
  have h : (t:ℝ)^(8*(δ^2/25)*(k:ℝ)+0.0005) ≤ scale t^20 := by
    rw [scale_pow ht]
    exact rpow_le_rpow_of_exponent_le ht.le (by simpa [k] using (show _ ≤ 0.001*(20:ℝ) from (exponent hd hs).trans (by norm_num)))
  rw [count,Nat.cast_mul,Nat.cast_pow,show 620 = 20+600 from rfl,pow_add]
  change ((k:ℝ)+1) * (((X.card:ℝ)^k * factor k) * scale t^600) ≤ _
  rw [← mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (g.trans h) (by positivity)

theorem cost (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ (_ : 1 < (t:ℝ)),
    let k := ⌈6/δ⌉₊
    ∀ X : Finset Names, (X.card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) →
      ((k:ℝ)+1)*(Fintype.card (Code X k) * scale t^600) ≤ scale t^620 :=
  cost_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end Shapes
end
end AHC.State.Sample
