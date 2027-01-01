import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.TwinCharges
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

open Filter Real

set_option maxRecDepth 4096 in
theorem enough_rows_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {B : Names},
    J ⊆ ↑B → (B.card:ℝ) ≤ z^21 → ((d.O \ C).card:ℝ) ≤ z^995 →
    ∀ v, c.candidate v → c'.candidate v → c.price c' v ≤ t+ε*t/8 → c.ManyRows c' v := by
  filter_upwards [affordable_rows_of_rates hd hs rates₀,rates₀.pattern,
    rates₀.twin] with t rows few large
  intro ht p z F U d ext sz high L C J G cost c c' B rep count thin v a b price
  obtain ⟨P,sub,lab⟩ := c.labels rep count
  refine rows ht ext sz c c' sub lab v
    a (c.within c' few thin a b ?_)
  have live : v ∈ d.live :=
    mem_union_left _ (c.config.setup.rules.sub a.1.1.inside)
  have small : z^997 ≤ (t:ℝ)^(0.9999:ℝ) := by
    unfold z
    rw [scale_pow ht]
    exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
  change 16/ε ≤ (t:ℝ)^(0.0001:ℝ) at large
  have tp := zero_lt_one.trans ht
  have gap := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
    (rpow_nonneg tp.le 0.9999)
  rw [mul_right_comm _ ε,← rpow_add tp,show (0.0001:ℝ)+0.9999 = 1 by norm_num,rpow_one] at gap
  linarith only [high,price,small,ext.marks_bound live,gap,mul_pos he tp]

theorem enough_rows {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {B : Names},
    J ⊆ ↑B → (B.card:ℝ) ≤ z^21 → ((d.O \ C).card:ℝ) ≤ z^995 →
    ∀ v, c.candidate v → c'.candidate v → c.price c' v ≤ t+ε*t/8 → c.ManyRows c' v :=
  enough_rows_of_rates hd hs he (WeightRates.fixed hd he)

end ReturnCopy
end
end AHC.State.Sample
