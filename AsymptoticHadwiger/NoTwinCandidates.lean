import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.PartitionSecond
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
variable {loss : Names} {pieces : Finset Names} {ε : ℝ}

open Filter

/-- The conclusion of Sections 9 and 10. All uses of the second
partition, row supply and the new endpoint are internal to the proof. -/
theorem no_candidates_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {κ : ℕ → Names} {B V : Names},
    Classes.Index p d z L C κ → J ⊆ ↑B → (B.card:ℝ) ≤ z^21 →
    ((d.O \ C).card:ℝ) ≤ z^994 → c.Matches c' →
    z^970 ≤ (V.card:ℝ) →
    (∀ v ∈ V, c.candidate v ∧ c'.candidate v ∧ c.price c' v ≤ t+ε*t/8) → False := by
  filter_upwards [choose_second_of_rates hd hs he rates₀,exclude_moves_of_rates hd hs he rates₀,rates₀.one]
    with t choose stop big
  intro ht p z F U d ext sz high L C J G cost c c' κ B V ix rep count thin same large pairs
  obtain ⟨r,w,A,mov⟩ := choose ht ext sz high c c' rep count
    (thin.trans (pow_le_pow_right₀ big (by decide : 994 ≤ 995))) same large pairs
  exact stop ht ext sz high r ix thin mov

theorem no_candidates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {κ : ℕ → Names} {B V : Names},
    Classes.Index p d z L C κ → J ⊆ ↑B → (B.card:ℝ) ≤ z^21 →
    ((d.O \ C).card:ℝ) ≤ z^994 → c.Matches c' →
    z^970 ≤ (V.card:ℝ) →
    (∀ v ∈ V, c.candidate v ∧ c'.candidate v ∧ c.price c' v ≤ t+ε*t/8) → False :=
  no_candidates_of_rates hd hs he (WeightRates.fixed hd he)

end ReturnCopy
end
end AHC.State.Sample
