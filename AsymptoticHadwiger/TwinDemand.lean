import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.TwinProjections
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

/-- Eligibility can be imposed by deleting a set of ordinary vertices.
The remaining forbidden names are the conflicts of the candidate. -/
def Affordable (c' : ReturnCopy p d z δ L C J G cost) (v : ℕ) :=
  ∃ bad : Names, conflicts d v (profile d L v) ⊆ bad ∧
    (∀ w ∈ neighbours d v, w ∉ bad → c.eligible v w ∧ c'.eligible v w) ∧
    z^183 + (∑ i ∈ bad, due p d i) + z^990 < value p d

open Filter

theorem affordable_rows_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {P : Names},
    misses d c.S ∪ J ⊆ ↑P → (P.card:ℝ) ≤ z^140 →
    ∀ v, c.candidate v → c.Affordable c' v → c.ManyRows c' v := by
  filter_upwards [row_rounding_of_rates hd rates₀,rates₀.big,rates₀.twice]
    with t round big few
  intro ht p z F U d ext sz L C J G cost c c' P sub lab v hv h
  obtain ⟨bad,avoid,allow,h⟩ := h
  obtain ⟨D,ad,one,two,loss⟩ := project_cost hd hs ht big sz few c c' ext sub lab v
  have pos : 0 < p.θ := Real.rpow_pos_of_pos (zero_lt_one.trans ht) _
  exact c.supply_rows c' ext hd pos (round ht).1 (round ht).2 hv ad one two bad avoid allow
    (by linarith only [loss,h])

theorem affordable_rows (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {P : Names},
    misses d c.S ∪ J ⊆ ↑P → (P.card:ℝ) ≤ z^140 →
    ∀ v, c.candidate v → c.Affordable c' v → c.ManyRows c' v :=
  affordable_rows_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end ReturnCopy
end
end AHC.State.Sample
