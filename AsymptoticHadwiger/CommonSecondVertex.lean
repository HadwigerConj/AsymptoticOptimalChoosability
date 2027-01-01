import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.TwinSupply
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

open Filter

def demand (v : ℕ) := ((profile d L v).card:ℝ) + (c.family.card:ℝ)/p.L

def movable (A : Names) (w : ℕ) (bound : ℝ) :=
  z^950 ≤ (A.card:ℝ) ∧ ∀ v ∈ A, c.candidate v ∧ c.usable v w ∧ c.demand v ≤ bound

theorem price_left (c' : ReturnCopy p d z δ L C J G cost) :
    c.demand v ≤ c.price c' v := by
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset_union_left))
    (by linarith [p.hl])

theorem price_right (c' : ReturnCopy p d z δ L C J G cost) :
    c'.demand v ≤ c.price c' v := by
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset_union_right))
    (by linarith [p.hl])

set_option maxRecDepth 4096 in
/-- From the bound on the candidates to one common second vertex w
and enough choices of the new first vertex for Section 10. -/
theorem choose_second_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {B V : Names},
    J ⊆ ↑B → (B.card:ℝ) ≤ z^21 → ((d.O \ C).card:ℝ) ≤ z^995 → c.Matches c' →
    z^970 ≤ (V.card:ℝ) →
    (∀ v ∈ V, c.candidate v ∧ c'.candidate v ∧ c.price c' v ≤ t+ε*t/8) →
    ∃ r : ReturnCopy p d z δ L C J G cost, ∃ w A, r.movable A w (t+ε*t/8) := by
  filter_upwards [enough_rows_of_rates hd hs he rates₀,transfer_of_rates hd hs rates₀] with t rows tr
  intro ht p z F U d ext sz high L C J G cost c c' B V rep count thin same large pairs
  obtain ⟨_,_,space,vld⟩ := c.space.space
  have bo : (d.O.card:ℝ) ≤ z^1001 :=
    (Nat.cast_le.mpr (card_le_card (subset_union_left.trans vld.toValid.live_sub))).trans space.order
  obtain ⟨r,h,w,_,many⟩ := c.many_candidates c' space.large bo (tr ht ext sz c c') same large
    (fun v m => ⟨(pairs v m).1,(pairs v m).2.1,rows ht ext sz high c c' rep count thin
      v (pairs v m).1 (pairs v m).2.1 (pairs v m).2.2⟩)
  refine ⟨r,w,_,many,?_⟩
  intro v m
  obtain ⟨b,u⟩ := mem_filter.mp m
  obtain ⟨a,e,g⟩ := pairs _ b
  rcases h with rfl|rfl
  · exact ⟨a,u,(r.price_left c').trans g⟩
  exact ⟨e,u,(c.price_right r).trans g⟩

theorem choose_second {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {B V : Names},
    J ⊆ ↑B → (B.card:ℝ) ≤ z^21 → ((d.O \ C).card:ℝ) ≤ z^995 → c.Matches c' →
    z^970 ≤ (V.card:ℝ) →
    (∀ v ∈ V, c.candidate v ∧ c'.candidate v ∧ c.price c' v ≤ t+ε*t/8) →
    ∃ r : ReturnCopy p d z δ L C J G cost, ∃ w A, r.movable A w (t+ε*t/8) :=
  choose_second_of_rates hd hs he (WeightRates.fixed hd he)

end ReturnCopy
end
end AHC.State.Sample
