import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.SecondPieces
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

theorem partition {κ : ℕ → Names} {α : ℝ} (ix : Classes.Index p d z L C κ)
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) (thin : ((d.O \ C).card:ℝ) ≤ z^994)
    (inv : 1/p.β ≤ z) (num : (⌈1/p.β⌉₊:ℝ) ≤ z^2) (mov : c.movable B w α) :
    ∃ loss pieces, c.Partition w loss pieces := by
  obtain ⟨F,U,space,ext⟩ := c.space.space
  have pos : 0 < z := by linarith only [space.large]
  have sub : c.material w ⊆ C := filter_subset _ _
  obtain ⟨S,s,l,D,k,a⟩ := split_scale space.large ext space.nonneg space.rho space.rank
    inv c.space.tests (sub.trans ix.inside)
  have pieces := Classes.prune space.large ix sub ((Nat.cast_le.mpr k).trans num) k s l a
  obtain ⟨v,m⟩ := card_pos.mp (Nat.cast_pos.mp
    ((by positivity : 0 < z^950).trans_le mov.1))
  exact ⟨_,_,c.second_pieces pieces few thin (mov.2 v m).2.1.1.sample⟩

open Filter

set_option maxRecDepth 4096 in
theorem exclude_moves_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost) {κ : ℕ → Names} {B : Names} {w : ℕ},
    Classes.Index p d z L C κ → ((d.O \ C).card:ℝ) ≤ z^994 →
    c.movable B w (t+ε*t/8) → False := by
  filter_upwards [no_movable_of_rates hd hs he rates₀,rates₀.big,rates₀.pattern]
    with t stop big few
  intro ht p z F U d ext sz high L C J G cost c κ B w ix thin mov
  obtain ⟨_,_,_,_,num,inv⟩ := scale_budget hd (by linarith only [hs]) ht big sz
  obtain ⟨_,_,part⟩ := c.partition ix few thin inv num mov
  exact stop ht ext sz high c part mov

theorem exclude_moves (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost) {κ : ℕ → Names} {B : Names} {w : ℕ},
    Classes.Index p d z L C κ → ((d.O \ C).card:ℝ) ≤ z^994 →
    c.movable B w (t+ε*t/8) → False :=
  exclude_moves_of_rates hd hs he (WeightRates.fixed hd he)

end ReturnCopy
end
end AHC.State.Sample
