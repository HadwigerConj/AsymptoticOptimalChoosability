import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.CandidateMove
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
variable (c' : ReturnCopy p d z δ L C J G cost)

def Matches :=
  (∀ i, PrivateAt L c.S (c.f 0) i → PrivateAt L c'.S (c'.f 0) i) ∧
  ∀ t ∈ c'.S, t ∉ exceptions d p.q (z^120) c.S

def commonRow (v : ℕ) (B : Names) :=
  Surviving p d (z^120) L C c.S B (c.f 0) v (misses d c.S ∪ J) ∧
  Surviving p d (z^120) L C c'.S B (c'.f 0) v (misses d c.S ∪ J) ∧
  rounded p d v - δ * rounded p d (c.f c.n) / 8 ≤ ∑ t ∈ B, rounded p d t

def Transfer :=
  c.Matches c' → ∀ v, c.candidate v → c'.candidate v → ∀ B, c.commonRow c' v B →
    ∃ w ∈ B, c.usable v w ∨ c'.usable v w

theorem transfer_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost), c.Transfer c' := by
  filter_upwards [two_copies_of_rates hd (by linarith only [hs]) rates₀] with t two
  intro ht p z F U d ext sz L C J G cost c c' match' v hv hv' B h
  have ey : (t:ℝ)^(0.12:ℝ) = z^120 := by unfold z; rw [scale_pow ht]; norm_num
  dsimp only at two
  rw [ey] at two
  have b := two ht ext sz (c.row hv h.1) (c'.row hv' h.2.1)
    Set.Subset.rfl Set.subset_union_left match'.1 match'.2 h.2.2
  rcases b.2 with e|e
  · obtain ⟨w,m,u⟩ := c.hit hv h.1 e
    exact ⟨w,m,.inl u⟩
  obtain ⟨w,m,u⟩ := c'.hit hv' h.2.1 e
  exact ⟨w,m,.inr u⟩

theorem transfer (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost), c.Transfer c' :=
  transfer_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end ReturnCopy
end
end AHC.State.Sample
