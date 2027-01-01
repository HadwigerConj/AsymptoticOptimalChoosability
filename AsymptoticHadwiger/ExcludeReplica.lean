import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ClassDomain
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



open Filter
variable {κ : ℕ → Names} {D : Names}

theorem Domains.exclude_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C D B : Names} {κ : ℕ → Names} {G cost : ℝ},
    Domains p d z δ L C D B κ → ∀ c : ReturnCopy p d z δ L C ↑B G cost,
    MinimumOrder d p.q (z^120) L D c.P → False := by
  filter_upwards [ReturnCopy.no_comparable_of_rates hd hs he rates₀,ReturnCopy.control_of_rates hd hs rates₀,
    rates₀.pattern,rates₀.one] with t stop ctrl few one
  intro ht p z F U d ext sz high L C D B κ G cost h c mn
  have wide : c.Wider D := ⟨h.rules,h.pat,h.safe,mn,h.ix.mates h.large one⟩
  obtain ⟨b,b',j⟩ := c.second_copy wide h.sub h.ix h.large h.many few (ctrl ht ext sz)
  have thin := (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff
    (Subset.rfl : d.O ⊆ d.O) h.sub))).trans h.thin
  obtain ⟨_,_,space,_⟩ := c.space.space
  have tiny := thin.trans (power_gap space.large (by decide : 993 < 994)
    (by norm_num : (2:ℝ) ≤ 3000))
  exact stop ht ext sz high b b' h.ix h.large Set.Subset.rfl h.count tiny j

theorem Domains.exclude {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C D B : Names} {κ : ℕ → Names} {G cost : ℝ},
    Domains p d z δ L C D B κ → ∀ c : ReturnCopy p d z δ L C ↑B G cost,
    MinimumOrder d p.q (z^120) L D c.P → False :=
  Domains.exclude_of_rates hd hs he (WeightRates.fixed hd he)

theorem Domains.path (h : Domains p d z δ L C D B κ)
    (rate : p.L - 1 = 1 + δ) (hd : 0 < δ) (hs : δ ≤ 1/100)
    (pc : P ⊆ C) (a : FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ))
    (mn : MinimumOrder d p.q (z^120) L D P) :
    LightSetup p d (z^120) δ L C P ↑B ⌈6/δ⌉₊ f n := by
  refine ⟨rate,hd,h.rules.restrict h.sub,h.pat.restrict h.sub,
    fun i m v x => h.safe i m v (h.sub x),?_,pc,a,?_⟩
  · exact (Nat.add_le_add_left (by decide : 1 ≤ 2) _).trans (a.capacity hd hs)
  intro v x sample
  refine ⟨a.full,?_⟩
  intro T sub conn full
  exact mn T (sub.trans ((insert_subset x pc).trans h.sub)) (sample.mono sub) conn full

end
end AHC.State.Sample
