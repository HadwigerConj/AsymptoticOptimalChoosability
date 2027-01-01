import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.NoTwinCandidates
import AsymptoticHadwiger.Substitutes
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

structure Control (U : Names) : Prop where
  family : SubstituteConclusions U p d (z^120) z L C c.P c.W c.S c.f c.n G
  force : ∀ v, c.candidate v → ∀ w, Additional p d (z^120) C c.S w →
    (∀ i, PrivateAt L c.P (c.f 0) i → L i w) →
    G < rounded p d w → d.G.Adj v w → d.G.Adj (c.f 0) w

theorem control_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost), c.Control U := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [substitutes_lemma_of_rates hd hδ rates₀,ready_of_rates hd hs rates₀,route_of_rates hd hδ rates₀] with t subs r rt
  intro ht p z F U d ext sz L C J G cost c
  have ey : (t:ℝ)^(0.12:ℝ) = z^120 := by unfold z; rw [scale_pow ht]; norm_num
  dsimp only at subs rt
  rw [ey] at subs rt
  refine ⟨subs ht ext sz c.designated,?_⟩
  intro v hv w ad cover high e
  by_contra no
  have s := c.designated
  have sample := hv.1.1.sample.pair ad.sample e
  obtain ⟨i,_,priv,miss⟩ := s.missed c.space.tests ext c.space.room
  have off := (r ht ext sz c v hv).2 w ad sample (fun h => no h.2.1)
    ⟨i,priv,miss,cover _ priv⟩ (.inl e)
  have all (x) (m : x ∈ c.S) : ¬d.G.Adj x w := by
    by_cases eq : x = c.f 0
    · exact eq.symm ▸ no
    exact off x (mem_erase.mpr ⟨eq,m⟩)
  have info := s.info c.space.tests ext c.space.room
    (fun _ b => (rt ht ext sz s.setup b).2.2) hv.1
  have low := s.old_upper c.space.tests ext c.space.room hv.1 info hv.2 ad e all
    (ad.sample.pair hv.1.1.sample e.symm)
  linarith only [s.gains.half,s.gains.slack,high,hv.2,low]

theorem control (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost), c.Control U :=
  control_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end ReturnCopy
end
end AHC.State.Sample
