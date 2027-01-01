import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.CopyDesignation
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

def Ready : Prop :=
  ∀ v, c.candidate v →
    (∀ w, c.usable v w → Relocation p d (z^120) L C c.P c.W c.S c.f c.n c.x v w) ∧
    (∀ w, Additional p d (z^120) C c.S w →
      Sampled d p.q (z^120) (insert v (insert w c.S)) →
      ¬Substitute p d (z^120) L C c.S (c.f 0) w →
      (∃ l, PrivateAt L c.P (c.f 0) l ∧ (∀ t ∈ c.W, ¬L l t) ∧ L l w) →
      LightPath p d (z^120) δ L C c.S v w (c.f c.n) → ∀ t ∈ c.S.erase (c.f 0), ¬d.G.Adj t w)

set_option maxRecDepth 4096 in
theorem ready_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost), c.Ready := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [rates₀.big,rates₀.room hd hδ,route_of_rates hd hδ rates₀,connections_of_rates hd hδ rates₀]
    with t big room rt conn
  intro ht p z F U d ext sz L C J G cost c v hv
  have ey : (t:ℝ)^(0.12:ℝ) = z^120 := by unfold z; rw [scale_pow ht]; norm_num
  have test := test_bounds hd ht big (scale_budget hd hδ ht big sz).2.2.2.2.2
  dsimp only at rt conn
  rw [ey] at rt conn
  have width : c.S.card + 2 ≤ ⌈6/δ⌉₊ :=
    (Nat.add_le_add_left (by decide : 2 ≤ 3) _).trans c.width
  have app (l) (b : RouteData p d (z^120) L C c.P c.W J c.f c.n c.x v c.i l) :=
    (rt ht ext sz c.config.setup b).2.2
  have use (w) (ad : Additional p d (z^120) C c.S w)
      (s : Sampled d p.q (z^120) (insert v (insert w c.S))) :=
    conn ht ext sz c.config c.minimum width c.col hv.1 hv.2 ad s (c.mates ad)
  constructor
  · rintro w ⟨ad,out,e,s,t⟩
    have y := use w ad s
    exact c.pair.relocate c.config test ext (room ht) app hv.1 hv.2 width ad e s
      (fun h => y.1 out h (.inl e)) (y.2 e.symm) t
  exact fun w ad s => (use w ad s).1

theorem ready (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost), c.Ready :=
  ready_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

theorem move (r : c.Ready) (hv : c.candidate v) (u : c.usable v w) :
    Nonempty (MovedPath p d (z^120) δ L C c.P c.S (newSet c.P c.W c.f c.x v w)
        (c.f 0) v c.x J) ∧
      Sampled d p.q (z^120) (c.S ∪ newSet c.P c.W c.f c.x v w) := by
  obtain ⟨F,U,_,ext⟩ := c.space.space
  exact Relocation.configuration c.pair ((r v hv).1 w u) c.config c.space.tests ext c.space.room
    ((Nat.add_le_add_right (Nat.add_le_add_left (by decide : 2 ≤ 4) _) _).trans c.size)

end ReturnCopy
end
end AHC.State.Sample
