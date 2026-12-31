import AsymptoticHadwiger.RowRelocation
import AsymptoticHadwiger.TwoCopies
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}


open PathPair

/-- One of the two sampled copies from Section 9. The gain and the
slack index both copies, but their sets of actual misses may differ. -/
structure ReturnCopy (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C : Names) (J : Set ℕ) (G cost : ℝ) where
  P : Names
  T : Names
  W : Names
  S : Names
  f : ℕ → ℕ
  g : ℕ → ℕ
  n : ℕ
  m : ℕ
  x : ℕ
  i : ℕ
  pair : PathPair p d (z^120) L P T W S f g n m x
  config : Configuration p d (z^120) δ L C P W S J f g n m x i
  gain : G = PathPair.best p d S f g n m x
  loss : cost = PathPair.slack p d f g n m
  size : S.card + 4 + ⌈1+1/((p.L-1)-1)⌉₊ ≤ ⌈6/δ⌉₊
  space : EndSpace p d z δ L C P J ⌈6/δ⌉₊ f n
  supply : MateSupply p d L C z
  minimum : ∀ B ⊆ C, Sampled d p.q (z^120) B → Joined d.G B → Path.Meets L ↑d.A B →
    P.card ≤ B.card

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

def candidate (v : ℕ) :=
  Substitute p d (z^120) L C c.S (c.f 0) v ∧ rounded p d v ≤ rounded p d (c.f 0)

def touches (w : ℕ) := ∃ t ∈ (parity c.f c.n 0).erase (c.f 0), d.G.Adj t w

def usable (v w : ℕ) :=
  Additional p d (z^120) C c.S w ∧ ¬Substitute p d (z^120) L C c.S (c.f 0) w ∧
  d.G.Adj v w ∧ Sampled d p.q (z^120) (insert v (insert w c.S)) ∧ c.touches w

theorem mates (ad : Additional p d (z^120) C c.S w) :
    ∃ u₁ u₂, EndMates p d (z^120) L C c.P (c.f 0) (c.f c.n) w u₁ u₂ :=
  c.space.mates c.supply c.pair.ap c.pair.bp
    (ad.sample.mono (insert_subset_insert _ c.pair.ps))

theorem col : ∃ r, Proper d.G (insert (c.f c.n) c.W) r := by
  rw [← c.pair.tw,← c.pair.eq]
  exact c.pair.line.colours

theorem width : c.S.card + 3 ≤ ⌈6/δ⌉₊ :=
  (Nat.add_le_add_left (by decide : 3 ≤ 4) _).trans ((Nat.le_add_right _ _).trans c.size)

theorem low : (p.L-1)*mid p d c.f c.n < rounded p d c.x := by
  have s := c.config
  have t := c.pair.ends.right
  have edge := (s.attach _ (mem_erase.mpr ⟨t.2.2.1.ne.symm,t.2.1⟩)).mpr rfl
  have seen : L c.i c.x := (s.cover _ s.priv).resolve_right fun h => by
    obtain ⟨r,m,l⟩ := h
    exact s.miss _ (mem_erase.mp m).2 l
  exact c.pair.low s.priv seen edge

end ReturnCopy
end
end AHC.State.Sample
