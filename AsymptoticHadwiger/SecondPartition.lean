import AsymptoticHadwiger.CopyWeights
import AsymptoticHadwiger.SelectedContradiction
import AsymptoticHadwiger.SelectCandidate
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

/-- The partition of Section 10 is chosen with w fixed, before v. -/
structure Partition (w : ℕ) (loss : Names) (pieces : Finset Names) : Prop where
  part : MovedPieces p d (z^120) L C c.S (insert w c.S) loss (c.f 0) pieces
  keep : c.f 1 ∉ loss
  small : (loss.card:ℝ) ≤ z^995
  count : pieces.card ≤ ⌈1/p.β⌉₊
  regions : ∀ B ∈ pieces, Region d B (z^945)
  freq : ∀ B ∈ pieces, ∀ l ∈ d.A, (contact L B l).Nonempty → z^945 ≤ (contact L B l).card
  thick : ∀ B ∈ pieces, ∀ x ∈ B, z^945 ≤ ((B.filter fun u => rounded p d u = rounded p d x).card:ℝ)

variable (part : c.Partition w loss pieces)
include part

theorem enlarge : MovedPieces p d (z^120) L C c.S (insert v (insert w c.S)) loss (c.f 0) pieces :=
  ⟨part.part.apart,part.part.inside,fun t m o r a =>
    part.part.cover _ m o r (a.mono (insert_subset_insert t (subset_insert _ _)))⟩

theorem reached (r : c.Ready) (a : c.candidate v) (u : c.usable v w)
    (sel : SelectedAt d L (remainingLabels L c.P c.W (c.f 0)) pieces k v)
    (missing : ∃ l ∈ misses d (newSet c.P c.W c.f c.x v w),
      ∀ B ∈ pieces, z^945 ≤ (hood d.G B v).card → ∀ x ∈ B, ¬L l x)
    (count : (reachedNew d.G L c.P c.W (c.f 0) v pieces (z^945)).card < k)
    (ins : CanInsert p d z v c.family (insert v (insert w c.S)) loss pieces) :
    False := by
  obtain ⟨⟨mv⟩,_⟩ := c.move r a u
  have out : v ∉ c.W := fun m => a.1.1.out (c.pair.ws m)
  exact sel.finish mv subset_union_right out missing count
    (insert_subset_insert v (subset_insert w c.S)) (c.enlarge part) ins (r v a).2

end ReturnCopy
end
end AHC.State.Sample
