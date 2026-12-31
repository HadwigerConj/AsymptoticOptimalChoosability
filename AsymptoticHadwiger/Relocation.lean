import AsymptoticHadwiger.NewFamilies
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}


def newSet (P W : Names) (f : ℕ → ℕ) (x v w : ℕ) :=
  insert x (newPath P f v w) ∪ W

/-- The candidate v and its neighbour w in the surviving row. -/
structure Relocation (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C P W S : Names) (f : ℕ → ℕ) (n x v w : ℕ) : Prop where
  start : NewStart d P f n v w
  first : Additional p d y C S v
  second : Additional p d y C S w
  sub : S ⊆ C
  sample : Sampled d p.q y (insert v (insert w S))
  cover : CoversAt L P (f 0) v
  left : profileLe L v (f 0)
  right : profileLe L w v
  miss : ∃ i, PrivateAt L P (f 0) i ∧ ¬L i w
  partialOff : ¬d.G.Adj v x
  vw : ∀ t ∈ W, ¬d.G.Adj v t
  ww : ∀ t ∈ W, ¬d.G.Adj w t
  safe : ∀ t ∈ insert x W, t ∉ exceptions d p.q y P

namespace Relocation
variable {w : ℕ}
  (a : PathPair p d y L P T W S f g n m x)
  (b : Relocation p d y L C P W S f n x v w)
include a b

omit b in
theorem path_sub : newPath P f v w ⊆ insert v (insert w S) :=
  insert_subset_insert _ (insert_subset_insert _
    (((erase_subset _ _).trans (erase_subset _ _)).trans a.ps))

omit b in
theorem all_sub : newSet P W f x v w ⊆ insert v (insert w S) :=
  union_subset (insert_subset (mem_insert_of_mem (mem_insert_of_mem a.xs)) (path_sub a))
    (a.ws.trans ((subset_insert w _).trans (subset_insert v _)))

theorem inside : newSet P W f x v w ⊆ C :=
  (all_sub a).trans (insert_subset b.first.inside (insert_subset b.second.inside b.sub))

theorem joint : Sampled d p.q y (S ∪ newSet P W f x v w) :=
  b.sample.mono (union_subset ((subset_insert w _).trans (subset_insert v _)) (all_sub a))

omit b in
theorem size : (newSet P W f x v w).card ≤ S.card + 2 :=
  (card_le_card (all_sub a)).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1))

theorem apart : Disjoint (insert x (newPath P f v w)) W := by
  refine disjoint_left.mpr ?_
  intro t h r
  rcases mem_insert.mp h with rfl|h
  · exact a.xw r
  rcases mem_insert.mp h with rfl|h
  · exact b.first.out (a.ws r)
  rcases mem_insert.mp h with rfl|h
  · exact b.second.out (a.ws r)
  exact disjoint_left.mp a.pw (mem_erase.mp (mem_erase.mp h).2).2 r

theorem out : x ∉ newPath P f v w := by
  intro h
  rcases mem_insert.mp h with rfl|h
  · exact b.first.out a.xs
  rcases mem_insert.mp h with rfl|h
  · exact b.second.out a.xs
  exact a.out (mem_erase.mp (mem_erase.mp h).2).2

theorem evens : (parity (swapStart f v w) n 0).erase v ⊆ S.erase (f 0) :=
  b.start.evens.trans (erase_subset_erase _ (a.ep.trans a.ps))

end Relocation
end
end AHC.State.Sample
