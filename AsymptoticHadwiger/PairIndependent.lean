import AsymptoticHadwiger.PairSides
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem ind0 : d.G.IsIndepSet ↑(evenBoth f g n m) := by
  apply independent_across a.side.even
    (a.ret.even.mono (show ↑((parity g m 0).erase (f n)) ⊆ (↑(parity g m 0) : Set ℕ)
      from erase_subset _ _))
  intro u h v k e
  by_cases b : u = f n
  · subst u
    exact a.ret.even a.qb (mem_erase.mp k).2 e.ne e
  exact a.off u (mem_insert_of_mem (mem_erase.mpr ⟨b,a.ep h⟩)) v (a.ew k) e

theorem before : d.G.IsIndepSet ↑(insert x ((parity f n 0).erase (f n))) := by
  rw [← singleton_union]
  apply independent_across (by simp [SimpleGraph.IsIndepSet])
    (a.side.even.mono (show ↑((parity f n 0).erase (f n)) ⊆ (↑(parity f n 0) : Set ℕ)
      from erase_subset _ _))
  intro u h v k e
  obtain rfl := mem_singleton.mp h
  exact a.avoid _ k e.symm

theorem ind1 : d.G.IsIndepSet ↑(evenOdd f g n m x) := by
  rw [evenOdd,← insert_union]
  apply independent_across a.before a.ret.odd
  intro u h v k
  exact a.off u (insert_subset_insert _ (erase_subset_erase _ a.ep) h)
    v (mem_erase.mp (a.ow k)).2

theorem ind2 : d.G.IsIndepSet ↑(oddBoth f g n m) :=
  independent_across a.side.odd a.ret.odd fun u h v k =>
    a.off u (mem_insert_of_mem (a.path.odd_inside.1 h)) v (mem_erase.mp (a.ow k)).2

theorem firstTotals : PathTotals (p.L-1) (rounded p d (f 0)) (rounded p d (f n))
    ((∑ v ∈ parity f n 0, rounded p d v) - rounded p d (f 0) - rounded p d (f n))
    (∑ v ∈ parity f n 1, rounded p d v) :=
  a.side.totals a.path.growth a.ea a.eb a.ab a.path.left a.path.right
    (a.ends.left.delete a.ends.joined) (a.ends.right.delete a.ends.joined)

theorem lastTotals : PathTotals (p.L-1) (rounded p d (f n)) (rounded p d (g m))
    ((∑ v ∈ parity g m 0, rounded p d v) - rounded p d (f n) - rounded p d (g m))
    (∑ v ∈ parity g m 1, rounded p d v) :=
  a.ret.totals a.gr a.qb a.qu a.ub.symm (a.start ▸ a.mark) a.right
    (a.other.left.delete a.other.joined) (a.other.right.delete a.other.joined)

end PathPair
end
end AHC.State.Sample
