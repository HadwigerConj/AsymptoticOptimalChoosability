import AsymptoticHadwiger.PairConnected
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

def evenBoth (f g : ℕ → ℕ) (n m : ℕ) := parity f n 0 ∪ (parity g m 0).erase (f n)
def evenOdd (f g : ℕ → ℕ) (n m x : ℕ) := insert x ((parity f n 0).erase (f n) ∪ parity g m 1)
def oddBoth (f g : ℕ → ℕ) (n m : ℕ) := parity f n 1 ∪ parity g m 1

theorem side : TwoSides d.G P (parity f n 0) (parity f n 1) :=
  parity_sides a.path.line a.path.eq

theorem ret : TwoSides d.G T (parity g m 0) (parity g m 1) := parity_sides a.line a.eq

theorem ep : parity f n 0 ⊆ P := a.side.cover ▸ subset_union_left

theorem et : parity g m 0 ⊆ T := a.ret.cover ▸ subset_union_left

theorem ew : (parity g m 0).erase (f n) ⊆ W := by
  rw [a.beyond]
  exact erase_subset_erase _ a.et

theorem op : parity f n 1 ⊆ P.erase (f 0) := by
  intro v m
  exact mem_erase.mpr ⟨fun e => a.path.odd_inside.2 (e ▸ m),
    (mem_erase.mp (a.path.odd_inside.1 m)).2⟩

theorem ow : parity g m 1 ⊆ W.erase (g m) := by
  have ot : parity g m 1 ⊆ T := a.ret.cover ▸ subset_union_right
  rw [a.beyond]
  intro v h
  exact mem_erase.mpr ⟨fun e => disjoint_left.mp a.ret.disjoint a.qu (e ▸ h),
    mem_erase.mpr ⟨fun e => disjoint_left.mp a.ret.disjoint a.qb (e ▸ h),ot h⟩⟩

theorem even0 : evenBoth f g n m ⊆ parity f n 0 ∪ W :=
  union_subset_union Subset.rfl a.ew

theorem even1 : evenOdd f g n m x ⊆ insert x (parity f n 0 ∪ W) :=
  insert_subset_insert _ (union_subset_union (erase_subset _ _) (a.ow.trans (erase_subset _ _)))

theorem odd2 : oddBoth f g n m ⊆ parity f n 1 ∪ W :=
  union_subset_union Subset.rfl (a.ow.trans (erase_subset _ _))

theorem at0 : f 0 ∈ evenBoth f g n m := mem_union_left _ a.ea
theorem at1 : f 0 ∈ evenOdd f g n m x :=
  mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨a.ab,a.ea⟩))

theorem first : evenBoth f g n m ⊆ S.erase x := by
  rw [a.wo]
  exact union_subset_union a.ep a.ew

theorem second : evenOdd f g n m x ⊆ S.erase (g m) := by
  have e : x ∈ S.erase (g m) :=
    mem_erase.mpr ⟨fun (eq : x = g m) => a.xt (eq.symm ▸ a.ut),a.xs⟩
  refine insert_subset e (Subset.trans ?_ (erase_subset x _))
  rw [a.without]
  exact union_subset_union ((erase_subset _ _).trans a.ep) a.ow

theorem otherOdds : oddBoth f g n m ⊆ P.erase (f 0) ∪ W.erase (g m) :=
  union_subset_union a.op a.ow

theorem odd : oddBoth f g n m ⊆ (S.erase (g m)).erase x := by
  rw [a.without]
  exact union_subset_union (a.op.trans (erase_subset _ _)) a.ow

end PathPair
end
end AHC.State.Sample
