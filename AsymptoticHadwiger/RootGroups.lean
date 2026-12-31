import AsymptoticHadwiger.MinorModel
import AsymptoticHadwiger.CommonNeighbours
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}
variable {ι : Type} {D : Finset ι} {K : ℕ} {r : ℝ} {P : ι → Finset V}

variable {B : ι → Finset V} {W : Finset V} {c : ι → V}

/-- P i consists of the roots, B i of the selected vertices, and c i
is the common neighbour assigned to the roots of group i. -/
structure Groups (G : SimpleGraph V) (W : Finset V) (P B : ι → Finset V) (c : ι → V) : Prop where
  separate : ∀ i j, i ≠ j → Disjoint (P i ∪ B i) (P j ∪ B j)
  free : ∀ i, Disjoint W (P i ∪ B i)
  fresh : ∀ i, c i ∉ W ∧ ∀ j, c i ∉ P j ∪ B j
  distinct : Function.Injective c
  attach : ∀ i, ∀ x ∈ B i, ∃ a ∈ P i, G.Adj a x
  common : ∀ i, ∀ a ∈ P i, G.Adj a (c i)
  touch : ∀ i j, i ≠ j → ∃ x ∈ P i ∪ B i, ∃ y ∈ P j ∪ B j, G.Adj x y

def groupSet (W : Finset V) (P B : ι → Finset V) (c : ι → V) :
    ι ⊕ ↥W → Finset V
  | .inl i => insert (c i) (P i ∪ B i)
  | .inr v => {v.val}

def contract (G : SimpleGraph V) (W : Finset V) (P B : ι → Finset V) (c : ι → V) :
    SimpleGraph (ι ⊕ ↥W) where
  Adj u v := u ≠ v ∧ ∃ x ∈ groupSet W P B c u, ∃ y ∈ groupSet W P B c v, G.Adj x y
  symm := by
    constructor
    rintro i j ⟨ne,x,hx,y,hy,e⟩
    exact ⟨ne.symm,y,hy,x,hx,e.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Groups
variable (s : Groups G W P B c)
include s

theorem connected (i : ι) :
    (G.induce (↑(insert (c i) (P i ∪ B i)) : Set V)).Connected := by
  let T := insert (c i) (P i ∪ B i)
  let root : ↥T := ⟨c i,mem_insert_self _ _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root,?_⟩
  rintro ⟨v,m⟩
  change v ∈ T at m
  rcases mem_insert.mp m with rfl|h
  · exact .rfl
  rcases mem_union.mp h with a|b
  · exact SimpleGraph.Adj.reachable (s.common i v a).symm
  obtain ⟨u,p,e⟩ := s.attach i v b
  let a : ↥T := ⟨u,mem_insert_of_mem (mem_union_left _ p)⟩
  have first : (G.induce ↑T).Adj root a := (s.common i u p).symm
  exact first.reachable.trans (SimpleGraph.Adj.reachable e)

theorem apart (i j : ι ⊕ ↥W) (ne : i ≠ j) :
    Disjoint (groupSet W P B c i) (groupSet W P B c j) := by
  have free (i) (x : ↥W) : x.val ∉ insert (c i) (P i ∪ B i) := by
    intro h
    rcases mem_insert.mp h with e|m
    · exact (s.fresh i).1 (e ▸ x.property)
    exact disjoint_left.mp (s.free i) x.property m
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have n : i ≠ j := fun e => ne (congrArg Sum.inl e)
      apply disjoint_left.mpr
      intro x m h
      rcases mem_insert.mp m with rfl|a <;> rcases mem_insert.mp h with e|b
      · exact n (s.distinct e)
      · exact (s.fresh i).2 j b
      · exact (s.fresh j).2 i (e ▸ a)
      exact disjoint_left.mp (s.separate i j n) a b
    | inr x => exact disjoint_singleton_right.mpr (free i x)
  | inr x =>
    cases j with
    | inl j => exact disjoint_singleton_left.mpr (free j x)
    | inr y => exact disjoint_singleton_left.mpr fun m => ne (congrArg Sum.inr (Subtype.ext (mem_singleton.mp m)))

def minor (s : Groups G W P B c) : MinorModel G (contract G W P B c) where
  branch i := ↑(groupSet W P B c i)
  connected := by
    rintro (i|v)
    · exact s.connected i
    rw [show (↑(groupSet W P B c (.inr v)) : Set V) = {v.val} by ext; simp [groupSet]]
    exact SimpleGraph.Connected.of_subsingleton
  disjoint := fun i j n => Finset.disjoint_coe.mpr (s.apart i j n)
  touch := fun _ _ e => e.2

theorem contracted (h : HadAtMost G t) : HadAtMost (contract G W P B c) t :=
  h.of_model s.minor

theorem clique : (contract G W P B c).IsClique (Set.range Sum.inl) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ n
  obtain ⟨x,m,y,h,e⟩ := s.touch i j (fun a => n (congrArg Sum.inl a))
  exact ⟨n,x,mem_insert_of_mem m,y,mem_insert_of_mem h,e⟩
end Groups
end
end AHC.Earlier
