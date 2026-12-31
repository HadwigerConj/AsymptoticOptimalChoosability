import AsymptoticHadwiger.RecordExtension
import AsymptoticHadwiger.ActiveSets

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}
variable {d : ℝ} {T : V → Finset V} {Q : V → Set V}

namespace Diagram

variable (p : Diagram U X N k t γ σ)

def group (x : V) := insert x (p.A.filter fun a => p.stars.head a = x)

theorem point (x : V) : x ∈ p.group x := mem_insert_self _ _

theorem joins (m : a ∈ p.A) : a ∈ p.group (p.stars.head a) :=
  mem_insert_of_mem (mem_filter.mpr ⟨m,rfl⟩)

theorem domain (m : x ∈ p.B ∪ U) : p.group x ⊆ X ∪ U := by
  intro y e
  rcases mem_insert.mp e with eq|a
  · subst y
    exact union_subset_union p.right Subset.rfl m
  exact mem_union_left _ (p.left (mem_filter.mp a).1)

theorem apart (off : Disjoint X U) (m : x ∈ p.B ∪ U) (n : y ∈ p.B ∪ U)
    (ne : x ≠ y) : Disjoint (p.group x) (p.group y) := by
  have dis : Disjoint p.A (p.B ∪ U) :=
    disjoint_union_right.mpr ⟨p.sep,off.mono_left p.left⟩
  apply disjoint_left.mpr
  intro a u v
  rcases mem_insert.mp u with e|i <;> rcases mem_insert.mp v with f|j
  · exact ne (e.symm.trans f)
  · exact disjoint_left.mp dis (mem_filter.mp j).1 (e.symm ▸ m)
  · exact disjoint_left.mp dis (mem_filter.mp i).1 (f.symm ▸ n)
  exact ne ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)

def merged (Q : V → Set V) (x : V) := bundle Q (p.group x)

theorem clusters (h : Family G (X ∪ U) Q)
    (off : Disjoint X U) (contact : ∀ a ∈ X, ∀ v ∈ N a, Link G Q a v) :
    Family G (p.B ∪ U) (p.merged Q) := by
  apply h.combine _ _ (fun _ m => p.domain m) _ (fun _ m _ n ne => p.apart off m n ne)
  intro x _
  refine ⟨x,p.point x,?_⟩
  intro y m ne
  obtain ⟨u,eq⟩ := mem_filter.mp ((mem_insert.mp m).resolve_left ne)
  exact (contact y (p.left u) x (eq ▸ p.stars.centre _ u)).symm

theorem along (contact : ∀ a ∈ X, ∀ v ∈ N a, Link G Q a v)
    (e : p.stars.edge x y) : Link G (p.merged Q) x y := by
  obtain ⟨a,m,rfl,u⟩ := e
  exact (contact _ (p.left m) _ (p.stars.leaves a m u)).enlarge
    (bundled Q (p.joins m)) (bundled Q (p.point y))

theorem realise (h : Family G (X ∪ U) Q)
    (off : Disjoint X U) (contact : ∀ a ∈ X, ∀ v ∈ N a, Link G Q a v) :
    Represents G p.stars.graph U (p.merged Q) := by
  refine ⟨(p.clusters h off contact).restrict subset_union_right,?_⟩
  intro x _ y _ e
  exact e.elim (p.along contact) (fun z => (p.along contact z).symm)

end Diagram
end
end AHC.Levels
