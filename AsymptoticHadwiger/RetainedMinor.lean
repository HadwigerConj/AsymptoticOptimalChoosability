import AsymptoticHadwiger.RecordClusters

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

/-- A minor of G[L] retaining each vertex of U under its own
name. Vertices of the ambient type outside D are isolated in J. -/
structure Retained (G J : SimpleGraph V) (L U : Finset V) where
  D : Finset V
  P : V → Set V
  keep : U ⊆ D
  root : ∀ x ∈ D, x ∈ P x
  contained : ∀ x ∈ D, P x ⊆ ↑L
  support : ∀ x y, J.Adj x y → x ∈ D
  model : Represents G J D P

def quotient (G : SimpleGraph V) (D : Finset V) (Q : V → Set V) : SimpleGraph V where
  Adj x y := x ∈ D ∧ y ∈ D ∧ x ≠ y ∧ Link G Q x y
  symm := ⟨fun _ _ e => ⟨e.2.1,e.1,e.2.2.1.symm,e.2.2.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2.2.1 rfl⟩

namespace Diagram
variable (p : Diagram U X N k t γ σ)

def result (G : SimpleGraph V) (Q : V → Set V) :=
  quotient G (p.B ∪ U) (p.merged Q)

def retained (h : Family G (X ∪ U) Q) (off : Disjoint X U)
    (contact : ∀ a ∈ X, ∀ v ∈ N a, Link G Q a v)
    (mark : ∀ x ∈ X ∪ U, x ∈ Q x) (sub : ∀ x ∈ X ∪ U, Q x ⊆ ↑L) :
    Retained G (p.result G Q) L U where
  D := p.B ∪ U
  P := p.merged Q
  keep := subset_union_right
  root x m := bundled Q (p.point x) (mark x (p.domain m (p.point x)))
  contained := by
    rintro x m v ⟨i,e,z⟩
    exact sub i (p.domain m e) z
  support _ _ e := e.1
  model := ⟨p.clusters h off contact,fun _ _ _ _ e => e.2.2.2⟩

theorem satisfies (h : Family G (X ∪ U) Q) (off : Disjoint X U)
    (contact : ∀ a ∈ X, ∀ v ∈ N a, Link G Q a v)
    (sub : S ⊆ U) (pos : 0 ≤ ξ) (ok : p.Serves S) (eq : σ = ξ^3) :
    Dense (p.result G Q) S t γ ∧ Earlier.Common (p.result G Q) S ∅ k ξ t := by
  have edge (x) (m : x ∈ U) (y) (n : y ∈ U) (e : p.stars.graph.Adj x y) :
      (p.result G Q).Adj x y :=
    ⟨mem_union_right _ m,mem_union_right _ n,e.ne,(p.realise h off contact).2 x m y n e⟩
  constructor
  · intro x m
    apply le_trans _ (ok.1 x m)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y e
    obtain ⟨n,ne,w⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨n,ne,fun z => w (edge x (sub m) y (sub n) z)⟩
  have enough := ok.2
  subst σ
  apply enough.common pos sub (off.mono_left p.right) edge
  intro a m v n
  have u := p.history.sub a m n
  have ne : a ≠ v := fun e => disjoint_left.mp off (p.right m) (e.symm ▸ u)
  exact ⟨mem_union_left _ m,mem_union_right _ u,ne,
    (contact a (p.right m) v n).enlarge (bundled Q (p.point a)) (bundled Q (p.point v))⟩
end Diagram
end
end AHC.Levels
