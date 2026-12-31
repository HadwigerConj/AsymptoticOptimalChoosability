import AsymptoticHadwiger.ActualGrowth
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}


def misses (d : Data) (P : Names) : Set ℕ :=
  {i | i ∈ d.A ∧ ∀ x ∈ P, ¬d.G.Adj x i}

structure TwoSides (G : SimpleGraph ℕ) (P E O : Names) : Prop where
  joined : Joined G P
  cover : E ∪ O = P
  disjoint : Disjoint E O
  even : G.IsIndepSet ↑E
  odd : G.IsIndepSet ↑O

/-- For any connected addition outside the closed neighbourhood of the odd
vertices, some actual miss remains. No minimality of the path is needed. -/
theorem TestBounds.remains (h : TestBounds p y z) (v : Extremal p F U d)
    (room : Room p) (hr : 2 < p.L) (path : TwoSides d.G P E' O')
    (dis : Disjoint P S) (s : Sampled d p.q y (P ∪ S)) (j : Joined d.G (P ∪ S))
    (off : ∀ u ∈ O', ∀ x ∈ S, ¬d.G.Adj u x)
    (safe : ∀ i ∈ misses d P, ∀ x ∈ S, x ∉ exceptional d p.q y i) :
    ∃ i ∈ misses d P, ∀ x ∈ S, ¬d.G.Adj x i := by
  by_contra! all
  have grow := h.actual v room (s.mono subset_union_right) hr (misses d P)
    (fun _ m => m.1) safe
  apply grow.no_extension (F:=Set.univ) dis path.joined j (fun i _ => all i.val i.property)
    path.cover path.disjoint path.even path.odd off
  intro T t jt mt I a ind
  apply h.full v room (s.mono (union_subset_union Subset.rfl t)) jt _ a ind
  intro i hi
  by_cases seen : ∃ x ∈ P, d.G.Adj x i
  · obtain ⟨x,m,e⟩ := seen
    exact ⟨x,mem_union_left _ m,e⟩
  push Not at seen
  obtain ⟨x,m,e⟩ := mt ⟨i,hi,seen⟩ (Set.mem_univ _)
  exact ⟨x,mem_union_right _ m,e⟩
end
end AHC.State.Sample
