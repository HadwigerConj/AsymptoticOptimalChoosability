import AsymptoticHadwiger.CellCuts

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {c f g : V → V}

def row (G : SimpleGraph V) (H : Finset V) (c : V → V) (x : V) :=
  H.filter fun y => G.Adj x y ∧ c x ≠ c y

def cost (G : SimpleGraph V) (H : Finset V) (c : V → V) :=
  ∑ x ∈ H, ((row G H c x).card:ℝ)

structure Small (H : Finset V) (c : V → V) (a : ℝ) : Prop where
  label : ∀ x ∈ H, c x ∈ H
  size : ∀ x ∈ H, ((H.filter fun y => c x = c y).card:ℝ) ≤ a

theorem Small.side (h : Small A f a) (g' : Small B g a) (off : Disjoint A B)
    (l : ∀ x ∈ A, c x = f x) (r : ∀ x ∈ B, c x = g x)
    (m : x ∈ A) :
    (((A ∪ B).filter fun y => c x = c y).card:ℝ) ≤ a := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.size _ m)
  intro y b
  obtain ⟨u,e⟩ := mem_filter.mp b
  rw [l x m] at e
  rcases mem_union.mp u with w|w
  · rw [l y w] at e
    exact mem_filter.mpr ⟨w,e⟩
  rw [r y w] at e
  exact (disjoint_left.mp off (h.label x m) (e.symm ▸ g'.label y w)).elim

theorem Small.combine (h : Small A f a) (g' : Small B g a) (off : Disjoint A B)
    (l : ∀ x ∈ A, c x = f x) (r : ∀ x ∈ B, c x = g x) :
    Small (A ∪ B) c a := by
  constructor
  · intro x m
    rcases mem_union.mp m with u|u
    · rw [l x u]
      exact mem_union_left _ (h.label _ u)
    rw [r x u]
    exact mem_union_right _ (g'.label _ u)
  intro x m
  rcases mem_union.mp m with u|u
  · exact h.side g' off l r u
  rw [union_comm]
  exact g'.side h off.symm r l u

theorem cost_side (G : SimpleGraph V) (B : Finset V) (l : ∀ x ∈ A, c x = f x) :
    ∑ x ∈ A, ((row G (A ∪ B) c x).card:ℝ) ≤ cost G A f + cross G A B := by
  rw [cost,cross,← sum_add_distrib]
  apply sum_le_sum
  intro x m
  have s : row G (A ∪ B) c x ⊆ row G A f x ∪ B.filter (G.Adj x) := by
    intro y b
    obtain ⟨u,e,d⟩ := mem_filter.mp b
    rcases mem_union.mp u with w|w
    · rw [l x m,l y w] at d
      exact mem_union_left _ (mem_filter.mpr ⟨w,e,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨w,e⟩)
  unfold degreeIn
  exact_mod_cast (card_le_card s).trans (card_union_le _ _)

theorem cost_union (G : SimpleGraph V) (off : Disjoint A B)
    (l : ∀ x ∈ A, c x = f x) (r : ∀ x ∈ B, c x = g x) :
    cost G (A ∪ B) c ≤ cost G A f + cost G B g + 2*cross G A B := by
  have u := cost_side G A r
  rw [union_comm B A,cross_swap G B A] at u
  rw [cost,sum_union off]
  linarith only [cost_side G B l,u]

end
end AHC.Cells
