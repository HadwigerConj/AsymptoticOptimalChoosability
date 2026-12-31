import AsymptoticHadwiger.CountRecords
import AsymptoticHadwiger.CommonNeighbours
import AsymptoticHadwiger.PartialTransversal
namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
private theorem avoid_empty {x : V} (h : x ∉ S) : x ∉ S ∪ (∅ : Finset V) := by
  simpa using h
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}

/-- A reserve is indexed by a vertex of its branch set. -/
def reserves (B : Finset V) (N : V → Finset V) (M : Finset (Finset V)) :=
  B.filter fun x => ∃ E ∈ M, E ⊆ N x

def Enough (J : SimpleGraph V) (U B : Finset V) (N : V → Finset V)
    (S : Finset V) (k : ℕ) (z : ℝ) : Prop :=
  ∀ M : Finset (Finset V), Pieces M S k →
    (M.card:ℝ) ≤ (reserves B N M).card + (outside J U S M).card + z

theorem Enough.common (h : Enough J U B N S k (ξ^3*t)) (pos : 0 ≤ ξ)
    (sub : S ⊆ U) (apart : Disjoint B U)
    (star : ∀ x ∈ U, ∀ v ∈ U, J.Adj x v → G.Adj x v)
    (reserve : ∀ x ∈ B, ∀ v ∈ N x, G.Adj x v) : Earlier.Common G S ∅ k ξ t := by
  intro ι D P ne inside used small sep
  obtain ⟨j,m⟩ := ne
  obtain ⟨v,hv⟩ := used j m
  letI : Nonempty V := ⟨v⟩
  let a (i : ι) := ((B ∪ U) \ S).filter fun x => ∀ w ∈ P i, G.Adj w x
  have unique : Set.InjOn P ↑D := by
    intro i mi l ml eq
    by_contra diff
    obtain ⟨w,mw⟩ := used i mi
    exact disjoint_left.mp (sep i mi l ml diff) mw (eq ▸ mw)
  have hall (I : Finset ι) (hI : I ⊆ D) : (I.card:ℝ) ≤ (I.biUnion a).card + ξ^3*t := by
    let F := I.image P
    have pieces : Pieces F S k := by
      constructor
      · intro E e
        obtain ⟨i,u,rfl⟩ := mem_image.mp e
        exact ⟨inside i (hI u),used i (hI u),small i (hI u)⟩
      intro E e L l diff
      obtain ⟨i,u,rfl⟩ := mem_image.mp e
      obtain ⟨r,w,rfl⟩ := mem_image.mp l
      exact sep i (hI u) r (hI w) (fun eq => diff (congrArg P eq))
    have dis : Disjoint (reserves B N F) (outside J U S F) :=
      disjoint_left.mpr fun _ x y =>
        disjoint_left.mp apart (mem_filter.mp x).1 (mem_sdiff.mp (mem_filter.mp y).1).1
    have inc : reserves B N F ∪ outside J U S F ⊆ I.biUnion a := by
      intro x hx
      rcases mem_union.mp hx with r|r
      · obtain ⟨b,E,e,y⟩ := mem_filter.mp r
        obtain ⟨i,u,rfl⟩ := mem_image.mp e
        exact mem_biUnion.mpr ⟨i,u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ b,
          fun s => disjoint_left.mp apart b (sub s)⟩,fun w mw => (reserve x b w (y mw)).symm⟩⟩
      obtain ⟨b,E,e,y⟩ := mem_filter.mp r
      obtain ⟨i,u,rfl⟩ := mem_image.mp e
      obtain ⟨z,o⟩ := mem_sdiff.mp b
      exact mem_biUnion.mpr ⟨i,u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ z,o⟩,
        fun w mw => (star x z w (sub (inside i (hI u) mw)) (y w mw)).symm⟩⟩
    have ub := card_le_card inc
    rw [card_union_of_disjoint dis] at ub
    have eq : F.card = I.card := card_image_of_injOn (unique.mono (show (↑I:Set ι) ⊆ ↑D from hI))
    rw [← eq]
    exact (h F pieces).trans (add_le_add_left (by exact_mod_cast ub) _)
  obtain ⟨A,inc,num,f,inj,ok⟩ := partial_transversal (D:=D) a (ξ^3*t) (by positivity) hall
  refine ⟨A,inc,num,f,inj,?_⟩
  intro i m
  obtain ⟨u,w⟩ := mem_filter.mp (ok i m)
  exact ⟨avoid_empty (mem_sdiff.mp u).2,w⟩

theorem failure (h : ¬ Enough J U B N S k σ) :
    ∃ M, Pieces M S k ∧
      ((reserves B N M).card:ℝ) + (outside J U S M).card < (M.card:ℝ) - σ := by
  unfold Enough at h
  push Not at h
  obtain ⟨M,m,z⟩ := h
  exact ⟨M,m,lt_sub_iff_add_lt.mpr z⟩
end
end AHC.Levels
