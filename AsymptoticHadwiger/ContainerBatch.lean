import AsymptoticHadwiger.ContainerMass
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}


def keep (A F : Finset (Finset V)) := A.filter (avoids F)
def grow (A F : Finset (Finset V)) := keep A F ∪ F

structure Batch (U : Finset V) (m : ℕ) (q τ : ℝ) (A F : Finset (Finset V)) (k : ℕ) : Prop where
  rank : k ≤ m
  edges : ∀ T ∈ F, T ⊆ U ∧ T.Nonempty ∧ T.card = k ∧ avoids A T
  old : ∀ T : Finset V, T.Nonempty → mass q (part A k T) ≤ τ*q^T.card
  new : ∀ T : Finset V, T.Nonempty → mass q (part F k T) ≤ τ*q^T.card

theorem grow_covers (A F : Finset (Finset V)) (e : E ∈ A) :
    ∃ L ∈ grow A F, L ⊆ E := by
  by_cases h : avoids F E
  · exact ⟨E,mem_union_left _ (mem_filter.mpr ⟨e,h⟩),Subset.rfl⟩
  unfold avoids at h
  push Not at h
  obtain ⟨L,m,k⟩ := h
  exact ⟨L,mem_union_right _ m,k⟩

theorem grow_avoids (u : avoids A I) (v : avoids F I) : avoids (grow A F) I := by
  intro E m
  rcases mem_union.mp m with b|b
  · exact u E (mem_filter.mp b).1
  exact v E b

namespace Batch
variable (b : Batch U m q τ A F k) (ok : Valid U m A q τ) (p : Parameters m q τ)
include b ok p

theorem valid : Valid U m (grow A F) q τ := by
  constructor
  · intro E a
    rcases mem_union.mp a with h|h
    · exact ok.edges E (mem_filter.mp h).1
    obtain ⟨s,n,c,_⟩ := b.edges _ h
    exact ⟨s,n,c.trans_le b.rank⟩
  · intro E a L l sub
    rcases mem_union.mp a with h|h <;> rcases mem_union.mp l with z|z
    · exact ok.minimal E (mem_filter.mp h).1 L (mem_filter.mp z).1 sub
    · exact (mem_filter.mp h).2 L z sub.1
    · exact (b.edges E h).2.2.2 L (mem_filter.mp z).1 sub.1
    have eq := (b.edges L z).2.2.1.trans (b.edges E h).2.2.1.symm
    exact (card_lt_card sub).ne eq
  intro L ne s
  have sub : part (grow A F) s L ⊆ part A s L ∪ part F s L := by
    intro E e
    obtain ⟨a,h⟩ := mem_part.mp e
    rcases mem_union.mp a with l|l
    · exact mem_union_left _ (mem_part.mpr ⟨(mem_filter.mp l).1,h⟩)
    exact mem_union_right _ (mem_part.mpr ⟨l,h⟩)
  apply (mass_mono p.pos.le sub).trans
  by_cases eq : s = k
  · subst s
    apply (mass_union p.pos.le _ _).trans
    linarith only [b.old L ne,b.new L ne]
  have zero : part F s L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro E e
    obtain ⟨a,h,_⟩ := mem_part.mp e
    exact eq (h.symm.trans (b.edges E a).2.2.1)
  rw [zero,union_empty]
  exact ok.limit _ ne s

theorem progress : mass q A + mass q F / 2 ≤ mass q (grow A F) := by
  have sub : keep A F ⊆ A := filter_subset _ _
  have apart : Disjoint (keep A F) F :=
    disjoint_left.mpr fun E e l => (mem_filter.mp e).2 E l Subset.rfl
  have removed : mass q (A \ keep A F) ≤ mass q F / 2 := by
    apply (charge p.pos.le F (fun L => A.filter fun E => L ⊂ E) ?_).trans
    · conv => rhs; rw [mass,div_eq_mul_inv,Finset.sum_mul]
      simp only [← div_eq_mul_inv]
      exact sum_le_sum fun L e => ok.above p (b.edges L e).2.1
    intro E h
    obtain ⟨a,k⟩ := mem_sdiff.mp h
    have fail : ¬avoids F E := fun z => k (mem_filter.mpr ⟨a,z⟩)
    unfold avoids at fail
    push Not at fail
    obtain ⟨L,l,j⟩ := fail
    exact ⟨L,l,mem_filter.mpr ⟨a,j,fun s => (b.edges L l).2.2.2 E a s⟩⟩
  have eq : mass q (A \ keep A F) + mass q (keep A F) = mass q A := sum_sdiff sub
  have add : mass q (grow A F) = mass q (keep A F) + mass q F := sum_union apart
  linarith only [removed,eq,add]
end Batch
end
end AHC.Containers
