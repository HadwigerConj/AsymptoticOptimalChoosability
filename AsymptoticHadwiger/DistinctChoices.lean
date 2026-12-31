import AsymptoticHadwiger.Weighted
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

variable {ι : Type} {D : Finset ι} {K : ℕ} {r : ℝ} {P : ι → Finset V}

theorem distinct_choices [Nonempty V] (T : ι → Finset V)
    (many : ∀ i ∈ D, D.card ≤ (T i).card) :
    ∃ f : ι → V, Set.InjOn f ↑D ∧ ∀ i ∈ D, f i ∈ T i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V,by simp,by simp⟩
  | insert i D out ih =>
    have num := card_insert_of_notMem out
    obtain ⟨f,inj,hit⟩ := ih (fun j m => (card_le_card (subset_insert i D)).trans
      (many j (mem_insert_of_mem m)))
    have lt : (D.image f).card < (T i).card := by
      have h := many i (mem_insert_self _ _)
      rw [num] at h
      exact lt_of_le_of_lt card_image_le h
    obtain ⟨x,m,n⟩ := exists_mem_notMem_of_card_lt_card lt
    have diff (j) (k : j ∈ D) : j ≠ i := by rintro rfl; contradiction
    let g := Function.update f i x
    have eq (j) (k : j ∈ D) : g j = f j := Function.update_of_ne (diff j k) _ _
    have val : g i = x := Function.update_self i x f
    refine ⟨g,?_,?_⟩
    · intro u ha v hb e
      rcases mem_insert.mp ha with rfl|a <;> rcases mem_insert.mp hb with rfl|b
      · rfl
      · exact (n (mem_image.mpr ⟨_,b,(eq _ b).symm.trans (e.symm.trans val)⟩)).elim
      · exact (n (mem_image.mpr ⟨_,a,(eq _ a).symm.trans (e.trans val)⟩)).elim
      exact inj a b ((eq _ a).symm.trans (e.trans (eq _ b)))
    intro j a
    rcases mem_insert.mp a with rfl|a
    · rwa [val]
    rw [eq j a]; exact hit j a
end
end AHC.Earlier
