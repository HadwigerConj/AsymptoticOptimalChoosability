import AsymptoticHadwiger.BranchFamilies

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

/-- Contract the two edges from a to b and c. Keep b as the
name of the contracted branch and delete the names a and c. -/
theorem Family.merge (h : Family G (A ∪ B) P) (off : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ B) (ne : b ≠ c)
    (ab : Link G P a b) (ac : Link G P a c) :
    ∃ Q, Family G (A.erase a ∪ B.erase c) Q ∧
      (∀ x ∈ A.erase a ∪ B.erase c, P x ⊆ Q x) ∧ P c ⊆ Q b := by
  let D := A.erase a ∪ B.erase c
  let group (x : V) := if x = b then ({a,b,c} : Finset V) else {x}
  have fixed (x : V) : x ∈ group x := by
    by_cases e : x = b <;> simp [group,e]
  have inc : D ⊆ A ∪ B := union_subset_union (erase_subset _ _) (erase_subset _ _)
  have lost (x : V) (m : x ∈ D) : x ≠ a ∧ x ≠ c := by
    rcases mem_union.mp m with r|r
    · obtain ⟨u,v⟩ := mem_erase.mp r
      exact ⟨u,fun e => disjoint_left.mp off (e ▸ v) hc⟩
    obtain ⟨u,v⟩ := mem_erase.mp r
    exact ⟨fun e => disjoint_left.mp off ha (e ▸ v),u⟩
  have own (x : V) (m : x ∈ D) (y : V) (u : y ∈ group x) :
      (if y = a ∨ y = c then b else y) = x := by
    by_cases eq : x = b
    · subst x
      simp only [group,if_true,mem_insert,mem_singleton] at u
      rcases u with rfl|rfl|rfl <;> simp
    have e : y = x := by simpa [group,eq] using u
    rw [e,if_neg (not_or.mpr (lost x m))]
  refine ⟨fun i => bundle P (group i),?_,fun x _ => bundled P (fixed x),
    bundled P (show c ∈ group b by simp [group])⟩
  apply h.combine
  · intro i m
    by_cases eq : i = b
    · subst i
      simp only [group,if_true]
      exact insert_subset (mem_union_left _ ha) (insert_subset (mem_union_right _ hb)
        (singleton_subset_iff.mpr (mem_union_right _ hc)))
    simpa [group,eq] using (inc m)
  · intro i _
    by_cases eq : i = b
    · subst i
      refine ⟨a,by simp [group],?_⟩
      intro y u n
      simp [group,n] at u
      rcases u with rfl|rfl
      · exact ab
      exact ac
    exact ⟨i,fixed i,fun y u n => (n (by simpa [group,eq] using u)).elim⟩
  intro i m j n neq
  exact disjoint_left.mpr fun y l r => neq ((own i m y l).symm.trans (own j n y r))
end
end AHC.Levels
