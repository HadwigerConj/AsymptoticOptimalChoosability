import AsymptoticHadwiger.Weighted

/-! Thinning followed by deletion of one vertex per surviving exclusion.
The proof chooses vertices by conditional expectations. -/
namespace AHC
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {p : ℝ} {E : Multiset (Finset V)}

def penalty (p : ℝ) (X S J : Finset V) : ℝ :=
  if J ⊆ X ∪ S then p ^ (J \ X).card else 0

def losses (p : ℝ) (X S : Finset V) (E : Multiset (Finset V)) : ℝ :=
  (E.map (penalty p X S)).sum

private theorem split_penalty (p : ℝ) (X S J : Finset V) {v : V}
    (hx : v ∉ X) (hs : v ∉ S) :
    penalty p X (insert v S) J =
      p * penalty p (insert v X) S J + (1-p) * penalty p X S J := by
  unfold penalty
  rw [union_insert,insert_union]
  by_cases sub : J ⊆ X ∪ S
  · have nv : v ∉ J := fun h => (mem_union.mp (sub h)).elim hx hs
    have e : J \ insert v X = J \ X := by
      ext a
      by_cases h : a = v
      · simp [h,nv]
      · simp [h]
    rw [if_pos (sub.trans (subset_insert _ _)), if_pos (sub.trans (subset_insert _ _)),
        if_pos sub,e]
    ring
  rw [if_neg sub]
  split_ifs with h
  · have hv : v ∈ J := by
      by_contra nv
      apply sub
      intro x m
      exact (mem_insert.mp (h m)).resolve_left (fun e => nv (e ▸ m))
    have e : J \ insert v X = (J \ X).erase v := by ext; simp; tauto
    have c := card_erase_add_one (s := J \ X) (mem_sdiff.mpr ⟨hv,hx⟩)
    rw [e, ← c,pow_succ]
    ring
  · ring

private theorem split_losses (p : ℝ) (X S : Finset V) {v : V}
    (hx : v ∉ X) (hs : v ∉ S) (E : Multiset (Finset V)) :
    losses p X (insert v S) E =
      p * losses p (insert v X) S E + (1-p) * losses p X S E := by
  induction E using Multiset.induction_on with
  | empty => simp [losses]
  | cons J E ih =>
    simp only [losses, Multiset.map_cons, Multiset.sum_cons] at *
    rw [split_penalty p X S J hx hs, ih]
    ring

private theorem delete_bad (p : ℝ) (X : Finset V)
    (ne : ∀ J ∈ E, J.Nonempty) :
    ∃ U ⊆ X, (∀ J ∈ E, ¬ J ⊆ U) ∧ (X.card : ℝ) - losses p X ∅ E ≤ U.card := by
  induction E using Multiset.induction_on with
  | empty => exact ⟨X,Subset.rfl,by simp,by simp [losses]⟩
  | cons J E ih =>
    obtain ⟨U,sub,good,size⟩ := ih (fun I hi => ne I (Multiset.mem_cons_of_mem hi))
    simp only [losses, Multiset.map_cons, Multiset.sum_cons, penalty, union_empty] at size ⊢
    have unit (h : J ⊆ X) : p ^ (J \ X).card = 1 := by rw [sdiff_eq_empty_iff_subset.mpr h,card_empty,pow_zero]
    by_cases h : J ⊆ U
    · obtain ⟨v,hv⟩ := ne J (by simp)
      refine ⟨U.erase v,(erase_subset _ _).trans sub, ?_, ?_⟩
      · intro I hi bad
        rcases Multiset.mem_cons.mp hi with rfl | hm
        · exact notMem_erase _ _ (bad hv)
        · exact good I hm (bad.trans (erase_subset _ _))
      · have e : ((U.erase v).card : ℝ) + 1 = U.card := by
          exact_mod_cast card_erase_add_one (h hv)
        rw [if_pos (h.trans sub), unit (h.trans sub)]
        linarith
    · refine ⟨U,sub,?_,?_⟩
      · simpa using And.intro h good
      · split_ifs with t
        · rw [unit t]; linarith
        · linarith

private theorem choose_set (X S : Finset V) (dis : Disjoint X S)
    (ne : ∀ J ∈ E, J.Nonempty) (hp : 0 ≤ p) (le : p ≤ 1) :
    ∃ U ⊆ X ∪ S, (∀ J ∈ E, ¬ J ⊆ U) ∧
      (X.card : ℝ) + p * S.card - losses p X S E ≤ U.card := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa using delete_bad p X ne
  | @insert v S hv ih =>
    obtain ⟨hx,d⟩ := disjoint_insert_right.mp dis
    obtain ⟨A,sa,ga,ha⟩ := ih (insert v X) (disjoint_insert_left.mpr ⟨hv,d⟩)
    obtain ⟨B,sb,gb,hb⟩ := ih X d
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one] at ha
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,split_losses p X S hx hv,union_insert]
    rw [insert_union] at sa
    have h := add_le_add (mul_le_mul_of_nonneg_left ha hp)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr le))
    rcases le_total (A.card : ℝ) B.card with h' | h'
    · exact ⟨B,sb.trans (subset_insert _ _),gb,by linarith [mul_le_mul_of_nonneg_left h' hp]⟩
    · exact ⟨A,sa,ga,by linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr le)]⟩

theorem alteration (S : Finset V) (ne : ∀ J ∈ E, J.Nonempty)
    (hp : 0 ≤ p) (le : p ≤ 1) :
    ∃ U ⊆ S, (∀ J ∈ E, ¬ J ⊆ U) ∧
      p * S.card - (E.map fun J => p ^ J.card).sum ≤ U.card := by
  obtain ⟨U,sub,g,h⟩ := choose_set ∅ S (by simp) ne hp le
  simp only [empty_union,card_empty,Nat.cast_zero,zero_add] at sub h
  refine ⟨U,sub,g,le_trans (sub_le_sub_left ?_ _) h⟩
  clear ne g h
  induction E using Multiset.induction_on with
  | empty => simp [losses]
  | cons J E ih =>
    simp only [losses,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    apply add_le_add _ ih
    simp only [penalty,sdiff_empty]
    split
    · exact le_rfl
    · positivity

end
end AHC
