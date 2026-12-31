import AsymptoticHadwiger.SelectionUpdate
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

/-- Each exclusion contains at most one label. -/
theorem one_label (pq : 0 < q) (one : ∀ J ∈ E, (J ∩ A).card ≤ 1) (T : Names) :
    ∑ a ∈ A, degree q E (insert a T) ≤ degree q E T := by
  induction E using Multiset.induction_on with
  | empty => simp [degree]
  | cons J E ih =>
    have c := one J (Multiset.mem_cons_self _ _)
    have k := ih (fun I m => one I (Multiset.mem_cons_of_mem m))
    simp only [degree,Multiset.map_cons,Multiset.sum_cons,sum_add_distrib] at k ⊢
    refine add_le_add ?_ k
    by_cases h : T ⊆ J
    · simp only [insert_subset_iff,h,and_true,if_true,sum_ite_mem,sum_const,nsmul_eq_mul]
      rw [inter_comm] at c
      exact mul_le_of_le_one_left (by unfold price; positivity) (by exact_mod_cast c)
    simp [insert_subset_iff,h]

def listedBy (q s : ℝ) (E : Images) (A T : Names) :=
  A.filter fun a => (q*s)^T.card ≤ degree q E (insert a T)

def listed (q s : ℝ) (E : Images) (A I : Names) :=
  (I.powerset.erase ∅).biUnion (listedBy q s E A)

theorem unlisted_bound (out : a ∉ listed q s E A I) (lab : a ∈ A)
    (sub : T ⊆ I) (n : 1 ≤ T.card) :
    degree q E (insert a T) < q^T.card * s^T.card := by
  rw [← mul_pow]
  by_contra! b
  exact out (mem_biUnion.mpr ⟨T,mem_erase.mpr
    ⟨nonempty_iff_ne_empty.mp (card_pos.mp n),mem_powerset.mpr sub⟩,mem_filter.mpr ⟨lab,b⟩⟩)

theorem listedBy_cost (pq : 0 < q) (one : ∀ J ∈ E, (J ∩ A).card ≤ 1) (T : Names) :
    ((listedBy q s E A T).card:ℝ)*(q*s)^T.card ≤ degree q E T := by
  calc
    _ = ∑ _a ∈ listedBy q s E A T, (q*s)^T.card := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ listedBy q s E A T, degree q E (insert a T) :=
      sum_le_sum fun a h => (mem_filter.mp h).2
    _ ≤ ∑ a ∈ A, degree q E (insert a T) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => degree_nn pq.le _ _
    _ ≤ _ := one_label pq one T

theorem listedBy_bound (pq : 0 < q) (ps : 0 < s)
    (one : ∀ J ∈ E, (J ∩ A).card ≤ 1)
    (cut : ∀ v ∈ I, degree q E {v} ≤ u)
    (permitted : ∀ T ⊆ I, 2 ≤ T.card → degree q E T < price q T * s^(2*T.card))
    (m : T ∈ I.powerset.erase ∅) :
    ((listedBy q s E A T).card:ℝ)*(q*s) ≤
      (if T.card = 1 then u else 0) + s^2*largePrice s T := by
  obtain ⟨ne,sub⟩ := mem_erase.mp m
  have h := listedBy_cost (s:=s) pq one T
  by_cases eq : T.card = 1
  · rw [if_pos eq,largePrice,if_neg (by omega : ¬2 ≤ T.card),mul_zero,add_zero]
    rw [eq,pow_one] at h
    apply h.trans
    obtain ⟨v,rfl⟩ := card_eq_one.mp eq
    exact cut v (mem_powerset.mp sub (mem_singleton_self _))
  have k := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  have big : 2 ≤ T.card := by omega
  rw [if_neg eq,zero_add,largePrice,if_pos big,price]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (q*s)^(T.card-1))
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel k]
  refine (h.trans (permitted T (mem_powerset.mp sub) big).le).trans_eq ?_
  rw [price,mul_pow,show 2*T.card = 2+(T.card-1)+(T.card-1) by omega,pow_add,pow_add]
  ring
end
end AHC.Earlier
