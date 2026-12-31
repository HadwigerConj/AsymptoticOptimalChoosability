import AsymptoticHadwiger.ListedLabels
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}


theorem listed_bound (pq : 0 < q) (ps : 0 < s) (nu : 0 ≤ u)
    (one : ∀ J ∈ E, (J ∩ A).card ≤ 1)
    (cut : ∀ v ∈ I, degree q E {v} ≤ u)
    (permitted : ∀ T ⊆ I, 2 ≤ T.card → degree q E T < price q T * s^(2*T.card))
    (small : I.card*s ≤ 1) :
    ((listed q s E A I).card:ℝ)*(q*s) ≤ I.card*u + (I.card:ℝ)^2*s^3 := by
  let g := fun T : Names => (if T.card = 1 then u else 0) + s^2*largePrice s T
  have nn (T) : 0 ≤ g T := by
    unfold g largePrice price
    split <;> split <;> positivity
  have sing : I.powerset.filter (fun T => T.card = 1) = I.powersetCard 1 := by
    ext T
    simp
  calc
    _ ≤ ((∑ T ∈ I.powerset.erase ∅, (listedBy q s E A T).card : ℕ):ℝ)*(q*s) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ ≤ ∑ T ∈ I.powerset.erase ∅, g T := by
      rw [Nat.cast_sum,sum_mul]
      exact sum_le_sum fun T m => listedBy_bound pq ps one cut permitted m
    _ ≤ ∑ T ∈ I.powerset, g T :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun T _ _ => nn T
    _ ≤ _ := by
      unfold g
      rw [sum_add_distrib,← sum_filter,sing,sum_const,nsmul_eq_mul,card_powersetCard,
        Nat.choose_one_right,← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (subset_price ps.le small) (sq_nonneg s)]

theorem new_label (pq : 0 < q) (ps : 0 < s)
    (absent : ∀ J ∈ E, a ∉ J) (T : Names) :
    degree q E (insert a T) < q^T.card * s^T.card := by
  have e : degree q E (insert a T) = 0 := by
    induction E using Multiset.induction_on with
    | empty => simp [degree]
    | cons J E ih =>
      have n : ¬insert a T ⊆ J := fun h => absent J (Multiset.mem_cons_self _ _) (h (mem_insert_self _ _))
      have b := ih (fun K m => absent K (Multiset.mem_cons_of_mem m))
      simp only [degree,Multiset.map_cons,Multiset.sum_cons,if_neg n,zero_add] at b ⊢
      exact b
  rw [e]
  positivity
end
end AHC.Earlier
