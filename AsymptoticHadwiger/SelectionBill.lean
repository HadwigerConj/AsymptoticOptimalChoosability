import AsymptoticHadwiger.SampleBudget
import AsymptoticHadwiger.FinalCost
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

/-- Combining the selected vertices with their destination label
costs at most the sum of these geometrically decreasing prices. -/
theorem selection_bill (pq : 0 < q) (ns : 0 ≤ s) (small : P.card * s ≤ 1)
    (bound : ∀ T ⊆ P, 2 ≤ T.card → degree q E T ≤ price q T * price s T) :
    bill q P E ≤ (P.card:ℝ)^2 * s := by
  refine (bill_le pq P E).trans ((sum_le_sum ?_).trans (subset_price ns small))
  intro T h
  by_cases size : 2 ≤ T.card
  · have e := bound T (mem_powerset.mp h) size
    rw [billTerm,largePrice,largePrice,if_pos size,if_pos size]
    refine (mul_le_mul_of_nonneg_left e (by unfold price; positivity : 0 ≤ price (1/q) T)).trans ?_
    rw [← mul_assoc,price,price,one_div,inv_pow,inv_mul_cancel₀ (by positivity),one_mul]
  simp [billTerm,largePrice,size]

theorem no_collapse (pq : 0 < q) (small : bill q P E < 1)
    (ha : a ∈ P) (m : J ∈ E) (size : 2 ≤ J.card) :
    2 ≤ (J.image (identify P a)).card := by
  have notSub : ¬J ⊆ P := by
    intro sub
    have b := (charge_le_bill pq.le P m).trans_lt small
    rw [charge,inter_eq_left.mpr sub,if_pos size,sdiff_eq_empty_iff_subset.mpr sub,
      card_empty,pow_zero] at b
    exact lt_irrefl _ b
  obtain ⟨x,hx,nx⟩ := not_subset.mp notSub
  have lt : ({x} : Names).card < J.card := by simp; omega
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card lt
  have ne : x ≠ identify P a y := fun e => ny (mem_singleton.mpr (fibre_outside ha nx e.symm))
  have sub : ({x,identify P a y} : Names) ⊆ J.image (identify P a) :=
    insert_subset (mem_image.mpr ⟨x,hx,fixed_outside nx _⟩)
      (singleton_subset_iff.mpr (mem_image_of_mem _ hy))
  simpa [ne] using card_le_card sub

/-- The exclusion test on I and the test for an unlisted group
together bound every subset of the merged set. -/
theorem merge_bound (pq : 0 < q) (ns : 0 < s) (hs : s ≤ 1)
    (permitted : ∀ T ⊆ I, 2 ≤ T.card →
      degree q E T < price q T * s^(2*T.card))
    (unlisted : ∀ T ⊆ I, 1 ≤ T.card →
      degree q E (insert a T) < q^T.card * s^T.card)
    (sub : T ⊆ insert a I) (size : 2 ≤ T.card) :
    degree q E T ≤ price q T * price s T := by
  by_cases mem : a ∈ T
  · have k : T.erase a ⊆ I := fun _ m =>
      (mem_insert.mp (sub (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
    have e := unlisted _ k (by rw [card_erase_of_mem mem]; omega)
    rw [insert_erase mem,card_erase_of_mem mem] at e
    exact e.le
  have k : T ⊆ I := fun x h => (mem_insert.mp (sub h)).resolve_left (by rintro rfl; contradiction)
  exact (permitted T k size).le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ns.le hs (by omega : T.card - 1 ≤ 2*T.card))
    (by unfold price; positivity))
end
end AHC.Earlier
