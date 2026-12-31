import AsymptoticHadwiger.Budget
namespace AHC.State
open Finset
variable {q θ : ℝ} {E : Images} {P S T J : Names} {a x : ℕ}

theorem bill_split (hq : 0 ≤ q) (one : q ≤ 1) (ha : a ∈ P) (T : Names) (E : Images) :
    bill q T E ≤ bill q (T ∩ P) E + bill q (T.image (identify P a)) (contract P a E) := by
  induction E using Multiset.induction_on with
  | empty => simp [bill,contract]
  | cons J E ih =>
    simp only [bill,contract,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    linarith only [ih,charge_split hq one ha T J]

theorem image_meet (_ha : a ∈ P) (meet : (T ∩ P).Nonempty) :
    T.image (identify P a) = insert a (T \ P) := by
  obtain ⟨u,hu⟩ := meet
  obtain ⟨ut,up⟩ := mem_inter.mp hu
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    by_cases m : v ∈ P
    · simp [identify,m]
    · exact mem_insert_of_mem (by rw [fixed_outside m]; exact mem_sdiff.mpr ⟨hv,m⟩)
  · intro hx
    rcases mem_insert.mp hx with rfl|m
    · exact mem_image.mpr ⟨u,ut,if_pos up⟩
    · obtain ⟨t,n⟩ := mem_sdiff.mp m
      exact mem_image.mpr ⟨x,t,fixed_outside n _⟩

theorem card_meet (ha : a ∈ P) (meet : (T ∩ P).Nonempty) :
    (T.image (identify P a)).card + (T ∩ P).card = T.card + 1 := by
  rw [image_meet ha meet, card_insert_of_notMem (by simp [ha])]
  have eq : T \ P = T \ (T ∩ P) := by ext; simp
  have b := card_sdiff_add_card_eq_card (show T ∩ P ⊆ T from inter_subset_left)
  rw [eq]; omega

/-- Any set whose image passes the new tests passes all original tests,
provided the set that was identified also passed. -/
theorem Pass.expand (inside : Pass q θ E P) (hq : 0 ≤ q) (one : q ≤ 1)
    (ht : 0 ≤ θ) (ha : a ∈ P) (out : Pass q θ (contract P a E) (S.image (identify P a))) :
    Pass q θ E S := by
  intro T sub big
  apply le_trans (bill_split hq one ha T E)
  have ne : T.Nonempty := card_pos.mp (by omega)
  have extBound := out.bound ht (image_subset_image sub) (ne.image _)
  by_cases m : (T ∩ P).Nonempty
  · have intBound := inside.bound ht (T := T ∩ P) inter_subset_right m
    have eq : ((T.image (identify P a)).card : ℝ) + (T ∩ P).card = T.card + (1:ℝ) :=
      by exact_mod_cast card_meet ha m
    linarith only [extBound,intBound,congrArg (fun x : ℝ => θ*x) eq]
  · rw [small_bill q E (show (T ∩ P).card < 2 by simp [not_nonempty_iff_eq_empty.mp m]),
        zero_add]
    exact extBound.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (by exact_mod_cast (card_image_le (s := T) (f := identify P a))) le_rfl) ht)

theorem price_delta (hq : 0 ≤ q) (ha : a ∈ P) (J : Names) :
    price q (J.image (identify P a)) ≤ price q J + charge q P J := by
  by_cases meet : (J ∩ P).Nonempty
  · by_cases big : 2 ≤ (J ∩ P).card
    · rw [image_meet ha meet,price,card_insert_of_notMem (by simp [ha]),Nat.add_sub_cancel,
        charge,if_pos big]
      exact le_add_of_nonneg_left (by unfold price; positivity)
    have h := card_meet ha meet
    have s := card_pos.mpr meet
    rw [price,show (J.image (identify P a)).card = J.card by omega]
    exact le_add_of_nonneg_right (charge_nn hq _ _)
  · have e : J.image (identify P a) = J := by
      have h (i) (hi : i ∈ J) : identify P a i = i :=
        fixed_outside (fun m => meet ⟨i,mem_inter.mpr ⟨hi,m⟩⟩) a
      ext x
      constructor
      · intro m
        obtain ⟨i,hi,rfl⟩ := mem_image.mp m
        rwa [h i hi]
      · intro m
        exact mem_image.mpr ⟨x,m,h x m⟩
    rw [e]
    exact le_add_of_nonneg_right (charge_nn hq _ _)

theorem cost_delta (hq : 0 ≤ q) (ha : a ∈ P) (E : Images) :
    cost q (contract P a E) ≤ cost q E + bill q P E := by
  induction E using Multiset.induction_on with
  | empty => simp [cost,contract,bill]
  | cons J E ih =>
    simp only [cost,contract,bill,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    linarith only [ih,price_delta hq ha J]

theorem incidence_mono (hq : 0 ≤ q) (one : q ≤ 1) (hx : x ∉ P) (a : ℕ) (E : Images) :
    incidence q x E ≤ incidence q x (contract P a E) := by
  induction E using Multiset.induction_on with
  | empty => simp [incidence,contract]
  | cons J E ih =>
    simp only [incidence,contract,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    apply add_le_add _ ih
    by_cases m : x ∈ J
    · rw [if_pos m,if_pos (mem_image.mpr ⟨x,m,fixed_outside hx _⟩)]
      exact pow_le_pow_of_le_one hq one (Nat.sub_le_sub_right card_image_le 1)
    rw [if_neg m]
    unfold price
    split <;> positivity

theorem Pass.image_size (p : Pass q θ E P) (hq : 0 ≤ q) (ht : 0 ≤ θ)
    (ha : a ∈ P) (m : J ∈ E) (size : 2 ≤ J.card) (small : θ * J.card < 1) :
    2 ≤ (J.image (identify P a)).card := by
  obtain ⟨x,hx,nx⟩ := not_subset.mp (p.avoids hq ht m size small)
  have lt : ({x} : Names).card < J.card := by simp; omega
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card lt
  have ne : x ≠ identify P a y := fun e => ny (mem_singleton.mpr (fibre_outside ha nx e.symm))
  have sub : ({x,identify P a y} : Names) ⊆ J.image (identify P a) :=
    insert_subset (mem_image.mpr ⟨x,hx,fixed_outside nx _⟩)
      (singleton_subset_iff.mpr (mem_image_of_mem _ hy))
  simpa [ne] using card_le_card sub

end AHC.State
