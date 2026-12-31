import AsymptoticHadwiger.ProjectionCost

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {q : ℝ} {E : Images} {P Q T J : Names}

theorem bill_nn (hq : 0 ≤ q) (T : Names) (E : Images) : 0 ≤ bill q T E := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  exact charge_nn hq _ _

theorem charge_mono (hq : 0 ≤ q) (one : q ≤ 1) {S : Names} (sub : S ⊆ T) :
    charge q S J ≤ charge q T J := by
  by_cases m : 2 ≤ (J ∩ S).card
  · have n := m.trans (card_le_card (inter_subset_inter Subset.rfl sub))
    rw [charge,charge,if_pos m,if_pos n]
    exact pow_le_pow_of_le_one hq one (card_le_card (sdiff_subset_sdiff Subset.rfl sub))
  rw [charge,if_neg m]
  exact charge_nn hq _ _

theorem charge_hit (hq : 0 ≤ q) (one : q ≤ 1) (J P T : Names) :
    charge q T J ≤ charge q (T ∩ P) J + charge q (T \ P) (J \ P) +
      (((T \ P) ∩ (J \ P)).card:ℝ) * price q (J \ P) := by
  have nn := charge_nn hq (T ∩ P) J
  have nn' := charge_nn hq (T \ P) (J \ P)
  have nn'' : 0 ≤ (((T \ P) ∩ (J \ P)).card:ℝ) * price q (J \ P) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)
  by_cases sub : J ∩ T ⊆ P
  · have same : J ∩ (T ∩ P) = J ∩ T := by rw [← inter_assoc,inter_eq_left.mpr sub]
    have eq : J \ (T ∩ P) = J \ T := by
      ext i
      have b : i ∈ J → i ∈ T → i ∈ P := fun u v => sub (mem_inter.mpr ⟨u,v⟩)
      simp only [mem_sdiff,mem_inter]
      tauto
    exact (le_add_of_le_of_nonneg (by simp [charge,same,eq]) nn').trans
      (le_add_of_nonneg_right nn'')
  obtain ⟨x,hx,n⟩ := not_subset.mp sub
  obtain ⟨j,t⟩ := mem_inter.mp hx
  have gt : 0 < ((J \ P) ∩ (T \ P)).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨j,n⟩,mem_sdiff.mpr ⟨t,n⟩⟩⟩
  have less : ((J \ P) \ (T \ P)).card ≤ (J \ T).card := by
    apply card_le_card
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun u => b (mem_sdiff.mpr ⟨u,(mem_sdiff.mp a).2⟩)⟩
  have z : charge q T J ≤ q ^ ((J \ P) \ (T \ P)).card := by
    unfold charge
    split
    · exact pow_le_pow_of_le_one hq one less
    · exact pow_nonneg hq _
  apply z.trans
  by_cases big : 2 ≤ ((J \ P) ∩ (T \ P)).card
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le nn
      (by rw [charge,if_pos big])) nn''
  have k := card_sdiff_add_card_eq_card
    (show (J \ P) ∩ (T \ P) ⊆ J \ P from inter_subset_left)
  have eq : (J \ P) \ ((J \ P) ∩ (T \ P)) = (J \ P) \ (T \ P) := by ext; simp
  rw [eq] at k
  rw [inter_comm (T \ P),show ((J \ P) ∩ (T \ P)).card = 1 by omega,
    Nat.cast_one,one_mul,price,show (J \ P).card - 1 = ((J \ P) \ (T \ P)).card by omega]
  exact le_add_of_nonneg_left (add_nonneg nn nn')

theorem no_hit (m : ¬(J ∩ P).Nonempty) (T : Names) :
    charge q T J = charge q (T \ P) J := by
  have n (i) (h : i ∈ J) : i ∉ P := fun a => m ⟨i,mem_inter.mpr ⟨h,a⟩⟩
  have a : J ∩ (T \ P) = J ∩ T := by
    ext i
    by_cases u : i ∈ J <;> simp [u,show i ∈ J → i ∉ P from n i]
  have b : J \ (T \ P) = J \ T := by
    ext i
    by_cases u : i ∈ J
    · simp [u,n i u]
    simp [u]
  rw [charge,charge,a,b]

theorem bill_keep (q : ℝ) (T : Names) (E : Images) :
    bill q T (keep E) = bill q T E := by
  induction E using Multiset.induction_on with
  | empty => simp [bill,keep]
  | cons J E ih =>
    by_cases b : 2 ≤ J.card
    · simp [bill,keep,b] at ih ⊢
      exact ih
    have n : ¬ 2 ≤ (J ∩ T).card := fun z => b (z.trans (card_le_card inter_subset_left))
    simp [bill,keep,b,charge,n] at ih ⊢
    exact ih

end
end AHC.State
