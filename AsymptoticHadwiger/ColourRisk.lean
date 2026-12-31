import AsymptoticHadwiger.ProjectionUnion
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {q θ : ℝ} {E : Images} {Q S J : Names} {x : ℕ}

/-- Before assigning x, charge each image that already meets the colour. -/
def exposure (q : ℝ) (x : ℕ) (Q J : Names) :=
  if x ∈ J ∧ (J ∩ Q).Nonempty then q ^ (J \ Q).card else 0

def risk (q : ℝ) (x : ℕ) (Q : Names) (E : Images) :=
  (E.map (exposure q x Q)).sum

theorem exposure_nn (hq : 0 ≤ q) (x : ℕ) (Q J : Names) : 0 ≤ exposure q x Q J := by
  unfold exposure
  split <;> positivity

theorem risk_nn (hq : 0 ≤ q) (x : ℕ) (Q : Names) (E : Images) : 0 ≤ risk q x Q E := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  exact exposure_nn hq _ _ _

theorem risk_mono (hq : 0 ≤ q) (one : q ≤ 1) (x : ℕ) (sub : S ⊆ Q) (E : Images) :
    risk q x S E ≤ risk q x Q E := by
  induction E using Multiset.induction_on with
  | empty => simp [risk]
  | cons J E ih =>
    simp only [risk,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    apply add_le_add _ ih
    by_cases m : x ∈ J ∧ (J ∩ S).Nonempty
    · have n := And.intro m.1 (m.2.mono (inter_subset_inter Subset.rfl sub))
      rw [exposure,if_pos m,exposure,if_pos n]
      exact pow_le_pow_of_le_one hq one (card_le_card (sdiff_subset_sdiff Subset.rfl sub))
    rw [exposure,if_neg m]
    exact exposure_nn hq _ _ _

theorem insert_charge (hq : 0 ≤ q) (x : ℕ) (Q J : Names) :
    q * (charge q (insert x Q) J - charge q Q J) ≤ exposure q x Q J := by
  by_cases hx : x ∈ Q
  · rw [insert_eq_of_mem hx,sub_self,mul_zero]
    exact exposure_nn hq _ _ _
  by_cases m : x ∈ J
  · have eq : J ∩ insert x Q = insert x (J ∩ Q) := by
      ext v
      by_cases n : v = x <;> simp [n,m]
    have ne : x ∉ J ∩ Q := fun i => hx (mem_inter.mp i).2
    have z : J \ Q = insert x (J \ insert x Q) := by
      ext v
      by_cases n : v = x <;> simp [n,m,hx]
    have le : q * charge q (insert x Q) J ≤ exposure q x Q J := by
      by_cases hit : (J ∩ Q).Nonempty
      · have big : 2 ≤ (J ∩ insert x Q).card := by
          rw [eq,card_insert_of_notMem ne]
          have := card_pos.mpr hit
          omega
        rw [charge,if_pos big,exposure,if_pos ⟨m,hit⟩,z,card_insert_of_notMem (by simp),
          pow_succ,mul_comm]
      · have small : ¬ 2 ≤ (J ∩ insert x Q).card := by
          simp [eq,not_nonempty_iff_eq_empty.mp hit]
        rw [charge,if_neg small,mul_zero]
        exact exposure_nn hq _ _ _
    rw [mul_sub]
    exact (sub_le_self _ (mul_nonneg hq (charge_nn hq Q J))).trans le
  · have a : J ∩ insert x Q = J ∩ Q := by
      ext v
      by_cases n : v = x <;> simp [n,m]
    have b : J \ insert x Q = J \ Q := by
      ext v
      by_cases n : v = x <;> simp [n,m]
    rw [charge,a,b,← charge,sub_self,mul_zero]
    exact exposure_nn hq _ _ _

theorem insert_bill (hq : 0 ≤ q) (x : ℕ) (Q : Names) (E : Images) :
    q * (bill q (insert x Q) E - bill q Q E) ≤ risk q x Q E := by
  induction E using Multiset.induction_on with
  | empty => simp [risk,bill]
  | cons J E ih =>
    simp only [risk,bill,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    linarith only [ih,insert_charge hq x Q J]

theorem Pass.of_risk (h : Pass q θ E Q) (hq : 0 < q) (one : q ≤ 1) (ht : 0 ≤ θ)
    (small : risk q x Q E ≤ q * θ) : Pass q θ E (insert x Q) := by
  intro T s c
  by_cases m : x ∈ T
  · have sub : T.erase x ⊆ Q := fun _ i =>
      (mem_insert.mp (s (mem_erase.mp i).2)).resolve_left (mem_erase.mp i).1
    have k := card_erase_add_one m
    have ne : (T.erase x).Nonempty := card_pos.mp (by omega)
    have a := h.bound ht sub ne
    have b := le_of_mul_le_mul_left ((insert_bill hq.le x (T.erase x) E).trans
      ((risk_mono hq.le one x sub E).trans small)) hq
    rw [insert_erase m] at b
    have z : ((T.erase x).card:ℝ) + 1 = T.card := by exact_mod_cast k
    linarith only [a,b,congrArg (fun y : ℝ => θ*y) z]
  exact h _ (fun i hi => (mem_insert.mp (s hi)).resolve_left (fun e => m (e ▸ hi))) c

end
end AHC.State
