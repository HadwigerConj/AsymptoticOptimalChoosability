import AsymptoticHadwiger.ProjectionUnion

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {z : ℝ} {Q : Names} {x : ℕ}

def largePrice (z : ℝ) (I : Names) : ℝ := if 2 ≤ I.card then price z I else 0

theorem split_powerset_sum (n : x ∉ Q) (f : Names → ℝ) :
    ∑ I ∈ (insert x Q).powerset, f I = (∑ I ∈ Q.powerset, f I) +
      ∑ I ∈ Q.powerset, f (insert x I) := by
  have dis : Disjoint Q.powerset (Q.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro I a b
    obtain ⟨J,_,rfl⟩ := mem_image.mp b
    exact n (mem_powerset.mp a (mem_insert_self _ _))
  have inj : Set.InjOn (fun I : Names => insert x I) (Q.powerset : Set Names) := by
    intro I h J m eq
    have b := congrArg (fun S : Names => S.erase x) eq
    simpa only [erase_insert (notMem_of_mem_powerset_of_notMem h n),
      erase_insert (notMem_of_mem_powerset_of_notMem m n)] using b
  rw [powerset_insert,sum_union dis,sum_image inj]

theorem largePrice_insert (z : ℝ) (n : x ∉ Q) :
    largePrice z (insert x Q) = z * largePrice z Q + if Q.card = 1 then z else 0 := by
  by_cases b : 2 ≤ Q.card
  · have k : 2 ≤ Q.card + 1 := by omega
    simp only [largePrice,price,card_insert_of_notMem n,if_pos k,if_pos b,
      if_neg (show Q.card ≠ 1 by omega),add_zero,Nat.add_sub_cancel]
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  by_cases u : Q.card = 1
  · simp [largePrice,price,card_insert_of_notMem n,u]
  simp [largePrice,card_insert_of_notMem n,show Q.card = 0 by omega]

theorem subset_price (hz : 0 ≤ z) (small : Q.card * z ≤ 1) :
    ∑ I ∈ Q.powerset, largePrice z I ≤ (Q.card:ℝ)^2 * z := by
  induction Q using Finset.induction_on with
  | empty => simp [largePrice]
  | @insert x Q n ih =>
    rw [card_insert_of_notMem n,Nat.cast_add,Nat.cast_one] at small
    have old : Q.card * z ≤ 1 := by linarith
    have b := ih old
    have sing : Q.powerset.filter (fun I => I.card = 1) = Q.powersetCard 1 := by
      ext I
      simp
    rw [split_powerset_sum n,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    have step := sum_congr (s₁ := Q.powerset) (s₂ := Q.powerset) rfl
      (fun I h => largePrice_insert z (notMem_of_mem_powerset_of_notMem h n))
    rw [step,sum_add_distrib,← mul_sum,← sum_filter,sing,sum_const,nsmul_eq_mul,
      card_powersetCard,Nat.choose_one_right]
    have sq := mul_le_mul_of_nonneg_right old (mul_nonneg (Nat.cast_nonneg Q.card) hz)
    linarith only [hz,b,mul_le_mul_of_nonneg_left b hz,sq]

theorem row_price {D : Finset Names} {L : ℝ} (hz : 0 ≤ z)
    (size : ∀ I ∈ D, 2 ≤ I.card) (small : L*z ≤ 1) (c : (Q.card:ℝ) ≤ L) :
    (∑ I ∈ D, if I ⊆ Q then price z I else 0) ≤ L^2*z := by
  rw [← sum_filter]
  have e : ∑ I ∈ D.filter (· ⊆ Q), price z I = ∑ I ∈ D.filter (· ⊆ Q), largePrice z I :=
    sum_congr rfl fun _ h => (if_pos (size _ (mem_filter.mp h).1)).symm
  rw [e]
  have sub : D.filter (· ⊆ Q) ⊆ Q.powerset := fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
    unfold largePrice price; split <;> positivity)).trans
  apply (subset_price hz ((mul_le_mul_of_nonneg_right c hz).trans small)).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) c 2) hz

end
end AHC.State
