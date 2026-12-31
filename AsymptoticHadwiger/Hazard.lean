import AsymptoticHadwiger.CoinTail
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α : Type} [DecidableEq α] {A : Finset α} {p c : α → ℝ} {i : α}
  {f g : Finset α → ℝ} {u : ℝ}


def select (k : α → ℝ) (i : α) := 1 - exp (-k i)

omit [DecidableEq α] in
theorem valid_select {k : α → ℝ} (h : ∀ i ∈ A, 0 ≤ k i) : Valid A (select k) := by
  intro i hi
  unfold select
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (h i hi))),
    sub_le_self _ (exp_pos _).le⟩

omit [DecidableEq α] in
theorem select_le (k : α → ℝ) (i : α) : select k i ≤ k i := by
  unfold select
  linarith only [add_one_le_exp (-k i)]

def hazard (A : Finset α) (k : α → ℝ) (Q : α → Prop) :=
  ∑ i ∈ A, k i * flag (Q i)

def avoid (Q : α → Prop) (S : Finset α) := ∀ i ∈ S, ¬ Q i

theorem avoid_prob (A : Finset α) (k : α → ℝ) (Q : α → Prop) :
    prob A (select k) (avoid Q) = exp (-hazard A k Q) := by
  unfold prob hazard
  induction A using Finset.induction_on with
  | empty => simp [avoid,flag]
  | insert i A n ih =>
    rw [avg_insert n, sum_insert n, neg_add, exp_add, ← ih]
    by_cases q : Q i
    · have e : (fun S : Finset α => flag (avoid Q (insert i S))) = fun _ => 0 := by
        funext S
        exact flag_false (fun h => h i (mem_insert_self _ _) q)
      rw [e,avg_const,flag_true q,mul_one,mul_zero,add_zero]
      simp [select]
    have e : (fun S : Finset α => flag (avoid Q (insert i S))) = fun S => flag (avoid Q S) := by
      funext S
      simp [avoid,q]
    rw [e,flag_false q,mul_zero,neg_zero,exp_zero]
    ring

theorem alone_prob (hi : i ∈ A) (k : α → ℝ) (Q : α → Prop) (qi : Q i) :
    k i * exp (-hazard A k Q) ≤
      prob A (select k) (fun S => i ∈ S ∧ avoid Q (S.erase i)) := by
  let f (S : Finset α) := flag (i ∈ S ∧ avoid Q (S.erase i))
  have z : avg (A.erase i) (select k) f = 0 := by
    apply sum_eq_zero
    intro S hS
    have n := notMem_of_mem_powerset_of_notMem hS (notMem_erase i A)
    simp [f,flag,n]
  have eq : avg (A.erase i) (select k) (fun S => f (insert i S)) =
      prob (A.erase i) (select k) (avoid Q) := by
    apply sum_congr rfl
    intro S hS
    have n := notMem_of_mem_powerset_of_notMem hS (notMem_erase i A)
    simp [f,erase_insert n]
  have step := avg_insert (notMem_erase i A) (select k) f
  rw [insert_erase hi,z,eq,avoid_prob,mul_zero,zero_add] at step
  have hs : hazard A k Q = k i + hazard (A.erase i) k Q := by
    unfold hazard
    rw [← add_sum_erase A (fun j => k j * flag (Q j)) hi,flag_true qi,mul_one]
  change _ ≤ avg A (select k) f
  rw [step,hs,neg_add,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have l := mul_le_mul_of_nonneg_right (add_one_le_exp (k i)) (exp_pos (-k i)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at l
  unfold select
  linarith only [l]
end
end AHC.Coin
