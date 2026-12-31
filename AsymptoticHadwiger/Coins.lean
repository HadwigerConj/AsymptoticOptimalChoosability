import AsymptoticHadwiger.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α : Type} [DecidableEq α] {A : Finset α} {p c : α → ℝ} {i : α}
  {f g : Finset α → ℝ} {u : ℝ}


def Valid (A : Finset α) (p : α → ℝ) := ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ 1

def weight (A : Finset α) (p : α → ℝ) (S : Finset α) :=
  ∏ i ∈ A, if i ∈ S then p i else 1 - p i

def avg (A : Finset α) (p : α → ℝ) (f : Finset α → ℝ) :=
  ∑ S ∈ A.powerset, weight A p S * f S

omit [DecidableEq α] in
theorem Valid.sub (h : Valid A p) {B : Finset α} (s : B ⊆ A) : Valid B p :=
  fun _ i => h _ (s i)

theorem Valid.nonneg (h : Valid A p) (S : Finset α) : 0 ≤ weight A p S := by
  apply prod_nonneg
  intro i hi
  split
  · exact (h _ hi).1
  exact sub_nonneg.mpr (h _ hi).2

@[simp] theorem avg_empty (p : α → ℝ) (f : Finset α → ℝ) : avg ∅ p f = f ∅ := by
  simp [avg,weight]

theorem avg_insert (n : i ∉ A) (p : α → ℝ) (f : Finset α → ℝ) :
    avg (insert i A) p f = (1-p i) * avg A p f + p i * avg A p (fun S => f (insert i S)) := by
  unfold avg
  rw [sum_powerset_insert n, mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    rw [weight,prod_insert n,if_neg (notMem_of_mem_powerset_of_notMem hS n),mul_assoc]
    rfl
  refine sum_congr rfl fun S _ => ?_
  rw [weight,prod_insert n,if_pos (mem_insert_self _ _),mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  simp [show j ≠ i from fun e => n (e ▸ hj)]

@[simp] theorem avg_const (A : Finset α) (p : α → ℝ) (a : ℝ) :
    avg A p (fun _ => a) = a := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A n ih => rw [avg_insert n,ih]; ring

theorem total (A : Finset α) (p : α → ℝ) :
    ∑ S ∈ A.powerset, weight A p S = 1 := by simpa [avg] using avg_const A p 1

theorem avg_add (A : Finset α) (p : α → ℝ) (f g : Finset α → ℝ) :
    avg A p (fun S => f S + g S) = avg A p f + avg A p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_sub (A : Finset α) (p : α → ℝ) (f g : Finset α → ℝ) :
    avg A p (fun S => f S - g S) = avg A p f - avg A p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (A : Finset α) (p : α → ℝ) (a : ℝ) (f : Finset α → ℝ) :
    avg A p (fun S => a * f S) = a * avg A p f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {β : Type} (A : Finset α) (p : α → ℝ) (B : Finset β)
    (F : Finset α → β → ℝ) :
    avg A p (fun S => ∑ j ∈ B, F S j) = ∑ j ∈ B, avg A p (fun S => F S j) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem Valid.mono (h : Valid A p) (s : ∀ S ⊆ A, f S ≤ g S) : avg A p f ≤ avg A p g :=
  sum_le_sum fun _ m => mul_le_mul_of_nonneg_left (s _ (mem_powerset.mp m)) (h.nonneg _)

theorem Valid.diff (h : Valid A p) (s : ∀ S ⊆ A, |f S - g S| ≤ u) :
    |avg A p f - avg A p g| ≤ u := by
  rw [← avg_sub]
  exact abs_le.mpr ⟨(avg_const A p (-u)).symm.le.trans
    (h.mono (fun S m => (abs_le.mp (s S m)).1)),
    (h.mono (fun S m => (abs_le.mp (s S m)).2)).trans (avg_const A p u).le⟩
end
end AHC.Coin
