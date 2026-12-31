import AsymptoticHadwiger.CoinChernoff

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

open Real
variable {A : Finset β} {scope : β → Finset α} {F : β → Finset α → ℝ}
  {u B W a b : ℝ}

/-- Exponential moment of a single bounded nonnegative variable. -/
theorem moment (v : Valid I p) (h : ∀ S ⊆ I, 0 ≤ f S ∧ f S ≤ B)
    (k : |u| * B ≤ 1) :
    avg I p (fun S => exp (u*f S)) ≤ exp ((u+u^2*B)*avg I p f) := by
  have e : avg I p (fun S => exp (u*f S)) ≤
      avg I p (fun S => 1+(u+u^2*B)*f S) := by
    apply v.mono
    intro S s
    obtain ⟨nn,hi⟩ := h S s
    have l : |u*f S| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg nn]
      exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans k
    apply (quadratic l).trans
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi nn) (sq_nonneg u)]
  apply e.trans
  rw [avg_add,avg_const,avg_mul,add_comm]
  exact add_one_le_exp _

/-- The individual summands may each use many independent coins.
Disjointness is needed only between the summands in this sum. -/
structure Separate (I : Finset α) (A : Finset β) (scope : β → Finset α)
    (F : β → Finset α → ℝ) (B : ℝ) : Prop where
  sub : ∀ x ∈ A, scope x ⊆ I
  reads : ∀ x ∈ A, Reads I (scope x) (F x)
  apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (scope x) (scope y)
  bound : ∀ x ∈ A, ∀ S ⊆ I, 0 ≤ F x S ∧ F x S ≤ B

theorem Separate.mgf (s : Separate I A scope F B) (v : Valid I p) (k : |u| * B ≤ 1) :
    avg I p (fun S => exp (u * ∑ x ∈ A, F x S)) ≤
      exp ((u+u^2*B)*(∑ x ∈ A, avg I p (F x))) := by
  have r (x : β) (m : x ∈ A) : Reads I (scope x) (fun S => u * F x S) :=
    (s.reads x m).comp (fun z => u*z)
  simp only [mul_sum]
  rw [exp_sum p s.sub r s.apart,Real.exp_sum]
  apply prod_le_prod _ (fun x m => moment v (s.bound x m) k)
  exact fun _ _ => (avg_const _ _ 0).symm.le.trans (v.mono fun _ _ => (exp_pos _).le)

theorem Separate.deviation (s : Separate I A scope F B) (v : Valid I p)
    (k : |u| * B ≤ 1) (hit : ∀ S ⊆ I, E S → b ≤ u * (∑ x ∈ A, F x S)) :
    prob I p E ≤ exp ((u+u^2*B)*(∑ x ∈ A, avg I p (F x))-b) := by
  have a : prob I p E ≤ avg I p (fun S => exp (-b)*exp (u * ∑ x ∈ A, F x S)) := by
    apply v.mono
    intro S m
    by_cases h : E S
    · rw [flag_true h,← exp_add,one_le_exp_iff]
      linarith only [hit S m h]
    rw [flag_false h]
    positivity
  rw [avg_mul] at a
  apply a.trans
  apply (mul_le_mul_of_nonneg_left (s.mgf v k) (exp_pos _).le).trans
  rw [← exp_add,sub_eq_add_neg,add_comm]

end
end AHC.Coin
