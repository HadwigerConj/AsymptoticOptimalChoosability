import AsymptoticHadwiger.CoinMissed

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
variable [DecidableEq V] {U W : Finset V} {w r : V → ℝ} {θ : ℝ}

variable [Fintype V] {D : Finset β} {Y : β → Finset α → Finset V}
  {scope : β → Finset α} {rate : β → V → ℝ} {a b : ℝ}

theorem missed_tail (v : Valid I p) (z : 0 ≤ θ)
    (sub : ∀ i ∈ D, scope i ⊆ I) (reads : ∀ i ∈ D, Reads I (scope i) (Y i))
    (dis : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (scope i) (scope j))
    (nn : ∀ i ∈ D, ∀ x ∈ U, 0 ≤ rate i x)
    (saving : ∀ i ∈ D, Saving I p (Y i) U θ (rate i))
    (m : ∀ x ∈ U, 0 ≤ w x ∧ w x ≤ 2)
    (bound : ∀ x ∈ U, exp (-(∑ i ∈ D, rate i x)) ≤ a) :
    prob I p (fun S => a*(∑ x ∈ U, w x) + b < ∑ x ∈ missed U Y D S, w x) ≤
      exp (-(θ*b)) := by
  let c := a*(∑ x ∈ U, w x)
  have h : (∑ x ∈ U, w x*exp (-(∑ i ∈ D, rate i x))) ≤ c := by
    unfold c
    rw [mul_sum]
    apply sum_le_sum
    intro x l
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (bound x l) (m x l).1
  have mgf := (missed_moment v z sub reads dis nn saving m).trans
    (exp_monotone (mul_le_mul_of_nonneg_left h z))
  let f (S : Finset α) := ∑ x ∈ missed U Y D S, w x
  have first : prob I p (fun S => c+b < f S) ≤
      avg I p (fun S => exp (-(θ*(c+b))) * exp (θ*f S)) := by
    apply v.mono
    intro S _
    by_cases e : c+b < f S
    · rw [flag_true e,← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left e.le z]
    rw [flag_false e]
    positivity
  rw [avg_mul] at first
  apply first.trans
  apply (mul_le_mul_of_nonneg_left mgf (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

end
end AHC.Coin
