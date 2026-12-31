import AsymptoticHadwiger.JointHazard
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α β : Type} {A : Finset α} {k : α → ℝ} {U : α → Finset ℕ} {V : Finset ℕ}
  {F : Finset β} {W : β → Finset ℕ} {b : β → ℝ} {τ d l q : ℝ} {r : ℕ}

/-- The sets are the portions of the edges outside a fixed test set. -/
structure Family (F : Finset β) (W : β → Finset ℕ) (b : β → ℝ)
    (V : Finset ℕ) (r : ℕ) (l q : ℝ) : Prop where
  nn : ∀ i ∈ F, 0 ≤ b i
  sub : ∀ i ∈ F, W i ⊆ V
  rank : ∀ i ∈ F, (W i).card ≤ r
  mass : ∑ i ∈ F, b i ≤ l
  localMass : ∀ v : ℕ, hazard F b (fun i => v ∈ W i) ≤ q

def adjusted (W : β → Finset ℕ) (b : β → ℝ) (τ : ℝ) (i : β) :=
  b i * exp ((W i).card * τ)

def survivors (F : Finset β) (W : β → Finset ℕ) (b : β → ℝ)
    (τ : ℝ) (U : α → Finset ℕ) (S : Finset α) :=
  ∑ i ∈ F, adjusted W b τ i * flag (avoid (hit U (W i)) S)

def influence (F : Finset β) (W : β → Finset ℕ) (b : β → ℝ)
    (τ : ℝ) (U : α → Finset ℕ) (j : α) :=
  hazard F (adjusted W b τ) (fun i => hit U (W i) j)

theorem Family.adjusted_nn (f : Family F W b V r l q) (τ : ℝ) :
    ∀ i ∈ F, 0 ≤ adjusted W b τ i :=
  fun i hi => mul_nonneg (f.nn i hi) (exp_pos _).le

theorem Family.adjusted_le (f : Family F W b V r l q) (nt : 0 ≤ τ) :
    ∀ i ∈ F, adjusted W b τ i ≤ b i * exp (r * τ) := by
  intro i hi
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (f.rank i hi)) nt)) (f.nn i hi)

theorem Family.mean [DecidableEq α] (f : Family F W b V r l q)
    (h : Rates A k U V τ d) (nd : 0 ≤ d) :
    avg A (select k) (survivors F W b τ U) ≤ l * exp ((r:ℝ)^2 * d) := by
  unfold survivors
  rw [avg_sum A (select k) F (fun S i => adjusted W b τ i * flag (avoid (hit U (W i)) S))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f.mass (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [avg_mul, ← prob,avoid_prob,adjusted,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (f.nn i hi)
  rw [exp_le_exp]
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le (α := ℝ) |>.mpr (f.rank i hi)) 2) nd
  linarith only [h.lower nd (f.sub i hi),z]

theorem Family.changes [DecidableEq α] (f : Family F W b V r l q) (A : Finset α) :
    Changes A (influence F W b τ U) (survivors F W b τ U) := by
  intro j _ S _
  unfold survivors influence hazard
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have nn := f.adjusted_nn τ i hi
  have ins : avoid (hit U (W i)) (insert j S) ↔
      ¬ hit U (W i) j ∧ avoid (hit U (W i)) S := by simp [avoid]
  rw [ins]
  by_cases a : hit U (W i) j <;> by_cases c : avoid (hit U (W i)) S <;>
    simp [flag,a,c,abs_of_nonneg nn,nn]
end
end AHC.Coin
