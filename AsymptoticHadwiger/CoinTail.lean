import AsymptoticHadwiger.CoinBound
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α : Type} [DecidableEq α] {A : Finset α} {p c : α → ℝ} {i : α}
  {f g : Finset α → ℝ} {u : ℝ}


open scoped Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_false {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag,h]
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def prob (A : Finset α) (p : α → ℝ) (E : Finset α → Prop) :=
  avg A p (fun S => flag (E S))

theorem Valid.union_bound {β : Type} (h : Valid A p) (B : Finset β)
    (E : β → Finset α → Prop) :
    prob A p (fun S => ∃ j ∈ B, E j S) ≤ ∑ j ∈ B, prob A p (E j) := by
  unfold prob
  rw [← avg_sum A p B (fun S j => flag (E j S))]
  apply h.mono
  intro S _
  by_cases b : ∃ j ∈ B, E j S
  · rw [flag_true b]
    obtain ⟨j,hj,v⟩ := b
    exact (flag_true v).symm.le.trans (single_le_sum (f := fun j => flag (E j S))
      (fun _ _ => flag_nn _) hj)
  rw [flag_false b]
  exact sum_nonneg fun _ _ => flag_nn _

theorem Valid.except (h : Valid A p) (E D : Finset α → Prop) :
    prob A p E - prob A p D ≤ prob A p (fun S => E S ∧ ¬D S) := by
  unfold prob
  rw [← avg_sub]
  apply h.mono
  intro S _
  by_cases a : E S <;> by_cases b : D S <;> norm_num [flag,a,b]

theorem tail (h : Valid A p) (d : Changes A c f) (nu : 0 ≤ u)
    (small : ∀ i ∈ A, u*c i ≤ 1) {a b : ℝ} (mean : avg A p f + a ≤ b) :
    prob A p (fun S => b < f S) ≤ exp ((∑ i ∈ A, p i * (u*c i)^2) - u*a) := by
  have pt : prob A p (fun S => b < f S) ≤
      avg A p (fun S => exp (-(u*b)) * exp (u*f S)) := by
    apply h.mono
    intro S _
    by_cases s : b < f S
    · rw [flag_true s, ← exp_add, one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left s.le nu]
    rw [flag_false s]
    positivity
  rw [avg_mul] at pt
  refine pt.trans ((mul_le_mul_of_nonneg_left (mgf h d nu small) (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left mean nu]

theorem tail_bound (h : Valid A p) (d : Changes A c f) (nu : 0 ≤ u)
    {a b B W : ℝ} (bpos : 0 ≤ B) (bound : ∀ i ∈ A, c i ≤ B) (small : u*B ≤ 1)
    (cost : ∑ i ∈ A, p i * c i ≤ W) (mean : avg A p f + a ≤ b) :
    prob A p (fun S => b < f S) ≤ exp (u^2 * B * W - u*a) := by
  have s := fun i (hi : i ∈ A) =>
    (mul_le_mul_of_nonneg_left (bound i hi) nu).trans small
  refine (tail h d nu s mean).trans (exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (mul_nonneg (sq_nonneg u) bpos))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have nn := (abs_nonneg _).trans (d i hi ∅ (empty_subset _))
  have l := mul_le_mul_of_nonneg_left (bound i hi)
    (mul_nonneg (sq_nonneg u) (mul_nonneg (h i hi).1 nn))
  linarith only [l]
end
end AHC.Coin
