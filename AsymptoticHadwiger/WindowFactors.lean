import AsymptoticHadwiger.WindowScales

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

/-- Expected future value after one transition. State j counts
the number of steps during which activation is blocked. -/
def evolve (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => (f 0 + ∑ h, u.scaleProb h * f (u.B h))/2
  | j+1 => f j

/-- Probability of activation at scale i after n intervening steps. -/
def factor : ℕ → ℕ → ℝ
  | 0 => fun j => if j = 0 then u.scaleProb i / 2 else 0
  | n+1 => u.evolve (factor n)

theorem factor_step (n j : ℕ) : u.factor i (n+1) (j+1) = u.factor i n j := by
  rw [factor,evolve]

theorem factor_add (n j k : ℕ) : u.factor i (n+k) (j+k) = u.factor i n j := by
  induction k with
  | zero => rfl
  | succ k ih => exact (u.factor_step i _ _).trans ih

theorem blocked (h : n < j) : u.factor i n j = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [add_comm n k]
  simpa only [zero_add] using (u.factor_add i 0 k n).trans
    (by simp only [factor,if_neg (show k ≠ 0 by omega)])

theorem factor_range (n j : ℕ) : 0 ≤ u.factor i n j ∧ u.factor i n j ≤ 1 := by
  induction n generalizing j with
  | zero =>
    simp only [factor]
    split
    · constructor <;> linarith only [u.scale_pos i,u.scale_le i]
    exact ⟨le_rfl,zero_le_one⟩
  | succ n ih =>
    cases j with
    | succ j => rw [factor_step]; exact ih j
    | zero =>
      rw [factor,evolve]
      have lo : 0 ≤ ∑ h, u.scaleProb h * u.factor i n (u.B h) :=
        sum_nonneg fun h _ => mul_nonneg (u.scale_pos h).le (ih _).1
      have hi : ∑ h, u.scaleProb h * u.factor i n (u.B h) ≤ 1 := by
        apply le_trans _ u.scale_sum.le
        exact sum_le_sum fun h _ => mul_le_of_le_one_right (u.scale_pos h).le (ih _).2
      constructor <;> linarith only [lo,hi,(ih 0).1,(ih 0).2]

def conditional (h : Fin u.L) (d : ℕ) := u.factor i (d-1) (u.B h)

theorem no_repeat (h : Fin u.L) (a : n ≤ u.B h) : u.conditional i h n = 0 := by
  have := u.B_pos h
  exact u.blocked i (by omega)

end
end AHC.Schedule
