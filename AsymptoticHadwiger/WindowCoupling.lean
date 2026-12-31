import AsymptoticHadwiger.WindowAverage

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

variable {f : ℕ → ℝ} {c : ℝ}

def Spread (f : ℕ → ℝ) (c : ℝ) :=
  ∀ x ≤ u.maxB, ∀ y ≤ u.maxB, |f x-f y| ≤ c

theorem one_step (h : u.Spread f c) (b : y < u.maxB) :
    |u.evolve f 0 - u.evolve f (y+1)| ≤ (|f 0 - f y| + c)/2 := by
  have e : u.evolve f 0 - u.evolve f (y+1) =
      ((f 0 - f y) + ∑ j, u.scaleProb j * (f (u.B j) - f y))/2 := by
    simp only [evolve,mul_sub,sum_sub_distrib,← sum_mul,u.scale_sum]
    ring
  rw [e,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ j, u.scaleProb j * c)
  · apply sum_le_sum
    intro j _
    rw [abs_mul,abs_of_pos (u.scale_pos j)]
    exact mul_le_mul_of_nonneg_left (h _ (u.B_max j) y b.le) (u.scale_pos j).le
  rw [← sum_mul,u.scale_sum,one_mul]

theorem evolve_spread (h : u.Spread f c) : u.Spread (u.evolve f) c := by
  have step (y : ℕ) (b : y < u.maxB) :
      |u.evolve f 0 - u.evolve f (y+1)| ≤ c := by
    exact (u.one_step h b).trans (by linarith only [h 0 (Nat.zero_le _) y b.le])
  intro x a y b
  cases x <;> cases y
  · simpa using h 0 a 0 b
  · exact step _ b
  · rw [abs_sub_comm]; exact step _ a
  exact h _ (Nat.le_of_succ_le a) _ (Nat.le_of_succ_le b)

theorem later (h : u.Spread (u.factor i n) c) (m : ℕ) :
    u.Spread (u.factor i (n+m)) c := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ,factor]
    exact u.evolve_spread ih

/-- When both counters are at most k, k tails couple the two
chains. The recurrence gives the same contraction directly. -/
theorem couple (h : u.Spread (u.factor i n) c) (k : ℕ) (a : k ≤ u.maxB) :
    ∀ x ≤ k, ∀ y ≤ k, |u.factor i (n+k) x - u.factor i (n+k) y| ≤
      (1-(1/2:ℝ)^k)*c := by
  have nn := (abs_nonneg _).trans (h 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  induction k with
  | zero =>
    intro x s y t
    simp [Nat.eq_zero_of_le_zero s,Nat.eq_zero_of_le_zero t]
  | succ k ih =>
    have b := Nat.le_of_succ_le a
    have z := ih b
    have step (y : ℕ) (l : y ≤ k) :
        |u.factor i (n+(k+1)) 0 - u.factor i (n+(k+1)) (y+1)| ≤
          (1-(1/2:ℝ)^(k+1))*c := by
      rw [Nat.add_succ,factor]
      apply (u.one_step (u.later i h k) (l.trans_lt a)).trans
      rw [pow_succ]
      linarith only [z 0 (Nat.zero_le _) y l]
    have grow : (1-(1/2:ℝ)^k)*c ≤ (1-(1/2:ℝ)^(k+1))*c := by
      apply mul_le_mul_of_nonneg_right _ nn
      rw [pow_succ]
      linarith only [show 0 ≤ (1/2:ℝ)^k by positivity]
    intro x s y t
    cases x <;> cases y
    · simpa using (z 0 (Nat.zero_le _) 0 (Nat.zero_le _)).trans grow
    · exact step _ (Nat.le_of_succ_le_succ t)
    · rw [abs_sub_comm]; exact step _ (Nat.le_of_succ_le_succ s)
    rw [Nat.add_succ,factor_step,factor_step]
    exact (z _ (Nat.le_of_succ_le_succ s) _ (Nat.le_of_succ_le_succ t)).trans grow

end
end AHC.Schedule
