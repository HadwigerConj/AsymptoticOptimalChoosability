import AsymptoticHadwiger.WindowPreparation

namespace AHC.Schedule
open Finset Coin Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n j : ℕ} {a B : ℝ}

/-- The fresh random choice at a chain, ignored while the chain is blocked. -/
abbrev Move := Option (Fin u.L)

def odds : u.Move → ℝ
  | none => 1/2
  | some h => u.scaleProb h/2

theorem odds_sum : ∑ h, u.odds h = 1 := by
  rw [Fintype.sum_option]
  simp only [odds,div_eq_mul_inv,← sum_mul,u.scale_sum]
  norm_num

def advance : ℕ → u.Move → ℕ
  | 0, none => 0
  | 0, some h => u.B h
  | j+1, _ => j

theorem advance_bound (b : j ≤ u.maxB) (m : u.Move) : u.advance j m ≤ u.maxB := by
  cases j with
  | succ j => rw [advance]; omega
  | zero =>
    cases m with
    | none => exact Nat.zero_le _
    | some h => exact u.B_max h

def fires (j : ℕ) (m : u.Move) := j = 0 ∧ m = some i

def after : ℕ → ℕ → u.Move → ℝ
  | 0, j, m => if u.fires i j m then 1 else 0
  | n+1, j, m => u.factor i n (u.advance j m)

theorem after_range (n j : ℕ) (m : u.Move) :
    0 ≤ u.after i n j m ∧ u.after i n j m ≤ 1 := by
  cases n with
  | zero => rw [after]; split <;> simp
  | succ n => exact u.factor_range i n _

theorem fair (n j : ℕ) : ∑ h, u.odds h*u.after i n j h = u.factor i n j := by
  cases n with
  | zero =>
    by_cases e : j = 0
    · simp [after,fires,e,factor,odds]
    simp [after,fires,e,factor]
  | succ n =>
    cases j with
    | succ j => simp only [after,advance,← sum_mul,u.odds_sum,one_mul,factor_step]
    | zero =>
      rw [Fintype.sum_option]
      simp only [odds,after,advance,div_mul_eq_mul_div,factor,evolve]
      simp only [div_eq_mul_inv,← sum_mul]
      ring

end
end AHC.Schedule
