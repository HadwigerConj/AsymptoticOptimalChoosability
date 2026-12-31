import AsymptoticHadwiger.BadTest
namespace AHC.Matching
open Finset State Real Coin
noncomputable section
variable {c τ l b x v : ℝ} {n r m : ℕ}

def gain (c τ : ℝ) (n : ℕ) := c * (1 - exp (-(n*τ)))

theorem gain_nn (nc : 0 ≤ c) (nt : 0 ≤ τ) (n : ℕ) : 0 ≤ gain c τ n :=
  mul_nonneg nc (sub_nonneg.mpr (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) nt))))

theorem gain_le (nc : 0 ≤ c) (τ : ℝ) (n : ℕ) : gain c τ n ≤ c :=
  mul_le_of_le_one_right nc (sub_le_self _ (exp_pos _).le)

theorem gain_succ (nc : 0 ≤ c) (τ : ℝ) (n : ℕ) :
    gain c τ (n+1) ≤ c * τ + gain c τ n * exp (-τ) := by
  unfold gain
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,neg_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-τ)) nc]

theorem fee (nc : 0 ≤ c) (nt : 0 ≤ τ) (pl : 0 < l) (limit : c * l * exp (2*x) ≤ 1) :
    c * τ + c * (x * τ) ≤ τ/l * exp (-x) := by
  have step : c * exp x ≤ 1/l * exp (-x) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),le_div_iff₀ pl]
    rw [two_mul,exp_add] at limit
    linarith only [limit]
  have g := mul_le_mul_of_nonneg_right step nt
  rw [mul_right_comm (1/l),one_div,inv_mul_eq_div] at g
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp x) (mul_nonneg nc nt),g]

theorem step_gain (nc : 0 ≤ c) (nt : 0 ≤ τ) (pl : 0 < l) (nv : 0 ≤ v)
    (limit : c * l * exp (2*x) ≤ 1) (nb : 0 ≤ b)
    (loss : exp x * b ≤ x * τ) (pos : 1 ≤ m) (bound : m*τ ≤ x) (n : ℕ) :
    gain c τ (n+1) * v ≤ τ/l * v * exp (-x) +
      gain c τ n * (v * exp (((m-1:ℕ):ℝ)*τ)) * (exp (-(m*τ)) - b) := by
  have eq : exp (((m-1:ℕ):ℝ)*τ) * exp (-(m*τ)) = exp (-τ) := by
    rw [← exp_add,Nat.cast_sub pos,Nat.cast_one]
    congr 1
    ring
  have r : exp (((m-1:ℕ):ℝ)*τ) ≤ exp x := exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) nt).trans bound)
  have err := (mul_le_mul_of_nonneg_right r nb).trans loss
  have a := mul_le_mul (gain_le nc τ n) err (mul_nonneg (exp_pos _).le nb) nc
  have step : gain c τ (n+1) ≤ τ/l * exp (-x) +
      gain c τ n * exp (((m-1:ℕ):ℝ)*τ) * (exp (-(m*τ)) - b) := by
    rw [mul_sub,mul_assoc _ _ (exp _),eq]
    linarith only [a,gain_succ nc τ n,fee nc nt pl limit]
  linarith only [mul_le_mul_of_nonneg_right step nv]
end
end AHC.Matching
