import AsymptoticHadwiger.ErrorWeights
import AsymptoticHadwiger.WeightRates

/-! Finite bounds for the choices of ends, prescriptions and path records. -/
namespace AHC.Quantitative
open Real State State.Sample
noncomputable section
variable {x : ℝ}

theorem patterns {n : ℕ} (hx : 1200 ≤ x) (m : (n:ℝ) ≤ 200*x^2) :
    (3:ℝ)^n*2 ≤ exp (x^50) := by
  have p : 1 ≤ x := by linarith
  have b : 602*x^2 ≤ x^50 := by
    calc
      _ ≤ x*x^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = x^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ p (by decide)
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul (by positivity) (by norm_num),log_pow,log_exp]
  linarith only [mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 3))
    (Nat.cast_nonneg (α := ℝ) n),log_le_self (by norm_num : (0:ℝ) ≤ 2),
    m,b,one_le_pow₀ (n:=2) p]

theorem binary {n : ℕ} (hx : 1200 ≤ x) (m : (n:ℝ) ≤ 200*x^2) :
    (2:ℝ)^n ≤ exp (x^50) := by
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) n).trans
    ((le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans (patterns hx m))

theorem path_size (hx : 1200 ≤ x) : (⌈6/(1/x)⌉₊:ℝ) ≤ 7*x := by
  have p : 0 < x := by linarith
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6/(1/x))).le.trans ?_
  rw [div_div_eq_mul_div,div_one]
  linarith

theorem shape_count (hx : 1200 ≤ x) :
    let k := ⌈6/(1/x)⌉₊
    ((k:ℝ)+1)*Shapes.factor k ≤ exp (x^50) := by
  intro k
  have small : (k:ℝ) ≤ 7*x := path_size hx
  have b : (k:ℝ)+1 ≤ 2^k := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have a : (↑(k+(k+(k*k+k*k))):ℝ) ≤ 200*x^2 := by
    push_cast
    nlinarith only [small,pow_le_pow_left₀ (Nat.cast_nonneg _) small 2,
      show x ≤ x^2 by nlinarith, sq_nonneg x]
  refine (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)).trans ?_
  simpa only [Shapes.factor,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] using binary hx a

theorem lists_size (hx : 1200 ≤ x) {c : ℝ} (lo : 0 ≤ c) (hi : c ≤ 19) :
    (⌈c/(1/x)^2⌉₊:ℝ) ≤ 20*x^2 := by
  have p : 1 ≤ x := by linarith
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ c/(1/x)^2)).le.trans ?_
  rw [one_div_pow,div_div_eq_mul_div,div_one]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg x),one_le_pow₀ (n:=2) p]

theorem ends_size (hx : 1200 ≤ x) :
    (⌈(1+(1+1/x))/((1+1/x)-1)⌉₊:ℝ) ≤ 7*x := by
  have p : 0 < x := by linarith
  rw [add_sub_cancel_left]
  apply le_trans _ (path_size hx)
  exact Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right
    (by linarith [one_div_le_one_div_of_le (by norm_num) hx]) (by positivity)))

end
end AHC.Quantitative
