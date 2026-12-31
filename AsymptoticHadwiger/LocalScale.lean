import AsymptoticHadwiger.LocalSparse

namespace AHC.Local
open Finset Coin
noncomputable section

open Real
variable {t n R : ℕ} {ε : ℝ}

theorem log_step (p : 0 < ε) (e : ε ≤ 1) : ε/4 ≤ log (1+ε/2) := by
  have h : 0 < 1+ε/2 := by positivity
  have b := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at b
  have l : (1+ε/2)⁻¹ ≤ 1-ε/4 := by
    rw [inv_eq_one_div,div_le_iff₀ h]
    nlinarith only [mul_nonneg p.le (sub_nonneg.mpr e),p]
  linarith only [b,l]

theorem length_choice (p : 0 < ε) (e : ε ≤ 1) (big : 100 ≤ (t:ℝ))
    (scale : 100 ≤ ε*t) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ 50/ε * log t ∧ n ≤ t^2 ∧
      (t:ℝ)^12 ≤ (1+ε/2)^n := by
  have ht : 1 < (t:ℝ) := by linarith only [big]
  have tp : 0 < (t:ℝ) := by linarith only [big]
  have l : 1/2 ≤ log t := by
    have b := log_le_sub_one_of_pos (inv_pos.mpr tp)
    rw [log_inv] at b
    have u : (t:ℝ)⁻¹ ≤ 1/2 := by
      rw [inv_eq_one_div,div_le_iff₀ tp]
      linarith only [big]
    linarith only [b,u]
  let n := ⌈48 * log t / ε⌉₊
  have ln := log_pos ht
  have upper : (n:ℝ) < 48 * log t / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have bound : (n:ℝ) ≤ 50/ε * log t := by
    rw [div_mul_eq_mul_div]
    refine upper.le.trans ?_
    rw [div_add_one p.ne',div_le_div_iff_of_pos_right p]
    linarith only [l,e]
  have coef : 50/ε ≤ (t:ℝ) := (div_le_iff₀ p).mpr (by linarith only [scale])
  have sq : (n:ℝ) ≤ (t:ℝ)^2 := by
    rw [sq]
    exact bound.trans (mul_le_mul coef (log_le_self tp.le) ln.le tp.le)
  refine ⟨n,Nat.ceil_pos.mpr (by positivity),bound,by exact_mod_cast sq,?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  have lower : 48*log t ≤ (n:ℝ)*ε := (div_le_iff₀ p).mp (Nat.le_ceil _)
  norm_num
  linarith only [lower,mul_le_mul_of_nonneg_left (log_step p e) (Nat.cast_nonneg (α := ℝ) n)]

theorem multiplicity_bound (big : 100 ≤ t) (h : R ≤ t) (l : n ≤ t^2) :
    multiplicity (t+1) (n*(2*R)) ≤ 1836*t^9 := by
  have u : 1 ≤ t^3 := one_le_pow₀ (by omega)
  have w : n*(2*R) ≤ 2*t^3 := by
    calc
      _ ≤ t^2*(2*t) := Nat.mul_le_mul l (Nat.mul_le_mul_left 2 h)
      _ = _ := by ring
  have a : t+1+1 ≤ 3*t := by omega
  have b : 4*(n*(2*R))+1 ≤ 9*t^3 := by omega
  have c : t+1 ≤ 2*t := by omega
  have d : 2*(4*(n*(2*R)))+1 ≤ 17*t^3 := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.mul_le_mul c
    (Nat.mul_le_mul c d))).trans (by ring_nf; exact le_rfl)

theorem cover_condition (p : 0 < ε) (big : 100 ≤ (t:ℝ))
    (scale : 100 ≤ ε*t) (h : R ≤ t) (l : n ≤ t^2) (z : (t:ℝ)^12 ≤ (1+ε/2)^n) :
    (multiplicity (t+1) (n*(2*R)) : ℝ) ≤ ε/2 * (1+ε/2)^n := by
  have a := multiplicity_bound (by exact_mod_cast big) h l
  have b : (1836:ℝ) ≤ ε/2 * (t:ℝ)^3 := by
    have u := mul_le_mul_of_nonneg_right scale (sq_nonneg (t:ℝ))
    nlinarith only [u,big,sq_nonneg ((t:ℝ)-100)]
  refine le_trans (by exact_mod_cast a : (multiplicity (t+1) (n*(2*R)) : ℝ) ≤ 1836*(t:ℝ)^9) ?_
  refine le_trans (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (t:ℝ)^9)) ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left z (by positivity)

end
end AHC.Local
