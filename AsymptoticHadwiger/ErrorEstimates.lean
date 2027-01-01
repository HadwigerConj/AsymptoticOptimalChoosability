import AsymptoticHadwiger.ErrorTower

/-! Uniform numerical comparisons in Section 17. In these estimates x = 1/s. -/
namespace AHC.Quantitative
open Real
noncomputable section

def nu (x : ℝ) := exp (-(x^300))
def lambda (x : ℝ) := tower 3 (x^300)
def loss (x t : ℝ) := exp (lambda x * (1+log (log t))^2)

variable {x t z : ℝ}

theorem tower_pow {n m a b : ℕ} (h : 1 ≤ x) (l : n ≤ m) (e : a ≤ b) :
    tower n (x^a) ≤ tower m (x^b) :=
  (tower_mono (pow_le_pow_right₀ h e) n).trans (height _ l)

theorem loglog_large (h : tower 6 (x^1000) ≤ t) :
    tower 4 (x^1000) ≤ log (log t) := tower_log (tower_log h)

theorem loglog_base (h : tower 6 (x^1000) ≤ t) (hx : 1 ≤ x) :
    x ≤ log (log t) :=
  (le_self_pow₀ hx (by decide : (1000:ℕ) ≠ 0)).trans
    ((bottom _ _).trans (loglog_large h))

theorem exp_four (hz : 1200 ≤ z) : 10 * z^4 ≤ exp z := by
  have h := pow_div_factorial_le_exp z (by linarith) 5
  norm_num [Nat.factorial] at h
  linarith only [h,mul_le_mul_of_nonneg_right hz (show 0 ≤ z^4 by positivity)]

/-- A comparison for the logarithms on the two sides of (17.3). -/
theorem compare_log (hx : 1200 ≤ x) (h : tower 6 (x^1000) ≤ t) :
    2 * log (lambda x) + 2 * lambda x * (1+log (log t))^2 ≤ nu x * log t := by
  let z := log (log t)
  have p : 1 ≤ x := by linarith
  have large : 1200 ≤ z := hx.trans (loglog_base h p)
  have one : 1 ≤ z := by linarith
  have pos : 0 < z := by linarith
  have a : lambda x ≤ z :=
    (tower_pow p (by decide : 3 ≤ 4) (by decide : 300 ≤ 1000)).trans (loglog_large h)
  have b : exp (x^300) ≤ z :=
    (tower_pow p (by decide : 1 ≤ 4) (by decide : 300 ≤ 1000)).trans (loglog_large h)
  have u : 0 < lambda x := exp_pos _
  have v : 0 < log t := (exp_pos _).trans_le (tower_log h)
  have first : 2 * log (lambda x) ≤ 2 * z^3 := by
    have c := le_self_pow₀ one (by decide : (3:ℕ) ≠ 0)
    exact mul_le_mul_of_nonneg_left (((log_le_self u.le).trans a).trans c) (by norm_num)
  have second : 2 * lambda x * (1+z)^2 ≤ 8 * z^3 := by
    calc
      _ ≤ 2*z*(z+z)^2 := by gcongr
      _ = _ := by ring
  have lhs : 2 * log (lambda x) + 2 * lambda x * (1+z)^2 ≤ 10*z^3 := by
    linarith only [first,second]
  unfold nu
  rw [exp_neg,inv_mul_eq_div]
  apply (le_div_iff₀ (exp_pos _)).mpr
  refine (mul_le_mul_of_nonneg_right lhs (exp_pos _).le).trans ?_
  calc
    _ ≤ 10*z^3 * z := by gcongr
    _ = 10*z^4 := by ring
    _ ≤ exp z := exp_four large
    _ = log t := exp_log v

/-- Equation (17.3), including the dependence of Q on t. -/
theorem universal_comparison (hx : 1200 ≤ x) (h : tower 6 (x^1000) ≤ t) :
    (lambda x)^2 * (loss x t)^2 ≤ t ^ nu x := by
  have tpos : 0 < t := (exp_pos _).trans_le h
  have p : 0 < lambda x := exp_pos _
  rw [rpow_def_of_pos tpos, mul_comm (log t)]
  unfold loss
  have a := Real.exp_le_exp.mpr (compare_log hx h)
  have twice (z : ℝ) : exp (2*z) = (exp z)^2 := by rw [two_mul,exp_add,sq]
  rw [mul_assoc 2 (lambda x), Real.exp_add, twice, twice, Real.exp_log p] at a
  exact a

/-- The final greedy step even with the O(t log t) degree bound used by Lean. -/
theorem greedy_log {C F : ℝ} (hx : 1200 ≤ x) (h : tower 6 (x^1000) ≤ t)
    (hc : 0 ≤ C) (hc' : C ≤ x) (hf : F ≤ exp (x^200)) :
    4 * C * F ≤ log t := by
  let z := log (log t)
  have p : 1 ≤ x := by linarith
  have xz : x ≤ z := loglog_base h p
  have large : 1200 ≤ z := hx.trans xz
  have one : 1 ≤ z := by linarith
  have fz : F ≤ z :=
    hf.trans ((tower_pow p (by decide : 1 ≤ 4) (by decide : 200 ≤ 1000)).trans (loglog_large h))
  have v : 0 < log t := (exp_pos _).trans_le (tower_log h)
  calc
    _ ≤ 4 * C * z := mul_le_mul_of_nonneg_left fz (by positivity)
    _ ≤ 4 * z * z := by
      gcongr
      exact hc'.trans xz
    _ = 4*z^2 := by ring
    _ ≤ 10*z^4 := by gcongr <;> norm_num
    _ ≤ exp z := exp_four large
    _ = log t := exp_log v

/-- Equation (17.4) with F the reciprocal of the last share. -/
theorem greedy_comparison {C F : ℝ} (hx : 1200 ≤ x) (h : tower 6 (x^1000) ≤ t)
    (hc : 0 ≤ C) (hc' : C ≤ x) (hf : F ≤ exp (x^200)) :
    C * F * (log t)^(-(3/2 : ℝ)) ≤ 1/4 := by
  have v : 1 ≤ log t := by
    have z : 1 ≤ log (log t) :=
      (show 1 ≤ x by linarith).trans (loglog_base h (by linarith))
    exact z.trans (log_le_self ((exp_pos _).trans_le (tower_log h)).le)
  have g := greedy_log hx h hc hc' hf
  have a := Real.rpow_le_rpow_of_exponent_le v (by norm_num : (1:ℝ) ≤ 3/2)
  rw [Real.rpow_one] at a
  rw [rpow_neg (zero_le_one.trans v), ← div_eq_mul_inv]
  apply (div_le_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le v) _)).mpr
  linarith only [g,a]

end
end AHC.Quantitative
