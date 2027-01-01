import AsymptoticHadwiger.ErrorEstimates

/-! The parameter choice (17.2), with x = 1/s. -/
namespace AHC.Quantitative
open Real Finset
noncomputable section

def denominator (x : ℝ) := ⌈10^12 * x^2⌉₊
def xi (x : ℝ) := 1 / (denominator x : ℝ)
def kappa (x : ℝ) := xi x / 1000
def coeff (x : ℝ) := 2 + 1/x + xi x/100
def alpha (x : ℝ) := (1/x)^2/100

variable {x : ℝ}

theorem denominator_bounds (hx : 1200 ≤ x) :
    10^12*x^2 ≤ (denominator x : ℝ) ∧ (denominator x : ℝ) ≤ 2*10^12*x^2 := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have p : 1 ≤ x^2 := one_le_pow₀ (by linarith)
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^12*x^2)).le.trans (by linarith only [p])

theorem xi_pos (hx : 1200 ≤ x) : 0 < xi x := by
  have p : 0 < x := by linarith
  exact one_div_pos.mpr (lt_of_lt_of_le (by positivity) (denominator_bounds hx).1)

theorem xi_times (hx : 1200 ≤ x) : xi x * (denominator x : ℝ) = 1 :=
  one_div_mul_cancel (ne_of_gt (one_div_pos.mp (xi_pos hx)))

theorem xi_upper (hx : 1200 ≤ x) : xi x ≤ 1/(10^12*x^2) := by
  have p : 0 < x := by linarith
  exact one_div_le_one_div_of_le (by positivity) (denominator_bounds hx).1

theorem xi_small (hx : 1200 ≤ x) : xi x < 1/10^8 := by
  refine (xi_upper hx).trans_lt (one_div_lt_one_div_of_lt (by norm_num) ?_)
  linarith only [one_le_pow₀ (show 1 ≤ x by linarith) (n:=2)]

theorem xi_alpha (hx : 1200 ≤ x) : xi x/10^10 < alpha x := by
  have p : 0 < x := by linarith
  refine (div_le_div_of_nonneg_right (xi_upper hx) (by norm_num : (0:ℝ) ≤ 10^10)).trans_lt ?_
  unfold alpha
  field_simp
  norm_num

theorem slack (hx : 1200 ≤ x) : 1001 * xi x ≤ 1/x := by
  have p : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left (xi_upper hx) (by norm_num : (0:ℝ) ≤ 1001)).trans ?_
  field_simp
  linarith

theorem kappa_range (hx : 1200 ≤ x) : (1/x)^10 ≤ kappa x ∧ kappa x ≤ 1/x := by
  have p : 0 < x := by linarith
  constructor
  · have a : (2000000000000000:ℝ) ≤ x^8 :=
      le_trans (by norm_num : (2000000000000000:ℝ) ≤ (1200:ℝ)^8)
        (pow_le_pow_left₀ (by norm_num) hx 8)
    have m : 1000*(denominator x:ℝ) ≤ x^10 := by
      rw [show x^10 = x^8*x^2 by ring]
      linarith only [(denominator_bounds hx).2, mul_le_mul_of_nonneg_right a (sq_nonneg x)]
    have dp : 0 < (denominator x:ℝ) := one_div_pos.mp (xi_pos hx)
    unfold kappa xi
    rw [one_div_pow]
    field_simp
    linarith only [m]
  · unfold kappa
    linarith only [slack hx,xi_pos hx]

theorem coeff_range (hx : 1200 ≤ x) : 2 ≤ coeff x ∧ coeff x ≤ 11/5 := by
  have p : 0 < x := by linarith
  have l : 1/x ≤ 1/1200 := one_div_le_one_div_of_le (by norm_num) hx
  unfold coeff
  constructor <;> linarith only [one_div_pos.mpr p,xi_pos hx,xi_small hx,l]

theorem coeff_slack (hx : 1200 ≤ x) : coeff x + 1000*xi x ≤ 2 + 2/x := by
  unfold coeff
  rw [show (2:ℝ)/x = 2*(1/x) by ring]
  linarith only [slack hx,xi_pos hx]

/-- Passing from a finite weighted cover to the inequality used for a cell. -/
theorem weighted_input (hx : 1200 ≤ x) {t : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {E : Multiset (Finset V)} {w : V → ℝ}
    {μ : Finset V → ℝ} (cover : Cover G A E (2+1/x) μ)
    (mass : (∑ I, μ I) ≤ (1+kappa x)*t) (hw : Dual G E w) :
    objective A 2 w ≤ coeff x * t := by
  have p : 0 < x := by linarith
  have l : 1/x ≤ 1/1200 := one_div_le_one_div_of_le (by norm_num) hx
  calc
    _ ≤ objective A (2+1/x) w := objective_mono (by linarith [one_div_pos.mpr p]) hw
    _ ≤ (2+1/x) * ∑ I, μ I := cover.dual_bound (by positivity) hw
    _ ≤ (2+1/x) * ((1+kappa x)*t) := mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ coeff x * t := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold coeff kappa
      linarith only [xi_pos hx, mul_le_mul_of_nonneg_right l (xi_pos hx).le]

end
end AHC.Quantitative
