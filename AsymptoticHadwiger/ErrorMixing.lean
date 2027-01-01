import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.WindowInput

/-! A finite mixing time valid at every scale. -/
namespace AHC.Quantitative
open Real Schedule
noncomputable section
variable (u : Schedule)

def omega := u.τ*(1/((u.L:ℝ)*u.maxB))/10^5
def blocks := ⌈(2:ℝ)^(u.maxB+1)*log (4/omega u)⌉₊
def mixingTime := 2*(u.maxB+1)*blocks u + u.maxB + 10

theorem omega_pos : 0 < omega u := by
  have := u.pos
  have := u.length_pos
  have := u.maxB_pos
  unfold omega Schedule.τ
  positivity

theorem omega_close (i : Fin u.L) : omega u < u.τ*u.φ i/10^4 := by
  have x := u.pos
  have y := u.length_pos
  have b := u.B_pos i
  have z : 0 < u.τ := by unfold Schedule.τ; positivity
  have a : 1/((u.L:ℝ)*u.maxB) ≤ u.φ i :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u.B_max i)) (Nat.cast_nonneg _))
  unfold omega
  linarith only [mul_le_mul_of_nonneg_left a z.le,mul_pos z (u.φ_pos i)]

theorem omega_small : omega u ≤ 1 := by
  have p : u.τ ≤ 1 := pow_le_one₀ u.pos.le (by linarith only [u.small])
  linarith only [omega_close u u.first,mul_le_mul p (u.φ_le u.first) (u.φ_pos u.first).le
    zero_le_one]

theorem blocks_pos : 0 < blocks u := by
  have o := omega_pos u
  have l := Real.log_pos (show 1 < 4/omega u from
    (lt_div_iff₀ o).mpr (by linarith only [omega_small u]))
  exact Nat.ceil_pos.mpr (by positivity)

theorem geometric : (1-(1/2:ℝ)^u.maxB)^blocks u ≤ omega u := by
  have o := omega_pos u
  have l := Real.log_pos (show 1 < 4/omega u from
    (lt_div_iff₀ o).mpr (by linarith only [omega_small u]))
  have b : 2^u.maxB*log (4/omega u) ≤ (blocks u:ℝ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_succ _)) l.le).trans (Nat.le_ceil _)
  have m : log (4/omega u) ≤ (blocks u:ℝ)*(1/2:ℝ)^u.maxB := by
    rw [one_div_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact b
  calc
    _ ≤ (exp (-((1/2:ℝ)^u.maxB)))^blocks u :=
      pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        (by linarith only [add_one_le_exp (-((1/2:ℝ)^u.maxB))]) _
    _ ≤ exp (-log (4/omega u)) := by
      rw [← exp_nat_mul,mul_neg]
      exact exp_le_exp.mpr (neg_le_neg m)
    _ ≤ omega u := by
      rw [exp_neg,exp_log (by positivity),inv_div]
      exact div_le_self o.le (by norm_num)

def timing : u.Timing where
  ω := omega u
  M := mixingTime u
  pos := omega_pos u
  tiny := omega_small u
  close := omega_close u
  long := by
    have h : 0 < 2*(u.maxB+1)*blocks u := mul_pos (by positivity) (blocks_pos u)
    unfold mixingTime
    omega
  mix := by
    intro i n low x b
    have small : blocks u*u.maxB ≤ 2*(u.maxB+1)*blocks u := by
      rw [mul_comm (blocks u)]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold mixingTime at low
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show blocks u*u.maxB ≤ n by omega)
    exact (u.stationary_bound i (u.later i (u.blocks i (blocks u)) m) b).trans (geometric u)

end
end AHC.Quantitative
