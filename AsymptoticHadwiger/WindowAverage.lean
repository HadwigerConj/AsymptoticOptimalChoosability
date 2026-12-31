import AsymptoticHadwiger.WindowFactors

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

/-- The unnormalised stationary average of a function on states. -/
def mass (f : ℕ → ℝ) : ℝ :=
  2*f 0 + ∑ h, u.scaleProb h * ∑ j ∈ range (u.B h), f (j+1)

theorem mass_evolve (f : ℕ → ℝ) : u.mass (u.evolve f) = u.mass f := by
  have shift (n : ℕ) : (∑ j ∈ range n, f j) =
      (∑ j ∈ range n, f (j+1)) + f 0 - f n := by
    have z := sum_range_succ' f n
    rw [sum_range_succ] at z
    linarith only [z]
  unfold mass
  simp only [evolve,shift,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,u.scale_sum]
  ring

theorem factor_mass (n : ℕ) : u.mass (u.factor i n) = u.scaleProb i := by
  induction n with
  | zero =>
    simp [mass,factor]
    ring
  | succ n ih => rw [factor,mass_evolve,ih]

theorem conditional_sum (h : Fin u.L) (k : ℕ) :
    (∑ s ∈ range (u.B h), u.conditional i h (k+1+s)) =
      ∑ j ∈ range (u.B h), u.factor i k (j+1) := by
  rw [← sum_range_reflect (fun j => u.factor i k (j+1))]
  refine sum_congr rfl fun s m => ?_
  have a := mem_range.mp m
  unfold conditional
  rw [show k+1+s-1 = k+s by omega,← u.factor_add i k (u.B h-1-s+1) s,
    show u.B h-1-s+1+s = u.B h by omega]

/-- The window average follows by dropping the nonnegative
contribution of state zero from the stationary average. -/
theorem windows_average (k : ℕ) :
    (∑ h, u.φ h * ∑ s ∈ range (u.B h), u.conditional i h (k+1+s)) ≤ u.φ i := by
  have z := u.factor_mass i k
  have a := (u.factor_range i k 0).1
  unfold mass at z
  apply le_of_mul_le_mul_right _ u.mean_pos
  rw [sum_mul]
  have eq : ∀ h, u.φ h * (∑ s ∈ range (u.B h), u.conditional i h (k+1+s)) * u.mean =
      u.scaleProb h * ∑ j ∈ range (u.B h), u.factor i k (j+1) := by
    intro h
    rw [conditional_sum,scaleProb,mul_right_comm]
  simp only [eq]
  change _ ≤ u.scaleProb i
  linarith only [z,a]

end
end AHC.Schedule
