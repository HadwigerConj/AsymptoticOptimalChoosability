import AsymptoticHadwiger.WindowCoupling

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

variable {f : ℕ → ℝ} {c : ℝ}

theorem mass_mono {g : ℕ → ℝ} (h : ∀ j ≤ u.maxB, f j ≤ g j) : u.mass f ≤ u.mass g := by
  refine add_le_add (mul_le_mul_of_nonneg_left (h _ (Nat.zero_le _)) (by norm_num)) ?_
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (u.scale_pos j).le
  exact sum_le_sum fun s m => h _ (le_trans (mem_range.mp m) (u.B_max j))

theorem mass_const (c : ℝ) : u.mass (fun _ => c) = (u.mean+2)*c := by
  simp only [mass,sum_const,card_range,nsmul_eq_mul,← mul_assoc,← sum_mul,u.mean_eq]
  ring

theorem stationary_bound (h : u.Spread (u.factor i n) c) (a : x ≤ u.maxB) :
    |u.factor i n x - u.stationary i| ≤ c := by
  have l : u.mass (fun _ => u.factor i n x - c) ≤ u.mass (u.factor i n) :=
    u.mass_mono fun y b => by linarith only [(abs_le.mp (h x a y b)).2]
  have r : u.mass (u.factor i n) ≤ u.mass (fun _ => u.factor i n x + c) :=
    u.mass_mono fun y b => by linarith only [(abs_le.mp (h x a y b)).1]
  rw [mass_const,factor_mass] at l r
  have p := u.mean_pos
  have pos : 0 < u.mean+2 := by positivity
  have z : (u.mean+2)*u.stationary i = u.scaleProb i :=
    mul_div_cancel₀ _ pos.ne'
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith only [l,r,z]

theorem blocks (k : ℕ) :
    u.Spread (u.factor i (k*u.maxB)) ((1-(1/2:ℝ)^u.maxB)^k) := by
  induction k with
  | zero =>
    intro x _ y _
    rw [pow_zero]
    have a := u.factor_range i (0*u.maxB) x
    have b := u.factor_range i (0*u.maxB) y
    exact abs_le.mpr ⟨by linarith only [a.1,b.2],by linarith only [a.2,b.1]⟩
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ']
    exact u.couple i ih _ le_rfl

/-- A common mixing time for every scale and initial state. -/
theorem mixing (e : 0 < ε) :
    ∃ M : ℕ, u.maxB+10 < M ∧ ∀ i : Fin u.L, ∀ n ≥ M-1, ∀ x ≤ u.maxB,
      |u.factor i n x - u.stationary i| ≤ ε := by
  have less : 1-(1/2:ℝ)^u.maxB < 1 := sub_lt_self _ (by positivity)
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one e less
  refine ⟨k*u.maxB+u.maxB+11,by omega,?_⟩
  intro i n low x b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k*u.maxB ≤ n by omega)
  exact (u.stationary_bound i (u.later i (u.blocks i k) m) b).trans h.le

end
end AHC.Schedule
