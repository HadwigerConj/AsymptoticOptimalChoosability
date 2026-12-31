import AsymptoticHadwiger.WindowScales

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

def Spaced := ∀ i j : Fin u.L, i < j → ((u.B i:ℝ)+u.H i) < u.ε*u.B j

theorem B_grow (j : Fin u.L) (h : i < j) :
    u.B i * u.R ≤ u.B j := by
  unfold B
  rw [mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right u.growth h)

theorem spaced_of_ratio {b : ℝ} (p : 0 < b) (eq : ∀ i, u.β i = b*u.r i)
    (large : 4 + 100/b < u.ε*u.R) : u.Spaced := by
  intro i j a
  have e := u.positive
  have bp := u.b_pos
  have ip := u.r_pos i
  have bi : 1 ≤ (u.B i:ℝ) := by exact_mod_cast u.B_pos i
  have h : u.r i/u.b = 100/b*u.B i := by
    have z := u.balance i
    rw [eq] at z
    field_simp
    linarith only [z]
  have upper : (u.H i:ℝ) < 3 + 100/b*u.B i := by
    unfold H
    push_cast
    rw [← h]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ u.r i/u.b by positivity)]
  have step : (u.B i:ℝ)*u.R ≤ u.B j := by exact_mod_cast u.B_grow i j a
  linarith only [upper,bi,mul_lt_mul_of_pos_right large (zero_lt_one.trans_le bi),
    mul_le_mul_of_nonneg_left step e.le]

/-- The factor βᵢ/rᵢ is independent of R. Choosing the ratio after
the other parameters separates every pair of tested intervals. -/
theorem spaced_exists {ξ : ℝ} (a : 0 < ξ) (b : ξ < 1/10^8) :
    ∃ p : Schedule, p.ξ = ξ ∧ p.Spaced := by
  let v : Schedule := ⟨ξ,1,a,b,by decide⟩
  let z := (1/10^10*ξ/100)/(10*v.J)/1000
  have w := v.width_pos
  have p : 0 < z := by unfold z; positivity
  obtain ⟨R,h⟩ := exists_nat_gt ((4+100/z)/v.ε)
  have e := v.positive
  have rp : (0:ℝ) < R := (show 0 < (4+100/z)/v.ε by positivity).trans h
  let u : Schedule := ⟨ξ,R,a,b,by exact_mod_cast rp⟩
  refine ⟨u,rfl,u.spaced_of_ratio p ?_ ?_⟩
  · intro j
    change ((1/10^10*ξ*u.r j/100)/(10*v.J)/1000) = z*u.r j
    unfold z
    ring
  exact (div_lt_iff₀' e).mp h

end
end AHC.Schedule
