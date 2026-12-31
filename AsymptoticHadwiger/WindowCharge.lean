import AsymptoticHadwiger.WindowMixing

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

variable {M : ℕ} {ω : ℝ}

/-- A choice of scale and offset from a vertex's level. -/
abbrev Slot := Σ h : Fin u.L, Fin (u.B h)

def charge (M : ℕ) (ω : ℝ) (h : Fin u.L) (d : ℕ) :=
  if d ≤ M then u.conditional i h d else u.stationary i + ω

def Mixed (M : ℕ) (ω : ℝ) :=
  ∀ i : Fin u.L, ∀ n ≥ M-1, ∀ x ≤ u.maxB, |u.factor i n x - u.stationary i| ≤ ω

theorem charge_upper (o : 0 ≤ ω) (h : u.Mixed M ω) (j : Fin u.L) (n : ℕ) :
    u.charge i M ω j n ≤ u.conditional i j n + 2*ω := by
  unfold charge
  split
  · linarith
  · unfold conditional
    linarith only [(abs_le.mp (h i (n-1) (by omega) _ (u.B_max j))).1]

theorem slots (k : ℕ) :
    (∑ s : u.Slot, u.φ s.1 * u.conditional i s.1 (k+1+s.2.val)) ≤ u.φ i := by
  rw [Fintype.sum_sigma]
  simp only [← mul_sum]
  apply le_trans _ (u.windows_average i k)
  refine sum_le_sum fun h _ => le_of_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => u.conditional i h (k+1+j))]

/-- A vertex above the window chooses a scale and delay. The loss
from replacing distant activations by a constant is at most 2ω. -/
theorem expected_charge (o : 0 ≤ ω) (h : u.Mixed M ω) (k : ℕ)
    (μ : u.Slot → ℝ) (nn : ∀ s, 0 ≤ μ s) (total : ∑ s, μ s = 1)
    (limit : ∀ s, μ s ≤ (1+5*u.ε)*u.φ s.1) :
    (∑ s, μ s * u.charge i M ω s.1 (k+1+s.2.val)) ≤
      (1+5*u.ε)*u.φ i + 2*ω := by
  let g (s : u.Slot) := u.conditional i s.1 (k+1+s.2.val)
  have b (s : u.Slot) : μ s * u.charge i M ω s.1 (k+1+s.2.val) ≤
      (1+5*u.ε)*(u.φ s.1 * g s) + μ s * (2*ω) := by
    apply (mul_le_mul_of_nonneg_left (u.charge_upper i o h _ _) (nn s)).trans
    rw [mul_add,← mul_assoc (1+5*u.ε)]
    exact add_le_add (mul_le_mul_of_nonneg_right (limit s) (show 0 ≤ g s from (u.factor_range i _ _).1)) le_rfl
  apply (sum_le_sum fun s _ => b s).trans
  rw [sum_add_distrib,← sum_mul,total,one_mul,← mul_sum]
  have := u.positive
  exact add_le_add (mul_le_mul_of_nonneg_left (u.slots i k) (by positivity)) le_rfl

end
end AHC.Schedule
