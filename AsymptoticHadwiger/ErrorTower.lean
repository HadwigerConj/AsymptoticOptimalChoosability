import AsymptoticHadwiger.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The change of variables between (17.5) and (17.6). We write x = 1/s,
so that the bottom exponent of the tower is a natural power. -/
namespace AHC.Quantitative
noncomputable section
open Filter Real Function

def tower (n : ℕ) (y : ℝ) := exp^[n] y

theorem tower_step (n : ℕ) (y : ℝ) : tower (n+1) y = exp (tower n y) :=
  iterate_succ_apply' exp n y

theorem tower_mono {y z : ℝ} (h : y ≤ z) (n : ℕ) : tower n y ≤ tower n z :=
  exp_monotone.iterate n h

theorem height (y : ℝ) : Monotone fun n => tower n y := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tower_step]
  linarith only [add_one_le_exp (tower n y)]

theorem bottom (n : ℕ) (y : ℝ) : y ≤ tower n y :=
  (height y) (Nat.zero_le n)

theorem tower_log {t y : ℝ} {n : ℕ} (h : tower (n+1) y ≤ t) :
    tower n y ≤ log t := by
  rw [tower_step] at h
  simpa only [log_exp] using log_le_log (exp_pos _) h

theorem invert (n : ℕ) (y : ℝ) : log^[n] (tower n y) = y :=
  (show LeftInverse log exp from log_exp).iterate n y

/-- The finite bound with the threshold in (17.5), written with x = 1/s. -/
def FiniteBound (x : ℝ) (t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), HadAtMost G t →
    (listChromatic G : ℝ) ≤ (2 + 2/x)*t

def precision (t : ℕ) := (log^[6] (t : ℝ))^((1 : ℝ)/1000)

theorem precision_large : Tendsto precision atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp
    ((tendsto_log_atTop.iterate 6).comp tendsto_natCast_atTop_atTop)

theorem tower_inversion : ∀ᶠ t : ℕ in atTop, tower 6 ((precision t)^1000) = t := by
  have h : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (tower 6 1)] with t ht
  have inv : ∀ (n : ℕ) (z : ℝ), tower n 1 ≤ z →
      1 ≤ log^[n] z ∧ tower n (log^[n] z) = z := by
    intro n
    induction n with
    | zero => exact fun z e => ⟨e,rfl⟩
    | succ n ih =>
      intro z e
      obtain ⟨a,b⟩ := ih (log z) (tower_log e)
      rw [iterate_succ_apply, tower_step, b, exp_log ((zero_lt_one.trans_le
        (bottom (n+1) 1)).trans_le e)]
      exact ⟨a,rfl⟩
  obtain ⟨p,u⟩ := inv 6 t ht
  unfold precision
  rw [← Real.rpow_mul_natCast (zero_le_one.trans p), show (1:ℝ)/1000 * ↑(1000:ℕ) = 1 by norm_num,
      Real.rpow_one]
  exact u

theorem explicit_of_finite
    (bound : ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, tower 6 (x^1000) ≤ t → FiniteBound x t) :
    Goals.explicitError := by
  filter_upwards [precision_large.eventually bound, tower_inversion] with t h e
  exact h t e.le

end
end AHC.Quantitative
