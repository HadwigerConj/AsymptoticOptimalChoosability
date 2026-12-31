import AsymptoticHadwiger.TransferScales

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

def maxB : ℕ := u.J*u.R^(u.L-1)

theorem B_max : u.B i ≤ u.maxB :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right u.growth (show i.val ≤ u.L-1 by omega))

theorem B_min : u.J ≤ u.B i :=
  Nat.le_mul_of_pos_right _ (pow_pos u.growth _)

theorem maxB_pos : 0 < u.maxB := (u.B_pos u.first).trans_le (u.B_max _)

def φ : ℝ := 1/((u.L:ℝ)*u.B i)
def mean : ℝ := 1 / ∑ h, u.φ h
def scaleProb : ℝ := u.φ i * u.mean
def θ : ℝ := u.mean/(u.mean+2)
def stationary : ℝ := u.scaleProb i/(u.mean+2)

theorem φ_pos : 0 < u.φ i := by
  have := u.B_pos i
  have := u.length_pos
  unfold φ
  positivity

theorem φ_sum : ∑ h, u.φ h * u.B h = 1 := by
  have z : ∀ h, u.φ h * u.B h = 1/(u.L:ℝ) := by
    intro h
    have l := u.length_pos
    have p := u.B_pos h
    unfold φ
    field_simp
  have := u.length_pos
  simp only [z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem total_pos : 0 < ∑ h, u.φ h :=
  sum_pos (fun h _ => u.φ_pos h) ⟨u.first,mem_univ _⟩

theorem mean_pos : 0 < u.mean := one_div_pos.mpr u.total_pos

theorem scale_pos : 0 < u.scaleProb i := mul_pos (u.φ_pos i) u.mean_pos

theorem scale_sum : ∑ h, u.scaleProb h = 1 := by
  simp only [scaleProb,← sum_mul,mean]
  exact mul_one_div_cancel u.total_pos.ne'

theorem scale_le : u.scaleProb i ≤ 1 := by
  rw [← u.scale_sum]
  exact single_le_sum (f := u.scaleProb) (fun h _ => (u.scale_pos h).le) (mem_univ _)

theorem mean_eq : ∑ h, u.scaleProb h * u.B h = u.mean := by
  simp only [scaleProb,mul_right_comm (u.φ _) u.mean,← sum_mul,u.φ_sum,one_mul]

theorem mean_lower : (u.J:ℝ) ≤ u.mean := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (u.B_min i)) (u.scale_pos i).le
  rwa [← sum_mul,u.scale_sum,one_mul,u.mean_eq] at h

theorem stationary_eq : u.stationary i = u.θ*u.φ i := by
  unfold stationary θ scaleProb
  ring

end
end AHC.Schedule
