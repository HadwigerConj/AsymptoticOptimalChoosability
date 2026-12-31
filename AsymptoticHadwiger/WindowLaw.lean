import AsymptoticHadwiger.WindowUsable
import AsymptoticHadwiger.WindowCharge

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

variable {U : Finset (Fin u.L)}

def allowed (U : Finset (Fin u.L)) (s : u.Slot) :=
  s.1 ∈ U ∧ s.2 ∈ u.offsets s.1

def slotMass (U : Finset (Fin u.L)) (s : u.Slot) :=
  if u.allowed U s then 1/((U.card:ℝ)*(u.offsets s.1).card) else 0

theorem slot_nn (U : Finset (Fin u.L)) (s : u.Slot) : 0 ≤ u.slotMass U s := by
  unfold slotMass
  split <;> positivity

theorem slot_ok {s : u.Slot} (h : u.slotMass U s ≠ 0) : u.allowed U s := by
  by_contra n
  exact h (if_neg n)

theorem enough (h : (1-u.ε)*u.L ≤ (U.card:ℝ)) : (0:ℝ) < U.card := by
  have l : (0:ℝ) < u.L := by exact_mod_cast u.length_pos
  have b : 0 < 1-u.ε := by unfold ε; linarith only [u.small]
  exact (mul_pos b l).trans_le h

theorem total_slot (h : (1-u.ε)*u.L ≤ (U.card:ℝ)) : ∑ s, u.slotMass U s = 1 := by
  have a := u.enough h
  have z (i : Fin u.L) : (∑ j : Fin (u.B i), u.slotMass U ⟨i,j⟩) =
      if i ∈ U then 1/(U.card:ℝ) else 0 := by
    have b : (0:ℝ) < (u.offsets i).card := by
      rw [offsets_size]
      exact_mod_cast Nat.sub_pos_of_lt (u.delay_lt i)
    by_cases m : i ∈ U
    · simp only [slotMass,allowed,m,true_and,if_true,← sum_filter,sum_const,nsmul_eq_mul]
      field_simp
      congr 2
      ext j
      simp
    simp [slotMass,allowed,m]
  rw [Fintype.sum_sigma]
  simp only [z,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp

theorem slack : 1 ≤ (1+5*u.ε)*((1-u.ε)*(1-2*u.ε)) := by
  have a : u.ε < 1/10 := by unfold ε; linarith only [u.small]
  have b := u.positive
  have low : 1-3*u.ε ≤ (1-u.ε)*(1-2*u.ε) := by nlinarith only [sq_nonneg u.ε]
  apply le_trans _ (mul_le_mul_of_nonneg_left low (by positivity))
  nlinarith only [mul_lt_mul_of_pos_right a b,b]

theorem slot_cap (h : (1-u.ε)*u.L ≤ (U.card:ℝ)) (s : u.Slot) :
    u.slotMass U s ≤ (1+5*u.ε)*u.φ s.1 := by
  have a := u.positive
  have l := u.length_pos
  have w := u.B_pos s.1
  have q := u.φ_pos s.1
  unfold slotMass
  split
  · have b : 0 < (1-2*u.ε) := by unfold ε; linarith only [u.small]
    have d : 0 < (1-u.ε) := by linarith only [a,b]
    have m := u.enough h
    have k := u.offsets_lower s.1
    have p := lt_of_lt_of_le (by positivity) k
    have v := mul_le_mul h k (by positivity) m.le
    have z := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 1+5*u.ε)
    unfold φ
    field_simp
    linarith only [z,mul_le_mul_of_nonneg_right u.slack
      (show 0 ≤ (u.L:ℝ)*u.B s.1 by positivity)]
  positivity

end
end AHC.Schedule
