import AsymptoticHadwiger.CellCore

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable {d : Sizes} {N : ℕ}

/-- Rounding the four sizes in the construction and the ball radius. -/
structure Rounded (d : Sizes) (z : ℝ) (N : ℕ) : Prop where
  large : 1024 ≤ z
  positive : 0 < d.p
  cap : d.D = d.p*z^3
  target : d.q = d.p*z^3
  region : 2 ≤ N
  length : log N < z/64
  radius : z^4 ≤ 8*(d.r:ℝ)
  paths : 2*(d.r:ℝ)+1 ≤ z^4
  samples : z^32 ≤ d.s
  upper : (d.L:ℝ)*d.s*z^16 ≤ N
  lower : (N:ℝ) ≤ 2*(d.L:ℝ)*d.s*z^16
  room : 4*d.p*z^3 < d.L
  many : 8*(d.b:ℝ) ≤ d.p*d.s
  few : d.p*d.s ≤ 16*d.b
  slots : d.M*z^10 ≤ d.p
  load : d.p ≤ 2*d.M*z^10

namespace Rounded
variable (h : Rounded d z N)
include h

theorem one : 1 ≤ z := by linarith only [h.large]

theorem pos : 0 < z := zero_lt_one.trans_le h.one

theorem grow {i j : ℕ} (lt : i < j) : 1024*z^i ≤ z^j := by
  calc
    _ ≤ z*z^i := mul_le_mul_of_nonneg_right h.large (pow_nonneg h.pos.le _)
    _ = z^(i+1) := (pow_succ' z i).symm
    _ ≤ _ := pow_le_pow_right₀ h.one lt

theorem sets : 0 < (d.L:ℝ) := by
  have := h.positive
  have := h.pos
  exact lt_trans (by positivity) h.room

theorem slots_pos : 0 < (d.M:ℝ) := by
  by_contra! neg
  have t := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 2) neg) (pow_nonneg h.pos.le 10)
  linarith only [t,h.load,h.positive]

theorem mark : 0 < (d.b:ℝ) := by
  have s := (pow_pos h.pos 32).trans_le h.samples
  linarith only [h.few,mul_pos h.positive s]

theorem max_load : (d.M:ℝ) ≤ d.L := by
  have a := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d.M) (one_le_pow₀ (n := 10) h.one)
  have b := le_mul_of_one_le_right h.positive.le (one_le_pow₀ (n := 3) h.one)
  linarith only [a,b,h.slots,h.room,h.positive]

theorem count : (d.used:ℝ) ≤ 2*d.L*d.s*z^4 := by
  unfold Sizes.used Sizes.size
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h.paths
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d.L) (Nat.cast_nonneg (α := ℝ) d.s))]

theorem deleted : 12*z^3*d.used ≤ N := by
  calc
    _ ≤ 12*z^3*(2*d.L*d.s*z^4) := mul_le_mul_of_nonneg_left h.count
      (mul_nonneg (by norm_num) (pow_nonneg h.pos.le _))
    _ = (d.L:ℝ)*d.s*(24*z^7) := by ring
    _ ≤ (d.L:ℝ)*d.s*z^16 := by
      gcongr
      linarith only [h.grow (by decide : 7 < 16),pow_nonneg h.pos.le 7]
    _ ≤ _ := h.upper

theorem light : 12*d.D*d.used ≤ d.p*N := by
  rw [h.cap]
  linarith only [mul_le_mul_of_nonneg_left h.deleted h.positive.le]

theorem small : 3*d.used ≤ 2*N := by
  have a := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) d.used) (one_le_pow₀ (n := 3) h.one)
  have u : 3*(d.used:ℝ) ≤ 2*N := by linarith only [a,h.deleted,Nat.cast_nonneg (α := ℝ) N]
  exact_mod_cast u
end Rounded

end
end AHC.Cells
