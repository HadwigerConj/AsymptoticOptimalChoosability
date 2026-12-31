import AsymptoticHadwiger.CellSizes

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable {d : Sizes} {N : ℕ}
namespace Rounded
variable (h : Rounded d z N)
include h

theorem spare : d.b*d.q < d.marks/4 := by
  rw [h.target,Sizes.marks]
  linarith only [mul_lt_mul_of_pos_right h.room h.mark]

theorem many_labels : d.q*N ≤ d.marks/4*d.s := by
  have gr : 128*z^19 ≤ z^32 := by
    linarith only [h.grow (by decide : 19 < 32),pow_nonneg h.pos.le 19]
  have need : 8*d.p*z^19 ≤ d.b := by
    have l := mul_le_mul_of_nonneg_left (gr.trans h.samples) h.positive.le
    linarith only [h.few,l]
  rw [h.target,Sizes.marks]
  calc
    _ ≤ d.p*z^3*(2*d.L*d.s*z^16) :=
      mul_le_mul_of_nonneg_left h.lower (mul_nonneg h.positive.le (pow_nonneg h.pos.le _))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right need (by positivity : 0 ≤ (d.L:ℝ)*d.s)]

theorem loss : 8*d.M*d.D*d.used ≤ d.p*d.marks := by
  have gr : 256*z^7 ≤ z^10 := by
    linarith only [h.grow (by decide : 7 < 10),pow_nonneg h.pos.le 7]
  have u := (mul_le_mul_of_nonneg_left gr (Nat.cast_nonneg (α := ℝ) d.M)).trans h.slots
  have l : 16*d.M*d.s*z^7 ≤ d.b := by
    linarith only [h.few,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) d.s)]
  have := h.positive
  have := h.pos
  rw [h.cap,Sizes.marks]
  refine (mul_le_mul_of_nonneg_left h.count (by positivity : 0 ≤ 8*d.M*(d.p*z^3))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ d.p*d.L)]

theorem rate : z^3*d.p < d.M*z^16 := by
  have gr : 2*z^13 < z^16 := by
    linarith only [h.grow (by decide : 13 < 16),pow_pos h.pos 13]
  have a := mul_lt_mul_of_pos_left gr h.slots_pos
  linarith only [a,mul_le_mul_of_nonneg_left h.load (pow_nonneg h.pos.le 3)]

theorem fresh_bound : d.D*(d.b+d.marks/d.M) < d.p/4*N := by
  have z0 := h.pos
  have p0 := h.positive
  have s0 := (pow_pos z0 32).trans_le h.samples
  have l0 := h.sets
  have m0 := h.slots_pos
  have u : (d.b:ℝ)*d.M ≤ d.marks := by
    rw [Sizes.marks,mul_comm]
    exact mul_le_mul_of_nonneg_right h.max_load (Nat.cast_nonneg _)
  have l : 8*z^3*d.marks < d.M*N := by
    rw [Sizes.marks]
    have x := mul_le_mul_of_nonneg_left h.many (by positivity : 0 ≤ z^3*d.L)
    have y := mul_lt_mul_of_pos_right h.rate (by positivity : 0 < (d.L:ℝ)*d.s)
    have w := mul_le_mul_of_nonneg_left h.upper m0.le
    linarith only [x,y,w]
  rw [h.cap,show (d.b:ℝ)+d.marks/d.M = (d.b*d.M+d.marks)/d.M by field_simp,
    ← mul_div_assoc,div_lt_iff₀ m0]
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ d.p*z^3),
    mul_lt_mul_of_pos_left l p0]

end Rounded

end
end AHC.Cells
