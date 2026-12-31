import AsymptoticHadwiger.CellBudgets
import AsymptoticHadwiger.LocalScale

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

theorem growth : (N:ℝ) < (1+d.p/4/d.D)^d.r := by
  have p := h.positive
  have u := h.pos
  have n : 0 < (N:ℝ) := by exact_mod_cast (by have := h.region; omega : 0 < N)
  have b : 1/(2*z^3) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ (n := 3) h.one]
  have l := Local.log_step (by positivity : 0 < 1/(2*z^3)) b
  have eq : d.p/4/d.D = 1/(2*z^3)/2 := by rw [h.cap]; field_simp; norm_num
  rw [eq,← log_lt_log_iff n (by positivity),log_pow]
  refine h.length.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)))
  field_simp
  linarith only [h.radius]

theorem bounds : Bounds d N := by
  have p := h.positive
  have u := h.pos
  refine ⟨p,by rw [h.cap]; positivity,h.region,by exact_mod_cast h.sets,
    by exact_mod_cast h.mark,by exact_mod_cast h.slots_pos,by rw [h.target]; positivity,
    h.growth,h.small,h.light,?_,h.fresh_bound,h.loss,h.many_labels,h.spare⟩
  linarith only [h.many,Nat.cast_nonneg (α := ℝ) d.b]

end Rounded

theorem half_floor (h : 2 ≤ a) : a ≤ 2*⌊a⌋₊ := by
  linarith only [h,Nat.lt_floor_add_one a]

theorem order_room (l : 1024 ≤ z) (u : 1 ≤ p)
    (n : p*z^102 ≤ 2*(N:ℝ)) (w : (s:ℝ) ≤ 2*z^32) (v : 0 < (s:ℝ)) :
    2 ≤ (N:ℝ)/(s*z^16) ∧ 4*p*z^3 < (⌊(N:ℝ)/(s*z^16)⌋₊:ℝ) := by
  have pu := zero_lt_one.trans_le u
  have a : 1 ≤ z := by linarith only [l]
  have b := zero_lt_one.trans_le a
  have c : 32*z^51 < z^102 := by
    have high : z*z^51 ≤ z^102 := by rw [← pow_succ']; exact pow_le_pow_right₀ a (by decide)
    exact (mul_lt_mul_of_pos_right (by linarith only [l] : 32 < z) (pow_pos b _)).trans_le high
  have d : 8*p*z^3 < (N:ℝ)/(s*z^16) := by
    rw [lt_div_iff₀ (by positivity)]
    have w' := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ p*z^19)
    linarith only [w',n,mul_lt_mul_of_pos_left c pu]
  have e : 2 ≤ (N:ℝ)/(s*z^16) := by
    have m := le_mul_of_one_le_right pu.le (one_le_pow₀ (n := 3) a)
    linarith only [d,m,u]
  exact ⟨e,by linarith only [d,half_floor e]⟩

end
end AHC.Cells
