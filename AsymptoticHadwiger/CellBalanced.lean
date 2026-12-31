import AsymptoticHadwiger.CellRounding

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable [DecidableEq V] [Fintype V]

structure Scale (t : ℕ) (z : ℝ) : Prop where
  pos : 0 < t
  logs : 1 ≤ Real.log t
  big : 1024*Real.log t ≤ z
  small : z^13 ≤ t

theorem Scale.large (h : Scale t z) : 1024 ≤ z := by linarith only [h.logs,h.big]

theorem Scale.positive (h : Scale t z) : 0 < z := by linarith only [h.large]

theorem Scale.limit (h : Scale t z) : 4*(Levels.limit t:ℝ) < t*z := by
  have lt : 4*(168*log t) < z := by linarith only [h.big,h.logs]
  have a := mul_lt_mul_of_pos_left lt (by exact_mod_cast h.pos : 0 < (t:ℝ))
  linarith only [limit_estimate h.pos h.logs,a]

/-- The balanced cut for a subgraph of one region, using the parameters
p = t/z² and the weaker maximum degree bound tz. -/
theorem Scale.cut (h : Scale t z) (minor : HadAtMost G t)
    (degree : Bounded G H (t*z)) (size : t*z^100 < H.card)
    (region : log H.card < z/64) : Balanced G H (t/z^2) := by
  have zp := h.positive
  have high : z^11 ≤ (t:ℝ)/z^2 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact h.small
  apply balanced_of_bounds minor h.pos (by positivity) degree
  intro N lower upper
  have a : (2:ℝ)*H.card ≤ 3*N := by exact_mod_cast lower
  have u : t*z^100 ≤ 2*(N:ℝ) := by
    linarith only [size,a,Nat.cast_nonneg (α := ℝ) N]
  have large : (t:ℝ)/z^2*z^102 ≤ 2*N := by
    rwa [show (t:ℝ)/z^2*z^102 = t*z^100 by field_simp]
  have hp : 0 < (H.card:ℝ) := (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zp.le 100)).trans_lt size
  have np : 0 < (N:ℝ) := by linarith only [hp,a]
  have small := (log_le_log np (Nat.cast_le.mpr upper)).trans_lt region
  obtain ⟨d,p,cap,b,q⟩ := round_sizes h.large high large small
  have eq : (t:ℝ)/z^2*z^3 = t*z := by field_simp
  exact ⟨d,p,cap.trans eq,b,h.limit.trans_eq (q.trans eq).symm⟩

end
end AHC.Cells
