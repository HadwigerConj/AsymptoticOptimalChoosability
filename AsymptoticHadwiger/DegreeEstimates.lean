import AsymptoticHadwiger.DegreeLimit

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}

theorem budget_estimate (ht : 1 ≤ t) (hl : 1 ≤ log (t:ℝ)) :
    (budget t:ℝ) ≤ 12*t*log t := by
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have pos := zero_lt_one.trans_le one
  have plus : ((t+1:ℕ):ℝ) ≤ 2*t := by push_cast; linarith
  have lg : log ((t+1:ℕ):ℝ) ≤ 2*log t := by
    apply (log_le_log (by positivity) plus).trans
    rw [log_mul (by positivity) pos.ne']
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),hl]
  have large : (t:ℝ) ≤ t*log t := le_mul_of_one_le_right pos.le hl
  have bd : ((t+1:ℕ):ℝ)*(2*log ((t+1:ℕ):ℝ)+1) ≤ (2*t)*(2*(2*log (t:ℝ))+1) := by
    gcongr
  have c : (quota (t+1):ℝ) < ((t+1:ℕ):ℝ)*(2*log ((t+1:ℕ):ℝ)+1)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [budget,Nat.cast_add]
  linarith only [c,bd,large,one]

theorem limit_estimate (ht : 1 ≤ t) (hl : 1 ≤ log (t:ℝ)) :
    (limit t:ℝ) ≤ 168*t*log t := by
  have b : limit t ≤ 12*(budget t+2*t) := by
    have e := Nat.div_mul_le_self (budget t+t) t
    unfold limit bins
    linarith only [e]
  have z := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at z
  linarith only [z,budget_estimate ht hl,le_mul_of_one_le_right (Nat.cast_nonneg t) hl]
end
end AHC.Levels
