import AsymptoticHadwiger.RoundGain
import AsymptoticHadwiger.ActivationOrder

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

def steps (t : ℕ) := ⌈log (log t)/u.ξ^2⌉₊
def thin (h : ℕ) := (1-u.drop)^h
def unspent (h : ℕ) := (1-u.ξ)^h
def share (h : ℕ) := u.φ i*u.unspent h

theorem unspent_pos (h : ℕ) : 0 < u.unspent h :=
  pow_pos (by linarith only [u.small]) _

theorem share_pos (h : ℕ) : 0 < u.share i h := mul_pos (u.φ_pos i) (u.unspent_pos h)

theorem thin_pos (h : ℕ) : 0 < u.thin h := pow_pos (sub_pos.mpr u.drop_lt) _

theorem thin_le (h : ℕ) : u.thin h ≤ u.unspent h :=
  pow_le_pow_left₀ (sub_nonneg.mpr u.drop_lt.le)
    (sub_le_sub_left u.drop_gt.le 1) h

theorem steps_upper (l : 1 ≤ log (log t)) :
    (u.steps t:ℝ)*u.ξ^2 ≤ 3/2*log (log t) := by
  have p := u.pos
  have a := Nat.ceil_lt_add_one (show 0 ≤ log (log t)/u.ξ^2 from
    div_nonneg (zero_le_one.trans l) (sq_nonneg _))
  have b := mul_lt_mul_of_pos_right a (sq_pos_of_pos p)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at b
  unfold steps
  linarith only [l,b,pow_le_pow_left₀ p.le u.small.le 2]

theorem unspent_low (l : 1 ≤ log (log t)) (e : 0 < log (t:ℝ)) (k : h ≤ u.steps t) :
    (log t)^(-2/u.ξ) ≤ u.unspent h := by
  have p := u.pos
  have d : exp (-(4/3*u.ξ)) ≤ 1-u.ξ := by
    apply (exp_neg_quad (by positivity : 0 ≤ 4/3*u.ξ)).trans
    linarith only [mul_le_mul_of_nonneg_left u.small.le p.le,p]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le d h)
  rw [← exp_nat_mul,rpow_def_of_pos e,exp_le_exp]
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,div_mul_cancel₀ _ p.ne']
  have b := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr k) (sq_nonneg u.ξ)).trans
    (u.steps_upper l)
  linarith only [b]

theorem speed (l : 0 < log (t:ℝ)) :
    u.thin (u.steps t) ≤ u.unspent (u.steps t) * (log t)^(-2:ℝ) := by
  have p := u.pos
  have d : 1-u.drop ≤ (1-u.ξ)*exp (-(2*u.ξ^2)) := by
    have s := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*u.ξ^2)))
      (show 0 ≤ 1-u.ξ by linarith only [u.small])
    unfold drop
    linarith only [s,pow_nonneg p.le 3]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr u.drop_lt.le) d (u.steps t)).trans
  rw [mul_pow,← exp_nat_mul,rpow_def_of_pos l]
  apply mul_le_mul_of_nonneg_left _ (u.unspent_pos _).le
  rw [exp_le_exp]
  have b : log (log t) ≤ (u.steps t:ℝ)*u.ξ^2 :=
    (div_le_iff₀ (sq_pos_of_pos p)).mp (Nat.le_ceil _)
  linarith only [b]

end
end AHC.Schedule
