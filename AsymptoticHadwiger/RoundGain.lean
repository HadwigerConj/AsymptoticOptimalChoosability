import AsymptoticHadwiger.CoinSaving
import AsymptoticHadwiger.TransferScales

namespace AHC.Schedule
open Finset Real Filter Coin
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

/-- Target fraction removed in each round. -/
def drop := u.ξ*(1+2*u.ξ)

theorem drop_gt : u.ξ < u.drop := by
  unfold drop
  linarith only [sq_pos_of_pos u.pos]

theorem drop_lt : u.drop < 1 := by
  have a := mul_le_mul_of_nonneg_left (show 1+2*u.ξ ≤ 2 by linarith only [u.small]) u.pos.le
  unfold drop
  linarith only [a,u.small]

def exponentGain := u.ξ*(1-2*u.ξ)*(1-u.ε)*(1+10*u.ξ)

theorem gain_low : u.ξ*(1+6*u.ξ) ≤ u.exponentGain := by
  have a : 1-3*u.ξ ≤ (1-2*u.ξ)*(1-u.ε) := by
    unfold ε
    linarith only [u.pos,sq_nonneg u.ξ]
  have b : 1+6*u.ξ ≤ (1-3*u.ξ)*(1+10*u.ξ) := by
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [u.small] : 30*u.ξ ≤ 1) u.pos.le]
  unfold exponentGain
  rw [mul_assoc u.ξ,mul_assoc u.ξ]
  exact mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_right a (by linarith only [u.pos]))) u.pos.le

theorem gain_exp : exp (-u.exponentGain) ≤ 1-u.drop := by
  let z := u.ξ*(1+6*u.ξ)
  have a := u.pos
  have p : 0 ≤ z := by unfold z; positivity
  have b : z ≤ 2*u.ξ := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [u.small] : 1+6*u.ξ ≤ 2) u.pos.le]
  apply (exp_monotone (neg_le_neg u.gain_low)).trans
  apply (exp_neg_quad p).trans
  have sq := pow_le_pow_left₀ p b 2
  unfold drop
  unfold z at sq ⊢
  linarith only [sq]

end
end AHC.Schedule
