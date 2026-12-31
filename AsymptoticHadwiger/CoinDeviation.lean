import AsymptoticHadwiger.CoinMoment

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

open Real
variable {A : Finset β} {scope : β → Finset α} {F : β → Finset α → ℝ}
  {u B W a b : ℝ}

theorem Separate.upper (s : Separate I A scope F B) (v : Valid I p)
    (nn : 0 ≤ u) (d : 0 ≤ B) (k : u*B ≤ 1)
    (w : ∑ x ∈ A, avg I p (F x) ≤ W)
    (gap : (∑ x ∈ A, avg I p (F x)) + a ≤ b) :
    prob I p (fun S => b < ∑ x ∈ A, F x S) ≤ exp (u^2*B*W - u*a) := by
  apply (s.deviation v (u := u) (b := u*b) (by rwa [abs_of_nonneg nn])
    (fun S _ h => mul_le_mul_of_nonneg_left h.le nn)).trans
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left w (mul_nonneg (sq_nonneg u) d),
    mul_le_mul_of_nonneg_left gap nn]

theorem Separate.lower (s : Separate I A scope F B) (v : Valid I p)
    (nn : 0 ≤ u) (d : 0 ≤ B) (k : u*B ≤ 1)
    (w : ∑ x ∈ A, avg I p (F x) ≤ W)
    (gap : b + a ≤ ∑ x ∈ A, avg I p (F x)) :
    prob I p (fun S => (∑ x ∈ A, F x S) < b) ≤ exp (u^2*B*W - u*a) := by
  apply (s.deviation v (u := -u) (b := -u*b) (by rwa [abs_neg,abs_of_nonneg nn])
    (fun S _ h => mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr nn))).trans
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left w (mul_nonneg (sq_nonneg u) d),
    mul_le_mul_of_nonneg_left gap nn]

theorem Separate.linear (s : Separate I A scope F 2) (v : Valid I p)
    {t : ℕ} (nn : 0 < a) (small : a ≤ 1)
    (w : ∑ x ∈ A, avg I p (F x) ≤ 4*t)
    (gap : (∑ x ∈ A, avg I p (F x)) + a*t ≤ b) :
    prob I p (fun S => b < ∑ x ∈ A, F x S) ≤ exp (-(a^2/32)*t) := by
  apply (s.upper v (show 0 ≤ a/16 by positivity) (by norm_num)
    (by linarith only [small]) w gap).trans
  exact le_of_eq (congrArg exp (by ring))

end
end AHC.Coin
