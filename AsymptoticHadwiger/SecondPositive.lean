import AsymptoticHadwiger.ReturnMate
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}

/-- Positivity of the gain after deleting the new contact. Neither a
second auxiliary set nor an upper bound on the first gain is needed.
B is the weight of the common end before rescaling. -/
theorem second_positive {r A B c M P s Y f : ℝ}
    (hr : 1 < r) (bp : 0 < B) (nn : 0 ≤ s) (yp : 0 < Y)
    (cn : 0 ≤ c) (cm : c ≤ M) (pc : c < P)
    (odd : r*(M+f) < B+s) (even : r*(B+s) < Y+f)
    (slack : r*B + (r*(s+Y)-f) < A+c) :
    0 < r*(A+P+f)-s-B-c := by
  have b := lt_mul_of_one_lt_left (add_pos_of_pos_of_nonneg bp nn) hr
  have y := lt_mul_of_one_lt_left (add_pos_of_nonneg_of_pos nn yp) hr
  have low : M < B+s-f := by
    apply lt_sub_iff_add_lt.mpr
    exact lt_of_mul_lt_mul_left (odd.trans b) (zero_lt_one.trans hr).le
  have high : 2*(B+s-f) < A+c := by
    linarith only [slack,even,b,y,lt_mul_of_one_lt_left bp hr]
  have a : B+s-f < A := by linarith only [cm,low,high]
  have g : B+s+c < A+P+f := by linarith only [a,pc]
  have pos : 0 < A+P+f := by linarith only [g,bp,nn,cn]
  linarith only [g,lt_mul_of_one_lt_left pos hr]

end
end AHC.State.Sample
