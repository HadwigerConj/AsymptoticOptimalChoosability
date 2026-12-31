import AsymptoticHadwiger.PathTotals
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}
variable {r A' B' d' f' c M' ω P' Y' s H' G G' : ℝ}

theorem PathTotals.bounds (a : PathTotals r A' B' d' f')
    (ec : c = f' - r*d') (em : r*M' = r*f' - d') :
    0 < c ∧ c ≤ M' ∧ r*M' < A' ∧ r*M' < B' := by
  have p := a.factor
  have rp := zero_lt_one.trans p
  have y := mul_lt_mul_of_pos_right p a.first
  have u := mul_lt_mul_of_pos_right p a.last
  have n := mul_le_mul_of_nonneg_right (show 1 ≤ r*r by nlinarith) a.internal
  exact ⟨by linarith only [ec,a.fromFirst,a.fromLast,y,u],
    le_of_mul_le_mul_left (by linarith only [n,em,congrArg (fun x : ℝ => r*x) ec]) rp,
    by linarith only [a.dropLast,em],by linarith only [a.dropFirst,em]⟩

/-- Arithmetic for the two designations, with no change of scale. -/
structure GainTests (r A B c M P s Y f H ω G G' : ℝ) : Prop where
  factor : 1 < r
  start : 0 < A
  last : 0 < B
  nn : 0 ≤ s
  yp : 0 < Y
  fp : 0 ≤ f
  cp : 0 < c
  cm : c ≤ M
  low : r*M < P
  partialBound : r*(A+P) < B+c
  odd : r*(M+f+ω) = B+s
  omegaPos : 0 < ω
  even : r*(B+s) < Y+f
  drop : r*f < s+Y
  value : H = r*(s+Y)-f
  slack : r*B + H < A+c
  first : G = r*(A+B)+H-c-P
  second : G' = r*(A+P+f)-s-B-c

namespace GainTests
variable (a : GainTests r A' B' c M' P' s Y' f' H' ω G G')
include a

theorem partial_pos : c < P' :=
  a.cm.trans_lt ((lt_mul_of_one_lt_left (a.cp.trans_le a.cm) a.factor).trans a.low)

theorem after_deletion : 0 < G' := by
  rw [a.second]
  have h := a.slack
  rw [a.value] at h
  exact second_positive a.factor a.last a.nn a.yp a.cp.le a.cm a.partial_pos
    (by linarith only [a.odd,mul_pos (zero_lt_one.trans a.factor) a.omegaPos]) a.even h

theorem lower :
    0 < H' ∧ M'+ω < Y' ∧ 2*(M'+ω) < A'+c := by
  have t := a.factor
  have m := a.cp.trans_le a.cm
  have u := lt_mul_of_one_lt_left (add_pos_of_pos_of_nonneg a.last a.nn) t
  have v := lt_mul_of_one_lt_left (add_pos_of_nonneg_of_pos a.nn a.yp) t
  have w := lt_mul_of_one_lt_left
    (add_pos (add_pos_of_pos_of_nonneg m a.fp) a.omegaPos) t
  have y := mul_le_mul_of_nonneg_right t.le a.fp
  exact ⟨by linarith only [a.drop,a.value,v,y],
    by linarith only [a.even,a.odd,u,w],
    by linarith only [a.slack,a.value,a.even,a.odd,v,w,u,lt_mul_of_one_lt_left a.last t]⟩

end GainTests

end
end AHC.State.Sample
