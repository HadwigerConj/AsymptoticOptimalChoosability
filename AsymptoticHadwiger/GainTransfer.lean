import AsymptoticHadwiger.ContactDesignations
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace GainTests
variable {r A B c M P s Y f H ω G G' : ℝ}
  (a : GainTests r A B c M P s Y f H ω G G')
include a

/-- The weight of the partial vertex bounds the interior after moving
the endpoint, even when the new penultimate vertex is not adjacent to it. -/
theorem transfer (h : G < A) : r*(M+ω) < P := by
  have h₁ := lt_mul_of_one_lt_left (add_pos_of_pos_of_nonneg a.last a.nn) a.factor
  have h₂ := lt_mul_of_one_lt_left a.yp a.factor
  have h₃ := lt_mul_of_one_lt_left a.start a.factor
  linarith only [a.odd,a.value,a.lower.2.1,a.cm,a.omegaPos,a.first,h,h₁,h₂,h₃,
    mul_le_mul_of_nonneg_right a.factor.le a.fp]

theorem positive_half : A < 2 * max G G' := by
  have am : M < A := by linarith only [a.cm,a.lower.2.2,a.omegaPos]
  linarith only [am,a.sum_bound,a.omegaPos]

theorem reserve : 2*(A+c-r*B-H) < G := by
  linarith only [a.lower.1,a.first_bound.1]

end GainTests
end
end AHC.State.Sample
