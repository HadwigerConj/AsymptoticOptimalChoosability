import AsymptoticHadwiger.GainTests
import AsymptoticHadwiger.SubstituteBounds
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
namespace GainTests
variable {r A' B' f' c M' ω P' Y' s H' G G' : ℝ}
variable (a : GainTests r A' B' c M' P' s Y' f' H' ω G G')
include a

theorem gap : 2*(M'+ω) < r*B'+H' := by
  have u := lt_mul_of_one_lt_left (add_pos_of_pos_of_nonneg a.last a.nn) a.factor
  have v := lt_mul_of_one_lt_left (add_pos_of_nonneg_of_pos a.nn a.yp) a.factor
  have w := lt_mul_of_one_lt_left
    (add_pos (add_pos_of_pos_of_nonneg (a.cp.trans_le a.cm) a.fp) a.omegaPos) a.factor
  linarith only [a.value,a.even,a.odd,v,w,u,lt_mul_of_one_lt_left a.last a.factor]

theorem first_bound :
    H' + 2*(A'+c-r*B'-H') < G ∧ A' < G+P' := by
  have pos := a.cp.trans a.partial_pos
  have h := lt_mul_of_one_lt_left (add_pos a.start pos) a.factor
  have t := lt_mul_of_one_lt_left (add_pos a.start a.last) a.factor
  have above : 2*(A'-c) < G-H' := by
    linarith only [h,a.partialBound,a.first,t]
  have m : 2*c < r*B'+H' := by linarith only [a.gap,a.cm,a.omegaPos]
  constructor
  · linarith only [above,m]
  linarith only [a.first,m,a.cp,lt_mul_of_one_lt_left a.start a.factor]

theorem sum_bound : 2*A'-M'+ω < 2*max G G' := by
  have b := a.lower.2.1
  have p := a.cp.trans a.partial_pos
  have pos := add_pos (add_pos a.start a.last) (add_pos_of_nonneg_of_pos a.nn a.yp)
  have t := lt_mul_of_one_lt_left pos a.factor
  have v := lt_mul_of_one_lt_left (add_pos_of_pos_of_nonneg (add_pos a.start p) a.fp) a.factor
  linarith only [a.first,a.second,a.value,a.cm,b,t,v,le_max_left G G',le_max_right G G']

theorem substitute (bound : max G G' < A') :
    SubstituteBounds r A' G H' (A'+c-r*B'-H') (max G G') M' ω P' := by
  have hr := a.factor
  have pm := a.cp.trans_le a.cm
  have lp : 0 < A'+c-r*B'-H' := by linarith only [a.slack]
  obtain ⟨first,large⟩ := a.first_bound
  have sum := a.sum_bound
  have am : M' < A' := by linarith only [a.cm,a.lower.2.2,a.omegaPos]
  refine ⟨hr,a.start,lp,by linarith only [first,lp,a.lower.1],first,large,bound,?_,?_,?_⟩
  · linarith only [sum,a.gap,a.cm,a.omegaPos]
  · have pos := mul_pos (zero_lt_one.trans hr) (sub_pos.mpr am)
    linarith only [mul_lt_mul_of_pos_left sum (zero_lt_one.trans hr),pos,
      lt_mul_of_one_lt_left a.start hr]
  have m : 1+r < 2*r^2 := by nlinarith only [hr]
  have tr : 0 < 1+r := by linarith only [hr]
  linarith only [mul_lt_mul_of_pos_left sum tr,mul_lt_mul_of_pos_right m pm,
    mul_pos tr a.omegaPos]

end GainTests
end
end AHC.State.Sample
