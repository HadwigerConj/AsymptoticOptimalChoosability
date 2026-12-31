import AsymptoticHadwiger.ColouringIteration
import AsymptoticHadwiger.ActivationReduction

namespace AHC
open Filter

theorem Schedule.Timing.rounding {u : Schedule} (A : u.Timing) {L : ℝ}
    (lo : 1 ≤ L) (hi : L ≤ 11/5) : A.Rounding L := by
  intro B b
  filter_upwards [u.bounds b] with t bounds
  intro V C _ _ _ _ G lists minor P
  exact P.rounds lo hi minor bounds

/-- Theorem 2. -/
theorem boundedClique : Goals.boundedClique :=
  Schedule.clique_of_rounding fun A => A.rounding le_rfl (by norm_num)

/-- Theorem 4, including the transfer hypothesis in its statement. -/
theorem transfer : Goals.transfer :=
  Schedule.transfer_of_rounding fun A _ lo hi => A.rounding (by linarith only [lo]) hi

theorem main_of_covering (h : Goals.covering) : Goals.main :=
  introduction_reduction h transfer

end AHC
