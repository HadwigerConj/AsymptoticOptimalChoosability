import AsymptoticHadwiger.ExtremalTheorem
import AsymptoticHadwiger.ColouringTheorems

namespace AHC

/-- Theorem 3, both the fractional cover and the dual inequality. -/
theorem weighted : Goals.weighted :=
  State.weighted_of_extremalBound State.Sample.extremal_bound

/-- Theorem 1, by Theorems 3 and 4. -/
theorem main : Goals.main :=
  main_of_covering weighted.1

end AHC
