import AsymptoticHadwiger.RoundRates

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

/-- Numerical conditions used for every round at this scale. -/
structure Bounds (t : ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  big : 1 ≤ t
  later : (Levels.limit t:ℝ) ≤ u.capacity i t
  erase : u.outLimit i t*u.cap i t ≤ u.ξ
  second : u.tilt i t*(2*(u.rankSize i t:ℝ)+2*u.capacity i t*u.cap i t) ≤ u.ξ
  large : 1 ≤ u.rate i t
  log : Real.log t ≤ u.rate i t
  tests : u.logTests i t ≤ u.rate i t
  upper : 4*u.rate i t ≤ u.tilt i t*u.tolerance i t
  lower : 4*u.rate i t ≤ ((u.roundSlack i t)^2/32)*t
  cost : 3*t*exp (3*B*(Real.log t)^3) * (2*exp (-(u.rate i t))) ≤ 1/2
  error : ∀ h ≤ u.steps t, u.φ i*(Real.log t)^(-2/u.ξ) ≤ u.share i h ∧
    u.lossBound i t h ≤ u.ξ*u.share i h*t/2
  final : u.thin (u.steps t)*Levels.limit t ≤ u.ξ*u.share i (u.steps t)*t

theorem bounds (z : 0 < a) : ∀ᶠ t : ℕ in atTop, ∀ i, u.Bounds i t a := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [eventually_gt_atTop (0:ℕ),u.limit_cap j,u.erasure j,u.second_small j,
    u.reserve_rate j,part_budget (show 0 < 3*a by positivity) (u.rate_pos j) zero_lt_one,
    u.many_rounds j,u.final_neighbours j] with t p l e s r c a' b
  rw [one_mul] at c
  obtain ⟨k,w,n,x,y⟩ := r
  exact ⟨z,p,l,e,s,k,w,n,x,y,c,a',b⟩

end
end AHC.Schedule
