import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import AsymptoticHadwiger.SelectedWeight
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

open Filter Real

/-- Both the initial potential and the loss from the real roots
blocked by a listed group are negligible. -/
theorem root_rates {η r : ℝ} (he : η < 1) (hr : 0 < r) (hx : 0 < ξ) :
    ∀ᶠ t : ℕ in atTop, 0 < t ∧
      1024*(t:ℝ)^(1+η) ≤ ξ^9*(t:ℝ)^2 ∧
      4*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5)) ≤ ξ^2*t := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    lim.eventually ((tendsto_rpow_atTop (by linarith : 0 < 1-η)).eventually_ge_atTop (1024/ξ^9)),
    lim.eventually ((tendsto_rpow_atTop (by linarith : 0 < r/10)).eventually_ge_atTop (4/ξ^2))]
    with t ht e b
  have pt : 0 < (t:ℝ) := by positivity
  change 1024/ξ^9 ≤ (t:ℝ)^(1-η) at e
  change 4/ξ^2 ≤ (t:ℝ)^(r/10) at b
  refine ⟨ht,?_,?_⟩
  · calc
      _ ≤ ((t:ℝ)^(1-η)*ξ^9)*(t:ℝ)^(1+η) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ξ^9)).mp e) (by positivity)
      _ = ξ^9*((t:ℝ)^(1-η)*(t:ℝ)^(1+η)) := by ring
      _ = _ := by rw [← rpow_add pt,show 1-η+(1+η) = (2:ℝ) by ring]; norm_num
  calc
    _ ≤ ((t:ℝ)^(r/10)*ξ^2)*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ξ^2)).mp b) (by positivity)
    _ = ξ^2*((t:ℝ)^(r/10)*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5))) := by ring
    _ = _ := by
      rw [← rpow_add pt,← rpow_add pt,show r/10+(r/10+(1-r/5)) = 1 by ring,rpow_one]

/-- One witness root for each listed group suffices to bound the
number of rejected real roots. -/
theorem rejected {α R : Type} [DecidableEq R] (A : Finset R) (J : Finset α) (bad : α → Finset R)
    {r : ℝ} (hd : 0 < ξ) (large : ξ*t ≤ (A.card:ℝ))
    (rate : 4*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5)) ≤ ξ^2*t)
    (size : (J.card:ℝ) ≤ (t:ℝ)^(r/10))
    (few : ∀ i ∈ J, ((bad i).card:ℝ) ≤ (t:ℝ)^(1-r/5)) :
    4*((J.biUnion bad).card:ℝ) ≤ ξ*A.card := by
  have bound : ((J.biUnion bad).card:ℝ) ≤ (t:ℝ)^(r/10)*(t:ℝ)^(1-r/5) := by
    calc
      _ ≤ ((∑ i ∈ J, (bad i).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _i ∈ J, (t:ℝ)^(1-r/5) := by rw [Nat.cast_sum]; exact sum_le_sum few
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right size (by positivity)
  linarith only [rate,bound,mul_le_mul_of_nonneg_left large hd.le]
end
end AHC.Earlier
