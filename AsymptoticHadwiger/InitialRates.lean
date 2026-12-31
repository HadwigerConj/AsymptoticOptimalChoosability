import AsymptoticHadwiger.GrowthParameters
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open Real Filter

theorem initial_rates {δ ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t : ℝ),
    let p := paperParams δ hd t ht
    2 * p.R ≤ p.β * p.ρ ∧ p.τ ≤ p.β ∧
    9 * p.β * (t:ℝ)^(1+δ^2/100) ≤ ε*t := by
  let z := 3*δ^2/100
  have hp : 0 < z := by unfold z; positivity
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventual_room δ hd hs,
    lim.eventually ((tendsto_rpow_atTop hp).eventually_ge_atTop (9/ε)),
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).eventually_ge_atTop 2)]
    with t room large big
  change 9/ε ≤ (t:ℝ)^z at large
  change 2 ≤ (t:ℝ)^(0.0001:ℝ) at big
  intro ht p
  have tp : 0 < (t:ℝ) := by linarith
  refine ⟨?_,?_,?_⟩
  · change 2 * (⌊(t:ℝ)^(0.00001:ℝ)⌋₊ : ℝ) ≤ (t:ℝ)^(-(δ^2/25))*(t:ℝ)^(0.0002:ℝ)
    apply le_trans (mul_le_mul big (Nat.floor_le (by positivity)) (by positivity) (by positivity))
    rw [← rpow_add tp,← rpow_add tp]
    exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
  · have b : p.τ ≤ p.β/10 := (room ht).2.1
    linarith [p.hb]
  · have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
      (rpow_nonneg tp.le (1-z))
    rw [mul_right_comm _ ε,← rpow_add tp,show z+(1-z)=1 by ring,rpow_one] at b
    change 9 * (t:ℝ)^(-(δ^2/25)) * (t:ℝ)^(1+δ^2/100) ≤ ε*t
    rw [mul_assoc,← rpow_add tp,show -(δ^2/25)+(1+δ^2/100) = 1-z by unfold z; ring]
    rwa [mul_comm ε]

end
end AHC.State
