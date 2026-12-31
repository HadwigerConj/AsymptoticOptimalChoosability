import AsymptoticHadwiger.Rounding
import AsymptoticHadwiger.RobustConnectivity

namespace AHC.Matching
open Filter Real State

theorem rounds_eventually : ∀ᶠ t : ℕ in atTop, Rounds t := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [rounding,lim.eventually_gt_atTop 1] with t law big
  intro α inst V F e a _ s
  change 1 < (t:ℝ) at big
  have hy : 1 ≤ (t:ℝ)^(0.00001:ℝ) := one_le_rpow big.le (by norm_num)
  obtain ⟨μ,h⟩ := law (Nat.le_floor (by simpa using hy : ((1:ℕ):ℝ) ≤ (t:ℝ)^(0.00001:ℝ))) (Nat.floor_le (zero_le_one.trans hy)) s
  have er := rpow_le_rpow_of_exponent_le big.le
    (by norm_num : (-0.00008:ℝ) ≤ -0.00007)
  exact ⟨μ,h.nn,h.support,h.total,fun i m =>
    (mul_le_mul_of_nonneg_right (sub_le_sub_left er 1) (s.nn i m)).trans (h.inclusion i m)⟩
end AHC.Matching

namespace AHC.State.Boundary
open Filter AHC.Path
variable {ε : ℝ}

/-- Lemma 6. Both the exclusion of the paired separator and the resulting
connectivity hold for the same threshold. -/
theorem separator (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → NoCut p U d ∧
        ∀ Z : Names, (Z.card:ℝ) ≤ (t:ℝ)^(0.99998:ℝ) → Joined d.G (d.O \ Z) := by
  filter_upwards [Matching.rounds_eventually,separator_of_rounding δ hd hs he,
    connectivity_of_rounding δ hd hs he] with t m sep conn
  intro ht p F U d n h high
  exact ⟨sep ht m F U d n h high,conn ht m F U d n h high⟩

end AHC.State.Boundary
