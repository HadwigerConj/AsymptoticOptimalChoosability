import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ConflictDemand

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open Real Filter
variable {x : ℕ} {δ ε : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}

theorem Extremal.vertex_projection (h : Extremal (paperParams δ hd t ht) F U d)
    (hx : x ∈ d.live) :
    let p := paperParams δ hd t ht
    cost p.q (project {x} d.E) ≤ 2 * (t:ℝ)^(0.0302:ℝ) := by
  intro p
  have tp : 0 < (t:ℝ) := by linarith
  have q : 0 < p.q := rpow_pos_of_pos tp _
  have b := h.project_cost (singleton_subset_iff.mpr hx) (h.singleton hx).pass
  rw [card_singleton,Nat.cast_one,one_mul] at b
  apply le_of_mul_le_mul_left _ q
  apply b.trans
  change (t:ℝ)^(0.0002:ℝ) + (t:ℝ)^(-0.005:ℝ) ≤ (t:ℝ)^(-0.03:ℝ) * _
  rw [mul_left_comm,← rpow_add tp,show (-0.03:ℝ)+0.0302 = 0.0002 by norm_num,two_mul]
  exact add_le_add le_rfl (rpow_le_rpow_of_exponent_le ht.le (by norm_num))

theorem Extremal.vertex_loss (h : Extremal (paperParams δ hd t ht) F U d)
    (hx : x ∈ d.live) :
    let p := paperParams δ hd t ht
    lossBound p p.β (project {x} d.E) ≤ 4 * (t:ℝ)^(0.03521:ℝ) := by
  intro p
  have tp : 0 < (t:ℝ) := by linarith
  have b : (p.R:ℝ) / p.θ ≤ (t:ℝ)^(0.00501:ℝ) := by
    change (⌊(t:ℝ)^(0.00001:ℝ)⌋₊:ℝ) / (t:ℝ)^(-0.005:ℝ) ≤ _
    rw [div_le_iff₀ (by positivity),← rpow_add tp,
      show (0.00501:ℝ)+ -0.005 = 0.00001 by norm_num]
    exact Nat.floor_le (by positivity)
  have z : p.β / p.β + p.R / p.θ ≤ 2 * (t:ℝ)^(0.00501:ℝ) := by
    rw [div_self p.hb.ne',two_mul]
    exact add_le_add (one_le_rpow ht.le (by norm_num)) b
  apply le_trans (mul_le_mul z (h.vertex_projection hx) (cost_nn p.hq _) (by positivity))
  rw [mul_mul_mul_comm,← rpow_add tp]
  norm_num

theorem eventual_min_degree_of_rates (δ : ℝ) (hd : 0 < δ) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data), Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ x ∈ d.O, ε*t/4 ≤ (neighbours d x).card := by
  filter_upwards [rates₀.degree] with t large
  intro ht p F U d h high x hx
  have tp : 0 < (t:ℝ) := by linarith
  change 24/ε ≤ (t:ℝ)^(0.0001:ℝ) at large
  have small := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
    (rpow_nonneg tp.le 0.9999)
  rw [mul_right_comm _ ε,← rpow_add tp,show (0.0001:ℝ)+0.9999=1 by norm_num,rpow_one] at small
  have ht' : 0 < p.θ := rpow_pos_of_pos tp _
  have m := h.degree ht' hx
  have live : x ∈ d.live := mem_union_left _ hx
  have z := h.marks_bound live
  have e := h.vertex_loss live
  change value p d - lossBound p p.β (project {x} d.E) ≤
    1 + (neighbours d x).card + (t:ℝ) + (incident d x).card at m
  linarith only [high,m,z,e,small,one_le_rpow ht.le (by norm_num : (0:ℝ) ≤ 0.9999),
    rpow_le_rpow_of_exponent_le ht.le (by norm_num : (0.03521:ℝ) ≤ 0.9999)]

theorem eventual_min_degree (δ : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data), Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ x ∈ d.O, ε*t/4 ≤ (neighbours d x).card :=
  eventual_min_degree_of_rates δ hd he (WeightRates.fixed hd he)

end
end AHC.State
