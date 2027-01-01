import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.CutContradiction

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}

open Real Filter
variable {δ ε : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}


theorem big_margin_of_rates (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let D := (t:ℝ)^(0.99998:ℝ)
    100*D ≤ p.β*(ε*t) ∧ 100*D ≤ ε*t ∧
    1 ≤ (p.R:ℝ)*p.β ∧ 2*(t:ℝ)^(-0.029:ℝ) ≤ (t:ℝ)^(-0.01:ℝ) := by
  filter_upwards [rates₀.margin] with t b
  intro ht p D
  have tp : 0 < (t:ℝ) := by linarith
  change max 2 (100/ε) ≤ (t:ℝ)^(0.000005:ℝ) at b
  obtain ⟨big,le⟩ := max_le_iff.mp b
  have m : 100*D ≤ p.β*(ε*t) := by
    have u := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp le) (rpow_nonneg tp.le 0.99998)
    rw [mul_right_comm _ ε,← rpow_add tp] at u
    change _ ≤ (t:ℝ)^(-(δ^2/25))*(ε*t)
    rw [mul_left_comm,mul_comm ε]
    apply u.trans
    apply mul_le_mul_of_nonneg_right _ he.le
    have z := rpow_le_rpow_of_exponent_le ht.le
      (show (0.000005:ℝ) + 0.99998 ≤ -(δ^2/25)+1 by nlinarith)
    rwa [rpow_add tp _ 1,rpow_one] at z
  have one : p.β ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht.le (by nlinarith)
  refine ⟨m,m.trans (mul_le_of_le_one_left (by positivity) one),?_,?_⟩
  · have u : 2*(t:ℝ)^(δ^2/25) ≤ (t:ℝ)^(0.00001:ℝ) := by
      apply (mul_le_mul_of_nonneg_right big (rpow_nonneg tp.le _)).trans
      rw [← rpow_add tp]
      exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
    change 1 ≤ (⌊(t:ℝ)^(0.00001:ℝ)⌋₊:ℝ) * (t:ℝ)^(-(δ^2/25))
    rw [rpow_neg tp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    linarith only [Nat.lt_floor_add_one ((t:ℝ)^(0.00001:ℝ)),
      one_le_rpow ht.le (by positivity : 0 ≤ δ^2/25),u]
  · apply (mul_le_mul_of_nonneg_right big (rpow_nonneg tp.le _)).trans
    rw [← rpow_add tp]
    exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)

theorem big_margin (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let D := (t:ℝ)^(0.99998:ℝ)
    100*D ≤ p.β*(ε*t) ∧ 100*D ≤ ε*t ∧
    1 ≤ (p.R:ℝ)*p.β ∧ 2*(t:ℝ)^(-0.029:ℝ) ≤ (t:ℝ)^(-0.01:ℝ) :=
  big_margin_of_rates δ hd hs he (WeightRates.fixed hd he)

theorem row_errors (h : Extremal (paperParams δ hd t ht) F U d)
    (hs : δ ≤ 0.01) (r : Row (paperParams δ hd t ht) d P) :
    let p := paperParams δ hd t ht
    let D := (t:ℝ)^(0.99998:ℝ)
    ((blocked d P).card:ℝ) ≤ D ∧ cost p.q (project P d.E) ≤ 2*D ∧
      p.R * cost p.q (project P d.E) / p.θ ≤ 2*D := by
  intro p D
  have tp : 0 < (t:ℝ) := by linarith
  have sz : (P.card:ℝ) ≤ (t:ℝ)^(δ^2/25) := by
    have b := h.row_size r
    change (P.card:ℝ) * (t:ℝ)^(-(δ^2/25)) ≤ 1 at b
    rwa [rpow_neg tp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at b
  have u : cost p.q (project P d.E) ≤ 2*(t:ℝ)^(0.031:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < p.q from rpow_pos_of_pos tp _)
    apply (h.project_cost r.sub r.pass).trans
    have z : p.ρ + p.θ ≤ 2 * (t:ℝ)^(0.0002:ℝ) := by
      rw [two_mul]
      change (t:ℝ)^(0.0002:ℝ) + (t:ℝ)^(-0.005:ℝ) ≤ _
      exact add_le_add le_rfl (rpow_le_rpow_of_exponent_le ht.le (by norm_num))
    have rho : 0 ≤ p.ρ := rpow_nonneg tp.le _
    apply (mul_le_mul sz z (add_nonneg rho p.ht) (by positivity)).trans
    change _ ≤ (t:ℝ)^(-0.03:ℝ)*_
    rw [mul_left_comm,mul_left_comm ((t:ℝ)^(-0.03:ℝ)),← rpow_add tp,← rpow_add tp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le (by nlinarith)) (by norm_num)
  refine ⟨?_,u.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le
    (by norm_num : (0.031:ℝ) ≤ 0.99998)) (by norm_num)),?_⟩
  · apply (blocked_bound (P := P) (fun _ i => h.marks_bound (r.sub i))).trans
    apply (mul_le_mul_of_nonneg_right sz (by positivity)).trans
    rw [← rpow_add tp]
    exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
  · have rr : (p.R:ℝ) ≤ (t:ℝ)^(0.00001:ℝ) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ (show 0 < p.θ from rpow_pos_of_pos tp _)]
    apply (mul_le_mul rr u (cost_nn p.hq _) (by positivity)).trans
    change _ ≤ 2*(t:ℝ)^(0.99998:ℝ)*(t:ℝ)^(-0.005:ℝ)
    rw [mul_left_comm,mul_assoc,← rpow_add tp,← rpow_add tp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le (by norm_num)) (by norm_num)
end Boundary

end
end AHC.State
