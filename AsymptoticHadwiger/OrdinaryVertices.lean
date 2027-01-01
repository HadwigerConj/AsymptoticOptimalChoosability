import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.LabelColouring
import AsymptoticHadwiger.MinimumDegree

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open Real Filter
variable {δ ε : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}

theorem palette_room (hd : 0 < δ) (hs : δ ≤ 0.01) (ht : 1 < (t:ℝ))
    (large : 4 ≤ (t:ℝ)^(0.1:ℝ)) (n : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) :
    PaletteRoom (paperParams δ hd t ht) U ((t:ℝ)^(0.9999:ℝ)) ((t:ℝ)^(0.2:ℝ)) := by
  let p := paperParams δ hd t ht
  have pos : 0 < (t:ℝ) := by linarith
  have k : p.q * (t:ℝ)^(0.9999:ℝ) = (t:ℝ)^(0.9699:ℝ) := by
    change (t:ℝ)^(-0.03:ℝ) * _ = _
    rw [← rpow_add pos]
    norm_num
  have r : (p.R:ℝ) ≤ (t:ℝ)^(0.00001:ℝ) := Nat.floor_le (by positivity)
  have half : 2 * (p.R:ℝ) ≤ (t:ℝ)^(0.9699:ℝ) := by
    apply le_trans (mul_le_mul (by linarith : 2 ≤ (t:ℝ)^(0.1:ℝ)) r (by positivity) (by positivity))
    rw [← rpow_add pos]
    exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
  have unit := rpow_pos_of_pos pos (0.9699:ℝ)
  refine ⟨rpow_pos_of_pos pos _,by positivity,rpow_nonneg pos.le _,?_,?_,?_⟩
  · rw [k]
    change (p.R:ℝ) < _
    linarith only [unit,half]
  · rw [k]
    change (p.R:ℝ) * (U.card * (t:ℝ)^(0.0002:ℝ)) ≤ ((t:ℝ)^(0.9699:ℝ)-p.R)*_
    apply le_trans (mul_le_mul r (mul_le_mul_of_nonneg_right n (by positivity))
      (by positivity) (by positivity))
    have e : 4 * (t:ℝ)^(0.00001:ℝ) * (t:ℝ)^(1+δ^2/100) * (t:ℝ)^(0.0002:ℝ) ≤
        (t:ℝ)^(0.9699:ℝ) * (t:ℝ)^(0.2:ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right large (by positivity)) (by positivity)) (by positivity))
      simp only [← rpow_add pos]
      exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
    linarith only [e,mul_le_mul_of_nonneg_right half (rpow_nonneg pos.le 0.2)]
  · change (p.R:ℝ) * ((t:ℝ)^(0.0002:ℝ)+(t:ℝ)^(0.2:ℝ)) ≤
      (t:ℝ)^(0.9999:ℝ) * ((t:ℝ)^(-0.03:ℝ) * (t:ℝ)^(-0.005:ℝ))
    have u : (t:ℝ)^(0.0002:ℝ)+(t:ℝ)^(0.2:ℝ) ≤ (t:ℝ)^(0.1:ℝ)*(t:ℝ)^(0.2:ℝ) := by
      apply le_trans (b := 2 * (t:ℝ)^(0.2:ℝ))
      · rw [two_mul]
        exact add_le_add (rpow_le_rpow_of_exponent_le ht.le (by norm_num)) le_rfl
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    apply le_trans (mul_le_mul r u (by positivity) (by positivity))
    simp only [← rpow_add pos]
    exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)

theorem Extremal.label_weight (h : Extremal (paperParams δ hd t ht) F U d)
    (hs : δ ≤ 0.01) (large : 4 ≤ (t:ℝ)^(0.1:ℝ)) (n : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) :
    ∑ x ∈ d.L, d.w x ≤ t + 2*(t:ℝ)^(0.9999:ℝ) + 1 := by
  let C := range (t + ⌈2 * (t:ℝ)^(0.9999:ℝ)⌉₊)
  have card : (C.card:ℝ) = t + (⌈2 * (t:ℝ)^(0.9999:ℝ)⌉₊:ℝ) := by
    simp [C]
  obtain ⟨f,a⟩ := h.paint_labels (C := C) (palette_room hd hs ht large n) (by
    intro x hx
    rw [card]
    change (t:ℝ)^(0.9999:ℝ) + t + _ ≤ _
    linarith only [h.marks_bound (mem_union_right _ hx),Nat.le_ceil (2 * (t:ℝ)^(0.9999:ℝ))])
    Subset.rfl
  apply (a.labels_bound h.toValid).trans
  rw [card]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (t:ℝ)^(0.9999:ℝ))]

theorem ordinary_nonempty_of_rates (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → d.O.Nonempty := by
  filter_upwards [rates₀.ordinary, rates₀.tenth] with t large b
  intro ht p F U d n h high
  by_contra bad
  simp only [value,not_nonempty_iff_eq_empty.mp bad,sum_empty,zero_div,add_zero] at high
  have tp : 0 < (t:ℝ) := by linarith
  change 6/ε ≤ (t:ℝ)^(0.0001:ℝ) at large
  have small := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
    (rpow_nonneg tp.le 0.9999)
  rw [mul_right_comm _ ε,← rpow_add tp,show (0.0001:ℝ)+0.9999=1 by norm_num,rpow_one] at small
  linarith only [h.label_weight hs b n,high,small,
    one_le_rpow ht.le (by norm_num : (0:ℝ) ≤ 0.9999)]

theorem ordinary_nonempty (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → d.O.Nonempty :=
  ordinary_nonempty_of_rates δ hd hs he (WeightRates.fixed hd he)

end
end AHC.State
