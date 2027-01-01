import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.CompareCover
import AsymptoticHadwiger.GrowthParameters

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open Real Filter
variable {e : Data} {a K δ ε : ℝ}

theorem Valid.value_card (v : Valid p F U d) : value p d ≤ U.card := by
  have eq : value p d = ∑ i ∈ d.live, due p d i * d.w i := (v.sum_due _).symm
  rw [eq]
  apply (sum_le_sum (s := d.live) (fun _ hi => v.due_le hi)).trans
  simpa using (Nat.cast_le.mpr (card_le_card v.live_sub) : (d.live.card:ℝ) ≤ U.card)

theorem adjustment_gain (same : cost p.q e.E = cost p.q d.E) (cert : e.cert = d.cert)
    (marks : e.marks.card ≤ d.marks.card) (active : e.A.card ≤ p.t)
    (drop : a + e.live.card + e.O.card ≤ (d.live.card:ℝ) + d.O.card) :
    score p U d - adjustment p U e ≤ value p d - p.β*a + p.τ*p.t := by
  have b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr marks) p.hx
  have c := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr active) p.ha
  rw [score_eq]
  unfold adjustment
  rw [same,cert]
  linarith only [b,c,mul_le_mul_of_nonneg_left drop p.hb.le,
    mul_nonneg p.ha (Nat.cast_nonneg (α := ℝ) d.A.card)]

theorem interior_rates_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let L := (t:ℝ)^(δ^2/25)
    let z := (t:ℝ)^(-0.001:ℝ)
    p.τ ≤ p.β * ε/20 ∧
      2*(2*(t:ℝ)^(1+δ^2/100))*(L^2*z) ≤ ε*t/20 := by
  filter_upwards [rates₀.interior] with t b
  intro ht p L z
  have tp : 0 < (t:ℝ) := by linarith
  change 80/ε ≤ (t:ℝ)^(0.000005:ℝ) at b
  have big := (div_le_iff₀ he).mp b
  constructor
  · have y := mul_le_mul_of_nonneg_right big (rpow_nonneg tp.le (-0.00001))
    rw [mul_right_comm _ ε,← rpow_add tp] at y
    have e := rpow_le_rpow_of_exponent_le ht.le
      (show (0.000005:ℝ) + -0.00001 ≤ -(δ^2/25) by nlinarith)
    change (t:ℝ)^(-0.00001:ℝ) ≤ (t:ℝ)^(-(δ^2/25))*ε/20
    linarith only [y,mul_le_mul_of_nonneg_right e he.le,rpow_nonneg tp.le (-0.00001)]
  · have y := mul_le_mul_of_nonneg_right big (rpow_nonneg tp.le (0.999995))
    rw [mul_right_comm _ ε,← rpow_add tp,show (0.000005:ℝ)+0.999995 = 1 by norm_num,
      rpow_one] at y
    have c : (t:ℝ)^(1+δ^2/100) * (L^2*z) ≤ (t:ℝ)^(0.999995:ℝ) := by
      rw [sq L]
      unfold L z
      rw [← rpow_add tp,← rpow_add tp,← rpow_add tp]
      exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
    linarith only [y,c]

theorem interior_rates (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let L := (t:ℝ)^(δ^2/25)
    let z := (t:ℝ)^(-0.001:ℝ)
    p.τ ≤ p.β * ε/20 ∧
      2*(2*(t:ℝ)^(1+δ^2/100))*(L^2*z) ≤ ε*t/20 :=
  interior_rates_of_rates hd hs he (WeightRates.fixed hd he)

theorem Extremal.interior_cover {t : ℕ} {hd : 0 < δ} {ht : 1 < (t:ℝ)}
    (h : Extremal (paperParams δ hd t ht) F U d) (hs : δ ≤ 0.01)
    (v : Valid (paperParams δ hd t ht) F U e)
    (n : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) :
    let p := paperParams δ hd t ht
    let L := (t:ℝ)^(δ^2/25)
    let z := (t:ℝ)^(-0.001:ℝ)
    let K := value p d - p.β*a/2
    p.τ ≤ p.β * ε/20 → 2*(2*(t:ℝ)^(1+δ^2/100))*(L^2*z) ≤ ε*t/20 →
    ε*t/5 ≤ a → 0 ≤ a → 0 ≤ K →
    score p U d - adjustment p U e ≤ value p d - p.β*a + p.τ*p.t →
    (∀ Q, Row p e Q → (Q.card:ℝ)*p.β ≤ 1) →
    ∃ μ, FixedMass e.live (Row p e) (due p e) K μ ∧
      ∀ I ∈ tests p e, throughSet e.live μ I ≤ price ((t:ℝ)^(-0.029:ℝ)) I := by
  intro p L z K tau costB big nn pos adj len
  have tp : 0 < (t:ℝ) := by linarith
  have sz (Q) (r : Row p e Q) : (Q.card:ℝ) ≤ L := by
    have u := len Q r
    change (Q.card:ℝ) * (t:ℝ)^(-(δ^2/25)) ≤ 1 at u
    rwa [rpow_neg tp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at u
  have small : L*z ≤ 1 := by
    unfold L z
    rw [← rpow_add tp]
    exact rpow_le_one_of_one_le_of_nonpos ht.le (by nlinarith)
  have eq : p.q = (t:ℝ)^(-0.029:ℝ)*z := by
    unfold z
    rw [← rpow_add tp,show (-0.029:ℝ)+ -0.001 = -0.03 by norm_num]
    rfl
  apply h.spread_cover v pos sz (by positivity)
    (rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)) (rpow_nonneg tp.le _) small eq
  have u : K ≤ 2*(t:ℝ)^(1+δ^2/100) :=
    (sub_le_self _ (div_nonneg (mul_nonneg p.hb.le nn) (by norm_num))).trans
      (h.value_card.trans n)
  have b : 2*K*(L^2*z) ≤ ε*t/20 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num))
      (mul_nonneg (sq_nonneg _) (rpow_nonneg tp.le _))).trans costB
  rw [show p.t = t from rfl] at adj
  change score p U d - adjustment p U e + p.β * (2*K*(L^2*z)) ≤ K
  unfold K at b ⊢
  linarith only [adj,mul_le_mul_of_nonneg_left b p.hb.le,mul_le_mul_of_nonneg_left big p.hb.le,
    mul_le_mul_of_nonneg_right tau tp.le]

end
end AHC.State
