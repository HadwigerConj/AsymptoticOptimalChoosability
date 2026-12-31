import AsymptoticHadwiger.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace AHC.State
open Finset AHC.Path
noncomputable section

open Real Filter

/-- The parameters at the start of Section 2. -/
def paperParams (δ : ℝ) (hd : 0 < δ) (t : ℕ) (ht : 1 < (t : ℝ)) : Params where
  t := t
  R := ⌊(t:ℝ) ^ (0.00001 : ℝ)⌋₊
  u := ⌈(t:ℝ) ^ (6*(δ^2/25))⌉₊
  q := (t:ℝ) ^ (-0.03 : ℝ)
  θ := (t:ℝ) ^ (-0.005 : ℝ)
  ρ := (t:ℝ) ^ (0.0002 : ℝ)
  β := (t:ℝ) ^ (-(δ^2/25))
  ξ := (t:ℝ) ^ (-0.9999 : ℝ)
  τ := (t:ℝ) ^ (-0.00001 : ℝ)
  L := 2 + δ
  hq := by positivity
  one := rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
  ht := by positivity
  small := by
    have tp : 0 < (t:ℝ) := by linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity : 0 ≤ (t:ℝ) ^ (0.00001 : ℝ))) (by positivity))
    rw [← rpow_add tp]
    exact rpow_lt_one_of_one_lt_of_neg ht (by norm_num)
  hb := rpow_pos_of_pos (by linarith) _
  hx := by positivity
  ha := by positivity
  hu := lt_of_lt_of_le (rpow_pos_of_pos (by linarith : (0:ℝ) < t) _) (Nat.le_ceil _)
  hl := by linarith

theorem eventual_room (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t : ℝ), Room (paperParams δ hd t ht) := by
  let η := δ^2/25
  have hp : 0 < η := by unfold η; positivity
  have he : 0 < 0.00001 - η := by
    unfold η
    nlinarith
  have lim : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big (z : ℝ) (hz : 0 < z) : ∀ᶠ t : ℕ in atTop, 10 ≤ (t:ℝ)^z :=
    lim.eventually ((tendsto_rpow_atTop hz).eventually_ge_atTop 10)
  filter_upwards [big 0.005 (by norm_num),big _ he,big (5*η) (by positivity)]
    with t h1 h2 h3
  intro ht
  have tp : 0 < (t:ℝ) := by linarith
  refine ⟨?_,?_,?_⟩
  · change (t:ℝ)^(-0.005:ℝ) ≤ 1/10
    rw [rpow_neg tp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  · change (t:ℝ)^(-0.00001:ℝ) ≤ (t:ℝ)^(-η)/10
    have l := mul_le_mul_of_nonneg_left h2 (rpow_nonneg tp.le (-0.00001))
    rw [← rpow_add tp, show (-0.00001:ℝ) + (0.00001 - η) = -η by ring] at l
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 10)).mpr l
  · change 1 / (⌈(t:ℝ)^(6*η)⌉₊ : ℝ) ≤ (t:ℝ)^(-η)/10
    apply (one_div_le_one_div_of_le (rpow_pos_of_pos tp _) (Nat.le_ceil _)).trans
    rw [one_div,← rpow_neg tp.le,le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    have l := mul_le_mul_of_nonneg_left h3 (rpow_nonneg tp.le (-(6*η)))
    rw [← rpow_add tp,show -(6*η) + 5*η = -η by ring] at l
    exact l

theorem eventual_full_growth (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t : ℝ),
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data) (T Y : Names),
    Extremal p F U d → T ⊆ d.O → Joined d.G T → Y.Nonempty → Y ⊆ T →
    (((∀ i ∈ d.A, ∃ x ∈ T, d.G.Adj x i) ∧ Row p d Y) ∨
      ∃ i ∈ d.A, (∃ x ∈ T, d.G.Adj x i) ∧ Row p d (insert i Y)) →
    (2+δ) * (∑ x ∈ Y, rounded p d x) + (t:ℝ)^(-(δ^2/25)) * T.card <
      ∑ x ∈ T, rounded p d x := by
  filter_upwards [eventual_room δ hd hs] with t hr
  intro ht p F U d T Y h sub j ne ins test
  exact full_growth h (hr ht) sub j ne ins test

end
end AHC.State
