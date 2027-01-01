import AsymptoticHadwiger.SamplingRates
import AsymptoticHadwiger.Rounding

/-! Numerical inputs to the weighted argument. At fixed precision the filter
is atTop. For (17.1) the same argument runs at a single value of t. -/
namespace AHC.Matching
open State
noncomputable section

/-- Version sufficient for the separator, allowing mixed edge sizes and
degrees below one. -/
def Rounds (t : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] {V : Names} {F : Finset α} {e : α → Names} {a : α → ℝ},
    V.card ≤ t^2 →
    Fractional V F e a ⌊(t:ℝ)^(0.00001:ℝ)⌋₊ ((t:ℝ)^(-0.01:ℝ)) →
    ∃ ν, Law F e a ((t:ℝ)^(-0.00007:ℝ)) ν
end
end AHC.Matching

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

namespace AHC.State
open Filter Real
noncomputable section
namespace Sample.Shapes
def factor (k : ℕ) := Fintype.card
  (Finset (Fin k) × Finset (Fin k × Fin k) × Finset (Fin k × Fin k))

end Sample.Shapes
open Sample

structure WeightRates (δ ε : ℝ) (𝓕 : Filter ℕ) : Prop where
  large : ∀ᶠ t : ℕ in 𝓕, 1 < t
  matching : ∀ᶠ t : ℕ in 𝓕, Matching.Rounds t
  room : ∀ hd : 0 < δ, δ ≤ 0.01 → ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ), Room (paperParams δ hd t ht)
  big : ∀ᶠ t : ℕ in 𝓕, 3000 ≤ scale t
  one : ∀ᶠ t : ℕ in 𝓕, 1 ≤ scale t
  pattern : ∀ᶠ t : ℕ in 𝓕, 2^⌈6/δ⌉₊ ≤ scale t
  oneMore : ∀ᶠ t : ℕ in 𝓕, 2^(⌈6/δ⌉₊+1) ≤ scale t
  twoMore : ∀ᶠ t : ℕ in 𝓕, 2^(⌈6/δ⌉₊+2) ≤ scale t
  twice : ∀ᶠ t : ℕ in 𝓕, 2^(⌈6/δ⌉₊+⌈6/δ⌉₊) ≤ scale t
  both : ∀ᶠ t : ℕ in 𝓕, 2^(⌈6/δ⌉₊+⌈6/δ⌉₊+3) ≤ scale t
  before : ∀ᶠ t : ℕ in 𝓕, 2^(⌈6/δ⌉₊+3+2*⌈7/δ^2⌉₊) ≤ scale t
  ends : ∀ᶠ t : ℕ in 𝓕, 2^(⌈(1+(1+δ))/((1+δ)-1)⌉₊+2) ≤ scale t
  first : ∀ᶠ t : ℕ in 𝓕, 3^⌈7/δ^2⌉₊*2 ≤ scale t
  second : ∀ᶠ t : ℕ in 𝓕, 3^⌈19/δ^2⌉₊ * 2 ≤ scale t
  four : ∀ᶠ t : ℕ in 𝓕, 4/ε ≤ scale t
  eight : ∀ᶠ t : ℕ in 𝓕, 8/ε ≤ scale t
  margin : ∀ᶠ t : ℕ in 𝓕, max 2 (100/ε) ≤ (t:ℝ)^(0.000005:ℝ)
  interior : ∀ᶠ t : ℕ in 𝓕, 80/ε ≤ (t:ℝ)^(0.000005:ℝ)
  degree : ∀ᶠ t : ℕ in 𝓕, 24/ε ≤ (t:ℝ)^(0.0001:ℝ)
  ordinary : ∀ᶠ t : ℕ in 𝓕, 6/ε ≤ (t:ℝ)^(0.0001:ℝ)
  common : ∀ᶠ t : ℕ in 𝓕, 80/ε ≤ (t:ℝ)^(0.0001:ℝ)
  twin : ∀ᶠ t : ℕ in 𝓕, 16/ε ≤ (t:ℝ)^(0.0001:ℝ)
  square : ∀ᶠ t : ℕ in 𝓕, 2 ≤ (t:ℝ)^(0.5:ℝ)
  tenth : ∀ᶠ t : ℕ in 𝓕, 4 ≤ (t:ℝ)^(0.1:ℝ)
  insert : ∀ᶠ t : ℕ in 𝓕, 4/ε ≤ (t:ℝ)^(0.004:ℝ)
  rows : ∀ᶠ t : ℕ in 𝓕, 16/δ ≤ (t:ℝ)^(δ^2/25:ℝ)
  levels : ∀ᶠ t : ℕ in 𝓕, 6 ≤ (t:ℝ)^(δ^2/25:ℝ)
  loss : ∀ᶠ t : ℕ in 𝓕, 9/ε ≤ (t:ℝ)^(3*δ^2/100:ℝ)
  floor : ∀ᶠ t : ℕ in 𝓕, 2 ≤ (t:ℝ)^(0.0001:ℝ)
  shapes : let k := ⌈6/δ⌉₊
           ∀ᶠ t : ℕ in 𝓕, ((k:ℝ)+1)*Shapes.factor k ≤ (t:ℝ)^(0.0005:ℝ)

theorem WeightRates.fixed {δ ε : ℝ} (hd : 0 < δ) (_he : 0 < ε) :
    WeightRates δ ε atTop := by
  have pow (a g : ℝ) (pos : 0 < g) : ∀ᶠ t : ℕ in atTop, a ≤ (t:ℝ)^g :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop pos).eventually_ge_atTop a)
  constructor
  · exact eventually_gt_atTop _
  · exact Matching.rounds_eventually
  · exact eventual_room δ
  all_goals first | exact scale_large _ | (apply pow; positivity)

end
end AHC.State
