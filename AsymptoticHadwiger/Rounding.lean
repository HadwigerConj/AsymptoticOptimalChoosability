import AsymptoticHadwiger.RoundCount
namespace AHC.Matching
open Real Coin
noncomputable section
variable {y q l x : ℝ} {r : ℕ}

theorem round_bounds (hy : 100 ≤ y) (pr : 1 ≤ r) (hr : (r:ℝ) ≤ y) :
    Bounds r (1/y^200) (1+1/y^10) (1/y^16) (y^90) (1/y^40) (1-1/y^9) := by
  have py : 0 < y := by linarith
  refine ⟨pr,by positivity,by positivity,by positivity,
    sub_nonneg.mpr (near hy (by decide : 0 < 9)).2,?_,
    fun _ _ => expectation_limit hy hr, fun _ => rate_limit hy hr,
    fun _ _ => small_risk hy hr pr⟩
  intro q l pq hq pl hl
  have g : y^90 ≤ (y^90)^2 :=
    le_self_pow₀ (by linarith only [large hy (by decide : 0 < 90)]) (by decide)
  exact (mul_le_mul_of_nonneg_right g (by positivity)).trans (variance_coeff hy hr pq hq pl hl)

open Filter State
variable {α : Type} [DecidableEq α] {F : Finset α} {V : Names} {e : α → Names}
  {a : α → ℝ}

theorem round_at (hy : 100 ≤ y) (pr : 1 ≤ r) (hr : (r:ℝ) ≤ y)
    (s : Fractional V F e a r (1/y^1000)) :
    ∃ μ, Law F e a (1/y^8) μ := by
  have py : 0 < y := by linarith
  exact (round_bounds hy pr hr).round s (by positivity)
    (steps_growth hy) (steps_error hy) (steps_gain hy)

theorem reciprocal (y : ℝ) (py : 0 < y) (n : ℕ) :
    1 / (y^(0.00001:ℝ))^n = y^(-(0.00001*(n:ℝ))) := by
  rw [rpow_neg py.le,rpow_mul py.le,rpow_natCast,one_div]

/-- Lemma 31, allowing different edge sizes and singleton degrees below
one. There is no restriction on the number of vertices or parallel edges. -/
theorem rounding : ∀ᶠ t : ℕ in atTop,
    ∀ {α : Type} [DecidableEq α] {V : Names} {F : Finset α} {e : α → Names} {a : α → ℝ}
      {r : ℕ}, 1 ≤ r → (r:ℝ) ≤ (t:ℝ)^(0.00001:ℝ) →
      Fractional V F e a r ((t:ℝ)^(-0.01:ℝ)) →
        ∃ μ, Law F e a ((t:ℝ)^(-0.00008:ℝ)) μ := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001)
    ).eventually_ge_atTop 100),lim.eventually_gt_atTop 1] with t hy big
  intro α inst V F e a r pr hr s
  change 1 < (t:ℝ) at big
  have py := zero_lt_one.trans big
  have q := reciprocal t py 1000
  have b := reciprocal t py 8
  rw [show -(0.00001*((1000:ℕ):ℝ)) = -0.01 by norm_num] at q
  rw [show -(0.00001*((8:ℕ):ℝ)) = -0.00008 by norm_num] at b
  rw [← q] at s
  rw [← b]
  exact round_at hy pr hr s
end
end AHC.Matching
