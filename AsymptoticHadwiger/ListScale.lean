import AsymptoticHadwiger.TokenFamily
import AsymptoticHadwiger.Separation
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real
variable {S : Finset V} {L ξ : ℝ} {W : Finset (V → ℝ)}

open Filter
variable {η c φ ψ : ℝ}

structure Scale (t : ℕ) (η ξ ψ c : ℝ) : Prop where
  time : 0 < t
  sample : 0 < ψ
  loss : 6 ≤ ξ*ψ*(t:ℝ)^η
  point : 1+10*ξ ≤ 100*ξ*ψ*(t:ℝ)^(c/1000)

theorem scale (he : 0 < η) (hc : 0 < c) (hd : 0 < ξ) (hp : 0 < φ) :
    ∀ᶠ t : ℕ in atTop, ∀ ψ : ℝ, φ * (log t)^(-2/ξ) ≤ ψ → Scale t η ξ ψ c := by
  let d := min η (c/1000)
  have pd : 0 < d := by unfold d; positivity
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop (2/ξ) pd).def
    (show 0 < ξ*φ/(6+10*ξ) by positivity)
  filter_upwards [lim.eventually (eventually_gt_atTop 1),lim.eventually small] with t ht lg
  intro ψ low
  change 1 < (t:ℝ) at ht
  have pt := zero_lt_one.trans ht
  have lp := log_pos ht
  rw [neg_div,rpow_neg lp.le] at low
  have pos : 0 < ψ := lt_of_lt_of_le (by positivity) low
  change ‖(log (t:ℝ))^(2/ξ)‖ ≤ _ * ‖(t:ℝ)^d‖ at lg
  rw [Real.norm_of_nonneg (rpow_nonneg lp.le _),Real.norm_of_nonneg (rpow_nonneg pt.le _),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at lg
  have b : 6+10*ξ ≤ ξ*ψ*(t:ℝ)^d := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low hd.le)
      (rpow_nonneg pt.le d))
    rw [show ξ*(φ*((log (t:ℝ))^(2/ξ))⁻¹)*(t:ℝ)^d = ξ*φ*(t:ℝ)^d/(log (t:ℝ))^(2/ξ)
      by ring,le_div_iff₀ (by positivity)]
    linarith only [lg]
  have above (x : ℝ) (l : d ≤ x) := b.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le ht.le l) (mul_nonneg hd.le pos.le))
  exact ⟨by exact_mod_cast pt,pos,by linarith only [hd,above η (min_le_left _ _)],
    by linarith only [hd,above (c/1000) (min_le_right _ _)]⟩

theorem Scale.rounding (s : Scale t η ξ ψ c) (hd : 0 < ξ)
    {n : ℕ} (sz : (n:ℝ) ≤ (t:ℝ)^(1+η)) (hm : (t:ℝ)^(2*η) ≤ m) :
    6*n/(m:ℝ) ≤ ξ*ψ*t := by
  have pt : 0 < (t:ℝ) := by exact_mod_cast s.time
  have pm := (rpow_pos_of_pos pt _).trans_le hm
  have ps := s.sample
  apply (div_le_iff₀ pm).mpr
  calc
    _ ≤ 6*(t:ℝ)^(1+η) := by gcongr
    _ ≤ ξ*ψ*(t:ℝ)^η*(t:ℝ)^(1+η) := by gcongr; exact s.loss
    _ = ξ*ψ*t*(t:ℝ)^(2*η) := by
      rw [mul_assoc (ξ*ψ),← rpow_add pt,show η+(1+η) = 1+2*η by ring,
        rpow_add pt,rpow_one,mul_assoc]
      ring
    _ ≤ _ := by gcongr

theorem Scale.prob (s : Scale t η ξ ψ c) (hd : 0 < ξ) {n : ℝ} (len : 100*ξ*ψ*t ≤ n) :
    (1+10*ξ)/n ≤ (t:ℝ)^(-1+c/1000) := by
  have pt : 0 < (t:ℝ) := by exact_mod_cast s.time
  have ps := s.sample
  have pn : 0 < n := lt_of_lt_of_le (by positivity) len
  apply (div_le_iff₀ pn).mpr
  apply s.point.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left len (by positivity : 0 ≤ (t:ℝ)^(-1+c/1000)))
  rw [rpow_add pt,rpow_neg_one]
  exact le_of_eq (by field_simp)
end
end AHC.Tokens
