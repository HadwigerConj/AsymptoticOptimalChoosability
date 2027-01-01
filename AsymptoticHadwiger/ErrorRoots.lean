import AsymptoticHadwiger.ErrorSearchRates
import AsymptoticHadwiger.ErrorPreparation

/-! Choosing roots and bounding their contribution to the demand. -/
namespace AHC.Levels
open Finset Real AHC.Quantitative
noncomputable section
variable {ξ r H₀ : ℝ} {t : ℕ}

theorem root_budget_finite {K : ℝ} (p : 0 < K) (a : 0 < r) (b : ξ ≤ 1) (nn : 0 ≤ ξ)
    (B₀ : Budget H₀ t) (sr : Size H₀ r 1) (sk : Size H₀ K 6) :
    ∀ d : ℕ, (d:ℝ) ≤ K*log t →
      let q := (t:ℝ)^(1-r/10)
      q + (d+1:ℝ)*((1+ξ)*t+q) ≤ (t:ℝ)^(r/5)*q := by
  have big := B₀.log_one
  have ht := B₀.pos
  have a₀ := (B₀.num 4).add ((B₀.num 3).mul sk)
  have g := B₀.log_gap a₀.pos zero_lt_one (B₀.upper (a₀.div (B₀.num 1)))
    (show 1/log (log t) ≤ 1+r/10-1 by linarith only [B₀.lower (sr.div (B₀.num 10))])
  intro d l q
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have tp := zero_lt_one.trans_le one
  have small : q ≤ (t:ℝ) :=
    (rpow_le_rpow_of_exponent_le one
      (show 1-r/10 ≤ (1:ℝ) by linarith only [a])).trans (rpow_one _).le
  have eq : (t:ℝ)^(r/5)*q = (t:ℝ)^(1+r/10) := by
    unfold q
    rw [← rpow_add tp]
    ring_nf
  rw [eq]
  rw [rpow_one,one_mul] at g
  have bound : (1+ξ)*t+q ≤ 3*t := by
    linarith only [small,mul_le_mul_of_nonneg_right b tp.le]
  have cost := mul_le_mul (add_le_add l (by exact big : 1 ≤ log (t:ℝ))) bound
    (by unfold q; positivity) (by have h := log_natCast_nonneg t; positivity)
  linarith only [small,cost,g,mul_le_mul_of_nonneg_left
    (show 1 ≤ log (t:ℝ) from big) tp.le]

end
end AHC.Levels

namespace AHC.Schedule
open Real Finset Levels Local AHC.Quantitative
noncomputable section
open scoped Classical
variable {H₀ : ℝ} {t : ℕ} (u : Schedule) (i : Fin u.L)

theorem roots_finite {K : ℝ} (k : 0 < K)
    (s₀ : AHC.Quantitative.Scales H₀ u) (B₀ : Budget H₀ t) (sk : Size H₀ K 6) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} {l : V → ℕ}
      {D q d : ℕ} {x : V}, Levelled (u.scales D) G l t → F ≤ G →
      (d:ℝ) ≤ K*log t → (∀ y ∈ ball F d x, l y ≤ q) →
      Nonempty (u.Roots i G l q t (ball F d x)) := by
  have ht := B₀.pos
  have budget := root_budget_finite k (u.r_pos i) (by linarith only [u.small] : u.ξ ≤ 1)
    u.pos.le B₀ (s₀.ratio i) sk
  intro V _ _ G F l D q d x level sub rad low
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨J,⟨R⟩,ok⟩ := u.higher i level q
  have one := one_le_rpow tp (div_nonneg (u.r_pos i).le (by norm_num : (0:ℝ) ≤ 5))
  obtain ⟨Z,s,c,b,f⟩ := root_selection (mem_ball.mpr (Local.self (v := x) (r := d) (F := F)))
    (paths_to_ball sub x d) (U := upper l (q+u.H i))
    (fun Z m n a => (ok Z (fun y w => low y (m w)) n a).1)
    (by positivity) one (budget d rad)
  obtain ⟨size,dense,common⟩ := ok Z (fun y w => low y (s w)) c b
  refine ⟨⟨J,R,front G Z (upper l (q+u.H i)),filter_subset _ _,size,dense,common,?_,f⟩⟩
  intro y w
  obtain ⟨_,z,m,e⟩ := mem_filter.mp w
  exact ⟨z,s m,e⟩

theorem neighbour_error_finite
    (s₀ : AHC.Quantitative.Scales H₀ u) (B₀ : Budget H₀ t) :
    u.τ*t + (t:ℝ)^(1-u.r i/10) + ⌈u.ξ^2*t⌉₊ ≤ u.ξ*t := by
  have p := u.pos
  have a : u.τ ≤ u.ξ^2 :=
    pow_le_pow_of_le_one p.le (by linarith only [u.small]) (by decide : 2 ≤ 50)
  have small : u.ξ^2 ≤ u.ξ/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left u.small.le p.le,sq_nonneg u.ξ,p]
  have d : 0 < u.ξ/4 := by positivity
  have price := B₀.upper (s₀.xi.div (s₀.num 4)).recip
  have h := B₀.compare d price (show 1/log (log t) ≤ 1-(1-u.r i/10) by
    linarith only [B₀.lower ((s₀.ratio i).div (s₀.num 10))])
  have g := B₀.compare d price (show 1/log (log t) ≤ 1-0 by simpa using B₀.lower (s₀.num 1))
  rw [rpow_one] at h g
  rw [rpow_zero] at g
  have n := Nat.cast_nonneg (α:=ℝ) t
  linarith only [h,g,mul_le_mul_of_nonneg_right a n,mul_le_mul_of_nonneg_right small n,
    Nat.ceil_lt_add_one (show 0 ≤ u.ξ^2*t by positivity)]

end
end AHC.Schedule
