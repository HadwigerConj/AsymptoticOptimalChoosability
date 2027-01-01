import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.WeightClasses
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace Classes

open Filter Real

theorem class_count (hs : δ ≤ 1/100) (hd : 0 < δ) (ht : 1 < (t:ℝ)) :
    (t:ℝ)^(8*(δ^2/25)) ≤ scale t := by
  exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)

theorem supply_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∃ C κ, Groups p d (scale t) δ C κ := by
  filter_upwards [rates₀.big,level_limit_of_rates hd rates₀] with t big lim
  intro ht p F U d ext sz
  obtain ⟨nr,rho,rank,_,_,u⟩ := scale_budget hd (by linarith only [hs]) ht big sz
  have s (a : ℝ) := split_scale big ext nr rho rank u (test_bounds hd ht big u)
    (show level p d a ⊆ d.O from filter_subset _ _)
  choose W sub loss D count part using s
  have bound := lim ht ext
  apply assign big D W sub part count loss _ bound
  have g : (1:ℝ) ≤ ⌈1/p.β⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr (one_div_pos.mpr p.hb)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) g).trans
    (bound.trans (class_count hs hd ht))

theorem supply (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∃ C κ, Groups p d (scale t) δ C κ :=
  supply_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end Classes
end
end AHC.State.Sample
