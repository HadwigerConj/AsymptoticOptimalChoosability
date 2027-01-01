import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.MinimumSample
import AsymptoticHadwiger.DualBox
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace Classes

open Real Filter

theorem levels (ext : Extremal p F U d) :
    ((d.O.image (rounded p d)).card:ℝ) ≤ p.u + 1 := by
  let R := range (⌊p.u⌋₊+1)
  have sub : d.O.image (rounded p d) ⊆ R.image (fun i : ℕ => (i:ℝ)/p.u) := by
    intro a m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    have live : x ∈ d.live := mem_union_left _ h
    have nn := mul_nonneg (ext.nn _ live) p.hu.le
    have le : d.w x * p.u ≤ p.u := mul_le_of_le_one_left p.hu.le (ext.toValid.le_one _ live)
    refine mem_image.mpr ⟨⌊d.w x * p.u⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono le)),?_⟩
    rw [rounded,if_pos h,← Int.natCast_floor_eq_floor nn,Int.cast_natCast]
  have b := (card_le_card sub).trans card_image_le
  unfold R at b
  rw [card_range] at b
  exact (Nat.cast_le.mpr b).trans (by push_cast; linarith only [Nat.floor_le p.hu.le])

theorem level_limit_of_rates (hd : 0 < δ) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
      ((d.O.image (rounded p d)).card:ℝ) * ⌈1/p.β⌉₊ ≤ (t:ℝ)^(8*(δ^2/25)) := by
  filter_upwards [rates₀.levels] with t large
  intro ht p F U d ext
  have tp := zero_lt_one.trans ht
  let a := (t:ℝ)^(δ^2/25)
  change 6 ≤ a at large
  have eq : 1/p.β = a := by
    change 1 / (t:ℝ)^(-(δ^2/25)) = _
    rw [rpow_neg tp.le,one_div,inv_inv]
  have r : p.u = (⌈a^6⌉₊:ℝ) := by
    change (⌈(t:ℝ)^(6*(δ^2/25))⌉₊:ℝ) = _
    rw [mul_comm (6:ℝ),rpow_mul tp.le,rpow_ofNat]
  have h : 1 ≤ a := by linarith
  have u : p.u + 1 ≤ 3*a^6 := by
    rw [r]
    linarith only [one_le_pow₀ h (n:=6),Nat.ceil_lt_add_one (by positivity : 0 ≤ a^6)]
  have c : (⌈1/p.β⌉₊:ℝ) ≤ 2*a := by
    rw [eq]
    linarith only [large,Nat.ceil_lt_add_one (by linarith : 0 ≤ a)]
  refine (mul_le_mul ((levels ext).trans u) c (by positivity) (by positivity)).trans ?_
  rw [mul_comm (8:ℝ),rpow_mul tp.le,rpow_ofNat]
  change 3*a^6*(2*a) ≤ a^8
  nlinarith only [mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ a^7)]

theorem level_limit (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
      ((d.O.image (rounded p d)).card:ℝ) * ⌈1/p.β⌉₊ ≤ (t:ℝ)^(8*(δ^2/25)) :=
  level_limit_of_rates hd (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

end Classes
end
end AHC.State.Sample
