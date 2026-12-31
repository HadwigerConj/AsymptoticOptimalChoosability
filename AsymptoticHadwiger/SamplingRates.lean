import AsymptoticHadwiger.SamplingFinite
import AsymptoticHadwiger.GrowthParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}

open Filter
variable {t : ℕ} {δ : ℝ}

def scale (t : ℕ) := (t:ℝ)^(0.001:ℝ)

theorem scale_pow (ht : 1 < (t:ℝ)) (n : ℕ) :
    scale t ^ n = (t:ℝ)^(0.001*(n:ℝ)) := by
  rw [rpow_mul (by linarith : 0 ≤ (t:ℝ)),rpow_natCast]
  rfl

theorem scale_large (C : ℝ) : ∀ᶠ t : ℕ in atTop, C ≤ scale t := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).eventually_ge_atTop C)

theorem scale_budget (hd : 0 < δ) (hs : δ ≤ 0.01) (ht : 1 < (t:ℝ))
    (big : 3000 ≤ scale t) (small : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) :
    let p := paperParams δ hd t ht
    0 ≤ p.ρ ∧ p.ρ ≤ scale t ∧ (p.R:ℝ) ≤ scale t ∧
    (U.card:ℝ) ≤ scale t^1001 ∧ (⌈1/p.β⌉₊:ℝ) ≤ scale t^2 ∧ 1/p.β ≤ scale t := by
  have tp : 0 < (t:ℝ) := by linarith
  let p := paperParams δ hd t ht
  have u : 1/p.β ≤ scale t := by
    change 1 / ((t:ℝ)^(-(δ^2/25))) ≤ (t:ℝ)^(0.001:ℝ)
    rw [rpow_neg tp.le,one_div,inv_inv]
    exact rpow_le_rpow_of_exponent_le ht.le (by nlinarith)
  refine ⟨rpow_nonneg tp.le _, rpow_le_rpow_of_exponent_le ht.le (by norm_num),
    (Nat.floor_le (rpow_nonneg tp.le (0.00001:ℝ))).trans
      (rpow_le_rpow_of_exponent_le ht.le (by norm_num)),?_,?_,u⟩
  · have b : 2 ≤ (t:ℝ)^(0.0005:ℝ) := by
      have z := one_le_rpow ht.le (by norm_num : (0:ℝ) ≤ 0.0005)
      have y : ((t:ℝ)^(0.0005:ℝ))^2 = scale t := by
        rw [sq,← rpow_add tp,show (0.0005:ℝ)+0.0005=0.001 by norm_num]
        rfl
      nlinarith only [big,z,y]
    rw [scale_pow ht]
    refine small.trans ((mul_le_mul_of_nonneg_right b (rpow_nonneg tp.le _)).trans ?_)
    rw [← rpow_add tp]
    apply rpow_le_rpow_of_exponent_le ht.le
    push_cast
    nlinarith
  · have hb := p.hb
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/p.β)
    change (⌈1/p.β⌉₊:ℝ) ≤ scale t^2
    linarith only [u,x,big,power_gap big (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 3000)]

/-- Lemma 7(i). The bound is uniform over any prescribed constant B₀.
The construction even allows the regions to overlap. -/
theorem joint_sampling (hd : 0 < δ) (hs : δ ≤ 0.01) (B₀ : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {B : Names}, Sampled d p.q ((t:ℝ)^(0.12:ℝ)) B → B.card ≤ B₀ →
    ∀ {ι : Type} {L : Finset ι} {W : ι → Names} {D : ι → Finset Names},
    L.card ≤ ⌈1/p.β⌉₊ → (∀ i ∈ L, Region d (W i) ((t:ℝ)^(0.94:ℝ))) →
    (∀ i ∈ L, ∀ T ∈ D i, T ⊆ W i ∧ (t:ℝ)^(0.94:ℝ) ≤ T.card) →
    (∀ i ∈ L, (D i).card ≤ t^2) →
    Joint d p.q ((t:ℝ)^(0.12:ℝ)) L W D B (4*(t:ℝ)^(0.08:ℝ)) := by
  filter_upwards [scale_large 3000,scale_large (2^B₀)] with t big few
  intro ht p F U d h small B initial sz ι L W D len r large count
  obtain ⟨nr,hr,rank,un,ln,_⟩ := scale_budget hd hs ht big small
  have y : scale t^120 = (t:ℝ)^(0.12:ℝ) := by rw [scale_pow ht]; norm_num
  have x : scale t^940 = (t:ℝ)^(0.94:ℝ) := by rw [scale_pow ht]; norm_num
  have v : scale t^80 = (t:ℝ)^(0.08:ℝ) := by rw [scale_pow ht]; norm_num
  have m : scale t^2000 = (t:ℝ)^2 := by rw [scale_pow ht]; norm_num
  rw [← y] at initial
  rw [← x] at r large
  rw [← y,← v]
  apply sample_many big h nr hr rank un initial
    ((pow_le_pow_right₀ (by norm_num) sz).trans few) ((Nat.cast_le.mpr len).trans ln) r large
  intro i hi
  rw [m]
  exact_mod_cast count i hi
end
end AHC.State.Sample
