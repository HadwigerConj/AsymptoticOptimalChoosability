import AsymptoticHadwiger.SearchLedger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

open Real Filter
variable {ξ η r g z : ℝ} {t l : ℕ}

/-- Numerical bounds used at every stage of the search. -/
structure SearchBounds (t m : ℕ) (ξ r g s u : ℝ) : Prop where
  large : 1 ≤ (t:ℝ)
  ps : 0 < s
  hs : s ≤ 1
  cutoff : 1 ≤ ξ*u
  pos : 1 ≤ u
  size : (m+1:ℝ)*s ≤ 1
  merge : (m+1:ℝ)^2*s ≤ 1/2
  fail : 6*m^2*s^4 ≤ ξ
  labels : ∀ b : ℝ, b ≤ 13*r/500 →
    m*u + m^2*s^3 ≤ (t:ℝ)^(r/10)*((t:ℝ)^(-b)*s)

theorem price_scales (hz : 2 ≤ z) (many : 6 ≤ ξ*z)
    (ms : (m:ℝ)+1 ≤ z) (ps : 0 < s) (small : s*z^4 ≤ 1) :
    s ≤ 1 ∧ (m+1:ℝ)*s ≤ 1 ∧ (m+1:ℝ)^2*s ≤ 1/2 ∧ 6*m^2*s^4 ≤ ξ := by
  have one : 1 ≤ z := by linarith
  have pos := zero_lt_one.trans_le one
  have step (i : ℕ) (k : i ≤ 4) : z^i*s ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one k) ps.le).trans (by linarith)
  have hs : s ≤ 1 := by simpa using step 0 (by decide)
  have m2 : (m+1:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by positivity) ms _
  refine ⟨hs,(mul_le_mul_of_nonneg_right ms ps.le).trans (by simpa using step 1 (by decide)),?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right m2 ps.le).trans
    linarith only [step 3 (by decide),mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ z^2*s)]
  apply le_of_mul_le_mul_right _ pos
  have k : (m:ℝ)^2*s^4 ≤ z^2*s :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [ms] : (m:ℝ) ≤ z) _)
      (pow_le_of_le_one ps.le hs (by decide)) (by positivity) (by positivity)
  linarith only [many,mul_le_mul_of_nonneg_right k pos.le,step 3 (by decide)]

theorem search_bounds (hd : 0 < ξ) (hg : 0 < g) (gr : g ≤ r/1000)
    (he : 2*η < g/1000) :
    ∀ᶠ t : ℕ in atTop, SearchBounds t ⌈(t:ℝ)^(2*η)⌉₊ ξ r g
      ((t:ℝ)^(-g/8)) ((t:ℝ)^(r/100)) := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big (a : ℝ) (ha : 0 < a) (c : ℝ) : ∀ᶠ t : ℕ in atTop, c ≤ (t:ℝ)^a :=
    lim.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop c)
  filter_upwards [lim.eventually_ge_atTop 1,big (g/100) (by positivity) 4,
    big (g/100) (by positivity) (6/ξ),big (g/100-2*η) (by linarith) 2]
    with t ht four hz h
  have pt : 0 < (t:ℝ) := zero_lt_one.trans_le ht
  let z := (t:ℝ)^(g/100)
  let s := (t:ℝ)^(-g/8)
  let u := (t:ℝ)^(r/100)
  let m := ⌈(t:ℝ)^(2*η)⌉₊
  have two : 2 ≤ z := le_trans (by norm_num) four
  have many : 6 ≤ ξ*z := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hz
  have ms : (m:ℝ)+1 ≤ z := by
    have l := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^(2*η))
    rw [← rpow_add pt,sub_add_cancel] at l
    unfold m z
    linarith only [l,four,Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(2*η))]
  have ps : 0 < s := by unfold s; positivity
  have tiny : s*z^4 ≤ 1 := by
    unfold s z
    rw [← rpow_mul_natCast pt.le,← rpow_add pt]
    exact rpow_le_one_of_one_le_of_nonpos ht (by norm_num; linarith)
  obtain ⟨hs,size,merge,fail⟩ := price_scales two many ms ps tiny
  have zu : z ≤ u := rpow_le_rpow_of_exponent_le ht (by linarith)
  have pu := (show (1:ℝ) ≤ 2 by norm_num).trans (two.trans zu)
  refine ⟨ht,ps,hs,?_,pu,size,merge,fail,?_⟩
  · exact le_trans (by norm_num : (1:ℝ) ≤ 6) (many.trans (mul_le_mul_of_nonneg_left zu hd.le))
  intro b hb
  change m*u + m^2*s^3 ≤ (t:ℝ)^(r/10)*((t:ℝ)^(-b)*s)
  have mz : (m:ℝ) ≤ z := by linarith
  have a : (m:ℝ)^2*s^3 ≤ z*u := by
    have k := mul_le_mul mz (mz.trans zu) (Nat.cast_nonneg m) (by linarith)
    exact (mul_le_of_le_one_right (sq_nonneg (m:ℝ)) (pow_le_one₀ ps.le hs)).trans (by rwa [sq])
  have l : z^2*u ≤ (t:ℝ)^(r/10)*((t:ℝ)^(-b)*s) := by
    unfold z u s
    rw [← rpow_mul_natCast pt.le,← rpow_add pt,← rpow_add pt,← rpow_add pt]
    exact rpow_le_rpow_of_exponent_le ht (by norm_num; linarith)
  have pos : 0 ≤ z*u := mul_nonneg (by linarith) (by linarith)
  linarith only [a,l,mul_le_mul_of_nonneg_right two pos,
    mul_le_mul_of_nonneg_right mz (by linarith only [pu] : 0 ≤ u)]
end
end AHC.Earlier
