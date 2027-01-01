import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.EarlierBound

/-! Finite rates for the root search of Lemma 23. -/
namespace AHC.Quantitative
open Real Finset
noncomputable section

theorem Budget.num {H : ℝ} {t : ℕ} (B : Budget H t) (a : ℝ)
    (p : 1 ≤ a := by norm_num) (q : a ≤ 10^30 := by norm_num) : Size H a 1 :=
  Size.const B.base p q

def WeightedAt (L α ξ : ℝ) (t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (E : Multiset (Finset V)), Input t α G A E →
    (∀ I ∈ E, (I ∩ A).card ≤ 1) →
    ∀ w, Dual G E w → objective A 2 w ≤ (L+ξ)*t

end
end AHC.Quantitative

namespace AHC.Earlier
open Finset Filter Real AHC.Quantitative AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {H₀ ξ η r g L : ℝ} {t : ℕ}

theorem root_rates_finite {η r : ℝ} (_he : η < 1) (_hr : 0 < r) (hx : 0 < ξ)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1)
    (tiny₀ : η ≤ 1/10000000000) :
    0 < t ∧
      1024*(t:ℝ)^(1+η) ≤ ξ^9*(t:ℝ)^2 ∧
      4*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5)) ≤ ξ^2*t := by
  have ht : 0 < t := B₀.pos
  have e := B₀.power (B₀.upper ((B₀.num 1024).div (sx.pow 9)))
    (show 1/log (log t) ≤ 1-η by linarith only [tiny₀,B₀.lower (B₀.num 2).recip])
  have b := B₀.power (B₀.upper ((B₀.num 4).div (sx.pow 2)))
    (B₀.lower (sr.div (B₀.num 10)))
  have pt : 0 < (t:ℝ) := by positivity
  change 1024/ξ^9 ≤ (t:ℝ)^(1-η) at e
  change 4/ξ^2 ≤ (t:ℝ)^(r/10) at b
  refine ⟨ht,?_,?_⟩
  · calc
      _ ≤ ((t:ℝ)^(1-η)*ξ^9)*(t:ℝ)^(1+η) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ξ^9)).mp e) (by positivity)
      _ = ξ^9*((t:ℝ)^(1-η)*(t:ℝ)^(1+η)) := by ring
      _ = _ := by rw [← rpow_add pt,show 1-η+(1+η) = (2:ℝ) by ring]; norm_num
  calc
    _ ≤ ((t:ℝ)^(r/10)*ξ^2)*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ξ^2)).mp b) (by positivity)
    _ = ξ^2*((t:ℝ)^(r/10)*((t:ℝ)^(r/10)*(t:ℝ)^(1-r/5))) := by ring
    _ = _ := by
      rw [← rpow_add pt,← rpow_add pt,show r/10+(r/10+(1-r/5)) = 1 by ring,rpow_one]

theorem search_bounds_finite (hd : 0 < ξ) (hg : 0 < g) (gr : g ≤ r/1000)
    (he : 2*η < g/1000)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sg : Size H₀ g 3) :
    SearchBounds t ⌈(t:ℝ)^(2*η)⌉₊ ξ r g
      ((t:ℝ)^(-g/8)) ((t:ℝ)^(r/100)) := by
  have ht : 1 ≤ (t:ℝ) := B₀.time.le
  have x₀ := B₀.lower (sg.div (B₀.num 100))
  have four := B₀.power (B₀.upper (B₀.num 4)) x₀
  have hz := B₀.power (B₀.upper ((B₀.num 6).div sx)) x₀
  have h := B₀.power (B₀.upper (B₀.num 2))
    (show 1/log (log t) ≤ g/100-2*η by
      linarith only [he,hg,B₀.lower (sg.div (B₀.num 1000))])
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

theorem final_cost_finite {η : ℝ} (_he : 2*η < 1/100000)
    (B₀ : Budget H₀ t) (tiny₀ : η ≤ 1/10000000000) :
    ∀ {V : Type} {E : Multiset (Finset V)} {b : ℝ}, b ≤ 13/500 →
    (∀ I ∈ E, 2 ≤ I.card ∧ I.card ≤ ⌈(t:ℝ)^(2*η)⌉₊) →
    exclusionCost ((t:ℝ)^(-b)) E ≤ 3*t →
    (∀ I ∈ E, 2 ≤ I.card ∧ (I.card:ℝ) ≤ (t:ℝ)^(0.00001:ℝ)) ∧
    AHC.cost t E ≤ 2*t := by
  have ht : 1 ≤ (t:ℝ) := B₀.time.le
  have b := B₀.power (B₀.upper (B₀.num 2)) (B₀.lower (B₀.num 250).recip)
  have h := B₀.power (B₀.upper (B₀.num 2))
    (show 1/log (log t) ≤ 0.00001-2*η by
      linarith only [tiny₀,B₀.lower (B₀.num 1000000).recip])
  have k := B₀.power (B₀.upper (B₀.num 2))
    (show 1/log (log t) ≤ 0.00001 by
      linarith only [B₀.lower (B₀.num 100000).recip])
  intro V E u hu size budget
  have pos : 0 < (t:ℝ) := zero_lt_one.trans_le ht
  constructor
  · intro I m
    refine ⟨(size I m).1,(Nat.cast_le.mpr (size I m).2).trans ?_⟩
    have le := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(2*η))
    have g := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^(2*η))
    rw [← rpow_add pos,sub_add_cancel] at g
    linarith only [le,g,k]
  refine (cost_compare ht hu (fun I m => (size I m).1)).trans ?_
  rw [neg_div,rpow_neg pos.le,inv_mul_le_iff₀ (by positivity : 0 < (t:ℝ)^((1:ℝ)/250))]
  linarith only [budget,mul_le_mul_of_nonneg_right b pos.le,pos]

theorem room_finite (hd : 0 < ξ) (small : ξ < 1/100000000)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1) :
    ξ^3*t + (⌈1/ξ⌉₊:ℝ)*(t:ℝ)^(1-r/5) ≤ ξ^2*t := by
  have pos : 0 < ξ^2*(1-ξ) := mul_pos (by positivity) (by linarith)
  have c := (sx.pow 2).mul ((B₀.num 2).recip.between (B₀.num 1)
    (show (1:ℝ)/2 ≤ 1-ξ by linarith) (by linarith))
  have h := B₀.power (B₀.upper (sx.recip.ceil.div c)) (B₀.lower (sr.div (B₀.num 5)))
  have hp := zero_lt_one.trans B₀.time
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp h)
    (by positivity : 0 ≤ (t:ℝ)^(1-r/5))
  rw [mul_right_comm ((t:ℝ)^(r/5)),← rpow_add hp,show r/5+(1-r/5) = 1 by ring,rpow_one] at l
  linarith only [l]

end
end AHC.Earlier
