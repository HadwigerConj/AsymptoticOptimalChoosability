import AsymptoticHadwiger.CopyCost
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

open Real

theorem project_cost {t : ℕ} (hd : 0 < δ) (hs : δ ≤ 1/100)
    (ht : 1 < (t:ℝ)) (big : 3000 ≤ scale t) (sz : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100))
    (few : (2:ℝ)^(⌈6/δ⌉₊+⌈6/δ⌉₊) ≤ scale t) :
    let p := paperParams δ hd t ht
    ∀ (c c' : ReturnCopy p d (scale t) δ L C J G cost),
    Extremal p F U d → misses d c.S ∪ J ⊆ ↑P → (P.card:ℝ) ≤ scale t^140 →
    ∀ v, ∃ D, Admissible p U D ∧ c.prescribed v (misses d c.S ∪ J) D ∧
      c'.prescribed v (misses d c.S ∪ J) D ∧ lossBound p (p.β^2) D ≤ scale t^183 := by
  intro p c c' ext sub lab v
  have tp := zero_lt_one.trans ht
  obtain ⟨nr,rho,rank,_,_,beta⟩ := scale_budget hd (by linarith only [hs]) ht big sz
  obtain ⟨D,ad,h,k,test⟩ := c.projections_for c' ext nr sub v
  let A := insert v (c.S ∪ c'.S)
  have b : A.card ≤ ⌈6/δ⌉₊+⌈6/δ⌉₊ := by
    have x := card_insert_le v (c.S ∪ c'.S)
    have y := card_union_le c.S c'.S
    have := c.width
    have := c'.width
    unfold A
    omega
  have f := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b).trans few
  have l : (A.card:ℝ) ≤ scale t := by
    apply le_trans _ f
    exact_mod_cast (Nat.lt_two_pow_self (n:=A.card)).le
  refine ⟨D,ad,h,k,copy_cost big nr rho rank beta ?_ ?_ ?_ lab l f test⟩
  · change (t:ℝ)^(-0.03:ℝ)*_ = _
    rw [scale_pow ht,← rpow_add tp]
    norm_num
  · change (t:ℝ)^(-0.005:ℝ)*_ = _
    rw [scale_pow ht,← rpow_add tp]
    norm_num
  exact rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num : (-0.005:ℝ) ≤ 0)

end ReturnCopy
end
end AHC.State.Sample
