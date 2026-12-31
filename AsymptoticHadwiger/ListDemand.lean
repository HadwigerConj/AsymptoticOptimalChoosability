import AsymptoticHadwiger.ListScale
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real
variable {S : Finset V} {L ξ : ℝ} {W : Finset (V → ℝ)}
variable {η c φ ψ : ℝ} {D : Finset V}


def Sampled (X Y : Finset V) (W : Finset (V → ℝ)) (t : ℕ) (ξ ψ : ℝ) :=
  ∀ w ∈ W, (∑ v ∈ Y, w v) ≤ (1+5*(ξ/100))*ψ*(∑ v ∈ X, w v) + ξ*ψ*t

omit [DecidableEq V] in
theorem Tests.sum (a : Tests G X S m t L ξ r W) (scale : Scale t η ξ ψ c)
    (hd : 0 < ξ) (tiny : ξ < 1/100000000) (hu : L ≤ 11/5)
    (size : (X.card:ℝ) ≤ (t:ℝ)^(1+η)) (hm : (t:ℝ)^(2*η) ≤ m)
    (sub : Y ⊆ X) (sample : Sampled X Y W t ξ ψ) (inc : D ⊆ Y) (test : Test G D m y) :
    (∑ v ∈ D, adjusted G S L t y v) ≤ (L+23*ξ)*ψ*t := by
  obtain ⟨w,k,b⟩ := a.approx D (inc.trans sub) y test
  obtain ⟨range,all⟩ := a.bounded w k
  have ps := scale.sample
  have loss := scale.rounding hd ((Nat.cast_le.mpr (card_le_card (inc.trans sub))).trans size) hm
  have raw : (∑ v ∈ D, w v) ≤ ∑ v ∈ Y, w v :=
    sum_le_sum_of_subset_of_nonneg inc fun v e _ => (range v (sub e)).1
  have small : (1+5*(ξ/100))*(L+20*ξ) ≤ L+21*ξ := by
    linarith only [hd,mul_le_mul_of_nonneg_left hu hd.le,mul_le_mul_of_nonneg_left tiny.le hd.le]
  have upper := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small ps.le)
    (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [loss,b,raw,sample w k,upper,mul_le_mul_of_nonneg_left all
    (by positivity : 0 ≤ (1+5*(ξ/100))*ψ)]

omit [DecidableEq V] in
theorem demand_sum {b n : V → ℝ} (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (ps : 0 < ψ) (ht : 0 < t)
    (pos : ∀ v, 0 ≤ y v) (range : ∀ v, 1/2 ≤ b v ∧ b v ≤ 1)
    (len : ∀ v ∈ D, (L*b v+100*ξ)*ψ*t ≤ n v)
    (test : (∑ v ∈ D, y v/b v) ≤ (L+23*ξ)*ψ*t) :
    ∑ v ∈ D, (1+10*ξ)/n v*y v ≤ 1 := by
  have pl : 0 < L := by linarith
  have p : 0 < (L+100*ξ)*ψ*t := by positivity
  apply le_of_mul_le_mul_left _ p
  rw [mul_sum,mul_one]
  calc
    _ ≤ ∑ v ∈ D, (1+10*ξ)*(y v / b v) := by
      refine sum_le_sum ?_
      intro v k
      have pb : 0 < b v := by linarith only [(range v).1]
      have pn : 0 < n v := lt_of_lt_of_le (by positivity) (len v k)
      have le : (L+100*ξ)*ψ*t*b v ≤ n v := by
        refine le_trans ?_ (len v k)
        have eq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (range v).2 hd.le) ps.le) (Nat.cast_nonneg (α:=ℝ) t)
        linarith only [eq]
      have mul := mul_le_mul_of_nonneg_right le (pos v)
      field_simp
      linarith only [mul]
    _ ≤ (1+10*ξ)*((L+23*ξ)*ψ*t) := by rw [← mul_sum]; gcongr
    _ ≤ _ := by
      have num : (1+10*ξ)*(L+23*ξ) ≤ L+100*ξ := by
        linarith only [hd,mul_le_mul_of_nonneg_left hu hd.le,mul_le_mul_of_nonneg_left tiny.le hd.le]
      rw [← mul_assoc,← mul_assoc]
      gcongr
end
end AHC.Tokens
