import AsymptoticHadwiger.TokenProjection
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}


def rate (t : ℕ) (r : ℝ) := (t:ℝ)^(-23*r/1000)

theorem token_cost (ht : 1 ≤ (t:ℝ)) (hr : 0 < r) (k : ℕ) (h : 2 ≤ k) :
    (t:ℝ)^(-r*(k-1:ℝ)/40)*rate t r ≤ (t:ℝ)^(-r/500)*(rate t r)^k := by
  have pos := zero_lt_one.trans_le ht
  have n : 2 ≤ (k:ℝ) := by exact_mod_cast h
  unfold rate
  rw [← Real.rpow_add pos,← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
  apply Real.rpow_le_rpow_of_exponent_le ht
  linarith only [mul_le_mul_of_nonneg_left n hr.le]

theorem projection_cost (ht : 1 ≤ (t:ℝ)) (hr : 0 < r)
    (size : (t:ℝ)^(-r/500)*U.card ≤ t)
    (cost : mass (rate t r) A ≤ 2*rate t r*U.card) :
    earlierCost t r (project A) ≤ 2*t := by
  have pos := zero_lt_one.trans_le ht
  have pq : 0 < rate t r := Real.rpow_pos_of_pos pos _
  have nn : 0 ≤ (t:ℝ)^(-r/500) := by positivity
  apply le_of_mul_le_mul_right _ pq
  have eq : earlierCost t r (project A) =
      ∑ T ∈ distinct A, (t:ℝ)^(-r*((T.image Prod.fst).card-1:ℝ)/40) := by
    rw [earlierCost,project,Multiset.map_map]
    rfl
  rw [eq,sum_mul]
  calc
    _ ≤ (t:ℝ)^(-r/500)*mass (rate t r) (distinct A) := by
      rw [Containers.mass,mul_sum]
      refine sum_le_sum ?_
      intro T h
      obtain ⟨_,lo,inj⟩ := mem_filter.mp h
      rw [card_image_of_injOn inj]
      exact token_cost ht hr _ lo
    _ ≤ (t:ℝ)^(-r/500)*(2*rate t r*U.card) :=
      mul_le_mul_of_nonneg_left ((mass_mono pq.le (filter_subset _ _)).trans cost) nn
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right size pq.le]
end
end AHC.Tokens
