import AsymptoticHadwiger.LegalBlocks

namespace AHC
open Finset Real
variable {V : Type} {t : ℕ} {E : Multiset (Finset V)}

theorem loss_bound (ht : 1 < (t : ℝ)) (sizes : ∀ J ∈ E, 2 ≤ J.card) :
    (E.map fun J => ((t : ℝ)^(-0.5 : ℝ)) ^ J.card).sum ≤
      (t : ℝ)^(-0.97 : ℝ) * cost t E := by
  have tp : 0 < (t : ℝ) := by linarith
  induction E using Multiset.induction_on with
  | empty => simp [cost]
  | cons J E ih =>
    have hj : (2 : ℝ) ≤ J.card := by exact_mod_cast sizes J (by simp)
    have bound := ih (fun I hi => sizes I (Multiset.mem_cons_of_mem hi))
    simp only [cost,Multiset.map_cons,Multiset.sum_cons,mul_add] at bound ⊢
    apply add_le_add _ bound
    rw [← rpow_mul_natCast tp.le, ← rpow_add tp]
    exact rpow_le_rpow_of_exponent_le ht.le (by linarith)

/-- The powers leave room for both the expected losses and the Ramsey threshold. -/
theorem thinning_budget {n L : ℝ} (ht : 1 < (t : ℝ))
    (big : 5 ≤ (t : ℝ)^(0.05 : ℝ)) (hk : 2 ≤ (t : ℝ)^(0.002 : ℝ))
    (small : n ≤ (t : ℝ)^(1.001 : ℝ))
    (loss : L ≤ (t : ℝ)^(-0.97 : ℝ) * (2*(t+n))) :
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ)^200 ≤ (t : ℝ)^(-0.5 : ℝ) * (t : ℝ)^(0.95 : ℝ) - L ∧
      n / k + (t : ℝ)^(0.95 : ℝ) ≤ 3 * (t : ℝ)^(0.999 : ℝ) := by
  have tp : 0 < (t : ℝ) := by linarith
  let k := ⌊(t : ℝ)^(0.002 : ℝ)⌋₊
  have high : (k : ℝ) ≤ (t : ℝ)^(0.002 : ℝ) := Nat.floor_le (by positivity)
  have fl : (t : ℝ)^(0.002 : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have pos : (0 : ℝ) < k := by linarith
  have low : (t : ℝ)^(0.002 : ℝ) ≤ 2*k := by linarith
  refine ⟨k,by exact_mod_cast pos,?_,?_⟩
  · have rem : (k : ℝ)^200 ≤ (t : ℝ)^(0.4 : ℝ) := by
      apply le_trans (pow_le_pow_left₀ pos.le high 200)
      rw [← rpow_mul_natCast tp.le]
      exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
    have ln : L ≤ 4*(t : ℝ)^(0.4 : ℝ) := by
      have base : (t : ℝ) ≤ (t : ℝ)^(1.001 : ℝ) := by
        simpa using rpow_le_rpow_of_exponent_le ht.le (by norm_num : (1:ℝ) ≤ 1.001)
      calc
        L ≤ _ := loss
        _ ≤ (t : ℝ)^(-0.97 : ℝ) * (4*(t : ℝ)^(1.001 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by
          rw [mul_left_comm, ← rpow_add tp]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le
            (by norm_num)) (by norm_num)
    have h := mul_le_mul_of_nonneg_right big (rpow_nonneg tp.le (0.4 : ℝ))
    rw [← rpow_add tp, show (0.05:ℝ)+0.4 = -0.5+0.95 by norm_num, rpow_add tp] at h
    linarith
  · have h : n / k ≤ 2*(t : ℝ)^(0.999 : ℝ) := by
      apply (div_le_iff₀ pos).mpr
      have q := mul_le_mul_of_nonneg_left low (rpow_nonneg tp.le (0.999 : ℝ))
      rw [← rpow_add tp, show (0.999 : ℝ)+0.002 = 1.001 by norm_num] at q
      linarith
    linarith [rpow_le_rpow_of_exponent_le ht.le (by norm_num : (0.95:ℝ) ≤ 0.999)]

end AHC
