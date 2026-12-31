import AsymptoticHadwiger.LocalDepth
import AsymptoticHadwiger.LocalWeights

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {r d n : ℕ}
  {v w u : V} {A : Finset (Finset V)} {S T : Finset (ℕ × Finset V)}
  {x y : ℕ × Finset V} {P Q : Finset V}

variable {M k : ℕ} {q ε ζ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem shift (f : ℕ → ℝ) (n : ℕ) (h : 0 ≤ f n) :
    ∑ k ∈ range n, f k ≤ f 0 + ∑ k ∈ range n, f (k+1) := by
  have eq := sum_range_succ' f n
  rw [sum_range_succ] at eq
  linarith

omit [Fintype V] in
theorem Sparse.high (h : Sparse F (n*r) d M A) (len : 0 < n) (v : V) (pos : 0 ≤ q) :
    q^n ≤ ∑ k ∈ range n, depth F r A q v (k+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero len.ne'
  rw [sum_range_succ]
  exact (h.deep pos v).trans (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => depth_nn F r A v pos _))

omit [Fintype V] in
theorem Sparse.compare (h : Sparse F (n*r) d M A) (len : 0 < n)
    (pos : 0 < ε) (e : ε ≤ 1) (eq : q = 1+ε/2) (bound : M ≤ ε/2 * q^n) (v : V) :
    (1-ε)*(∑ k ∈ range n, ∑ P ∈ A, q^(k+1) *
      flag (∃ w ∈ core F ((k+1)*r) P, Close F r v w)) ≤
      ∑ k ∈ range n, depth F r A q v (k+1) := by
  have q0 : 0 ≤ q := by linarith only [eq,pos]
  let f := depth F r A q v
  let W := ∑ k ∈ range n, f (k+1)
  have high : q^n ≤ W := h.high len v q0
  have W0 := (pow_nonneg q0 n).trans high
  have low : f 0 ≤ ε/2 * W := ((h.zero r q v).trans bound).trans
    (mul_le_mul_of_nonneg_left high (by positivity))
  have upper : ∑ k ∈ range n, f k ≤ q*W := by
    refine (shift f n (depth_nn F r A v q0 n)).trans ?_
    change f 0 + W ≤ q*W
    rw [eq]
    linarith only [low]
  have coef : (1-ε)*q*q ≤ 1 := by
    rw [eq]
    nlinarith only [sq_nonneg ε,mul_nonneg pos.le (sq_nonneg ε)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => step q0 F r A v k) (sub_nonneg.mpr e)) ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper q0)
    (sub_nonneg.mpr e)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left W0 coef

/-- A sparse cover by sets of diameter d gives a locally sampled
partial partition with the same diameter bound. -/
theorem Sparse.partition (h : Sparse F (n*r) d M A) (len : 0 < n)
    (pos : 0 < ε) (e : ε ≤ 1) (z : 3*ε ≤ ζ) (bound : M ≤ ε/2 * (1+ε/2)^n) :
    Nonempty (Partition F r d (d+r+d) ζ) := by
  classical
  let q := 1+ε/2
  have q1 : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have q0 : 0 ≤ q := zero_le_one.trans q1
  refine weighted_partition (I := slots n A) (p := fun x => q^(x.1+1))
    (f := fun x => core F ((x.1+1)*r) x.2) pos e z ?_ ?_ ?_ ?_
  · intro x m v a w b
    exact h.short _ (mem_slots.mp m).2 v (mem_core.mp a _ self) w (mem_core.mp b _ self)
  · exact fun _ _ => pow_nonneg q0 _
  · intro v
    rw [slots,sum_product]
    exact (one_le_pow₀ q1).trans (h.high len v q0)
  · intro v
    rw [slots,sum_product,sum_product]
    exact h.compare len pos e rfl bound v

end
end AHC.Local
