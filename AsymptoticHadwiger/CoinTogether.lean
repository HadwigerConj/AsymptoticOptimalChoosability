import AsymptoticHadwiger.CoinSecond

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
variable [DecidableEq V] {U W : Finset V} {w r : V → ℝ} {θ : ℝ}

variable {X Z : Finset α → Finset V} {ξ R : ℝ}

/-- A bound on the second moment before erasures and on individual
losses suffices. There is no truncation of the selected set. -/
theorem saving_of_second (h : Valid I p) (z : 0 ≤ θ)
    (sub : ∀ S ⊆ I, Z S ⊆ X S)
    (lo : ∀ v ∈ U, (1-ξ)*chance I p X v ≤ chance I p Z v)
    (pair : ∀ W ⊆ U, ∀ w : V → ℝ, (∀ v ∈ W, 0 ≤ w v ∧ w v ≤ 2) →
      ∀ v ∈ W, avg I p (fun S => flag (v ∈ X S) * picked W w (X S)) ≤
        R * chance I p X v)
    (small : θ*R ≤ ξ) :
    Saving I p Z U θ (fun v => (1-2*ξ)*chance I p X v) := by
  intro W d w m
  have nn (v : V) (a : v ∈ W) := (m v a).1
  have a : (1-ξ)*avg I p (fun S => picked W w (X S)) ≤
      avg I p (fun S => picked W w (Z S)) := by
    rw [picked_mean,picked_mean,mul_sum]
    refine sum_le_sum fun v b => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lo v (d b)) (nn v b)
  have b := picked_second nn (pair W d w m)
  have inc (S : Finset α) (s : S ⊆ I) :
      0 ≤ picked W w (Z S) ∧ picked W w (Z S) ≤ picked W w (X S) := by
    refine ⟨picked_nn nn _,?_⟩
    rw [picked_eq,picked_eq]
    exact sum_le_sum_of_subset_of_nonneg (inter_subset_inter Subset.rfl (sub S s))
      (fun v c _ => nn v (mem_inter.mp c).1)
  apply (lower_moment h z inc a b small).trans
  rw [picked_mean,mul_sum]
  simp only [mul_left_comm (1-2*ξ),le_refl]

/-- Count selections of other vertices in the same cell deterministically
and use independence for other cells. -/
theorem together {v : V} (h : Valid I p) {H : Finset V}
    {m b : ℝ} (bn : 0 ≤ b) (bd : ∀ S ⊆ I, ((H ∩ X S).card:ℝ) ≤ m)
    (ind : ∀ y ∈ W, y ∉ H →
      prob I p (fun S => v ∈ X S ∧ y ∈ X S) ≤ chance I p X v * b)
    (wbox : ∀ y ∈ W, 0 ≤ w y ∧ w y ≤ 2) :
    avg I p (fun S => flag (v ∈ X S)*picked W w (X S)) ≤
      (2*m+2*W.card*b) * chance I p X v := by
  have same (S : Finset α) (s : S ⊆ I) : picked (W ∩ H) w (X S) ≤ 2*m := by
    rw [picked_eq]
    have a : (W ∩ H) ∩ X S ⊆ H ∩ X S := inter_subset_inter inter_subset_right Subset.rfl
    apply (sum_le_sum (s := (W ∩ H) ∩ X S)
      (fun y d => (wbox y (mem_inter.mp (mem_inter.mp d).1).1).2)).trans
    rw [sum_const,nsmul_eq_mul]
    linarith only [(Nat.cast_le.mpr (card_le_card a) : (((W ∩ H) ∩ X S).card:ℝ) ≤
      ((H ∩ X S).card:ℝ)).trans (bd S s)]
  let f (S : Finset α) (y : V) := flag (v ∈ X S ∧ y ∈ X S ∧ y ∉ H)
  have l : avg I p (fun S => flag (v ∈ X S)*picked W w (X S)) ≤
      avg I p (fun S => 2*m*flag (v ∈ X S) + ∑ y ∈ W, 2*f S y) := by
    apply h.mono
    intro S s
    by_cases a : v ∈ X S
    · rw [flag_true a,one_mul,mul_one]
      have k : picked W w (X S) = picked (W ∩ H) w (X S) + picked (W \ H) w (X S) := by
        unfold picked
        rw [add_comm]
        have eq : W \ H = W \ (W ∩ H) := by ext; simp
        rw [eq,sum_sdiff inter_subset_left]
      rw [k]
      refine add_le_add (same S s) ?_
      rw [picked_eq]
      apply (sum_le_sum (s := (W \ H) ∩ X S)
        (fun y d => (wbox y (Finset.mem_sdiff.mp (mem_inter.mp d).1).1).2)).trans
      rw [show (W \ H) ∩ X S = W.filter (fun y => v ∈ X S ∧ y ∈ X S ∧ y ∉ H)
          by ext; simp [a,and_comm,and_assoc],sum_filter]
      simp [f,flag]
    simp [a,f,flag]
  apply l.trans
  rw [avg_add,avg_mul,avg_sum,add_mul]
  refine add_le_add le_rfl ?_
  have k (y : V) (d : y ∈ W) : avg I p (fun S => 2*f S y) ≤ 2*(chance I p X v*b) := by
    rw [avg_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases a : y ∈ H
    · simp only [f,a,not_true_eq_false,and_false,flag,if_false,avg_const]
      exact mul_nonneg (prob_nn h _) bn
    simpa only [f,a,not_false_eq_true,and_true,prob] using ind y d a
  apply (sum_le_sum k).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end AHC.Coin
