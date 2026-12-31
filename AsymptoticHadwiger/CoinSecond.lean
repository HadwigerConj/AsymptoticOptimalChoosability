import AsymptoticHadwiger.CoinSaving

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
variable [DecidableEq V] {U W : Finset V} {w r : V → ℝ} {θ : ℝ}

variable {X Z : Finset α → Finset V} {ξ R : ℝ}

def chance (I : Finset α) (p : α → ℝ) (X : Finset α → Finset V) (v : V) :=
  prob I p (fun S => v ∈ X S)

omit [DecidableEq V] in
theorem picked_mean (I : Finset α) (p : α → ℝ) (X : Finset α → Finset V)
    (U : Finset V) (w : V → ℝ) :
    avg I p (fun S => picked U w (X S)) = ∑ v ∈ U, w v * chance I p X v := by
  unfold picked chance prob
  rw [avg_sum]
  simp only [avg_mul]

omit [DecidableEq V] in
theorem picked_second (m : ∀ v ∈ W, 0 ≤ w v)
    (pair : ∀ v ∈ W, avg I p (fun S => flag (v ∈ X S) * picked W w (X S)) ≤
      R * chance I p X v) :
    avg I p (fun S => (picked W w (X S))^2) ≤ R * avg I p (fun S => picked W w (X S)) := by
  have e (S : Finset α) : (picked W w (X S))^2 =
      ∑ v ∈ W, w v * (flag (v ∈ X S) * picked W w (X S)) := by
    rw [sq]
    conv_lhs => lhs; unfold picked
    rw [sum_mul]
    simp only [mul_assoc]
  simp only [e,avg_sum,avg_mul]
  rw [picked_mean,mul_sum]
  refine sum_le_sum fun v a => ?_
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (pair v a) (m v a)

omit [DecidableEq V] in
theorem lower_moment (h : Valid I p) {f g : Finset α → ℝ}
    (z : 0 ≤ θ) (m : ∀ S ⊆ I, 0 ≤ g S ∧ g S ≤ f S)
    (lo : (1-ξ)*avg I p f ≤ avg I p g)
    (hi : avg I p (fun S => (f S)^2) ≤ R*avg I p f)
    (small : θ*R ≤ ξ) :
    avg I p (fun S => exp (-(θ*g S))) ≤ 1-θ*((1-2*ξ)*avg I p f) := by
  have nn : 0 ≤ avg I p f := by
    rw [← avg_const I p 0]
    exact h.mono fun S e => (m S e).1.trans (m S e).2
  have b : avg I p (fun S => exp (-(θ*g S))) ≤
      avg I p (fun S => 1-θ*g S + θ^2*(f S)^2) := by
    apply h.mono
    intro S e
    obtain ⟨a,c⟩ := m S e
    apply (exp_neg_quad (mul_nonneg z a)).trans
    rw [mul_pow]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a c 2) (sq_nonneg _))
  apply b.trans
  rw [avg_add,avg_sub,avg_const,avg_mul,avg_mul]
  linarith only [mul_le_mul_of_nonneg_left lo z,
    mul_le_mul_of_nonneg_left hi (sq_nonneg θ),
    mul_le_mul_of_nonneg_right small (mul_nonneg z nn)]

end
end AHC.Coin
