import AsymptoticHadwiger.CoinTicket

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β V : Type} [DecidableEq α] [Fintype α]
  {p : α → ℝ} {θ ξ : ℝ} {t : ℕ}

variable {U : Finset V}
  {X : Fin t → Finset α → Finset V} {law : Fin t → α → ℝ}
  {r : Fin t → V → ℝ} {s : V → ℝ}

/-- Average the one-sided exponential estimate over the partition
index and the decision to spend. -/
theorem ticket_moment (ht : 0 < t) (a : 0 ≤ ξ) (z : 0 ≤ θ)
    (saving : ∀ j, Saving univ (law j) (X j) U θ (r j))
    (rate : ∀ v ∈ U, s v ≤ ξ/(t:ℝ) * ∑ j, r j v)
    (W : Finset V) (d : W ⊆ U) (w : V → ℝ) (m : ∀ v ∈ W, 0 ≤ w v ∧ w v ≤ 2) :
    ∑ k, ticket ξ law k * exp (-(θ * picked W w (selected X k))) ≤
      1 - θ*(∑ v ∈ W, w v*s v) := by
  rw [ticket_avg ξ law (fun k => exp (-(θ * picked W w (selected X k))))]
  have h := sum_le_sum (s := univ) (fun j _ => saving j W d w m)
  have l := mul_le_mul_of_nonneg_left h (show 0 ≤ ξ/(t:ℝ) by positivity)
  have e : exp (-(θ * picked W w ∅)) = 1 := by simp [picked,flag]
  simp only [selected,e,mul_one]
  apply (add_le_add le_rfl l).trans
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    mul_sub,div_mul_cancel₀ _ (by positivity : (t:ℝ) ≠ 0),← mul_sum,sum_comm]
  have b : ∑ v ∈ W, w v*s v ≤ ξ/(t:ℝ)*(∑ v ∈ W, ∑ j, w v * r j v) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v y
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rate v (d y)) (m v y).1
  linarith only [mul_le_mul_of_nonneg_left b z]

variable [DecidableEq β] [Fintype β] {L : β → Fin t → α → ℝ}

abbrev Tickets (ξ : ℝ) (L : β → Fin t → α → ℝ) :=
  Draw (fun k => ticket ξ (L k)) (fun _ _ => True)

theorem tickets (ht : 0 < t) (a : 0 ≤ ξ) (small : ξ ≤ 1)
    (v : ∀ k j, Valid univ (L k j)) : Nonempty (Tickets ξ L) :=
  draw (fun k => ticket_nn a small (v k)) (fun k => ticket_sum ht ξ (L k)) (by simp)

theorem Tickets.saving (D : Tickets ξ L) (k : β) (ht : 0 < t) (a : 0 ≤ ξ) (z : 0 ≤ θ)
    (save : ∀ j, Saving univ (L k j) (X j) U θ (r j))
    (rate : ∀ v ∈ U, s v ≤ ξ/(t:ℝ) * ∑ j, r j v) :
    Saving univ D.law (fun S => selected X (D.pick k S)) U θ s := by
  intro W d w m
  rw [D.expected k (fun j => exp (-(θ * picked W w (selected X j))))]
  exact ticket_moment ht a z save rate W d w m

end
end AHC.Coin
