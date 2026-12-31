import AsymptoticHadwiger.CoinTrim
import AsymptoticHadwiger.CoinMissedTail

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β V : Type} [DecidableEq α] [Fintype α]
  {p : α → ℝ} {θ ξ : ℝ} {t : ℕ}

/-- The colour remains unspent, or is spent using one of t
partitions and an independent sample for that partition. -/
abbrev Ticket (α : Type) (t : ℕ) := Option (Fin t × Finset α)

def ticket (ξ : ℝ) (p : Fin t → α → ℝ) : Ticket α t → ℝ
  | none => 1-ξ
  | some (j,S) => ξ/(t:ℝ)*weight univ (p j) S

variable {law : Fin t → α → ℝ}

theorem ticket_nn (nn : 0 ≤ ξ) (hi : ξ ≤ 1)
    (h : ∀ j, Valid univ (law j)) (x : Ticket α t) : 0 ≤ ticket ξ law x := by
  rcases x with _|⟨j,S⟩
  · exact sub_nonneg.mpr hi
  exact mul_nonneg (div_nonneg nn (Nat.cast_nonneg _)) ((h j).nonneg _)

theorem ticket_avg (ξ : ℝ) (law : Fin t → α → ℝ) (f : Ticket α t → ℝ) :
    ∑ x, ticket ξ law x * f x =
      (1-ξ)*f none + ξ/(t:ℝ) * ∑ j, avg univ (law j) (fun S => f (some (j,S))) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have e : (univ : Finset α).powerset = univ := by ext; simp
  simp only [ticket,avg,e,mul_sum,mul_assoc]

theorem ticket_sum (ht : 0 < t) (ξ : ℝ) (law : Fin t → α → ℝ) :
    ∑ x, ticket ξ law x = 1 := by
  have k := ticket_avg ξ law (fun _ => 1)
  simp only [mul_one,avg_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_mul_cancel₀ _ (by positivity : (t:ℝ) ≠ 0),sub_add_cancel] at k
  exact k

def selected (X : Fin t → Finset α → Finset V) : Ticket α t → Finset V
  | none => ∅
  | some (j,S) => X j S

def unspent (x : Ticket α t) := flag (x = none)

theorem unspent_mean (ξ : ℝ) (law : Fin t → α → ℝ) :
    ∑ x, ticket ξ law x * unspent x = 1-ξ := by
  simp [unspent,flag,ticket]

end
end AHC.Coin
