import AsymptoticHadwiger.CoinTicketMoment

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β V : Type} [DecidableEq α] [Fintype α]
  {p : α → ℝ} {θ ξ : ℝ} {t : ℕ}

variable {C : Type} [Fintype β] [DecidableEq β] {L : β → Fin t → α → ℝ}
  (D : Tickets ξ L) {A : Finset C} {k : C → β}

def rest (A : Finset C) (k : C → β) (z : β → Ticket α t) :=
  A.filter (fun c => z (k c) = none)

theorem Tickets.lower (nn : 0 ≤ ξ) (inj : Function.Injective k)
    (size : A.card ≤ 3*t) {a : ℝ} (pos : 0 < a) (small : a ≤ 1) :
    prob univ D.law (fun S =>
      ((rest A k (fun j => D.pick j S)).card:ℝ) < (1-ξ)*A.card-a*t) ≤
      exp (-(a^2/32)*t) := by
  let F (c : C) (S : Finset (β × Ticket α t)) := unspent (D.pick (k c) S)
  have sep : Separate univ A (fun c => group (Ticket α t) (k c)) F 2 := by
    refine ⟨fun _ _ => subset_univ _,fun c _ => (D.reads (k c)).comp unspent,
      fun _ _ _ _ e => Copies.apart (inj.ne e) univ,?_⟩
    intro c _ S _
    unfold F unspent flag
    split <;> norm_num
  have identity (S : Finset (β × Ticket α t)) :
      ((rest A k (fun j => D.pick j S)).card:ℝ) = ∑ c ∈ A, F c S := by
    have e (c : C) : F c S = if D.pick (k c) S = none then (1:ℝ) else 0 := by
      by_cases l : D.pick (k c) S = none <;> simp [F,unspent,flag,l]
    simp only [rest,e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have e (c : C) : avg univ D.law (F c) = 1-ξ :=
    (D.expected (k c) unspent).trans (unspent_mean ξ (L _))
  have mean : (∑ c ∈ A, avg univ D.law (F c)) = (1-ξ)*A.card := by
    simp only [e,sum_const,nsmul_eq_mul,mul_comm]
  have w : (∑ c ∈ A, avg univ D.law (F c)) ≤ 4*t := by
    rw [mean]
    apply (mul_le_of_le_one_left (Nat.cast_nonneg A.card) (by linarith only [nn])).trans
    exact_mod_cast (show A.card ≤ 4*t by omega)
  simp only [identity]
  apply (sep.lower D.valid (show 0 ≤ a/16 by positivity) (by norm_num)
    (by linarith only [small]) w (a := a*t) (b := (1-ξ)*A.card-a*t)
    (by rw [mean,sub_add_cancel])).trans
  exact le_of_eq (congrArg exp (by ring))

end
end AHC.Coin
