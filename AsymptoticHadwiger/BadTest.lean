import AsymptoticHadwiger.Isolated
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}
variable {L : ℝ} {S : Finset (α ⊕ ℕ)} {i : α}
variable [DecidableEq α]

def risk (r : ℕ) (l q τ u a : ℝ) :=
  (2:ℝ)^r * exp (u^2 * (r * (l*q * exp (r*τ))) * (l * exp (r*τ) * (r * τ)) - u*a)

theorem Slack.bad_le (h : Slack V F e a r q l) (nt : 0 ≤ τ) (pl : 0 < l)
    (pq : 0 < q) (hr : 1 ≤ r) (mi : i ∈ F) {u z : ℝ}
    (nu : 0 ≤ u) (small : u * (r * (l*q * exp (r*τ))) ≤ 1)
    (mean : l * exp ((r:ℝ)^2 * (τ*q)) + z ≤ L) :
    prob (F.disjSum V) (select (rate F e a τ l)) (bad F e a q τ L i) ≤ risk r l q τ u z := by
  have hR := h.rates nt pl
  let p := select (rate F e a τ l)
  let E (T : Names) (S : Finset (α ⊕ ℕ)) := T.Nonempty ∧ L < test F e a q τ T S
  let M := exp (u^2 * (r * (l*q * exp (r*τ))) * (l * exp (r*τ) * (r * τ)) - u*z)
  have v : Valid (F.disjSum V) p := valid_select hR.nn
  have bound (T : Names) : prob (F.disjSum V) p (E T) ≤ M := by
    by_cases m : T.Nonempty
    · have zt := (h.family pq pl.le m).tail hR nt (mul_nonneg nt pq.le)
        (mul_nonneg pl.le pq.le) (h.removes_rank hr) nu small mean
      simp only [E,m,true_and]
      exact zt
    have n : E T = fun _ => False := by funext S; simp [E,m]
    rw [n]
    simp [prob,flag,M,(exp_pos _).le]
  refine (v.union_bound (e i).powerset E).trans
    ((sum_le_sum (g := fun _ => M) fun T _ => bound T).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h.rank i mi).2) (exp_pos _).le
end
end AHC.Matching
