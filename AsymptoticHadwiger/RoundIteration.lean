import AsymptoticHadwiger.CombineDraw
import AsymptoticHadwiger.RoundEstimate
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}
variable {L : ℝ} {S : Finset (α ⊕ ℕ)} {i : α}
variable [DecidableEq α]

variable {Q D u z c : ℝ} {n : ℕ}

/-- Scalar inequalities used at all rounds up to the stopping time. -/
structure Bounds (r : ℕ) (Q D τ u z c : ℝ) : Prop where
  rank : 1 ≤ r
  time : 0 ≤ τ
  arg : 0 ≤ u
  step : 0 ≤ z
  rate : 0 ≤ c
  small : ∀ q l : ℝ, 0 < q → q ≤ Q → 0 < l → l ≤ D →
    u * (r * (l*q * exp (r*τ))) ≤ 1
  mean : ∀ q l : ℝ, 0 < q → q ≤ Q → 0 < l → l ≤ D →
    l * exp ((r:ℝ)^2 * (τ*q)) + z ≤ l + 2*z
  limit : ∀ l : ℝ, 0 < l → l ≤ D → c * l * exp (2*(r*τ)) ≤ 1
  loss : ∀ q l : ℝ, 0 < q → q ≤ Q → 0 < l → l ≤ D →
    exp (r*τ) * risk r l q τ u z ≤ r*τ * τ

theorem Bounds.iterate (h : Bounds r Q D τ u z c) (s : Slack V F e a r q l)
    (pl : 0 < l) (pq : 0 < q) (ql : q * exp (n * τ) ≤ Q) (ll : l + n*(2*z) ≤ D) :
    ∃ d : Draw F e, ∀ i ∈ F, gain c τ n * a i ≤ d.marginal i := by
  have nt := h.time
  have nz := h.step
  induction n generalizing F a q l with
  | zero =>
    refine ⟨Draw.empty F e, fun i _ => ?_⟩
    simp [gain,Draw.marginal,Draw.empty,flag]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,exp_add,← mul_assoc] at ql
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ll
    have ll' : l + 2*z + n*(2*z) ≤ D := by linarith only [ll]
    have pl' : 0 < l + 2*z := by positivity
    have hq : q ≤ Q := by
      have e1 := one_le_exp_iff.mpr nt
      have e2 := one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) nt)
      exact (le_mul_of_one_le_right pq.le e1).trans
        ((le_mul_of_one_le_right (by positivity) e2).trans ql)
    have hl : l ≤ D := le_trans (le_add_of_nonneg_right (by positivity)) ll
    choose d hd using fun S : Finset (α ⊕ ℕ) =>
      ih (s.next pq pl.le pl'.le S) pl' (mul_pos pq (exp_pos _)) ql ll'
    refine ⟨combine s nt pl d, fun i mi => ?_⟩
    have loss := s.bad_le nt pl pq h.rank mi h.arg
      (h.small q l pq hq pl hl) (h.mean q l pq hq pl hl)
    have alive := s.survival nt pl mi loss
    have g := combined_bound s nt pl d mi (fun S m => hd S i m)
    have nn : 0 ≤ gain c τ n * nextMass e a τ i :=
      mul_nonneg (gain_nn h.rate nt n) (mul_nonneg (s.nn i mi) (exp_pos _).le)
    refine le_trans ?_ ((add_le_add (s.isolated nt pl mi)
      (mul_le_mul_of_nonneg_left alive nn)).trans g)
    exact step_gain h.rate nt pl (s.nn i mi) (h.limit l pl hl)
      (by unfold risk; positivity) (h.loss q l pq hq pl hl)
      (card_pos.mpr (s.rank i mi).1) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (s.rank i mi).2) nt) n

theorem Bounds.round (h : Bounds r Q D τ u z c) (s : Fractional V F e a r q)
    (pq : 0 < q) (ql : q * exp (n * τ) ≤ Q) (ll : 1 + n*(2*z) ≤ D)
    (final : 1 - err ≤ gain c τ n) : ∃ μ, Law F e a err μ := by
  obtain ⟨d,hd⟩ := h.iterate (s.slack pq.le) zero_lt_one pq ql ll
  exact ⟨d.atom,d.law fun i m =>
    (mul_le_mul_of_nonneg_right final (s.nn i m)).trans (hd i m)⟩
end
end AHC.Matching
