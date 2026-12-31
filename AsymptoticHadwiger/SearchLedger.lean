import AsymptoticHadwiger.FailedTests
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {ξ loss : ℝ} {t i l : ℕ}

def eraseVertex (x : ℕ) (E : Images) := E.filter fun T => x ∉ T

theorem deletion_cost (x : ℕ) (q : ℝ) (E : Images) :
    State.cost q (eraseVertex x E) + degree q E {x} = State.cost q E := by
  induction E using Multiset.induction_on with
  | empty => simp [State.cost,eraseVertex,degree]
  | cons J E ih =>
    by_cases h : x ∈ J
    · simp [State.cost,eraseVertex,degree,h] at ih ⊢
      linarith only [ih]
    simp [State.cost,eraseVertex,degree,h] at ih ⊢
    linarith only [ih]

/-- After i selections and l failed searches, loss is the weight
of all positive vertices deleted at the incidence cutoff. -/
structure Ledger (t : ℕ) (ξ q : ℝ) (E : Images) (i l : ℕ) (loss : ℝ) : Prop where
  positive : 0 < ξ
  base : 0 < q
  selections : i ≤ t
  failures : ξ*l ≤ 1
  nonneg : 0 ≤ loss
  balance : State.cost q E + loss/(2*ξ) ≤ 2*t + (i:ℝ)/2 + ξ*l*t/2

namespace Ledger
variable (h : Ledger t ξ q E i l loss)
include h

theorem limit : State.cost q E + loss/(2*ξ) ≤ 3*t := by
  linarith only [h.balance,show (i:ℝ) ≤ t from Nat.cast_le.mpr h.selections,
    mul_le_mul_of_nonneg_right h.failures (Nat.cast_nonneg (α:=ℝ) t)]

theorem cost_bound : State.cost q E ≤ 3*t :=
  (le_add_of_nonneg_right (div_nonneg h.nonneg (by linarith only [h.positive]))).trans h.limit

theorem deleted : loss ≤ 6*ξ*t := by
  have u : loss/(2*ξ) ≤ 3*t := by linarith only [h.limit,cost_nn h.base.le E]
  linarith only [(div_le_iff₀ (by linarith only [h.positive] : 0 < 2*ξ)).mp u]

theorem erase (cut : 1 ≤ ξ*u) (bad : u < degree q E {x}) {w : ℝ}
    (nw : 0 ≤ w) (cap : w ≤ 2) :
    Ledger t ξ q (eraseVertex x E) i l (loss+w) := by
  refine ⟨h.positive,h.base,h.selections,h.failures,add_nonneg h.nonneg nw,?_⟩
  have price : w/(2*ξ) ≤ degree q E {x} := by
    apply (div_le_iff₀ (by linarith only [h.positive] : 0 < 2*ξ)).mpr
    linarith only [cut,cap,mul_lt_mul_of_pos_left bad h.positive]
  rw [add_div]
  linarith only [price,h.balance,deletion_cost x q E]

theorem select {F : Images} (more : i < t) (price : State.cost q F ≤ State.cost q E + 1/2) :
    Ledger t ξ q F (i+1) l loss := by
  refine ⟨h.positive,h.base,more,h.failures,h.nonneg,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [price,h.balance]

theorem failed {F : Images} (more : ξ*(l+1:ℝ) ≤ 1) (pos : 0 < s)
    (small : 6*m^2*s^4 ≤ ξ)
    (price : State.cost (q*s^8) F ≤ State.cost q E * (1+m^2*s^4)) :
    Ledger t ξ (q*s^8) F i (l+1) loss := by
  refine ⟨h.positive,mul_pos h.base (by positivity),h.selections,
    by simpa using more,h.nonneg,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h.balance,price,mul_le_mul_of_nonneg_right h.cost_bound
    (by positivity : 0 ≤ (m:ℝ)^2*s^4),mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) t)]
end Ledger
end
end AHC.Earlier
