import AsymptoticHadwiger.ActivationOrder
import AsymptoticHadwiger.TileOffer
import AsymptoticHadwiger.RoundGain

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local Cells
open Cells.Prepared
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {R : V → Finset C} {U W : Finset V} {i : Fin u.L}

/-- Live vertices eligible to use a given colour in a given part. -/
def eligible (U : Finset V) (R : V → Finset C) (k : C × Finset V) :=
  U.filter (fun x => k.1 ∈ R x ∧ P.key x k.1 = k)

theorem eligible_sub (k : C × Finset V) : P.eligible U R k ⊆ U := filter_subset _ _

def target (u : Schedule) (R : V → Finset C) (x : V) := (1+10*u.ξ)/((R x).card:ℝ)

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
theorem target_nn (x : V) : 0 ≤ target u R x := by
  have := u.pos
  unfold target
  positivity

theorem eligible_key {k : C × Finset V} (h : x ∈ P.eligible U R k) :
    x ∈ U ∧ k.1 ∈ R x ∧ P.key x k.1 = k := mem_filter.mp h

theorem eligible_iff (x : V) (c : C) (S : Finset V) :
    x ∈ P.eligible U R (c,S) ↔ x ∈ U ∧ c ∈ R x ∧ (P.parts c).part x = S := by
  simp only [eligible,mem_filter,key,Prod.mk.injEq,true_and]

theorem total_gain [Fintype C] (m : x ∈ U) (l : 0 < (R x).card) :
    (∑ k, gain u.ε u.ξ (target u R) (P.eligible U R k) x) = u.exponentGain := by
  rw [Fintype.sum_prod_type]
  let z := u.ξ*(1-2*u.ξ)*(1-u.ε)*target u R x
  have one (c : C) : (∑ S, gain u.ε u.ξ (target u R) (P.eligible U R (c,S)) x) =
      if c ∈ R x then z else 0 := by
    by_cases b : c ∈ R x <;> simp [gain,P.eligible_iff,m,b,z]
  simp only [one,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  unfold z target exponentGain
  field_simp

theorem miss_rate [Fintype C] (m : x ∈ U) (l : 0 < (R x).card) :
    exp (-(∑ k, gain u.ε u.ξ (target u R) (P.eligible U R k) x)) ≤ 1-u.drop := by
  rw [P.total_gain m l]
  exact u.gain_exp

end
end AHC.Schedule.Timing.Input
