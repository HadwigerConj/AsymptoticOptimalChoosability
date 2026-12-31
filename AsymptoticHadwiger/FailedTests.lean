import AsymptoticHadwiger.ListedBound
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {D : Finset Names}

theorem degree_sum (pq : 0 < q) (ns : 0 ≤ s)
    (size : ∀ T ∈ D, 2 ≤ T.card) (small : (m:ℝ)*s ≤ 1) (rank : ∀ J ∈ E, J.card ≤ m) :
    ∑ T ∈ D, price s T * degree q E T ≤ State.cost q E * ((m:ℝ)^2*s) := by
  induction E using Multiset.induction_on with
  | empty => simp [degree,State.cost]
  | cons J E ih =>
    have c := rank J (Multiset.mem_cons_self _ _)
    have b := ih (fun I u => rank I (Multiset.mem_cons_of_mem u))
    simp only [degree,State.cost,Multiset.map_cons,Multiset.sum_cons,mul_add,sum_add_distrib,add_mul] at b ⊢
    refine add_le_add ?_ b
    have u := row_price ns size small (Nat.cast_le.mpr c)
    rw [mul_comm (price q J)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right u (by unfold price; positivity : 0 ≤ price q J))
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun T _ => by split <;> simp)

theorem repriced (pq : 0 < q) (ps : 0 < s) (hs : s ≤ 1)
    (big : 2 ≤ T.card)
    (fail : price q T * s^(2*T.card) ≤ degree q E T) :
    price (q*s^8) T ≤ price (s^4) T * degree q E T := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fail
    (by unfold price; positivity : 0 ≤ price (s^4) T))
  unfold price
  rw [mul_pow,← pow_mul,← pow_mul,mul_left_comm,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ps.le hs (by omega)) (by positivity)

/-- D consists of the new ordinary exclusions at a failed search.
The old exclusions are repriced at the lower value of q. -/
theorem failed_tests (pq : 0 < q) (ps : 0 < s) (hs : s ≤ 1)
    (size : ∀ T ∈ D, 2 ≤ T.card) (small : (m:ℝ)*s^4 ≤ 1) (rank : ∀ J ∈ E, J.card ≤ m)
    (fail : ∀ T ∈ D, price q T * s^(2*T.card) ≤ degree q E T) :
    State.cost (q*s^8) (E + D.val) ≤ State.cost q E * (1 + m^2*s^4) := by
  have old : State.cost (q*s^8) E ≤ State.cost q E := by
    have eq : q*s^8 ≤ q := mul_le_of_le_one_right pq.le (pow_le_one₀ ps.le hs)
    clear rank fail
    induction E using Multiset.induction_on with
    | empty => simp [State.cost]
    | cons J E ih =>
      simp only [State.cost,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      exact add_le_add (pow_le_pow_left₀ (by positivity) eq _) ih
  rw [mul_add,mul_one]
  have add : State.cost (q*s^8) (E + D.val) =
      State.cost (q*s^8) E + ∑ T ∈ D, price (q*s^8) T := by
    simp only [State.cost,Multiset.map_add,Multiset.sum_add]
    rfl
  rw [add]
  exact add_le_add old ((sum_le_sum fun T h =>
    repriced pq ps hs (size T h) (fail T h)).trans
      (degree_sum pq (by positivity) size small rank))
end
end AHC.Earlier
