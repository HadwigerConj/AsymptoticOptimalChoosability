import AsymptoticHadwiger.ImageDegree
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}

open scoped Classical

def term (d : Data) (q y : ℝ) (J : Names) :=
  if 2 ≤ J.card ∧ d.G.IsIndepSet ↑J then y^J.card * degree q d.E J else 0

def mass (d : Data) (q y : ℝ) (S : Names) :=
  ∑ J ∈ S.powerset, term d q y J

def increment (d : Data) (q y : ℝ) (S : Names) (v : ℕ) :=
  ∑ J ∈ S.powerset, term d q y (insert v J)

theorem term_nn (nq : 0 ≤ q) (ny : 0 ≤ y) (d : Data) (J : Names) : 0 ≤ term d q y J := by
  unfold term
  split
  · exact mul_nonneg (pow_nonneg ny _) (degree_nn nq _ _)
  exact le_rfl

theorem mass_nn (nq : 0 ≤ q) (ny : 0 ≤ y) (d : Data) (S : Names) : 0 ≤ mass d q y S :=
  sum_nonneg fun J _ => term_nn nq ny d J

theorem increment_nn (nq : 0 ≤ q) (ny : 0 ≤ y) (d : Data) (S : Names) (v : ℕ) :
    0 ≤ increment d q y S v :=
  sum_nonneg fun _ _ => term_nn nq ny d _

theorem insert_mass (n : v ∉ S) : mass d q y (insert v S) =
    mass d q y S + increment d q y S v := split_powerset_sum n _

theorem term_of_pair (s : x ∈ J) (b : v ∈ J) (a : d.G.Adj x v) : term d q y J = 0 := by
  apply if_neg
  intro k
  exact k.2 s b a.ne a

theorem term_extension (h : Extremal p F U d) (ny : 0 ≤ y) (s : J ⊆ d.O)
    (n : Disjoint J W) :
    ∑ v ∈ W, term d p.q y (insert v J) ≤
      y * p.R * term d p.q y J + (if J.card = 1 then y^2 * p.R * p.ρ else 0) := by
  have ext := extensions p.hq (R := p.R) (E := d.E) (fun I m => (h.images I m).2.2) J W
  have b : ∑ v ∈ W, term d p.q y (insert v J) ≤
      y^(J.card + 1) * (p.R * degree p.q d.E J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ext (pow_nonneg ny _))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [term,card_insert_of_notMem (disjoint_right.mp n hi)]
    split
    · exact le_rfl
    exact mul_nonneg (pow_nonneg ny _) (degree_nn p.hq _ _)
  by_cases one : J.card = 1
  · rw [if_pos one]
    obtain ⟨x,rfl⟩ := card_eq_one.mp one
    have u := h.low_incidence (mem_union_left _ (s (mem_singleton_self x)))
    rw [card_singleton,degree_single,← mul_assoc] at b
    refine b.trans (le_add_of_nonneg_of_le ?_ (mul_le_mul_of_nonneg_left u (by positivity)))
    exact mul_nonneg (by positivity) (term_nn p.hq ny _ _)
  rw [if_neg one,add_zero]
  by_cases m : 2 ≤ J.card ∧ d.G.IsIndepSet ↑J
  · rw [term,if_pos m]
    exact b.trans (le_of_eq (by ring))
  rw [term,if_neg m,mul_zero]
  apply le_of_eq
  apply sum_eq_zero
  intro i hi
  apply if_neg
  intro t
  have c := t.1
  rw [card_insert_of_notMem (disjoint_right.mp n hi)] at c
  exact m ⟨by omega,fun _ a _ b => t.2 (mem_insert_of_mem a) (mem_insert_of_mem b)⟩

theorem total_increments (h : Extremal p F U d) (ny : 0 ≤ y) (s : S ⊆ d.O)
    (n : Disjoint S W) :
    ∑ v ∈ W, increment d p.q y S v ≤
      y * p.R * mass d p.q y S + S.card * (y^2 * p.R * p.ρ) := by
  have sing : S.powerset.filter (fun J => J.card = 1) = S.powersetCard 1 := by
    ext J; simp
  unfold increment
  rw [sum_comm]
  have b := sum_le_sum (s := S.powerset) fun J m => term_extension h ny
    ((mem_powerset.mp m).trans s) (n.mono_left (mem_powerset.mp m))
  rw [sum_add_distrib,← mul_sum,← sum_filter,sing,sum_const,nsmul_eq_mul,
    card_powersetCard,Nat.choose_one_right] at b
  exact b
end
end AHC.State.Sample
