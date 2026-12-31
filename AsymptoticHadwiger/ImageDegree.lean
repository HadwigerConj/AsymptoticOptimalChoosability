import AsymptoticHadwiger.SubsetPrice
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}


def degree (q : ℝ) (E : Images) (S : Names) :=
  (E.map (fun I => if S ⊆ I then price q I else 0)).sum

theorem degree_single (q : ℝ) (E : Images) (v : ℕ) :
    degree q E {v} = incidence q v E := by simp [degree,incidence]

theorem degree_nn (nq : 0 ≤ q) (E : Images) (S : Names) : 0 ≤ degree q E S := by
  apply Multiset.sum_nonneg
  intro z m
  obtain ⟨I,_,rfl⟩ := Multiset.mem_map.mp m
  split
  · exact pow_nonneg nq _
  exact le_rfl

theorem degree_zero (rank : ∀ I ∈ E, I.card ≤ R) (big : R < J.card) :
    degree q E J = 0 := by
  induction E using Multiset.induction_on with
  | empty => simp [degree]
  | cons I E ih =>
    have n : ¬J ⊆ I := fun s => big.not_ge
      ((card_le_card s).trans (rank I (Multiset.mem_cons_self _ _)))
    have z := ih (fun T m => rank T (Multiset.mem_cons_of_mem m))
    simp only [degree,Multiset.map_cons,Multiset.sum_cons,if_neg n,zero_add] at z ⊢
    exact z

theorem extensions (nq : 0 ≤ q) (rank : ∀ I ∈ E, I.card ≤ R) (S W : Names) :
    ∑ v ∈ W, degree q E (insert v S) ≤ R * degree q E S := by
  induction E using Multiset.induction_on with
  | empty => simp [degree]
  | cons I E ih =>
    have c := rank I (Multiset.mem_cons_self _ _)
    have b := ih (fun T m => rank T (Multiset.mem_cons_of_mem m))
    simp only [degree,Multiset.map_cons,Multiset.sum_cons,mul_add,sum_add_distrib] at b ⊢
    refine add_le_add ?_ b
    by_cases h : S ⊆ I
    · simp only [insert_subset_iff,h,and_true,if_true,sum_ite_mem,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans c)) (pow_nonneg nq _)
    simp [insert_subset_iff,h]

open scoped Classical

def exceptional (d : Data) (q y : ℝ) (i : ℕ) :=
  {v ∈ d.O | ¬d.G.Adj v i ∧ 1 ≤ y * degree q d.E {v,i}}

theorem heavy_pairs (h : Extremal p F U d) (ny : 0 ≤ y) (m : x ∈ d.live)
    (W : Names) (b : ∀ v ∈ W, 1 ≤ y * degree p.q d.E {v,x}) :
    (W.card:ℝ) ≤ y * (p.R * p.ρ) := by
  have a := extensions p.hq (E := d.E) (R := p.R) (fun I k => (h.images I k).2.2) {x} W
  rw [degree_single] at a
  have t := a.trans (mul_le_mul_of_nonneg_left (h.low_incidence m) (Nat.cast_nonneg _))
  have u := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at u
  exact u.trans (mul_le_mul_of_nonneg_left t ny)

theorem exceptional_card (h : Extremal p F U d) (ny : 0 ≤ y) (m : x ∈ d.A) :
    ((exceptional d p.q y x).card:ℝ) ≤ y * (p.R * p.ρ) := by
  classical
  exact heavy_pairs h ny (mem_union_right _ (h.active m)) _ fun _ k => (mem_filter.mp k).2.2

theorem memberships (h : Extremal p F U d) (ny : 0 ≤ y) (m : v ∈ d.O) :
    ((d.A.filter fun i => v ∈ exceptional d p.q y i).card:ℝ) ≤ y * (p.R * p.ρ) := by
  classical
  apply heavy_pairs h ny (mem_union_left _ m)
  intro i k
  rw [pair_comm]
  exact (mem_filter.mp (mem_filter.mp k).2).2.2
end
end AHC.State.Sample
