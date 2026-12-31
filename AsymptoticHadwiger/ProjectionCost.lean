import AsymptoticHadwiger.Deactivate
import AsymptoticHadwiger.CertificateCost

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {q : ℝ} {E : Images} {P Q T J : Names}

/-- Retain projected singletons for incidence counting only. -/
def project (P : Names) (E : Images) :=
  (E.filter (fun J => (J ∩ P).Nonempty)).map (fun J => J \ P)

def keep (E : Images) := E.filter fun J => 2 ≤ J.card

def loadOn (q : ℝ) (S : Names) (E : Images) := ∑ x ∈ S, incidence q x E

theorem load_cons (q : ℝ) (S J : Names) (E : Images) :
    loadOn q S (J ::ₘ E) = ((S ∩ J).card:ℝ) * price q J + loadOn q S E := by
  simp [loadOn,incidence,sum_add_distrib,sum_ite_mem]

theorem load_nn (hq : 0 ≤ q) (S : Names) (E : Images) : 0 ≤ loadOn q S E := by
  induction E using Multiset.induction_on with
  | empty => simp [loadOn,incidence]
  | cons J E ih =>
    rw [load_cons]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) ih

theorem cost_nn (hq : 0 ≤ q) (E : Images) : 0 ≤ cost q E := by
  exact Multiset.sum_nonneg (by
    intro x h
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h
    exact pow_nonneg hq _)

theorem cost_keep (hq : 0 ≤ q) (E : Images) : cost q (keep E) ≤ cost q E := by
  induction E using Multiset.induction_on with
  | empty => simp [cost,keep]
  | cons J E ih =>
    by_cases b : 2 ≤ J.card
    · simpa [keep,cost,b] using add_le_add (le_refl (price q J)) ih
    · simpa [keep,cost,b] using ih.trans (le_add_of_nonneg_left
        (show 0 ≤ price q J from pow_nonneg hq _))

theorem project_price (hq : 0 ≤ q) (one : q ≤ 1) (m : (J ∩ P).Nonempty) :
    q * price q (J \ P) ≤ ((P ∩ J).card:ℝ) * price q J + charge q P J := by
  have e : q * price q (J \ P) ≤ q ^ (J \ P).card := by
    rw [price,mul_comm,← pow_succ]
    exact pow_le_pow_of_le_one hq one (by omega)
  apply e.trans
  rw [inter_comm P J]
  by_cases big : 2 ≤ (J ∩ P).card
  · rw [charge,if_pos big]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
  have c : (J ∩ P).card = 1 := by have := card_pos.mpr m; omega
  have eq : J \ P = J \ (J ∩ P) := by ext; simp
  have k := card_sdiff_add_card_eq_card (show J ∩ P ⊆ J from inter_subset_left)
  rw [eq,show (J \ (J ∩ P)).card = J.card - 1 by omega,c,Nat.cast_one,one_mul,price]
  exact le_add_of_nonneg_right (charge_nn hq _ _)

theorem projected_cost (hq : 0 ≤ q) (one : q ≤ 1) (P : Names) (E : Images) :
    q * cost q (project P E) ≤ loadOn q P E + bill q P E := by
  induction E using Multiset.induction_on with
  | empty => simp [cost,project,loadOn,incidence,bill]
  | cons J E ih =>
    rw [load_cons]
    by_cases m : (J ∩ P).Nonempty
    · have b := project_price hq one m
      simp [project,cost,m,bill,mul_add] at ih ⊢
      linarith only [b,ih]
    · have b : 0 ≤ ((P ∩ J).card:ℝ) * price q J + charge q P J :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (charge_nn hq _ _)
      simp [project,cost,m,bill] at ih ⊢
      linarith only [b,ih]

theorem Extremal.project_cost (h : Extremal p F U d) (s : P ⊆ d.live)
    (pass : Pass p.q p.θ d.E P) :
    p.q * cost p.q (project P d.E) ≤ P.card * (p.ρ + p.θ) := by
  apply (projected_cost p.hq p.one P d.E).trans
  have b : loadOn p.q P d.E ≤ P.card * p.ρ := by
    simpa [loadOn] using sum_le_sum (s := P) (fun _ i => h.low_incidence (s i))
  have z : bill p.q P d.E ≤ p.θ * P.card := by
    rcases P.eq_empty_or_nonempty with e|n
    · rw [small_bill _ _ (by simp [e])]
      exact mul_nonneg p.ht (Nat.cast_nonneg _)
    exact (pass.bound p.ht Subset.rfl n).trans
      (mul_le_mul_of_nonneg_left (by linarith) p.ht)
  linarith only [b,z]

end
end AHC.State
