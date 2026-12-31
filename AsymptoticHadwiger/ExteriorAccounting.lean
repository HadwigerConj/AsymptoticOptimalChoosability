import AsymptoticHadwiger.ExteriorTest
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}

variable {K : ℝ}

theorem cover_average {R : Names → Prop} {g f : ℕ → ℝ} {ν : Names → ℝ}
    (m : FixedMass S R g K ν) {z : ℝ} (h : ∀ Q, R Q → ∑ i ∈ Q, f i ≤ z) :
    ∑ i ∈ S, g i * f i ≤ K * z := by
  calc
    _ = ∑ i ∈ S, throughSet S ν {i} * f i := sum_congr rfl fun i hi => by rw [m.exactAt _ hi]
    _ = ∑ Q ∈ S.powerset, ν Q * ∑ i ∈ Q, f i := by
      simp only [throughSet,sum_mul,singleton_subset_iff]
      rw [sum_comm]
      refine sum_congr rfl fun Q hQ => ?_
      simp only [ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hQ),mul_sum]
    _ ≤ _ := by
      rw [← m.total,sum_mul]
      apply sum_le_sum
      intro Q hQ
      by_cases u : ν Q = 0
      · simp [u]
      exact mul_le_mul_of_nonneg_left (h Q (m.support _ hQ u)) (m.nn Q hQ)

theorem fee_sum (v : Valid p F U d) (P S : Names) :
    ∑ i ∈ S, due p d i * fee p d P i ≤
      (blocked d P).card + p.R * cost p.q (project P d.E) / p.θ := by
  have le (i) (_ : i ∈ S) : due p d i * fee p d P i ≤ fee p d P i := by
    apply mul_le_of_le_one_left (fee_nn _ _ _ _)
    unfold due
    split
    · exact le_rfl
    exact div_le_self zero_le_one (by linarith [p.hl])
  apply (sum_le_sum le).trans
  simp only [fee,sum_add_distrib,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,
    ← sum_mul]
  exact add_le_add (Nat.cast_le.mpr (card_le_card inter_subset_right))
    (mul_le_mul_of_nonneg_right (total_incidence p S _ (fun _ h =>
      (admissible_project v P _ h).2)) (inv_nonneg.mpr p.ht))

theorem bonus_sum (m : b.border ⊆ S) (p : Params) (d : Data) (W : ℕ → Names) (P : Names) :
    ∑ i ∈ S, due p d i * bonus d b W P i =
      (∑ i ∈ b.border, due p d i * partWeight d (W i)) -
      (∑ i ∈ b.border, due p d i) * partWeight d P := by
  simp only [bonus,mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr m,mul_sub,sum_sub_distrib,sum_mul]

theorem Witnesses.exterior_account (w : Witnesses p d b W) (a : b.Paired d)
    (h : Extremal p F U d) (c : b.Outside d Y) (ht : 0 < p.θ)
    (inside : P ⊆ b.H) (row : Row p d P) (iso : isolates p d b B)
    (adm : Admissible p U B)
    (bound : score p U d - adjustment p U (b.exterior d W Y) +
      p.β * (cost p.q B + cost p.q (project P d.E)) ≤ K) :
    (∑ i ∈ Y ∪ d.L, due p d i * d.w i) +
      (K - ∑ i ∈ b.border, due p d i) * partWeight d P +
      (∑ i ∈ b.border, due p d i * partWeight d (W i)) ≤
        K + (blocked d P).card + p.R * cost p.q (project P d.E) / p.θ := by
  let E := B + project P d.E
  let e := b.exterior d W Y
  have ad : Admissible p U E := by
    intro I m
    exact (Multiset.mem_add.mp m).elim (adm _) (admissible_project h.toValid P I)
  have v : Valid p F U (b.finalData d W Y P B) := (w.exterior_valid a h.toValid c).augment ad
  have adj : adjustment p U (b.finalData d W Y P B) =
      adjustment p U e - p.β * cost p.q (keep E) := by
    change adjustment p U (augment e E) = _
    simp only [adjustment,augment,Data.live,cost_add]
    ring
  obtain ⟨ν,m⟩ := h.compare_cover v (K := K) (by
    rw [adj]
    have u := cost_keep p.hq E
    rw [show E = B + project P d.E from rfl,cost_add] at u
    linarith only [mul_le_mul_of_nonneg_left u p.hb.le,bound])
  have q := cover_average (f := fun i => d.w i + bonus d b W P i - fee p d P i) m
    (fun _ r => w.final_test a h.toValid c ht inside row iso r)
  change (∑ i ∈ Y ∪ d.L, due p d i * (d.w i + bonus d b W P i - fee p d P i)) ≤ _ at q
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at q
  rw [bonus_sum (c.contains a h.toValid)] at q
  linarith only [q,fee_sum h.toValid P (Y ∪ d.L)]

end Boundary

end
end AHC.State
