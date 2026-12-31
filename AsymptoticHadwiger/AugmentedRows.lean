import AsymptoticHadwiger.ProjectionUnion
import AsymptoticHadwiger.OptimalRows

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {B : Images} {μ : Names → ℝ}

/-- The singleton projections are used only in the incidence estimates. -/
def Admissible (p : Params) (U : Names) (B : Images) :=
  ∀ J ∈ B, J ⊆ U ∧ J.card ≤ p.R

theorem admissible_project (v : Valid p F U d) (P : Names) :
    Admissible p U (project P d.E) := by
  intro J hj
  obtain ⟨I,hi,rfl⟩ := Multiset.mem_map.mp hj
  have h := v.images _ (Multiset.mem_filter.mp hi).1
  exact ⟨sdiff_subset.trans h.1,(card_le_card sdiff_subset).trans h.2.2⟩

structure Augmented (p : Params) (d : Data) (B : Images) (μ : Names → ℝ) : Prop where
  nn : ∀ Q ∈ d.live.powerset, 0 ≤ μ Q
  support : ∀ Q ∈ d.live.powerset, μ Q ≠ 0 → Row p d Q ∧ Pass p.q p.θ (d.E + keep B) Q
  marginal : ∀ x ∈ d.live, (∑ Q ∈ d.live.powerset, if x ∈ Q then μ Q else 0) = due p d x
  upper : (∑ Q ∈ d.live.powerset, μ Q) ≤ value p d + p.β * cost p.q B

def augment (d : Data) (B : Images) := {d with E := d.E + keep B}

theorem row_augment {Q : Names} (r : Row p (augment d B) Q) :
    Row p d Q ∧ Pass p.q p.θ (d.E + keep B) Q :=
  ⟨⟨r.sub,r.edge,r.label,r.mark,(show Pass p.q p.θ (d.E + keep B) Q from r.pass).original p.hq⟩,
    r.pass⟩

theorem Valid.augment (v : Valid p F U d) (a : Admissible p U B) :
    Valid p F U (State.augment d B) := by
  refine ⟨v.model,v.disj,v.active,v.symm,v.actual,v.clique,v.sparse,v.marks,?_,?_,
    v.nn,fun _ r => v.dual _ (row_augment r).1⟩
  · intro x hx
    obtain ⟨u,n,b⟩ := v.cert _ hx
    refine ⟨u,n,b.trans_le ?_⟩
    change _ ≤ incidence p.q x (d.E + keep B)
    rw [incidence_add]
    exact le_add_of_nonneg_right (incidence_nn p.hq x _)
  · intro I hi
    rcases Multiset.mem_add.mp hi with l|r
    · exact v.images _ l
    obtain ⟨m,s⟩ := Multiset.mem_filter.mp r
    exact ⟨(a _ m).1,s,(a _ m).2⟩

theorem Extremal.augmented (h : Extremal p F U d) (a : Admissible p U B) :
    ∃ μ, Augmented p d B μ := by
  let e := augment d B
  let z := optimise p e
  have v := h.toValid.augment a
  obtain ⟨μ,r⟩ := v.optimise.exact_rows v.optimised
  refine ⟨μ,r.nn,?_,r.marginal,?_⟩
  · intro Q hQ nz
    have b := r.support Q hQ nz
    exact row_augment ⟨b.sub,b.edge,b.label,b.mark,b.pass⟩
  · have b := h.maximum z v.optimise
    change (∑ Q ∈ z.live.powerset, μ Q) ≤ _
    rw [r.total]
    change value p z + p.β * (2 * (U.card:ℝ) - d.live.card - d.O.card - cost p.q (d.E + keep B)) +
      2 * d.cert.card - p.ξ * d.marks.card - p.τ * d.A.card ≤
      value p d + p.β * (2 * (U.card:ℝ) - d.live.card - d.O.card - cost p.q d.E) +
      2 * d.cert.card - p.ξ * d.marks.card - p.τ * d.A.card at b
    rw [cost_add] at b
    change value p z ≤ _
    linarith only [b,mul_le_mul_of_nonneg_left (cost_keep p.hq B) p.hb.le]

theorem Augmented.integrate (m : Augmented p d B μ) (f : ℕ → ℝ) :
    ∑ Q ∈ d.live.powerset, μ Q * (∑ x ∈ Q, f x) = ∑ x ∈ d.live, due p d x * f x := by
  symm
  calc
    _ = ∑ x ∈ d.live, (∑ Q ∈ d.live.powerset, if x ∈ Q then μ Q else 0) * f x :=
      sum_congr rfl fun i hi => by rw [m.marginal i hi]
    _ = _ := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun Q hQ => ?_
      simp only [ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hQ),mul_sum]

def slack (d : Data) (Q : Names) := 1 - ∑ x ∈ Q, d.w x

theorem Augmented.slack_eq (m : Augmented p d B μ) (v : Valid p F U d) :
    ∑ Q ∈ d.live.powerset, μ Q * slack d Q =
      (∑ Q ∈ d.live.powerset, μ Q) - value p d := by
  simp only [slack,mul_sub,mul_one,sum_sub_distrib,m.integrate,v.sum_due]
  rfl

theorem Augmented.lower (m : Augmented p d B μ) (v : Valid p F U d) :
    value p d ≤ ∑ Q ∈ d.live.powerset, μ Q := by
  apply sub_nonneg.mp
  rw [← m.slack_eq v]
  apply sum_nonneg
  intro Q hQ
  by_cases z : μ Q = 0
  · simp [z]
  exact mul_nonneg (m.nn _ hQ) (sub_nonneg.mpr (v.dual _ (m.support _ hQ z).1))

theorem Augmented.integrated_load (m : Augmented p d B μ) (a : Admissible p U B) :
    ∑ Q ∈ d.live.powerset, μ Q * loadOn p.q Q B ≤ p.R * cost p.q B := by
  unfold loadOn
  rw [m.integrate]
  apply le_trans _ (total_incidence p d.live B (fun I h => (a _ h).2))
  apply sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (incidence_nn p.hq i _)
  unfold due
  split
  · exact le_rfl
  exact div_le_self zero_le_one (by linarith [p.hl])

end
end AHC.State
