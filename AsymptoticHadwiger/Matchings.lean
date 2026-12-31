import AsymptoticHadwiger.Budget
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} [DecidableEq α] {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}


/-- Edge indices distinguish parallel copies. -/
def degree (F : Finset α) (e : α → Names) (a : α → ℝ) (S : Names) : ℝ :=
  ∑ i ∈ F, if S ⊆ e i then a i else 0

structure Fractional (V : Names) (F : Finset α) (e : α → Names) (a : α → ℝ)
    (r : ℕ) (q : ℝ) : Prop where
  nn : ∀ i ∈ F, 0 ≤ a i
  sub : ∀ i ∈ F, e i ⊆ V
  rank : ∀ i ∈ F, (e i).Nonempty ∧ (e i).card ≤ r
  bound : ∀ S ⊆ V, S.Nonempty → S.card ≤ r → degree F e a S ≤ price q S

def DisjointEdges (F : Finset α) (e : α → Names) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (e i) (e j)

structure Law (F : Finset α) (e : α → Names) (a : α → ℝ) (err : ℝ)
    (μ : Finset α → ℝ) : Prop where
  nn : ∀ M ∈ F.powerset, 0 ≤ μ M
  support : ∀ M ∈ F.powerset, μ M ≠ 0 → DisjointEdges M e
  total : ∑ M ∈ F.powerset, μ M = 1
  inclusion : ∀ i ∈ F, (1-err)*a i ≤ ∑ M ∈ F.powerset, if i ∈ M then μ M else 0

theorem Law.weighted {μ : Finset α → ℝ} (m : Law F e a err μ)
    (nw : ∀ i ∈ F, 0 ≤ w i) :
    ∃ M ⊆ F, DisjointEdges M e ∧ (1-err) * (∑ i ∈ F, a i*w i) ≤ ∑ i ∈ M, w i := by
  let g (M : Finset α) := ∑ i ∈ M, w i
  let b := (1-err) * ∑ i ∈ F, a i*w i
  have eq : ∑ M ∈ F.powerset, μ M * g M =
      ∑ i ∈ F, (∑ M ∈ F.powerset, if i ∈ M then μ M else 0) * w i := by
    simp only [sum_mul]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro M hM
    simp only [g,ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hM),mul_sum]
  have le : b ≤ ∑ M ∈ F.powerset, μ M * g M := by
    unfold b
    rw [eq,mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (m.inclusion i hi) (nw i hi)
  by_contra! no
  have lt (M) (hM : M ∈ F.powerset) (z : μ M ≠ 0) : g M < b :=
    no M (mem_powerset.mp hM) (m.support M hM z)
  have pos : ∃ M ∈ F.powerset, μ M ≠ 0 := by
    by_contra! bad
    have h := sum_eq_zero bad
    linarith only [h,m.total]
  obtain ⟨M,hM,z⟩ := pos
  have strict : ∑ J ∈ F.powerset, μ J * g J < ∑ J ∈ F.powerset, μ J * b := by
    refine sum_lt_sum ?_ ⟨M,hM,mul_lt_mul_of_pos_left (lt M hM z)
      (lt_of_le_of_ne (m.nn M hM) (Ne.symm z))⟩
    intro J hJ
    by_cases u : μ J = 0
    · simp [u]
    exact mul_le_mul_of_nonneg_left (lt J hJ u).le (m.nn J hJ)
  rw [← sum_mul,m.total,one_mul] at strict
  exact strict.not_ge le
end
end AHC.Matching
