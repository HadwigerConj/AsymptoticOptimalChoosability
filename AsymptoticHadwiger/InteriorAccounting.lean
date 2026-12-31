import AsymptoticHadwiger.WitnessDegrees

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

open Matching
variable {μ : Names → ℝ} {K s : ℝ}

def partWeight (d : Data) (Q : Names) := ∑ i ∈ Q, d.w i
def benefit (p : Params) (d : Data) (b : Boundary) (e : Index) :=
  due p d e.2 * partWeight d (e.1 ∩ b.H)
def expected (p : Params) (d : Data) (b : Boundary) (μ : Names → ℝ) :=
  ∑ e ∈ b.edges μ, mass μ e * benefit p d b e

theorem Interior.boundary_total (w : Interior p d b K s μ) (a : b.Paired d) (v : Valid p F U d) :
    ∑ Q ∈ b.kept.powerset, μ Q * ∑ i ∈ b.pins Q, due p d i =
      ∑ i ∈ b.border, due p d i := by
  simp only [pins,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h := w.exactAt _ (show b.rep i ∈ b.kept from mem_union_right _ (a.rep_label v hi))
  rw [due,if_pos (show b.rep i ∈ (b.interior d).L from a.rep_label v hi)] at h
  have z := congrArg (fun y : ℝ => y * due p d i) h
  simpa only [throughSet,singleton_subset_iff,sum_mul,ite_mul,zero_mul,one_mul] using z

theorem Interior.ordinary_total (w : Interior p d b K s μ) (a : b.Paired d) (v : Valid p F U d) :
    ∑ Q ∈ b.kept.powerset, μ Q * partWeight d (Q ∩ b.H) =
      ∑ i ∈ b.H, due p d i * d.w i := by
  have eq (Q : Names) : partWeight d (Q ∩ b.H) = ∑ i ∈ b.H, if i ∈ Q then d.w i else 0 := by
    rw [partWeight,sum_ite_mem,inter_comm]
  simp only [eq,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h := w.exactAt _ (show i ∈ b.kept from mem_union_left _ hi)
  have same : due p (b.interior d) i = due p d i := by
    rw [due,if_neg (show i ∉ (b.interior d).L from disjoint_left.mp (a.split v) hi),
      due,if_neg (v.off (a.inside hi))]
  have z := congrArg (fun y : ℝ => y * d.w i) (h.trans same)
  simpa only [throughSet,singleton_subset_iff,sum_mul,ite_mul,zero_mul] using z

theorem Interior.benefit_le (w : Interior p d b K s μ) (a : b.Paired d)
    (v : Valid p F U d) {e : Index} (m : e ∈ b.edges μ) :
    0 ≤ benefit p d b e ∧ benefit p d b e ≤ due p d e.2 := by
  have row := w.edge_row a v m
  have sub : e.1 ∩ b.H ⊆ b.vertices e := subset_insert _ _
  have u := (due_pos p d e.2).le
  exact ⟨mul_nonneg u (sum_nonneg fun _ j => v.nn _ (row.sub (sub j))),
    mul_le_of_le_one_right u (v.dual _ (row.down sub))⟩

theorem Interior.expected_le (w : Interior p d b K s μ) (a : b.Paired d)
    (h : Extremal p F U d) : expected p d b μ ≤ p.t := by
  apply le_trans _ (a.border_bound h)
  rw [← w.boundary_total a h.toValid,← edges_sum b μ (fun e => due p d e.2)]
  exact sum_le_sum fun e m => mul_le_mul_of_nonneg_left (w.benefit_le a h.toValid m).2
    (w.nn _ (mem_edges.mp m).1)

theorem best_ordinary (p : Params) (d : Data) (b : Boundary) :
    ∃ P ⊆ b.H, Row p d P ∧ ∀ Q ⊆ b.H, Row p d Q → partWeight d Q ≤ partWeight d P := by
  classical
  let A := b.H.powerset.filter (Row p d)
  obtain ⟨P,h,m⟩ := exists_max_image A (partWeight d)
    ⟨∅,mem_filter.mpr ⟨empty_mem_powerset _,row_empty p d⟩⟩
  exact ⟨P,mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,
    fun Q sub row => m Q (mem_filter.mpr ⟨mem_powerset.mpr sub,row⟩)⟩

theorem Interior.account (w : Interior p d b K s μ) (a : b.Paired d)
    (v : Valid p F U d) {P : Names}
    (best : ∀ Q ⊆ b.H, Row p d Q → partWeight d Q ≤ partWeight d P) :
    ∑ i ∈ b.H, due p d i * d.w i ≤
      (K - ∑ i ∈ b.border, due p d i) * partWeight d P + expected p d b μ := by
  have per (Q) (u : Q ∈ b.kept.powerset) :
      μ Q * partWeight d (Q ∩ b.H) ≤
        (μ Q - μ Q * (∑ i ∈ b.pins Q, due p d i)) * partWeight d P +
        μ Q * (∑ i ∈ b.pins Q, benefit p d b (Q,i)) := by
    by_cases n : μ Q = 0
    · simp [n]
    have r := w.support Q u n
    have k := (a.pins_bound v r).2
    have g := best _ inter_subset_right ((a.old_row v r).down inter_subset_left)
    have l := mul_le_mul_of_nonneg_left g (mul_nonneg (w.nn Q u) (sub_nonneg.mpr k))
    simp only [benefit,← sum_mul]
    linarith only [l]
  have z := sum_le_sum per
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,w.total,w.boundary_total a v,w.ordinary_total a v] at z
  rw [expected,edges_sum]
  exact z
end Boundary

end
end AHC.State
