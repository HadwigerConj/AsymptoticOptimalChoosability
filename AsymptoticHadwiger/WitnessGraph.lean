import AsymptoticHadwiger.Matchings
import AsymptoticHadwiger.BorderSum
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

open Matching
variable {μ : Names → ℝ} {K s : ℝ}

abbrev Index := Names × ℕ

def edges (b : Boundary) (μ : Names → ℝ) : Finset Index := by
  classical
  exact (b.kept.powerset ×ˢ b.border).filter fun e => μ e.1 ≠ 0 ∧ b.rep e.2 ∈ e.1

def vertices (b : Boundary) (e : Index) := insert e.2 (e.1 ∩ b.H)
def mass (μ : Names → ℝ) (e : Index) := μ e.1

theorem mem_edges {e : Index} : e ∈ b.edges μ ↔
    e.1 ∈ b.kept.powerset ∧ e.2 ∈ b.border ∧ μ e.1 ≠ 0 ∧ b.rep e.2 ∈ e.1 := by
  classical
  simp only [edges,mem_filter,mem_product,and_assoc]

theorem edges_sum (b : Boundary) (μ : Names → ℝ) (g : Index → ℝ) :
    (∑ e ∈ b.edges μ, mass μ e * g e) =
      ∑ Q ∈ b.kept.powerset, μ Q * (∑ x ∈ b.pins Q, g (Q,x)) := by
  classical
  unfold edges
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun Q _ => ?_
  rw [pins,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases n : μ Q = 0 <;> simp [mass,n]

theorem edge_degree (b : Boundary) (μ : Names → ℝ) (S : Names) :
    degree (b.edges μ) b.vertices (mass μ) S =
      ∑ Q ∈ b.kept.powerset, μ Q * (∑ i ∈ b.pins Q,
        if S ⊆ insert i (Q ∩ b.H) then (1:ℝ) else 0) := by
  refine Eq.trans ?_ (b.edges_sum μ (fun e => if S ⊆ b.vertices e then 1 else 0))
  apply sum_congr rfl
  intro i _
  split <;> simp

structure Interior (p : Params) (d : Data) (b : Boundary) (K s : ℝ) (μ : Names → ℝ) : Prop
    extends FixedMass b.kept (Row p (b.interior d)) (due p (b.interior d)) K μ where
  spread : ∀ I ∈ tests p (b.interior d), throughSet b.kept μ I ≤ price s I

theorem Interior.degree_inside (w : Interior p d b K s μ) (a : b.Paired d)
    (v : Valid p F U d) {S : Names} (sub : S ⊆ b.H) :
    degree (b.edges μ) b.vertices (mass μ) S ≤ 2 * throughSet b.kept μ S := by
  rw [edge_degree,throughSet,mul_sum]
  apply sum_le_sum
  intro Q hQ
  by_cases z : μ Q = 0
  · simp [z]
  have r := w.support Q hQ z
  by_cases l : S ⊆ Q
  · have c : ((b.pins Q).card:ℝ) ≤ 2 := by exact_mod_cast (a.pins_bound v r).1
    rw [if_pos l,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (w.nn Q hQ)
    apply le_trans _ c
    apply le_trans (b := ∑ _i ∈ b.pins Q, (1:ℝ))
    · exact sum_le_sum fun _ _ => by split <;> norm_num
    simp
  rw [if_neg l]
  have no (i) (hi : i ∈ b.pins Q) : ¬ S ⊆ insert i (Q ∩ b.H) := by
    intro u
    refine l (fun j hj => (mem_inter.mp ((mem_insert.mp (u hj)).resolve_left ?_)).1)
    intro e
    exact a.border_out v (mem_filter.mp hi).1 (e ▸ sub hj)
  rw [sum_eq_zero (fun i hi => if_neg (no i hi)),mul_zero,mul_zero]

theorem Interior.degree_border (w : Interior p d b K s μ)
    {S : Names} (hx : x ∈ S) (out : x ∉ b.H) :
    degree (b.edges μ) b.vertices (mass μ) S ≤
      throughSet b.kept μ (insert (b.rep x) (S.erase x)) := by
  rw [edge_degree,throughSet]
  apply sum_le_sum
  intro Q hQ
  have lone (i) (_ : i ∈ b.pins Q) (n : i ≠ x) :
      (if S ⊆ insert i (Q ∩ b.H) then (1:ℝ) else 0) = 0 := by
    rw [if_neg]
    exact fun m => out (mem_inter.mp ((mem_insert.mp (m hx)).resolve_left n.symm)).2
  by_cases m : x ∈ b.pins Q
  · rw [sum_eq_single_of_mem x m lone]
    split
    · rename_i s'
      have sub : insert (b.rep x) (S.erase x) ⊆ Q :=
        insert_subset (mem_filter.mp m).2 (fun i hi => (mem_inter.mp
          ((mem_insert.mp (s' (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1)).1)
      rw [if_pos sub,mul_one]
    · rw [mul_zero]
      split
      · exact w.nn _ hQ
      exact le_rfl
  rw [sum_eq_zero (fun i hi => lone i hi (fun e => m (e ▸ hi))),mul_zero]
  split
  · exact w.nn _ hQ
  exact le_rfl

end Boundary

end
end AHC.State
