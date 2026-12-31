import AsymptoticHadwiger.WitnessGraph

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

open Matching
variable {μ : Names → ℝ} {K s : ℝ}

variable {e : Index} {q : ℝ}

theorem Interior.edge_row (w : Interior p d b K s μ) (a : b.Paired d)
    (v : Valid p F U d) (m : e ∈ b.edges μ) : Row p d (b.vertices e) := by
  obtain ⟨u,g,n,l⟩ := mem_edges.mp m
  exact a.interpret v (w.support _ u n) g l

theorem Interior.border_subset (_w : Interior p d b K s μ) (a : b.Paired d)
    (v : Valid p F U d) {S : Names} (hx : x ∈ S) (out : x ∉ b.H)
    (m : e ∈ b.edges μ) (sub : S ⊆ b.vertices e) :
    insert (b.rep x) (S.erase x) ⊆ b.kept ∧ (insert (b.rep x) (S.erase x)).card = S.card := by
  have ex := mem_edges.mp m
  have eq : x = e.2 := (mem_insert.mp (sub hx)).resolve_right
    (fun u => out (mem_inter.mp u).2)
  have z : S.erase x ⊆ b.H := by
    intro i hi
    have n : i ≠ e.2 := fun k => (mem_erase.mp hi).1 (k.trans eq.symm)
    exact (mem_inter.mp ((mem_insert.mp (sub (mem_erase.mp hi).2)).resolve_left n)).2
  have l := a.rep_label v (show x ∈ b.border from eq.symm ▸ ex.2.1)
  have n : b.rep x ∉ S.erase x := fun u => disjoint_left.mp (a.split v) (z u) l
  exact ⟨insert_subset (mem_union_right _ l) (z.trans subset_union_left),
    (card_insert_of_notMem n).trans (card_erase_add_one hx)⟩

theorem price_double (hs : 0 ≤ s) (h : 2*s ≤ q) (big : 2 ≤ J.card) :
    2 * price s J ≤ price q J := by
  have z : 2 ≤ (2:ℝ) ^ (J.card-1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ J.card - 1 by omega)
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*s) h (J.card-1))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right z (pow_nonneg hs _)

theorem Interior.fractional (w : Interior p d b K s μ) (a : b.Paired d)
    (h : Extremal p F U d) (rank : 1 ≤ (p.R:ℝ)*p.β) (hs : 0 ≤ s) (tiny : 2*s ≤ q) :
    Fractional U (b.edges μ) b.vertices (mass μ) p.R q := by
  have hq : 0 ≤ q := by linarith
  refine ⟨fun e m => w.nn _ (mem_edges.mp m).1,?_,?_,?_⟩
  · exact fun e m => (w.edge_row a h.toValid m).sub.trans h.live_sub
  · intro e m
    have k := (h.row_size (w.edge_row a h.toValid m)).trans rank
    exact ⟨insert_nonempty _ _,Nat.cast_le.mp (le_of_mul_le_mul_right k p.hb)⟩
  intro S _ ne c
  by_cases sub : S ⊆ b.H
  · apply (w.degree_inside a h.toValid sub).trans
    rcases lt_or_ge S.card 2 with small|big
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr ne; omega)
      have u := singleton_subset_iff.mp sub
      have l : i ∉ b.labels := disjoint_left.mp (a.split h.toValid) u
      rw [w.exactAt _ (mem_union_left _ u),price,card_singleton,Nat.sub_self,pow_zero]
      change 2 * (if i ∈ b.labels then (1:ℝ) else 1 / p.L) ≤ 1
      rw [if_neg l,← mul_div_assoc,mul_one,div_le_iff₀ (by linarith [p.hl]),one_mul]
      exact p.hl
    have m : S ∈ tests p (b.interior d) :=
      mem_filter.mpr ⟨mem_powerset.mpr (sub.trans subset_union_left),big,c⟩
    exact (mul_le_mul_of_nonneg_left (w.spread S m) (by norm_num)).trans
      (price_double hs tiny big)
  obtain ⟨x,hx,n⟩ := not_subset.mp sub
  by_cases existsEdge : ∃ i ∈ b.edges μ, S ⊆ b.vertices i
  · obtain ⟨i,hi,u⟩ := existsEdge
    obtain ⟨l,eq⟩ := w.border_subset a h.toValid hx n hi u
    apply (w.degree_border hx n).trans
    rcases lt_or_ge S.card 2 with small|big
    · have one : S.card = 1 := by have := card_pos.mpr ne; omega
      obtain ⟨j,jh⟩ := card_eq_one.mp (eq.trans one)
      rw [jh] at l ⊢
      rw [w.exactAt j (singleton_subset_iff.mp l),price,one,Nat.sub_self,pow_zero]
      unfold due
      split
      · exact le_rfl
      exact div_le_self zero_le_one (by linarith [p.hl])
    have m : insert (b.rep x) (S.erase x) ∈ tests p (b.interior d) :=
      mem_filter.mpr ⟨mem_powerset.mpr l,eq.symm ▸ big,eq.symm ▸ c⟩
    apply (w.spread _ m).trans
    rw [price,eq]
    exact pow_le_pow_left₀ hs (by linarith : s ≤ q) _
  · unfold degree
    rw [sum_eq_zero (fun i hi => if_neg (fun u => existsEdge ⟨i,hi,u⟩))]
    exact pow_nonneg hq _

end Boundary

end
end AHC.State
