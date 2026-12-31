import AsymptoticHadwiger.LevelRules

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι : Type} [Fintype V] {l l' : V → ℕ} {S T : Finset V}
  {j q : ℕ} {x : V} {c M : ℝ}

theorem peak (l : V → ℕ) (hc : 0 < c) :
    ∃ j, ∀ q, mass c l q ≤ mass c l j := by
  let n := univ.sup l
  obtain ⟨j,_,bound⟩ := exists_max_image (range (n+1)) (mass c l) (nonempty_range_iff.mpr (by omega))
  refine ⟨j,fun q => ?_⟩
  by_cases le : q ≤ n
  · exact bound q (mem_range.mpr (by omega))
  have empty : upper l q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x m => le ((mem_upper.mp m).trans (le_sup (mem_univ x)))
  unfold mass
  rw [empty,card_empty,Nat.cast_zero,mul_zero]
  positivity

variable [Fintype ι] {r : ι → Rule V c}

theorem Supported.bound (h : Supported r l) (pos : 0 < j) (hc : 0 < c)
    (maximal : ∀ q, mass c l q ≤ M) :
    mass c l j ≤ (c⁻¹ + ∑ i, (r i).cost)*M := by
  obtain ⟨S,ok,cov⟩ := h j pos
  have inc : upper l j ⊆ upper l (j+1) ∪ univ.biUnion S := by
    intro x m
    rcases (mem_upper.mp m).eq_or_lt with e|u
    · obtain ⟨i,a⟩ := cov x e.symm
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,a⟩)
    exact mem_union_left _ (mem_upper.mpr u)
  have num := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_biUnion_le))
  have z : ((upper l j).card:ℝ) ≤ (upper l (j+1)).card + ∑ i, ((S i).card:ℝ) := by
    exact_mod_cast num
  have next : c^j*(upper l (j+1)).card ≤ c⁻¹*M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (maximal (j+1)) (inv_nonneg.mpr hc.le))
    unfold mass
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_of_nonneg_left z (pow_nonneg hc.le j)).trans
  rw [mul_add,mul_sum,add_mul,sum_mul]
  exact add_le_add next (sum_le_sum fun i _ => (r i).bound pos (ok i) maximal)

theorem Supported.mass_le (h : Supported r l) (hc : 0 < c)
    (small : c⁻¹ + ∑ i, (r i).cost < 1) (q : ℕ) :
    mass c l q ≤ Fintype.card V := by
  obtain ⟨j,top⟩ := peak l hc
  have zero : mass c l 0 = Fintype.card V := by simp [mass,upper]
  by_cases e : j = 0
  · exact (top q).trans_eq (e.symm ▸ zero)
  have bound := h.bound (Nat.pos_of_ne_zero e) hc top
  have nn : 0 ≤ mass c l j := by unfold mass; positivity
  have eq : mass c l j = 0 := by
    by_contra ne
    exact bound.not_gt (by simpa only [one_mul] using
      mul_lt_mul_of_pos_right small (lt_of_le_of_ne nn (Ne.symm ne)))
  exact (top q).trans (eq.trans_le (Nat.cast_nonneg _))
end
end AHC.Levels
