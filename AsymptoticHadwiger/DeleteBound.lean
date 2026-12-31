import AsymptoticHadwiger.DeleteState
import AsymptoticHadwiger.Growth
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {x : ℕ} {C : Names}

theorem Valid.loss (v : Valid p F U d) (hx : x ∈ d.live) (C : Names) :
    value p (delete d x C) + due p d x * d.w x = value p d := by
  obtain ⟨_,o,l,_⟩ := v.delete_eq x C
  unfold value due
  rw [o,l,show (delete d x C).w = d.w from rfl]
  split
  · rename_i h
    rw [erase_eq_of_notMem (disjoint_right.mp v.disj h),one_mul,add_right_comm,
      sum_erase_add _ _ h]
  · rename_i h
    have i := (mem_union.mp hx).resolve_right h
    rw [erase_eq_of_notMem h,add_assoc,one_div,div_eq_mul_inv,mul_comm _ (d.w x),
      ← add_mul,sum_erase_add _ _ i,div_eq_mul_inv]

theorem Extremal.delete_bound (h : Extremal p F U d) (hx : x ∈ d.live)
    (hc : ∀ i ∈ C, i ∈ U ∧ i ∉ d.live ∩ d.live.erase x ∧ p.ρ < incidence p.q i d.E) :
    p.β + p.ξ * (incident d x).card + 2 * ((C.card:ℝ) - d.cert.card) ≤
      due p d x * d.w x := by
  let e := delete d x C
  have b := h.maximum e (h.toValid.restrict hc)
  have card : (e.live.card:ℝ) + 1 = d.live.card := by
    rw [show e.live = _ from (h.delete_eq x C).1]
    exact_mod_cast card_erase_add_one hx
  have ord : (e.O.card:ℝ) ≤ d.O.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have act : (e.A.card:ℝ) ≤ d.A.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have marks : (e.marks.card:ℝ) + (incident d x).card = d.marks.card := by
    exact_mod_cast (h.delete_eq x C).2.2.2
  have loss := h.loss hx C
  unfold value at loss
  unfold score at b
  rw [show e.cert = C from rfl,show e.E = d.E from rfl] at b
  linarith only [b,loss,congrArg (fun y : ℝ => p.β*y) card,
    congrArg (fun y : ℝ => p.ξ*y) marks,mul_le_mul_of_nonneg_left ord p.hb.le,
    mul_le_mul_of_nonneg_left act p.ha]

theorem Valid.due_le (v : Valid p F U d) (hx : x ∈ d.live) :
    due p d x * d.w x ≤ 1 := by
  apply le_trans _ (v.le_one _ hx)
  apply mul_le_of_le_one_left (v.nn _ hx)
  unfold due
  split
  · exact le_rfl
  · exact div_le_self zero_le_one (by linarith [p.hl])

theorem Extremal.low_incidence (h : Extremal p F U d) (hx : x ∈ d.live) :
    incidence p.q x d.E ≤ p.ρ := by
  by_contra! high
  have out : x ∉ d.cert := fun c => (h.cert _ c).2.1 hx
  have b := h.delete_bound (C := insert x d.cert) hx (by
    intro i hi
    rcases mem_insert.mp hi with rfl|c
    · exact ⟨h.live_sub hx,fun m => (mem_erase.mp (mem_inter.mp m).2).1 rfl,high⟩
    obtain ⟨u,n,s⟩ := h.cert _ c
    exact ⟨u,fun m => n (mem_inter.mp m).1,s⟩)
  rw [card_insert_of_notMem out,Nat.cast_add,Nat.cast_one] at b
  linarith only [b,h.due_le hx,p.hb,mul_nonneg p.hx (Nat.cast_nonneg (α := ℝ) (incident d x).card)]

theorem Extremal.vertex_bound (h : Extremal p F U d) (hx : x ∈ d.live) :
    p.β + p.ξ * (incident d x).card ≤ due p d x * d.w x := by
  have b := h.delete_bound (C := d.cert) hx (by
    intro i hi
    obtain ⟨u,n,s⟩ := h.cert _ hi
    exact ⟨u,fun m => n (mem_inter.mp m).1,s⟩)
  simpa using b

theorem Extremal.due_lower (h : Extremal p F U d) (hx : x ∈ d.live) :
    p.β ≤ due p d x * d.w x :=
  (le_add_of_nonneg_right (mul_nonneg p.hx (Nat.cast_nonneg _))).trans (h.vertex_bound hx)

theorem Extremal.rounded_lower (h : Extremal p F U d) (r : Room p) (hx : x ∈ d.O) :
    p.β < rounded p d x := by
  have b := h.due_lower (mem_union_left _ hx)
  rw [due,if_neg (disjoint_left.mp h.disj hx),one_div,inv_mul_eq_div] at b
  have m := (le_div_iff₀ (by linarith [p.hl] : 0 < p.L)).mp b
  have z := (round_sum p d {x}).2
  simp only [sum_singleton,card_singleton,Nat.cast_one,mul_one] at z
  linarith only [m,z,mul_le_mul_of_nonneg_left p.hl p.hb.le,r.2.2,p.hb]

theorem Extremal.row_size (h : Extremal p F U d) {Q : Names} (r : Row p d Q) :
    (Q.card:ℝ) * p.β ≤ 1 := by
  have b (i) (hi : i ∈ Q) : p.β ≤ d.w i := by
    have u := r.sub hi
    apply (h.due_lower u).trans
    apply mul_le_of_le_one_left (h.nn _ u)
    unfold due
    split
    · exact le_rfl
    · exact div_le_self zero_le_one (by linarith [p.hl])
  simpa using (sum_le_sum b).trans (h.dual _ r)

end
end AHC.State
