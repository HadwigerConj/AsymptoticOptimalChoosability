import AsymptoticHadwiger.Exterior

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}


theorem bill_mono (hq : 0 ≤ q) (m : A ≤ B) (T : Names) : bill q T A ≤ bill q T B := by
  obtain ⟨D,rfl⟩ := exists_add_of_le m
  rw [bill_add]
  exact le_add_of_nonneg_right (bill_nn hq _ _)

theorem Witnesses.old_budget (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (out : Disjoint Q b.H)
    (r : Pass p.q p.θ (reattach (b.target W) d.E + B) Q) :
    Pass p.q p.θ (d.E + B) Q := by
  intro T s big
  have u := r T s big
  rw [bill_add] at u ⊢
  apply le_trans _ u
  apply add_le_add _ le_rfl
  have step (J : Names) : charge p.q T J ≤ charge p.q T (J.image (redirect (b.target W) J)) := by
    apply charge_compare p.hq p.one (card_image_of_injOn (redirect_inj (w.idem a v) J)).symm
    apply card_le_card
    intro i hi
    obtain ⟨m,t⟩ := mem_inter.mp hi
    have fx := w.fixed (disjoint_left.mp out (s t))
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,m,redirect_fixed fx J⟩,t⟩
  generalize d.E = E
  induction E using Multiset.induction_on with
  | empty => simp [bill,reattach]
  | cons J E ih =>
    simp only [bill,reattach,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    exact add_le_add (step J) ih

theorem Witnesses.restore_budget (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y)
    (u : Q ⊆ Y ∪ d.L) (r : Pass p.q p.θ ((b.exterior d W Y).E + B) Q) :
    Pass p.q p.θ (d.E + B) Q := by
  unfold exterior at r
  simp only [add_assoc] at r
  have z := w.old_budget a v ((c.disjoint a v).mono_left u) r
  rw [add_comm (allCopies d.E W b.border) B,← add_assoc] at z
  exact z.original p.hq

theorem Witnesses.append_budget (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y)
    (r : Row p (b.exterior d W Y) Q) (m : i ∈ b.border) (hi : i ∈ Q) :
    Pass p.q p.θ d.E (Q ∪ W i) := by
  have u : (Q ∪ W i).image (identify (insert i (W i)) i) ⊆ Q := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold identify
    split
    · exact hi
    rename_i n
    exact (mem_union.mp hx).resolve_right (fun z => n (mem_insert_of_mem z))
  apply (w.row i m).pass.expand p.hq p.one p.ht (mem_insert_self _ _)
  intro T sub big
  have st := sub.trans u
  have out := (c.disjoint a v).mono_left (st.trans r.sub)
  have bd := r.pass T st big
  change bill p.q T (reattach (b.target W) d.E + allCopies d.E W b.border) ≤ _ at bd
  rw [bill_add] at bd
  exact (w.bill_compare a v m out _).trans ((add_le_add le_rfl
    (bill_mono p.hq (copies_le _ _ m) T)).trans bd)

theorem Witnesses.restore_row (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y) (r : Row p (b.exterior d W Y) Q) :
    Row p d Q := by
  refine ⟨r.sub.trans (union_subset_union c.sub Subset.rfl),?_,r.label,?_,?_⟩
  · have ord (x) (hx : x ∈ Q) (o : x ∈ d.O) : x ∈ Y :=
      (mem_union.mp (r.sub hx)).resolve_right (v.off o)
    intro x hx o y hy l
    exact r.edge _ hx (ord _ hx o) _ hy (mem_union.mpr
      ((mem_union.mp l).imp_left (ord _ hy)))
  · intro e he i j
    apply r.mark e _ i j
    have fx := w.fixed (disjoint_left.mp (c.disjoint a v) (r.sub j))
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,he,by simp [fx]⟩,r.sub j⟩
  · have z := w.restore_budget a v c r.sub (B := 0) (by rw [add_zero]; exact r.pass)
    rwa [add_zero] at z
end Boundary

end
end AHC.State
