import AsymptoticHadwiger.SelectionBill
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}


/-- Keep only images having at most one of the new group labels. -/
def update (P : Names) (a : ℕ) (A : Names) (E : Images) :=
  (State.contract P a E).filter fun J => (J ∩ A).card ≤ 1

theorem update_cost (pq : 0 < q) (P : Names) (a : ℕ) (A : Names) (E : Images) :
    State.cost q (update P a A E) ≤ State.cost q (State.contract P a E) := by
  have sub : update P a A E ≤ State.contract P a E := Multiset.filter_le _ _
  obtain ⟨M,h⟩ := exists_add_of_le sub
  rw [h]
  simpa only [State.cost,Multiset.map_add,Multiset.sum_add] using
    le_add_of_nonneg_right (a:=State.cost q (update P a A E)) (cost_nn pq.le M)

theorem selection_update (pq : 0 < q) (ns : 0 < s) (hs : s ≤ 1)
    (permitted : ∀ T ⊆ I, 2 ≤ T.card → degree q E T < price q T * s^(2*T.card))
    (unlisted : ∀ T ⊆ I, 1 ≤ T.card →
      degree q E (insert a T) < q^T.card * s^T.card)
    (sub : P ⊆ insert a I) (mem : a ∈ P)
    (small : P.card*s ≤ 1) (limit : (P.card:ℝ)^2*s < 1)
    (sizes : ∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ m) (A : Names) :
    State.cost q (update P a A E) ≤ State.cost q E + (P.card:ℝ)^2*s ∧
      ∀ J ∈ update P a A E, 2 ≤ J.card ∧ J.card ≤ m ∧ (J ∩ A).card ≤ 1 := by
  have bd := selection_bill pq ns.le small (E:=E)
    (fun _ h b => merge_bound pq ns hs permitted unlisted (h.trans sub) b)
  refine ⟨(update_cost pq P a A E).trans
    ((cost_delta pq.le mem E).trans (add_le_add le_rfl bd)),?_⟩
  intro J j
  obtain ⟨r,k⟩ := Multiset.mem_filter.mp j
  obtain ⟨T,t,rfl⟩ := Multiset.mem_map.mp r
  exact ⟨no_collapse pq (bd.trans_lt limit) mem t (sizes _ t).1,
    card_image_le.trans (sizes _ t).2,k⟩

/-- If the image contains at most one label, discarding the other
images cannot hide an original exclusion. -/
theorem expand_update (one : (W ∩ A).card ≤ 1)
    (pass : ∀ J ∈ update P a A E, ¬J ⊆ W)
    (sub : T.image (identify P a) ⊆ W) : ∀ J ∈ E, ¬J ⊆ T := by
  intro J j h
  have u := (image_subset_image (f:=identify P a) h).trans sub
  exact pass _ (Multiset.mem_filter.mpr
    ⟨Multiset.mem_map_of_mem _ j,(card_le_card (inter_subset_inter u Subset.rfl)).trans one⟩) u
end
end AHC.Earlier
