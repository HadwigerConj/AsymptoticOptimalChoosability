import AsymptoticHadwiger.Connectivity

namespace AHC.Path
open Finset SimpleGraph
variable {G : SimpleGraph ℕ} {S T : Finset ℕ} {x y : ℕ}

theorem Joined.spread (h : Joined G S) {P : ℕ → Prop} (hx : x ∈ S) (px : P x)
    (step : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → P a → P b) (hy : y ∈ S) : P y := by
  have aux (v : ↑(S : Set ℕ)) : P v.val := by
    have r := (reachable_iff_reflTransGen _ _).mp ((joined_iff.mp h) ⟨x,hx⟩ v)
    induction r with
    | refl => exact px
    | @tail u v _ e ih => exact step _ u.property _ v.property e ih
  exact aux ⟨y,hy⟩

theorem Joined.edge_out (h : Joined G S) (sub : T ⊂ S) (t : Joined G T) :
    ∃ a ∈ T, ∃ b ∈ S, b ∉ T ∧ G.Adj a b := by
  by_contra! no
  obtain ⟨u⟩ := (joined_iff.mp t).nonempty
  apply sub.2
  intro v hv
  exact h.spread (P := fun i => i ∈ T) (sub.1 u.property) u.property
    (fun i _ j hj e hi => by_contra fun ne => no i hi j hj ne e) hv

/-- Extend a prescribed connected set, keeping track of the final edge. -/
theorem Joined.last (h : Joined G S) (sub : T ⊂ S) (t : Joined G T) :
    ∃ b ∈ S, b ∉ T ∧ Joined G (S.erase b) ∧ ∃ a ∈ S.erase b, G.Adj a b := by
  classical
  let C := S.powerset.filter fun U => T ⊆ U ∧ U ⊂ S ∧ Joined G U
  have mem (U) : U ∈ C ↔ T ⊆ U ∧ U ⊂ S ∧ Joined G U := by
    simp only [C,mem_filter,mem_powerset]
    exact ⟨And.right,fun k => ⟨k.2.1.1,k⟩⟩
  obtain ⟨U,hu,hi⟩ := exists_max_image C Finset.card
    ⟨T,(mem T).mpr ⟨Subset.rfl,sub,t⟩⟩
  obtain ⟨tu,us,j⟩ := (mem _).mp hu
  obtain ⟨a,ha,b,hb,nb,e⟩ := h.edge_out us j
  have eq : insert b U = S := by
    rcases (insert_subset hb us.1).ssubset_or_eq with lt | eq
    · have k := hi _ ((mem _).mpr ⟨tu.trans (subset_insert _ _),lt,.add j ha e⟩)
      rw [card_insert_of_notMem nb] at k
      omega
    · exact eq
  have er : S.erase b = U := by rw [← eq,erase_insert nb]
  exact ⟨b,hb,fun m => nb (tu m),er.symm ▸ j,a,by rwa [er],e⟩

theorem Joined.union_edge (h : Joined G S) (t : Joined G T)
    (hx : x ∈ S) (hy : y ∈ T) (edge : G.Adj x y) : Joined G (S ∪ T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases (singleton_subset_iff.mpr hy).ssubset_or_eq with lt | eq
    · obtain ⟨b,hb,nb,j,a,ha,e⟩ := t.last lt (.single _)
      have yb : y ≠ b := fun p => nb (by simp [p])
      have w := ih _ (erase_ssubset hb) j (mem_erase.mpr ⟨yb,hy⟩)
      have z := Joined.add w (mem_union_right _ ha) e
      rwa [← union_insert,insert_erase hb] at z
    · rw [← eq,union_singleton]
      exact .add h hx edge

end AHC.Path
