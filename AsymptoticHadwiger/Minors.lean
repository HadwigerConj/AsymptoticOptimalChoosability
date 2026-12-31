import AsymptoticHadwiger.Basic

namespace AHC
variable {V : Type} {G : SimpleGraph V} {m n t : ℕ}

/-- Delete all but the first m branch sets. -/
def Model.restrict (M : Model G n) (h : m ≤ n) : Model G m where
  branch i := M.branch (Fin.castLE h i)
  connected i := M.connected (Fin.castLE h i)
  disjoint := fun _ _ ne => M.disjoint ((Fin.castLE_injective h).ne ne)
  touch := fun _ _ ne => M.touch ((Fin.castLE_injective h).ne ne)

theorem hadAtMost_iff : HadAtMost G t ↔ ¬ Nonempty (Model G (t+1)) := by
  refine ⟨fun h ⟨M⟩ => Nat.not_succ_le_self _ (h _ M), fun h n M => ?_⟩
  exact le_of_not_gt fun lt => h ⟨M.restrict lt⟩

theorem HadAtMost.mono (h : HadAtMost G m) (le : m ≤ n) : HadAtMost G n :=
  fun k M => (h k M).trans le

theorem hadAtMost_order [Fintype V] (G : SimpleGraph V) :
    HadAtMost G (Fintype.card V) := by
  intro n M
  let f (i : Fin n) := Classical.choice (M.connected i).nonempty
  have inj : Function.Injective (fun i => (f i).val) := by
    intro i j eq
    change (f i).val = (f j).val at eq
    by_contra ne
    exact Set.disjoint_left.mp (M.disjoint ne) (f i).property (eq.symm ▸ (f j).property)
  simpa using Fintype.card_le_of_injective _ inj

theorem HadAtMost.clique_card (h : HadAtMost G t) {A : Finset V} (c : G.IsClique ↑A) :
    A.card ≤ t := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have inj : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
  apply h
  exact {
    branch := fun i => {(f i).val}
    connected := fun _ => SimpleGraph.Connected.of_subsingleton
    disjoint := fun _ _ ne => Set.disjoint_singleton.mpr (inj.ne ne)
    touch := fun i j ne => ⟨_,rfl,_,rfl,c (f i).property (f j).property (inj.ne ne)⟩
  }

end AHC
