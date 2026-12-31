import AsymptoticHadwiger.ReconnectBound
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {p : ℕ}

/-- Grow from the label private at b which misses p but sees z. -/
theorem TwoLeaves.route_even (l : TwoLeaves G D a b x y)
    (g : Growth G (insert p D ∪ insert z U) w hit r)
    (out : p ∉ D) (dis : Disjoint (insert p D) (insert z U))
    (attach : ∀ v ∈ D.erase b, G.Adj v p ↔ v = y)
    (az : G.Adj a z) (be : b ∈ E) (ei : G.IsIndepSet ↑E)
    (split : E ∪ O = D) (eo : Disjoint E O)
    (priv : PrivateAt hit D b i) (np : ¬hit i p) (seen : hit i z) :
    r*((∑ v ∈ E, w v) - w b + w p) < (∑ v ∈ O, w v) + w z := by
  have ed : E ⊆ D := split ▸ subset_union_left
  have m := mem_erase.mpr ⟨l.right.2.2.1.ne.symm,l.right.2.1⟩
  have j := (l.right.delete l.joined).add m ((attach _ m).mpr rfl)
  have j' := j.add (mem_insert_of_mem (mem_erase.mpr ⟨l.diff,l.left.1⟩)) az
  have s := insert_subset_insert p (erase_subset b D)
  have t := insert_subset_insert p (erase_subset_erase b ed)
  have ind : G.IsIndepSet ↑(insert p (E.erase b)) := by
    rw [← singleton_union]
    apply independent_across (by simp [SimpleGraph.IsIndepSet])
      (ei.mono (show ↑(E.erase b) ⊆ (↑E : Set ℕ) from erase_subset _ _))
    intro u h v k e
    obtain rfl := mem_singleton.mp h
    obtain ⟨ne,d⟩ := mem_erase.mp k
    have eq := (attach _ (mem_erase.mpr ⟨ne,ed d⟩)).mp e.symm
    exact ei be d ne.symm (eq.symm ▸ l.right.2.2.1)
  have zv := mem_insert_self z U
  have test := g.grow _ (insert_subset (mem_union_right _ zv) (s.trans subset_union_left))
    j' i ⟨z,mem_insert_self _ _,seen⟩ _ (t.trans (subset_insert _ _)) ind
    (fun _ k => priv.off_end np _ (t k))
  have no := fun h => disjoint_right.mp dis zv (s h)
  rw [sum_insert (fun h => out (ed (mem_erase.mp h).2)),sum_insert no,
      sum_insert (fun h => out (mem_erase.mp h).2)] at test
  have eq := add_sum_erase D w l.right.1
  rw [← split,sum_union eo,split] at eq
  rw [← add_sum_erase _ _ be]
  linarith only [test,eq,add_sum_erase E w be]
end
end AHC.Path
