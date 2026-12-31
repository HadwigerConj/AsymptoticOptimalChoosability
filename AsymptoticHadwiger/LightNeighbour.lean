import AsymptoticHadwiger.MissedByLargest

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

variable {D E O : Finset ℕ} {a p : ℕ}

theorem Growth.light_neighbour (g : Growth G (insert p D) w L r)
    (jd : Joined G D) (del : Joined G (D.erase b))
    (ae : a ∈ E) (be : b ∈ E) (ab : a ≠ b)
    (split : E ∪ O = D) (eo : Disjoint E O)
    (ei : G.IsIndepSet ↑E) (oi : G.IsIndepSet ↑O)
    (ma : Marked L D a) (priv : PrivateAt L D b i) (miss : ¬L i p)
    (out : p ∉ D) (edge : G.Adj b p) (fresh : z ∉ insert p D)
    (ap : ∀ v ∈ E.erase b, ¬G.Adj v p) (az : ∀ v ∈ E.erase a, ¬G.Adj v z)
    (full : ∀ I ⊆ insert z (insert p D), G.IsIndepSet ↑I →
      2*(∑ u ∈ I, w u) < ∑ u ∈ insert z (insert p D), w u) :
    w z < 2*w a := by
  have ed : E ⊆ D := split ▸ subset_union_left
  have od : O ⊆ D := split ▸ subset_union_right
  have sub : O ⊆ D.erase b := by
    intro v m
    exact mem_erase.mpr ⟨fun h => disjoint_left.mp eo be (h ▸ m),od m⟩
  have one := (g.restrict (subset_insert _ _)).half (erase_subset b D) del ma
    (mem_erase.mpr ⟨ab,ed ae⟩) sub oi (disjoint_left.mp eo ae)
  have ind {u v : ℕ} (sep : ∀ t ∈ E.erase v, ¬G.Adj t u) :
      G.IsIndepSet ↑(insert u (E.erase v)) := by
    rw [← singleton_union]
    apply independent_across (by simp [SimpleGraph.IsIndepSet])
      (ei.mono (show ↑(E.erase v) ⊆ (↑E : Set ℕ) from erase_subset _ _))
    intro l m t n e
    obtain rfl := mem_singleton.mp m
    exact sep t n e.symm
  have mb : Marked L (insert p D) b := by
    refine ⟨i,priv.1,fun v m t => ?_⟩
    exact priv.2 v ((mem_insert.mp m).resolve_left (fun e => miss (e ▸ t))) t
  have two := g.half Subset.rfl (jd.add (ed be) edge) mb (mem_insert_of_mem (ed be))
    (insert_subset_insert p ((erase_subset b E).trans ed)) (ind ap)
    (by simp [edge.ne])
  have ez : E.erase a ⊆ insert p D :=
    ((erase_subset _ _).trans ed).trans (subset_insert _ _)
  have three := full _ (insert_subset_insert z ez) (ind az)
  rw [sum_insert (fun k => out (ed (mem_erase.mp k).2)),sum_insert out] at two
  rw [sum_insert (fun k => fresh (ez k)),sum_insert fresh,sum_insert out] at three
  have eq : (∑ u ∈ E, w u) + ∑ u ∈ O, w u = ∑ u ∈ D, w u := by
    rw [← sum_union eo,split]
  linarith only [one,two,three,eq,add_sum_erase D w (ed be),
    add_sum_erase E w ae,add_sum_erase E w be]

end
end AHC.Path
