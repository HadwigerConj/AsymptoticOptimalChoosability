import AsymptoticHadwiger.PrivateLeaf
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Growth.no_detour (g : Growth G (insert b (insert z V ∪ S)) w hit (1+δ))
    (bV : b ∉ V) (aV : a ∈ V) (bz : b ≠ z)
    (connect : Joined G (insert z V)) (sample : Joined G S)
    (reach : ∃ x ∈ S, G.Adj x b) (touch : ∃ x ∈ S, G.Adj x z)
    (low : ∀ x ∈ S, w x ≤ δ*w b)
    (off : ∀ x ∈ V, ¬G.Adj b x)
    (mb : Marked hit (insert b (insert z V ∪ S)) b)
    (mz : Marked hit (insert z V) z)
    (ha : hit i a) (nh : ¬hit i b) (uniq : ∀ x ∈ V, hit i x → x = a)
    (miss : ∀ x ∈ S, ¬hit i x) : False := by
  obtain ⟨x,m,e⟩ := reach
  obtain ⟨y,n,f⟩ := touch
  have zp : z ∈ insert z V := mem_insert_self _ _
  have out : b ∉ insert z V := fun k => (mem_insert.mp k).elim bz bV
  have j := sample.add n f
  have sub : insert b (insert z V) ⊆ insert b (insert z V ∪ S) :=
    insert_subset_insert _ subset_union_left
  by_cases seen : hit i z
  · have s : insert b (insert z S) ⊆ insert b (insert z V ∪ S) :=
      insert_subset_insert _ (insert_subset (mem_union_left _ zp) subset_union_right)
    have mark : Marked hit (insert b (insert z S)) z := by
      refine ⟨i,seen,?_⟩
      intro u h k
      have v := (mem_insert.mp h).resolve_left (fun d => nh (d ▸ k))
      exact (mem_insert.mp v).resolve_right (fun p => miss _ p k)
    have hs := g.restrict s
    have zm : z ∈ insert b (insert z S) := mem_insert_of_mem (mem_insert_self _ _)
    have bm := mem_insert_self b (insert z S)
    apply hs.adj_excluded bm zm (mb.mono s) mark
    apply hs.force_edge (j.add (mem_insert_of_mem m) e) (mb.mono s) mark bm zm bz
    intro u h edge ne
    exact low _ ((mem_insert.mp ((mem_insert.mp h).resolve_left edge.ne.symm)).resolve_left ne)
  have am : a ∈ insert z V := mem_insert_of_mem aV
  have ma : Marked hit (insert b (insert z V ∪ S)) a := by
    refine ⟨i,ha,?_⟩
    intro u h k
    have v := (mem_insert.mp h).resolve_left (fun d => nh (d ▸ k))
    have w := (mem_union.mp v).resolve_right (fun p => miss _ p k)
    exact uniq u ((mem_insert.mp w).resolve_left (fun d => seen (d ▸ k))) k
  have c := (connect.union_edge sample zp n f.symm).add (mem_union_right _ m) e
  have edge : G.Adj b z := by
    apply g.force_edge c mb ma (mem_insert_self _ _) (mem_insert_of_mem (mem_union_left _ am))
      (fun eq => bV (eq.symm ▸ aV))
    intro u h e ne
    have l := (mem_insert.mp h).resolve_left e.ne.symm
    exact low _ ((mem_union.mp l).resolve_left (fun k =>
      off _ ((mem_insert.mp k).resolve_left ne) e))
  apply (g.restrict sub).private_leaf out connect am zp (ma.mono sub) (mb.mono sub) mz edge
  intro u h k
  exact (mem_insert.mp h).resolve_right (fun v => off u v k)
end
end AHC.Path
