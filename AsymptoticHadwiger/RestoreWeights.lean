import AsymptoticHadwiger.OrdinaryNames
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {G : SimpleGraph ℕ} {U H X R : Names} {φ : ℕ → ℕ} {f level : ℝ} {w stamp : ℕ → ℝ}
  {E₀ : Images}

variable {F : Finset (Nodes A W)} {roots block : ↥A → Names} {c : ↥A → ℕ}


theorem Record.group_cap (cert : Record G E₀ w m U A φ E f stamp)
    (a : ↥A) (large : f ≤ stamp a.val)
    (sub : J ⊆ U) (ind : G.IsIndepSet ↑J) (names : J.image φ ⊆ insert a.val W)
    (sep : Disjoint A W) (avoid : ∀ K ∈ E, ¬K ⊆ J.image φ) :
    ∑ x ∈ J, w x ≤ stamp a.val := by
  have one : J.image φ ∩ A ⊆ {a.val} := by
    intro v e
    obtain ⟨h,m⟩ := mem_inter.mp e
    exact mem_singleton.mpr ((mem_insert.mp (names h)).resolve_right (disjoint_left.mp sep m))
  obtain ⟨_,_,ordinary,group⟩ := cert.bound J
    ⟨sub,ind,(card_le_card one).trans (by simp),avoid⟩
  by_cases h : a.val ∈ J.image φ
  · exact group _ (mem_inter.mpr ⟨h,a.property⟩)
  have d : Disjoint (J.image φ) A := by
    refine disjoint_left.mpr fun x j m => ?_
    exact h (mem_singleton.mp (one (mem_inter.mpr ⟨j,m⟩)) ▸ j)
  exact (ordinary d).trans large

theorem Record.block_bound (cert : Record G E₀ w m U A φ E f stamp)
    (a : ↥A) (large : f ≤ stamp a.val)
    (sub : J ⊆ U) (ind : G.IsIndepSet ↑J) (label : ∀ x ∈ J, φ x = a.val)
    (sizes : ∀ K ∈ E, 2 ≤ K.card) :
    ∑ x ∈ J, w x ≤ stamp a.val := by
  have names : J.image φ ⊆ {a.val} := by
    intro v e
    obtain ⟨x,m,rfl⟩ := mem_image.mp e
    exact mem_singleton.mpr (label _ m)
  refine cert.group_cap a large sub ind (W:=∅) names (by simp) ?_
  intro K h j
  have z := card_le_card (j.trans names)
  rw [card_singleton] at z
  exact (by decide : ¬2 ≤ 1) ((sizes K h).trans z)

theorem Record.restore (cert : Record G E₀ w m U A φ E f stamp)
    (lo : 1 ≤ f) (hi : f ≤ 2) (large : ∀ a ∈ A, f ≤ stamp a)
    (sep : Disjoint A W) (avail : W ⊆ U) (fixed : ∀ x ∈ W, φ x = x)
    (nonneg : ∀ x ∈ W, 0 ≤ w x)
    (sub : ∀ a, block a ⊆ U) (ind : ∀ a, G.IsIndepSet ↑(block a))
    (label : ∀ a, ∀ x ∈ block a, φ x = a.val) (groups : Groups G W roots block c) :
    Restoration (contract G W roots block c) (groupRoots ↥A W) (translated A W E)
      (score W block w) (stamp ∘ nameOf) f := by
  have keep (F : Finset (Nodes A W)) : (ordinaryNames F).image φ = ordinaryNames F := by
    simpa using image_congr (g:=id) (fun x h => fixed x (ordinary_subset F h))
  have incl (F : Finset (Nodes A W)) : ordinaryNames F ⊆ F.image nameOf :=
    image_subset_image sdiff_subset
  have d : (fun x y : Nodes A W => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Nodes A W)) := Subsingleton.elim _ _
  refine ⟨lo,hi,?_,groups.root_clique,?_,?_⟩
  · rintro (a|v) off
    · exact (off (in_groupRoots.mpr ⟨a,rfl⟩)).elim
    exact nonneg _ v.property
  · intro I leg
    rw [d,ordinary_score sep]
    have free (x) (h : x ∈ ordinaryNames I) : φ x ∉ A := by
      have m := ordinary_subset I h
      rw [fixed _ m]
      exact disjoint_right.mp sep m
    exact (cert.available ((ordinary_subset I).trans avail) free
      ⟨ordinary_indep leg.1,translated_avoids sep leg.2 (incl I)⟩).2.2
  intro I leg v h
  rw [d] at h
  obtain ⟨e,r⟩ := mem_inter.mp h
  obtain ⟨a,rfl⟩ := in_groupRoots.mp r
  have ds : Disjoint (block a) (ordinaryNames I) :=
    (groups.free a).symm.mono (fun x h => by simp [h]) (ordinary_subset I)
  rw [d,ordinary_score sep]
  change (∑ x ∈ block a, w x) + _ ≤ stamp a.val
  rw [← sum_union ds]
  have img : (block a ∪ ordinaryNames I).image φ ⊆ insert a.val (ordinaryNames I) := by
    rw [image_union,keep]
    refine union_subset ?_ (subset_insert _ _)
    intro x m
    obtain ⟨v,k,rfl⟩ := mem_image.mp m
    exact mem_insert.mpr (.inl (label _ _ k))
  exact cert.group_cap a (large _ a.property) (union_subset (sub a) ((ordinary_subset I).trans avail))
    (group_indep leg.1 a e (ind a)) (img.trans (insert_subset_insert _ (ordinary_subset I))) sep
    (translated_avoids sep leg.2 (img.trans (insert_subset (mem_image_of_mem nameOf e) (incl I))))
end
end AHC.Earlier
