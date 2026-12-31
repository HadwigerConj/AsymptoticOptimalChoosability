import AsymptoticHadwiger.ExpandRow
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {p : Params} {F : SimpleGraph ℕ} {U T Y Q : Names} {d : Data} {a x y : ℕ}
local notation "D" => foldState d T Y a
local notation "P" => insert a Y
local notation "S" => insert a T

theorem Move.disjoint (m : Move p d T Y a) (h : Valid p F U d) :
    Disjoint (D).O (D).L := by
  apply disjoint_left.mpr
  intro v hv lv
  obtain ⟨o,t⟩ := mem_sdiff.mp hv
  rcases mem_insert.mp lv with eq|l
  · subst v
    exact m.root.elim (fun i => t (m.inside i)) fun i => h.off o (h.active i)
  exact h.off o l

theorem Move.marks (m : Move p d T Y a) (h : Valid p F U d) :
    ∀ e ∈ (D).marks, e.1 ∈ (D).L ∧ e.2 ∈ (D).live ∧ e.1 ≠ e.2 ∧
      (e.2 ∈ (D).L ∨ e.1 ∉ (D).A) := by
  intro e he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  obtain ⟨mk,keep⟩ := mem_filter.mp hb
  obtain ⟨l,v,ne,ok⟩ := h.marks b mk
  refine ⟨mem_insert_of_mem l,?_⟩
  by_cases j : b.2 ∈ P
  · have n : b.1 ≠ a := fun eq => m.row.mark b mk (mem_insert.mpr (Or.inl eq)) j
    have la : a ∈ (D).L := mem_insert_self _ _
    simpa only [identify,if_pos j] using
      (show a ∈ (D).live ∧ b.1 ≠ a ∧ (a ∈ (D).L ∨ b.1 ∉ (D).A) from
        ⟨mem_union_right _ la,n,Or.inl la⟩)
  have ot := keep.resolve_right j
  simp only [fixed_outside j]
  refine ⟨?_,ne,?_⟩
  · rcases mem_union.mp v with o|y
    · exact mem_union_left _ (mem_sdiff.mpr ⟨o,ot⟩)
    · exact mem_union_right _ (mem_insert_of_mem y)
  rcases ok with y|z
  · exact Or.inl (mem_insert_of_mem y)
  right
  intro ac
  have eq := (mem_insert.mp ac).resolve_right z
  have ay := m.root.resolve_right (fun i => z (eq.symm ▸ i))
  exact h.off (m.sub (m.inside ay)) (eq ▸ l)

theorem Move.valid (m : Move p d T Y a) (h : Extremal p F U d) :
    Valid p F U D := by
  have v := h.toValid
  refine ⟨m.model v,m.disjoint v,insert_subset_insert a h.active,?_,m.actual v,
    fun _ i _ j n => Or.inr ⟨i,j,n⟩,m.sparse h,m.marks v,?_,?_,?_,?_⟩
  · rintro i _ j _ (⟨l,r,e⟩|⟨l,r,ne⟩)
    · exact Or.inl ⟨r,l,h.symm _ l _ r e⟩
    · exact Or.inr ⟨r,l,ne.symm⟩
  · intro x hx
    obtain ⟨mem,off,large⟩ := h.cert _ hx
    have np : x ∉ P := fun z => off (m.row.sub z)
    exact ⟨mem,fun z => off (m.live z),large.trans_le (incidence_mono p.hq p.one np a d.E)⟩
  · intro I hi
    obtain ⟨J,hj,rfl⟩ := Multiset.mem_map.mp hi
    obtain ⟨su,lo,up⟩ := h.images _ hj
    have small : p.θ * J.card < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr up) p.ht) p.small
    refine ⟨?_,m.row.pass.image_size p.hq p.ht (mem_insert_self _ _) hj lo small,
      card_image_le.trans up⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    unfold identify
    split
    · obtain ⟨b⟩ := h.model
      exact b.sub a m.root_live (b.name _ m.root_live)
    · exact su hy
  · intro x hx
    change 0 ≤ foldWeight d.w P a x
    unfold foldWeight
    split
    · exact sum_nonneg fun i hi => h.nn _ (m.row.sub hi)
    · exact h.nn _ (m.live hx)
  · intro Q r
    change ∑ x ∈ Q, foldWeight d.w P a x ≤ 1
    rw [sum_fold d.w (fun _ hv n => (m.outside v r hv n).2)]
    exact h.dual _ (m.expand v r)

end
end AHC.State
