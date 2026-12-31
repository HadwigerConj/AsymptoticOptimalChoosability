import AsymptoticHadwiger.Extremal
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {p : Params} {F : SimpleGraph ℕ} {U T Y Q : Names} {d : Data} {a x y : ℕ}
local notation "D" => foldState d T Y a
local notation "P" => insert a Y
local notation "S" => insert a T

theorem Valid.off (h : Valid p F U d) (o : x ∈ d.O) (l : x ∈ d.L) : False :=
  disjoint_left.mp h.disj o l

theorem Move.root_live (m : Move p d T Y a) : a ∈ d.live :=
  m.row.sub (mem_insert_self _ _)

theorem Move.s_live (m : Move p d T Y a) : S ⊆ d.live :=
  insert_subset m.root_live (m.sub.trans subset_union_left)

theorem Move.live (m : Move p d T Y a) : (D).live ⊆ d.live := by
  intro v hv
  rcases mem_union.mp hv with o|l
  · exact mem_union_left _ (mem_sdiff.mp o).1
  rcases mem_insert.mp l with rfl|l
  · exact m.root_live
  exact mem_union_right _ l

theorem Move.out (m : Move p d T Y a) (h : Valid p F U d) (hx : x ∈ (D).live)
    (ne : x ≠ a) : x ∉ S := by
  intro e
  have tx := (mem_insert.mp e).resolve_left ne
  rcases mem_union.mp hx with o|l
  · exact (mem_sdiff.mp o).2 tx
  exact h.off (m.sub tx) ((mem_insert.mp l).resolve_left ne)

theorem Move.model (m : Move p d T Y a) (h : Valid p F U d) :
    Nonempty (Named F U (D).G (D).live) := by
  obtain ⟨b⟩ := h.model
  exact ⟨b.comp (shrink_minor (mem_insert_self _ _) m.s_live m.joined
    fun v hv ne => ⟨m.live hv,m.out h hv ne⟩)⟩

theorem Move.actual (m : Move p d T Y a) (h : Valid p F U d) :
    ∀ i ∈ (D).L, ∀ j ∈ (D).L, (D).J i j → (D).G.Adj i j := by
  have root (i) (hi : i ∈ d.A) (ne : a ≠ i) : (D).G.Adj a i := by
    obtain ⟨x,hx,e⟩ := m.touch _ hi ne
    exact shrink_label (mem_insert_self _ _) hx ne e
  rintro i _ j _ (⟨hi,hj,e⟩|⟨hi,hj,ne⟩)
  · exact shrink_edge (mem_insert_self _ _) (h.actual _ hi _ hj e)
  rcases mem_insert.mp hi with e1|hi1
  · subst i; exact root _ ((mem_insert.mp hj).resolve_left ne.symm) ne
  rcases mem_insert.mp hj with e2|hj1
  · subst j; exact (root _ hi1 ne.symm).symm
  exact shrink_edge (mem_insert_self _ _)
    (h.actual _ (h.active hi1) _ (h.active hj1) (h.clique _ hi1 _ hj1 ne))

theorem Move.sparse (m : Move p d T Y a) (h : Extremal p F U d) :
    Sparse p.t (D).L (D).J := by
  intro W sub nonempty
  have act : (D).A ⊆ (D).L := insert_subset_insert a h.active
  by_cases new : a ∈ W ∧ a ∉ d.L
  · obtain ⟨b⟩ := m.model h.toValid
    have cl : (D).G.IsClique ↑(D).A :=
      fun i hi j hj ne => m.actual h.toValid i (act hi) j (act hj) (Or.inr ⟨hi,hj,ne⟩)
    have c := b.clique_bound h.minor (act.trans subset_union_right) cl
    have mem : a ∈ (D).A := mem_insert_self _ _
    refine ⟨a,new.1,(D).A.erase a,(card_erase_lt_of_mem mem).trans_le c,?_⟩
    rintro y _ (⟨l,_⟩|⟨_,hy,ne⟩)
    · exact (new.2 l).elim
    · exact mem_erase.mpr ⟨ne.symm,hy⟩
  have old : W ⊆ d.L := by
    intro i hi
    rcases mem_insert.mp (sub hi) with e|l
    · subst i
      exact Classical.byContradiction fun n => new ⟨hi,n⟩
    · exact l
  have oldA (i) (hi : i ∈ W) (ai : i ∈ insert a d.A) : i ∈ d.A := by
    rcases mem_insert.mp ai with e|l
    · subst i
      exact m.root.resolve_left fun z => h.toValid.off (m.sub (m.inside z)) (old hi)
    · exact l
  obtain ⟨v,hv,B,c,r⟩ := h.sparse W old nonempty
  refine ⟨v,hv,B,c,?_⟩
  rintro y hy (⟨_,_,e⟩|⟨i,j,ne⟩)
  · exact r y hy e
  · exact r y hy (h.clique _ (oldA _ hv i) _ (oldA _ hy j) ne)

end
end AHC.State
