import AsymptoticHadwiger.FoldMinor
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {p : Params} {F : SimpleGraph ℕ} {U T Y Q : Names} {d : Data} {a x y : ℕ}
local notation "D" => foldState d T Y a
local notation "P" => insert a Y
local notation "S" => insert a T

def expandRow (Q W : Names) (a : ℕ) :=
  Q.erase a ∪ if a ∈ Q then W else ∅

theorem in_expand {W : Names} (hx : x ∈ expandRow Q W a) :
    (x ≠ a ∧ x ∈ Q) ∨ (a ∈ Q ∧ x ∈ W) := by
  unfold expandRow at hx
  rcases mem_union.mp hx with m|m
  · exact Or.inl (mem_erase.mp m)
  split at m
  · exact Or.inr ⟨by assumption,m⟩
  · exact (notMem_empty _ m).elim

theorem Move.outside (m : Move p d T Y a) (h : Valid p F U d) (r : Row p D Q)
    (hx : x ∈ Q) (n : x ≠ a) : x ∉ T ∧ x ∉ P := by
  have o := m.out h (r.sub hx) n
  exact ⟨fun t => o (mem_insert_of_mem t),fun e => o (insert_subset_insert a m.inside e)⟩

theorem Move.label_in (m : Move p d T Y a) (h : Valid p F U d)
    (hx : x ∈ expandRow Q P a) (l : x ∈ d.L) : x ∈ Q := by
  rcases in_expand hx with z|⟨ha,hp⟩
  · exact z.2
  rcases mem_insert.mp hp with e|e
  · exact e.symm ▸ ha
  · exact (h.off (m.sub (m.inside e)) l).elim

theorem Move.edge_free (m : Move p d T Y a) (h : Valid p F U d) (r : Row p D Q)
    (hx : x ∈ expandRow Q P a) (o : x ∈ d.O)
    (hy : y ∈ expandRow Q P a) (b : y ∈ d.O ∪ d.A) : ¬d.G.Adj x y := by
  intro e
  have stay (qy : y ∈ Q) (n : y ≠ a) : y ∈ (D).O ∪ (D).A := by
    rcases mem_union.mp b with t|t
    · exact mem_union_left _ (mem_sdiff.mpr ⟨t,(m.outside h r qy n).1⟩)
    · exact mem_union_right _ (mem_insert_of_mem t)
  have root : a ∈ (D).O ∪ (D).A := mem_union_right _ (mem_insert_self _ _)
  rcases in_expand hx with ⟨nx,qx⟩|⟨ha,px⟩
  · have ox : x ∈ (D).O := mem_sdiff.mpr ⟨o,(m.outside h r qx nx).1⟩
    rcases in_expand hy with ⟨ny,qy⟩|⟨ha,py⟩
    · exact r.edge _ qx ox _ qy (stay qy ny) (shrink_edge (mem_insert_self _ _) e)
    · exact r.edge _ qx ox _ ha root
        (shrink_label (mem_insert_self _ _) (insert_subset_insert a m.inside py) nx.symm e.symm).symm
  rcases in_expand hy with ⟨ny,qy⟩|⟨_,py⟩
  · have adj : (D).G.Adj a y :=
      shrink_label (mem_insert_self _ _) (insert_subset_insert a m.inside px) ny.symm e
    rcases mem_union.mp (stay qy ny) with oy|ay
    · exact r.edge _ qy oy _ ha root adj.symm
    · have la : a ∈ (D).L := mem_insert_self _ _
      have ly : y ∈ (D).L := insert_subset_insert a h.active ay
      -- The target is an old active label. Its conflict with a is in J.
      exact r.label _ ha la _ qy ly (Or.inr ⟨mem_insert_self _ _,ay,ny.symm⟩)
  · exact m.row.edge _ px o _ py b e

theorem Move.expand (m : Move p d T Y a) (h : Valid p F U d) (r : Row p D Q) :
    Row p d (expandRow Q P a) := by
  have keep (v) (hv : v ∈ expandRow Q P a) :
      (v ∉ T ∨ v ∈ P) ∧ identify P a v ∈ Q := by
    rcases in_expand hv with ⟨n,q⟩|⟨ha,pv⟩
    · obtain ⟨ot,op⟩ := m.outside h r q n
      exact ⟨Or.inl ot,by rwa [fixed_outside op]⟩
    · exact ⟨Or.inr pv,by simpa [identify,pv] using ha⟩
  refine ⟨?_,fun _ hx o _ hy b => m.edge_free h r hx o hy b,?_,?_,?_⟩
  · intro v hv
    rcases in_expand hv with e|e
    · exact m.live (r.sub e.2)
    · exact m.row.sub e.2
  · intro i hi li j hj lj e
    exact r.label i (m.label_in h hi li) (mem_insert_of_mem li)
      j (m.label_in h hj lj) (mem_insert_of_mem lj) (Or.inl ⟨li,lj,e⟩)
  · intro e he hx hy
    have z := keep _ hy
    have me : (e.1,identify P a e.2) ∈ (D).marks :=
      mem_image.mpr ⟨e,mem_filter.mpr ⟨he,z.1⟩,rfl⟩
    exact r.mark _ me (m.label_in h hx (h.marks e he).1) z.2
  · apply m.row.pass.expand p.hq p.one p.ht (mem_insert_self _ _)
    apply r.pass.mono
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (keep _ hv).2

theorem sum_fold (w : ℕ → ℝ) {W : Names}
    (outside : ∀ v ∈ Q, v ≠ a → v ∉ W) :
    ∑ v ∈ Q, foldWeight w W a v = ∑ v ∈ expandRow Q W a, w v := by
  by_cases ha : a ∈ Q
  · have dis : Disjoint (Q.erase a) W := disjoint_left.mpr fun v hv =>
      outside v (mem_erase.mp hv).2 (mem_erase.mp hv).1
    unfold expandRow
    rw [if_pos ha,sum_union dis,← sum_erase_add _ _ ha]
    congr 1
    · exact sum_congr rfl fun v hv => if_neg (mem_erase.mp hv).1
    · exact if_pos rfl
  · rw [show expandRow Q W a = Q by simp [expandRow,ha]]
    exact sum_congr rfl fun v hv => if_neg fun (eq : v = a) => ha (eq ▸ hv)

end
end AHC.State
