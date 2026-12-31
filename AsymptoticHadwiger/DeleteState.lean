import AsymptoticHadwiger.DualBox
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {S C Q : Names} {x : ℕ}

def restrict (d : Data) (S C : Names) : Data :=
  {d with
    O := d.O ∩ S, L := d.L ∩ S, A := d.A ∩ S, cert := C,
    marks := d.marks.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)}

theorem live_restrict (d : Data) (S C : Names) :
    (restrict d S C).live = d.live ∩ S := by
  ext
  simp only [Data.live,restrict,mem_union,mem_inter]
  tauto

theorem row_restrict : Row p (restrict d S C) Q ↔ Row p d Q ∧ Q ⊆ S := by
  constructor
  · intro h
    have sub := h.sub
    rw [live_restrict] at sub
    have s := sub.trans inter_subset_right
    refine ⟨⟨sub.trans inter_subset_left,?_,?_,?_,h.pass⟩,s⟩
    · intro i hi oi j hj aj
      apply h.edge i hi (mem_inter.mpr ⟨oi,s hi⟩) j hj
      exact mem_union.mpr ((mem_union.mp aj).imp (fun u => mem_inter.mpr ⟨u,s hj⟩)
        (fun u => mem_inter.mpr ⟨u,s hj⟩))
    · exact fun i hi li j hj lj => h.label _ hi (mem_inter.mpr ⟨li,s hi⟩) _ hj
        (mem_inter.mpr ⟨lj,s hj⟩)
    · exact fun e he i j => h.mark _ (mem_filter.mpr ⟨he,s i,s j⟩) i j
  · rintro ⟨h,s⟩
    refine ⟨by rw [live_restrict]; exact subset_inter h.sub s,?_,?_,?_,h.pass⟩
    · intro i hi oi j hj aj
      apply h.edge _ hi (mem_inter.mp oi).1 _ hj
      exact mem_union.mpr ((mem_union.mp aj).imp (fun u => (mem_inter.mp u).1)
        (fun u => (mem_inter.mp u).1))
    · exact fun _ hi li _ hj lj => h.label _ hi (mem_inter.mp li).1 _ hj (mem_inter.mp lj).1
    · exact fun _ he => h.mark _ (mem_filter.mp he).1

theorem Valid.restrict (v : Valid p F U d)
    (hc : ∀ i ∈ C, i ∈ U ∧ i ∉ d.live ∩ S ∧ p.ρ < incidence p.q i d.E) :
    Valid p F U (State.restrict d S C) := by
  have sub : (State.restrict d S C).live ⊆ d.live := by
    rw [live_restrict]
    exact inter_subset_left
  refine ⟨?_,v.disj.mono inter_subset_left inter_subset_left,inter_subset_inter v.active Subset.rfl,
    fun _ l _ r => v.symm _ (mem_inter.mp l).1 _ (mem_inter.mp r).1,
    fun _ l _ r => v.actual _ (mem_inter.mp l).1 _ (mem_inter.mp r).1,
    fun _ l _ r => v.clique _ (mem_inter.mp l).1 _ (mem_inter.mp r).1,
    fun _ s => v.sparse _ (s.trans inter_subset_left),?_,?_,v.images,
    fun _ i => v.nn _ (sub i),fun _ r => v.dual _ (row_restrict.mp r).1⟩
  · obtain ⟨m⟩ := v.model
    exact ⟨⟨m.b,fun _ i => m.sub _ (sub i),fun _ i => m.name _ (sub i),
      fun _ i => m.connected _ (sub i),fun _ i _ j => m.separate _ (sub i) _ (sub j),
      fun _ i _ j => m.edges _ (sub i) _ (sub j)⟩⟩
  · intro e he
    obtain ⟨m,i,j⟩ := mem_filter.mp he
    obtain ⟨l,b,n,a⟩ := v.marks e m
    rw [live_restrict]
    exact ⟨mem_inter.mpr ⟨l,i⟩,mem_inter.mpr ⟨b,j⟩,n,
      a.imp (fun u => mem_inter.mpr ⟨u,j⟩) (fun u h => u (mem_inter.mp h).1)⟩
  · rw [live_restrict]
    exact hc

def incident (d : Data) (x : ℕ) := d.marks.filter fun e => e.1 = x ∨ e.2 = x

def delete (d : Data) (x : ℕ) (C : Names) := restrict d (d.live.erase x) C

theorem Valid.delete_eq (v : Valid p F U d) (x : ℕ) (C : Names) :
    (delete d x C).live = d.live.erase x ∧
    (delete d x C).O = d.O.erase x ∧ (delete d x C).L = d.L.erase x ∧
    (delete d x C).marks.card + (incident d x).card = d.marks.card := by
  have er (B : Names) (s : B ⊆ d.live) : B ∩ d.live.erase x = B.erase x := by
    ext i
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,s h.2⟩⟩
  refine ⟨by rw [delete,live_restrict]; exact er _ Subset.rfl,er _ subset_union_left,
    er _ subset_union_right,?_⟩
  have eq : (delete d x C).marks = d.marks.filter (fun e => ¬(e.1 = x ∨ e.2 = x)) := by
    apply filter_congr
    intro e he
    have l : e.1 ∈ d.live := mem_union_right _ (v.marks _ he).1
    simp [l,(v.marks _ he).2.1]
  rw [eq,add_comm]
  exact card_filter_add_card_filter_not _

end
end AHC.State
