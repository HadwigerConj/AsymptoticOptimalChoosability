import AsymptoticHadwiger.AvoidFirst
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}
namespace ContactData
variable (a : ContactData p d z δ L C P W J k f n x i h q u l)
include a

/-- The prefix together with its first new contact avoids the path
except at the last end, even before ruling out coverage of J_a. -/
theorem off (s : EndSpace p d z δ L C P J k f n) :
    ∀ t ∈ insert x (P.erase (f n)), ∀ v ∈ insert u W, ¬d.G.Adj t v := by
  by_cases cover : CoversAt L P (f 0) u
  · intro t m v r edge
    have eq := (mem_insert.mp r).resolve_right (fun b => a.prefix_off s t m v b edge)
    subst v
    have b := (mem_insert.mp m).resolve_left (fun h => (a.new_incomparable s).2 (h ▸ edge))
    by_cases h : t = f 0
    · exact a.avoid_first s cover (h ▸ edge)
    exact a.avoid_rest cover _ (mem_erase.mpr ⟨h,(mem_erase.mp b).2⟩) edge
  unfold CoversAt at cover
  push Not at cover
  obtain ⟨j,priv,no⟩ := cover
  have e := a.comp.setup
  have start := e.first.line.inside 0 (Nat.zero_le _)
  have uc := a.comp.sub (mem_union_right _ (mem_insert_self _ _))
  obtain ⟨l,o⟩ := e.pat.copy _ (insert_subset uc e.sub) ((card_insert_le _ _).trans e.small)
    j (e.rules.active _ (e.sub start) _ priv.1)
  have pr : PrivateAt L P (f 0) l.val :=
    ⟨(o _ (mem_insert_of_mem start)).mpr priv.1,
      fun v m t => priv.2 _ m ((o _ (mem_insert_of_mem m)).mp t)⟩
  refine a.fixed_off s l.property pr Subset.rfl (subset_insert _ _) (a.con.adjoin a.reach) ?_
  rintro ⟨v,h,y⟩
  rcases mem_insert.mp h with rfl|m
  · exact no ((o _ (mem_insert_self _ _)).mp y)
  exact a.previous pr _ m y

theorem line (s : EndSpace p d z δ L C P J k f n) :
    ∃ T g m, Line d.G T g m ∧ vertices g m = T ∧ 0 < m ∧
      g 0 = f n ∧ g m = u ∧ T ⊆ insert (f n) (insert u W) ∧
      Growth d.G T (rounded p d) (restricted L (insert i J)) (p.L-1) ∧
      Marked (restricted L (insert i J)) T (g 0) ∧
      Marked (restricted L (insert i J)) T (g m) := by
  have h := a.con.adjoin a.reach
  obtain ⟨v,m,e⟩ := a.edge
  have con := h.add (mem_insert_of_mem m) e.symm
  obtain ⟨g,r,path,b,y⟩ := con.line (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
  have bp := s.setup.first.line.inside n le_rfl
  have ne : f n ≠ u := fun l => disjoint_left.mp a.dis (mem_insert_self _ _)
    (mem_insert_of_mem (l ▸ bp))
  have len : 0 < r := Nat.pos_of_ne_zero fun k => ne (by rw [← y,k,b])
  have own : Line d.G (vertices g r) g r :=
    ⟨fun j n => mem_vertices.mpr ⟨j,n,rfl⟩,path.inj,path.adj⟩
  obtain ⟨F,U,_,ext⟩ := s.space
  have gr := a.comp.growth s.tests ext s.room
  refine ⟨_,g,r,own,rfl,len,b,y,path.sub,gr.restrict (path.sub.trans
    (insert_subset (mem_union_left _ (mem_insert_of_mem bp)) subset_union_right)),?_,?_⟩
  · rw [b]
    refine ⟨⟨i,Set.mem_insert _ _⟩,a.comp.priv.1,?_⟩
    intro t m h
    exact (mem_insert.mp (path.sub m)).resolve_right (fun r => a.miss ⟨t,r,h⟩)
  rw [y]
  refine ⟨⟨l,Set.mem_insert_of_mem _ a.newRep⟩,a.newHit,?_⟩
  intro t m h
  have seen : L l t := h
  have p := (mem_insert.mp (path.sub m)).resolve_left (fun z => a.newMiss (z ▸ seen))
  exact (mem_insert.mp p).resolve_right (fun r => a.newMiss (a.prefixLe t r l seen))

end ContactData
end
end AHC.State.Sample
