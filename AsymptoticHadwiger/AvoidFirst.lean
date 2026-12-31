import AsymptoticHadwiger.ContactSeparation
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

/-- Observation (b) at the first end rules out every other vertex
of the path when u sees all the private labels at that end. -/
theorem avoid_rest (cover : CoversAt L P (f 0) u) :
    ∀ t ∈ P.erase (f 0), ¬d.G.Adj t u := by
  have path := a.comp.setup.first
  obtain ⟨_,e,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have ins : insert u P ⊆ insert x P ∪ insert u W :=
    insert_subset (mem_union_right _ (mem_insert_self _ _))
      ((subset_insert _ _).trans subset_union_left)
  have m := a.comp.setup.minimum u (a.comp.sub (ins (mem_insert_self _ _)))
    (a.comp.sample.mono ins)
  intro t h edge
  have full := m.replace e.leaf e.conn (fun i _ => e.skip i) ⟨t,h,edge⟩ cover
  have eq := (full.2 _ h).mp edge
  exact a.odd _ (in_parity.mpr ⟨1,path.len,rfl,eq.symm⟩) u (mem_insert_self _ _) edge

/-- The shortest path to q can have length zero. The bridge argument
applies in this case too. -/
theorem avoid_first (s : EndSpace p d z δ L C P J k f n)
    (cover : CoversAt L P (f 0) u) : ¬d.G.Adj (f 0) u := by
  intro adj
  let D := insert x (P.erase (f n))
  have c := a.comp
  have path := c.setup.first
  obtain ⟨ends,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  obtain ⟨g,col⟩ := path.line.colours
  rw [path.eq] at col
  obtain ⟨join,_,f',proper⟩ := ends.replace_end col c.out c.attach
  have sub : D ⊆ insert x P := insert_subset_insert x (erase_subset _ _)
  have m : f 0 ∈ D := mem_insert_of_mem (mem_erase.mpr ⟨ends.diff,ends.left.1⟩)
  have uW := a.con.adjoin a.reach
  obtain ⟨v,t,o⟩ := a.sees
  obtain ⟨T,r,j,b,cl,w,wT,hit,only⟩ := uW.first (mem_insert_self _ _) (P:=L q)
    ⟨v,mem_insert_of_mem t,o⟩
  let I := insert i J
  let h' : I := ⟨h,Set.mem_insert_of_mem _ c.rep⟩
  let q' : I := ⟨q,Set.mem_insert_of_mem _ a.rep⟩
  let i' : I := ⟨i,Set.mem_insert _ _⟩
  have left : Marked (restricted L I) D (f 0) := by
    refine ⟨h',c.start.1,?_⟩
    intro v t h
    rcases mem_insert.mp t with rfl|r
    · exact (ends.diff.symm (c.start.2 _ ends.right.1 (c.inc _ h))).elim
    exact c.start.2 _ (mem_erase.mp r).2 h
  have right : Marked (restricted L I) T u := by
    refine ⟨h',cover _ c.start,?_⟩
    intro v t g
    exact (mem_insert.mp (r t)).resolve_right (fun l => a.previous c.start v l g)
  have px : Marked (restricted L I) (D ∪ T) x := by
    refine ⟨i',c.sees,?_⟩
    intro v t g
    have n := (mem_union.mp t).resolve_right (fun m => a.miss ⟨_,r m,g⟩)
    exact (mem_insert.mp n).resolve_right (fun u =>
      (mem_erase.mp u).1 (c.priv.2 _ (mem_erase.mp u).2 g))
  have qw : Marked (restricted L I) (D ∪ T) w := by
    refine ⟨q',hit,?_⟩
    intro v t g
    exact only _ ((mem_union.mp t).resolve_left (fun h => a.priv.off_end a.absent _ h g)) g
  obtain ⟨F,U,_,e⟩ := s.space
  have gr := (c.growth s.tests e s.room).restrict (union_subset_union sub r)
  apply gr.no_bridge join j proper cl (a.dis.symm.mono sub r) m b adj _
    left right (mem_insert_self _ _) wT px qw
  intro y ym z zm t
  have eq := (mem_insert.mp (r zm)).resolve_right (fun g => a.prefix_off s _ ym _ g t)
  subst z
  refine ⟨?_,rfl⟩
  have p := (mem_insert.mp ym).resolve_left (fun e => (a.new_incomparable s).2 (e ▸ t))
  exact by_contra fun ne => a.avoid_rest cover _
    (mem_erase.mpr ⟨ne,(mem_erase.mp p).2⟩) t

end ContactData
end
end AHC.State.Sample
