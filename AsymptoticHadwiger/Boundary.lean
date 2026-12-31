import AsymptoticHadwiger.Reattach
import AsymptoticHadwiger.InteriorCover
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path

/-- H is the interior, P contains one endpoint of each pair, and I
consists of the active labels on the boundary. -/
structure Boundary where
  H : Names
  I : Names
  P : Names
  mate : ℕ → ℕ

namespace Boundary
variable (b : Boundary)

def seconds := b.P.image b.mate
def paired := b.P ∪ b.seconds
def labels := b.P ∪ b.I
def border := b.paired ∪ b.I
def kept := b.H ∪ b.labels
def rep (i : ℕ) := if i ∈ b.seconds then b.mate i else i
def part (i : ℕ) : Names := if i ∈ b.P then {i,b.mate i} else {i}

def graph (d : Data) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ ∃ x ∈ b.part i, ∃ y ∈ b.part j, d.G.Adj x y
  symm := by
    constructor
    rintro i j ⟨ne,x,hx,y,hy,e⟩
    exact ⟨ne.symm,y,hy,x,hx,e.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure Paired (d : Data) : Prop where
  inside : b.H ⊆ d.O
  ordinary : b.paired ⊆ d.O
  active : b.I ⊆ d.A
  disj : Disjoint b.H b.paired
  endpoints : Disjoint b.P b.seconds
  reverse : ∀ i ∈ b.P, b.mate (b.mate i) = i
  edge : ∀ i ∈ b.P, d.G.Adj i (b.mate i)
  clique : (b.graph d).IsClique ↑b.labels

def interior (d : Data) : Data where
  O := b.H
  L := b.labels
  A := b.labels
  G := b.graph d
  J := (b.graph d).Adj
  marks := ∅
  cert := d.cert
  E := reattach b.rep d.E
  w := 0

theorem self_part (i) : i ∈ b.part i := by unfold part; split <;> simp

variable {b} {x y i j : ℕ} {J : Names}

theorem Paired.second (a : b.Paired d) (m : x ∈ b.seconds) :
    b.mate x ∈ b.P ∧ b.mate (b.mate x) = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  rw [a.reverse i hi]
  exact ⟨hi,rfl⟩

theorem Paired.moved (a : b.Paired d) (m : x ∈ b.seconds) :
    b.rep x ∈ b.P ∧ b.mate (b.rep x) = x := by
  rw [rep,if_pos m]
  exact a.second m

theorem Paired.idem (a : b.Paired d) (i) : b.rep (b.rep i) = b.rep i := by
  by_cases u : i ∈ b.seconds
  · exact if_neg (disjoint_left.mp a.endpoints (a.moved u).1)
  rw [show b.rep i = i from if_neg u]
  exact if_neg u

theorem Paired.redirect_hit (a : b.Paired d) (hx : x ∈ J) :
    b.rep x ∈ J.image (redirect b.rep J) := by
  by_cases m : b.rep x ∈ J
  · exact mem_image.mpr ⟨_,m,redirect_fixed (a.idem _) J⟩
  have u : x ∈ b.seconds := by
    by_contra n
    exact m (by rwa [rep,if_neg n])
  refine mem_image.mpr ⟨x,hx,if_neg ?_⟩
  rintro ⟨y,hy,ne,eq⟩
  by_cases n : y ∈ b.seconds
  · exact ne ((a.moved n).2.symm.trans ((congrArg b.mate eq).trans (a.moved u).2))
  exact m (eq ▸ (show b.rep y ∈ J by rwa [rep,if_neg n]))

theorem Paired.fixed (a : b.Paired d) (v : Valid p F U d) (hi : i ∈ b.kept) :
    b.rep i = i := by
  apply if_neg
  intro u
  rcases mem_union.mp hi with h|l
  · exact disjoint_left.mp a.disj h (mem_union_right _ u)
  rcases mem_union.mp l with k|k
  · exact disjoint_left.mp a.endpoints k u
  exact v.off (a.ordinary (mem_union_right _ u)) (v.active (a.active k))

theorem Paired.in_live (a : b.Paired d) (v : Valid p F U d) :
    b.kept ⊆ d.live := by
  intro i hi
  rcases mem_union.mp hi with h|l
  · exact mem_union_left _ (a.inside h)
  rcases mem_union.mp l with k|k
  · exact mem_union_left _ (a.ordinary (mem_union_left _ k))
  exact mem_union_right _ (v.active (a.active k))

theorem Paired.rep_of_part (a : b.Paired d) (v : Valid p F U d) (hi : i ∈ b.kept)
    (m : x ∈ b.part i) : b.rep x = i := by
  by_cases u : i ∈ b.P
  · rw [part,if_pos u] at m
    rcases mem_insert.mp m with rfl|eq
    · exact a.fixed v hi
    rw [mem_singleton.mp eq,rep,if_pos (show b.mate i ∈ b.seconds from mem_image_of_mem _ u)]
    exact a.reverse _ u
  rw [part,if_neg u] at m
  rw [mem_singleton.mp m]
  exact a.fixed v hi

theorem Paired.model (a : b.Paired d) (v : Valid p F U d) :
    Nonempty (Named F U (b.graph d) b.kept) := by
  obtain ⟨m⟩ := v.model
  refine ⟨m.comp ⟨b.part,?_,fun i _ => b.self_part i,?_,?_,fun _ _ _ _ e => e.2⟩⟩
  · intro i hi
    unfold part
    split
    · rename_i u
      exact insert_subset (a.in_live v hi) (singleton_subset_iff.mpr
        (mem_union_left _ (a.ordinary (mem_union_right _ (mem_image_of_mem _ u)))))
    exact singleton_subset_iff.mpr (a.in_live v hi)
  · intro i _
    unfold part
    split
    · rename_i u
      exact (Joined.single (b.mate i)).add (mem_singleton_self _) (a.edge _ u).symm
    exact .single i
  · intro i hi j hj n
    exact disjoint_left.mpr fun _ u w =>
      n ((a.rep_of_part v hi u).symm.trans (a.rep_of_part v hj w))

end Boundary

end
end AHC.State
