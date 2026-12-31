import AsymptoticHadwiger.StageSelection
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}


structure Bundle where
  roots : Names
  block : Names

namespace Bundle
variable {C D : Bundle} {j : ↥p.S}

def all (C : Bundle) := C.roots ∪ C.block
def edge (G : SimpleGraph ℕ) (C D : Bundle) := ∃ x ∈ C.all, ∃ y ∈ D.all, G.Adj x y
def piece (v : ℕ) (J : Names) : Bundle := ⟨{v},J⟩
def join (C D : Bundle) : Bundle := ⟨C.roots ∪ D.roots,C.block ∪ D.block⟩

theorem edge_symm {G : SimpleGraph ℕ} (h : edge G C D) : edge G D C := by
  obtain ⟨x,k,y,l,e⟩ := h
  exact ⟨y,l,x,k,e.symm⟩

theorem all_join (C D : Bundle) : (C.join D).all = C.all ∪ D.all := by
  unfold all join
  ext
  simp only [mem_union]
  tauto

structure Valid (p : Plan) (d : Stage) (F : Finset (Roots p.S p.t)) (a : ℕ) (C : Bundle) : Prop where
  real : C.roots ⊆ p.S
  old : ∀ v : ↥p.S, v.val ∈ C.roots → Sum.inl v ∉ F
  sub : C.block ⊆ d.U
  free : Disjoint d.W C.block
  assigned : ∀ v ∈ C.block, d.φ v = a
  ind : p.G.IsIndepSet ↑C.block
  attach : ∀ x ∈ C.block, ∃ v ∈ C.roots, p.G.Adj v x
  paid : 2*p.ξ*C.roots.card ≤ ∑ v ∈ C.block, p.w v

theorem Valid.away (c : C.Valid p d F a) (h : p.Sound) (ok : d.Valid p) :
    Disjoint d.W C.all :=
  disjoint_union_right.mpr ⟨h.apart.symm.mono ok.ordinary c.real,c.free⟩

theorem Valid.fresh (c : C.Valid p d F a) (h : p.Sound) (ok : d.Valid p)
    (next : Sum.inl j ∈ F) (sub : J ⊆ d.W) : Disjoint C.all (piece j.val J).all := by
  refine disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr ?_,(c.away h ok).symm.mono_right sub⟩
  intro m
  rcases mem_union.mp m with r|u
  · exact c.old j r next
  exact disjoint_left.mp h.apart j.property (mem_filter.mp (ok.inside (c.sub u))).1

theorem Valid.restrict (c : C.Valid p d F a)
    {e : Stage} {H : Finset (Roots p.S p.t)} (less : H ⊆ F) (avail : e.W ⊆ d.W)
    (keep : C.block ⊆ e.U) (fix : ∀ v ∈ C.block, e.φ v = a) :
    C.Valid p e H a :=
  ⟨c.real,fun v m r => c.old v m (less r),keep,c.free.mono_left avail,fix,
    c.ind,c.attach,c.paid⟩

theorem Valid.join (c : C.Valid p d F a) (e : D.Valid p d F b)
    (eq : a = b) (sep : Disjoint C.all D.all) (no : ¬C.edge p.G D) :
    (C.join D).Valid p d F a := by
  have ds : Disjoint C.block D.block := sep.mono subset_union_right subset_union_right
  have dr : Disjoint C.roots D.roots := sep.mono subset_union_left subset_union_left
  refine ⟨union_subset c.real e.real,?_,union_subset c.sub e.sub,
    disjoint_union_right.mpr ⟨c.free,e.free⟩,?_,?_,?_,?_⟩
  · intro v m
    exact (mem_union.mp m).elim (c.old v) (e.old v)
  · intro v m
    exact (mem_union.mp m).elim (c.assigned v) (fun k => (e.assigned v k).trans eq.symm)
  · intro x u y v ne adj
    rcases mem_union.mp u with r|r <;> rcases mem_union.mp v with s|s
    · exact c.ind r s ne adj
    · exact no ⟨x,mem_union_right _ r,y,mem_union_right _ s,adj⟩
    · exact no ⟨y,mem_union_right _ s,x,mem_union_right _ r,adj.symm⟩
    exact e.ind r s ne adj
  · intro x m
    rcases mem_union.mp m with l|r
    · obtain ⟨v,k,g⟩ := c.attach x l
      exact ⟨v,mem_union_left _ k,g⟩
    obtain ⟨v,k,g⟩ := e.attach x r
    exact ⟨v,mem_union_right _ k,g⟩
  simp only [Bundle.join,card_union_of_disjoint dr,Nat.cast_add,mul_add,sum_union ds]
  exact add_le_add c.paid e.paid
end Bundle
end
end AHC.Earlier
