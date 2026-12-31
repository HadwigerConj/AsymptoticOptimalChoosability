import AsymptoticHadwiger.SearchStage
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical

namespace Stage
variable {p : Plan} {d e : Stage} {I J : Names} {v a : ℕ}


def start (p : Plan) : Stage where
  U := p.support
  W := p.support
  A := ∅
  φ := id
  E := p.initial.filter fun J => J ⊆ p.support
  stamp := fun _ => 2
  count := 0
  l := 0
  loss := 0

theorem valid_start (h : p.Sound) : (start p).Valid p := by
  have eq : p.cap 0 = 2 := by simp [Plan.cap]
  have sub : (start p).E ≤ p.initial := Multiset.filter_le _ _
  have cost : State.cost (p.base 0) (start p).E ≤ State.cost (p.base 0) p.initial := by
    obtain ⟨M,b⟩ := exists_add_of_le sub
    conv => rhs; rw [b]
    simpa only [State.cost,Multiset.map_add,Multiset.sum_add] using
      le_add_of_nonneg_right (a:=State.cost (p.base 0) (start p).E) (cost_nn (h.pos 0).le M)
  refine ⟨Subset.rfl,Subset.rfl,empty_subset _,fun _ _ => rfl,fun _ u _ => u,
    by simp [start],Nat.zero_le _,?_,?_,?_,?_⟩
  · simp only [start,eq]
    exact Record.start h.loc h.time h.low h.rootSize
  · refine ⟨h.positive,h.pos _,Nat.zero_le _,by simp [start],le_rfl,?_⟩
    simpa [start] using cost.trans h.cost
  · intro J m
    simpa only [start,empty_union] using (Multiset.mem_filter.mp m).2
  intro J m
  obtain ⟨lo,hi⟩ := h.sizes J (Multiset.mem_filter.mp m).1
  exact ⟨lo,hi,by simp [start]⟩

theorem Valid.ordinary (ok : d.Valid p) : d.W ⊆ p.X :=
  ok.avail.trans (ok.inside.trans (filter_subset _ _))

theorem Valid.apart (ok : d.Valid p) (h : p.Sound) : Disjoint d.A d.W :=
  h.apart.mono ok.labels ok.ordinary

theorem Valid.local_bound (ok : d.Valid p) (h : p.Sound)
    (sub : I ⊆ d.W) (leg : Legal p.G d.E I) :
    Legal p.G p.initial I ∧ I.card ≤ p.m ∧ ∑ v ∈ I, p.w v ≤ p.cap d.l := by
  refine ok.record.available (sub.trans ok.avail) ?_ leg
  intro x m
  rw [ok.fixed x (sub m)]
  exact disjoint_right.mp (ok.apart h) (sub m)

def dropVertex (p : Plan) (d : Stage) (v : ℕ) : Stage :=
  {d with U := d.U.erase v, W := d.W.erase v, E := eraseVertex v d.E, loss := d.loss + p.w v}

theorem Valid.drop (ok : d.Valid p) (h : p.Sound) (mem : v ∈ d.W)
    (big : p.u < degree (p.base d.l) d.E {v}) : (dropVertex p d v).Valid p := by
  have off := disjoint_right.mp (ok.apart h) mem
  obtain ⟨pos,hi⟩ := h.weights v (ok.inside (ok.avail mem))
  refine ⟨(erase_subset _ _).trans ok.inside,erase_subset_erase v ok.avail,ok.labels,
    fun x m => ok.fixed x (mem_erase.mp m).2,?_,ok.range,ok.level,ok.record.erase off,
    ok.ledger.erase h.bounds.cutoff big pos hi,?_,fun J m => ok.size J (Multiset.mem_filter.mp m).1⟩
  · intro x m n
    obtain ⟨ne,b⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨ne,ok.free x b n⟩
  intro J m x e
  obtain ⟨k,r⟩ := Multiset.mem_filter.mp m
  rcases mem_union.mp (ok.whereAt J k e) with l|u
  · exact mem_union_left _ l
  exact mem_union_right _ (mem_erase.mpr ⟨fun eq => r (eq ▸ e),u⟩)
end Stage
end
end AHC.Earlier
