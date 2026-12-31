import AsymptoticHadwiger.StagePreparation
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical

namespace Stage
variable {p : Plan} {d e : Stage} {I J : Names} {v a : ℕ}


def marked (p : Plan) (d : Stage) (I : Names) := listed (p.base d.l) p.s d.E d.A I

def select (p : Plan) (d : Stage) (a : ℕ) (J : Names) : Stage :=
  { d with
    W := d.W \ J
    A := insert a d.A
    φ := identify (insert a J) a ∘ d.φ
    E := update (insert a J) a (insert a d.A) d.E
    stamp := fun x => if x ∈ d.A then d.stamp x else p.cap d.l
    count := d.count+1 }

theorem Valid.marked_size (ok : d.Valid p) (h : p.Sound)
    (cut : ∀ v ∈ d.W, degree (p.base d.l) d.E {v} ≤ p.u) (good : Candidate p d I) :
    ((marked p d I).card:ℝ) ≤ (p.t:ℝ)^(p.r/10) :=
  h.bounds.label_count (h.exponent ok.level) rfl (fun _ m => (ok.size _ m).2.2)
    (fun x m => cut x (good.1 m)) good.2.1.2 (ok.local_bound h good.1 good.2.1.1).2.1

theorem Valid.keeps (ok : d.Valid p) (h : p.Sound)
    (sub : J ⊆ d.W) (a : ℕ) (v : ℕ) (m : v ∈ d.A) : identify (insert a J) a v = v := by
  have off : v ∉ J := fun z => disjoint_left.mp (ok.apart h) m (sub z)
  by_cases eq : v = a <;> simp [identify,off,eq]

theorem Valid.select (ok : d.Valid p) (h : p.Sound) (more : d.count < p.t)
    (good : Candidate p d I) (sub : J ⊆ I) (real : a ∈ p.S) (clear : a ∉ marked p d I) :
    (Stage.select p d a J).Valid p := by
  have apart := disjoint_left.mp h.apart real
  have outside : a ∉ d.W := fun e => apart (ok.ordinary e)
  have k : J ⊆ d.W := sub.trans good.1
  have ready : (a ∈ d.A ∧ a ∉ marked p d I) ∨ ∀ K ∈ d.E, a ∉ K := by
    by_cases m : a ∈ d.A
    · exact .inl ⟨m,clear⟩
    exact .inr fun K e b => (mem_union.mp (ok.whereAt K e b)).elim m outside
  obtain ⟨ledger,sizes⟩ := h.bounds.selected ok.ledger more
    (ok.local_bound h good.1 good.2.1.1).2.1 good.2.1.2 ready (insert_subset_insert a sub)
    (mem_insert_self _ _) (fun K e => ⟨(ok.size K e).1,(ok.size K e).2.1⟩)
  have prev (v) (m : v ∈ d.A) : (Stage.select p d a J).stamp v = d.stamp v := if_pos m
  have first : p.cap d.l ≤ (Stage.select p d a J).stamp a := by
    by_cases m : a ∈ d.A
    · rw [prev a m]
      exact (ok.range a m).1
    simp [Stage.select,m]
  refine ⟨ok.inside,sdiff_subset.trans ok.avail,insert_subset real ok.labels,?_,?_,?_,ok.level,
    ok.record.merge (ok.keeps h k a) prev first,ledger,?_,sizes⟩
  · intro v m
    obtain ⟨e,n⟩ := mem_sdiff.mp m
    have ne : v ≠ a := fun eq => outside (eq ▸ e)
    simp [Stage.select,identify,ok.fixed v e,ne,n]
  · intro v m n
    change identify (insert a J) a (d.φ v) ∉ insert a d.A at n
    have off : d.φ v ∉ insert a J := fun b => n (by simp [identify,b])
    rw [fixed_outside off] at n
    have e := ok.free v m (fun b => n (mem_insert_of_mem b))
    rw [ok.fixed v e] at off
    exact mem_sdiff.mpr ⟨e,fun b => off (mem_insert_of_mem b)⟩
  · intro v m
    by_cases e : v ∈ d.A
    · rw [prev v e]
      exact ok.range v e
    simp only [Stage.select,if_neg e]
    exact ⟨le_rfl,(h.levels ok.level).2⟩
  intro K e
  obtain ⟨H,r,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp e).1
  intro x b
  obtain ⟨v,m,rfl⟩ := mem_image.mp b
  by_cases l : v ∈ insert a J
  · simp [Stage.select,identify,l]
  rw [fixed_outside l]
  rcases mem_union.mp (ok.whereAt H r m) with z|z
  · exact mem_union_left _ (mem_insert_of_mem z)
  exact mem_union_right _ (mem_sdiff.mpr ⟨z,fun b => l (mem_insert_of_mem b)⟩)
end Stage
end
end AHC.Earlier
