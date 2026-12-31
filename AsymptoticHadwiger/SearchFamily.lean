import AsymptoticHadwiger.SelectedBundle
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}


def mass (p : Plan) (A : Names) (Q : ℕ → Bundle) :=
  ∑ a ∈ A, ∑ x ∈ (Q a).block, p.w x

structure Family (p : Plan) (d : Stage) (F : Finset (Roots p.S p.t)) (Q : ℕ → Bundle) : Prop where
  valid : ∀ a ∈ d.A, (Q a).Valid p d F a
  own : ∀ a ∈ d.A, a ∈ (Q a).roots
  apart : ∀ a ∈ d.A, ∀ b ∈ d.A, a ≠ b → Disjoint (Q a).all (Q b).all
  touch : ∀ a ∈ d.A, ∀ b ∈ d.A, a ≠ b → (Q a).edge p.G (Q b)

theorem marked_subset (p : Plan) (d : Stage) (I : Names) : Stage.marked p d I ⊆ d.A := by
  intro a h
  obtain ⟨_,_,e⟩ := mem_biUnion.mp h
  exact (mem_filter.mp e).1

namespace Family
variable (f : Family p d F Q)
include f

theorem exposed (j : ↥p.S) (m : j.val ∈ d.A) : Sum.inl j ∉ F :=
  (f.valid _ m).old _ (f.own _ m)

theorem bound (ok : d.Valid p) (m : a ∈ d.A) :
    ∑ v ∈ (Q a).block, p.w v ≤ 2 :=
  (ok.record.block_bound ⟨a,m⟩ (ok.range a m).1 (f.valid a m).sub (f.valid a m).ind
    (f.valid a m).assigned (fun _ k => (ok.size _ k).1)).trans (ok.range a m).2

theorem restrict {e : Stage} {H : Finset (Roots p.S p.t)}
    (same : e.A = d.A) (less : H ⊆ F) (avail : e.W ⊆ d.W)
    (keep : ∀ a ∈ d.A, (Q a).block ⊆ e.U)
    (fix : ∀ a ∈ d.A, ∀ v ∈ (Q a).block, e.φ v = a) : Family p e H Q := by
  constructor
  · intro a m
    rw [same] at m
    exact (f.valid a m).restrict less avail (keep _ m) (fix _ m)
  · rw [same]; exact f.own
  · rw [same]; exact f.apart
  rw [same]; exact f.touch

/-- A root adjacent to each listed label can enlarge only an unlisted group. -/
theorem destination (ok : d.Valid p) (next : Sum.inl j ∈ F)
    (pass : ∀ x ∈ Stage.marked p d I, p.G.Adj x j.val) (J : Names) :
    ∃ a ∈ p.S, a ∉ Stage.marked p d I ∧
      ((a ∈ d.A ∧ ¬(Q a).edge p.G (Bundle.piece j.val J)) ∨
       (a = j.val ∧ a ∉ d.A ∧ ∀ b ∈ d.A, (Q b).edge p.G (Bundle.piece j.val J))) := by
  by_cases all : ∀ b ∈ d.A, (Q b).edge p.G (Bundle.piece j.val J)
  · have fresh : j.val ∉ d.A := fun m => f.exposed j m next
    exact ⟨j.val,j.property,fun e => fresh (marked_subset p d I e),.inr ⟨rfl,fresh,all⟩⟩
  push Not at all
  obtain ⟨a,m,no⟩ := all
  refine ⟨a,ok.labels m,?_,.inl ⟨m,no⟩⟩
  intro k
  exact no ⟨a,mem_union_left _ (f.own _ m),j.val,mem_union_left _ (mem_singleton_self _),pass a k⟩

theorem retain (h : p.Sound) (ok : d.Valid p) (sub : J ⊆ d.W)
    (a : ℕ) (b : ℕ) (m : b ∈ d.A) :
    (Q b).Valid p (Stage.select p d a J) (F.erase (Sum.inl j)) b := by
  have c := f.valid b m
  refine c.restrict (erase_subset _ _) sdiff_subset c.sub ?_
  intro x e
  exact (congrArg (identify (insert a J) a) (c.assigned _ e)).trans (ok.keeps h sub a _ m)
end Family

theorem piece_valid (ok : d.Valid p) (sub : J ⊆ d.W) (ind : p.G.IsIndepSet ↑J)
    (adj : ∀ x ∈ J, p.G.Adj j.val x) (paid : 2*p.ξ ≤ ∑ v ∈ J, p.w v) (a : ℕ) :
    (Bundle.piece j.val J).Valid p (Stage.select p d a J) (F.erase (Sum.inl j)) a := by
  refine ⟨singleton_subset_iff.mpr j.property,?_,sub.trans ok.avail,sdiff_disjoint,?_,ind,
    fun x k => ⟨j.val,mem_singleton_self _,adj x k⟩,by simpa [Bundle.piece] using paid⟩
  · intro v m
    have eq : v = j := Subtype.ext (mem_singleton.mp m)
    exact fun e => (mem_erase.mp e).1 (congrArg Sum.inl eq)
  intro x e
  change x ∈ J at e
  simp [Stage.select,ok.fixed x (sub e),identify,e]
end
end AHC.Earlier
