import AsymptoticHadwiger.ContainerBatch
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}


def Heavy (A : Finset (Finset V)) (q τ : ℝ) (s : ℕ) (L : Finset V) :=
  L.Nonempty ∧ τ*q^L.card < mass q (part A s L)

structure Query (A : Finset (Finset V)) (q τ : ℝ) (s : ℕ) (L : Finset V) : Prop where
  heavy : Heavy A q τ s L
  low : ∀ k < s, ∀ T : Finset V, T.Nonempty → mass q (part A k T) ≤ τ*q^T.card
  high : ∀ T : Finset V, L ⊂ T → mass q (part A s T) ≤ τ*q^T.card

theorem Parameters.small_one (p : Parameters m q τ) : q ≤ 1 := by
  have a := p.pos.trans_le p.small
  linarith only [p.small,p.slack,a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) a.le]

theorem singleton_batch (p : Parameters m q τ) (sub : E ⊆ U) (ne : E.Nonempty)
    (sz : E.card ≤ m) (free : avoids A E)
    (low : ∀ T : Finset V, T.Nonempty → mass q (part A E.card T) ≤ τ*q^T.card) :
    Batch U m q τ A {E} E.card := by
  refine ⟨sz,by simpa using And.intro sub (And.intro ne free),low,?_⟩
  intro T _
  by_cases k : T ⊂ E
  · have len := card_lt_card k
    have sub : part {E} E.card T ⊆ {E} := filter_subset _ _
    apply (mass_mono p.pos.le sub).trans
    simp only [mass,sum_singleton]
    refine (pow_le_pow_of_le_one p.pos.le p.small_one (show T.card+1 ≤ E.card from len)).trans ?_
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right p.small (pow_nonneg p.pos.le _)
  have empty : part {E} E.card T = ∅ := by ext; simp; grind
  rw [empty,mass,sum_empty]
  exact mul_nonneg (p.pos.le.trans p.small) (pow_nonneg p.pos.le _)

theorem Heavy.witness (p : Parameters m q τ) (h : Heavy A q τ s L) :
    ∃ E ∈ A, E.card = s ∧ L ⊂ E := by
  have nz : (part A s L).Nonempty := by
    by_contra! empty
    have z := h.2
    rw [empty,mass,sum_empty] at z
    exact z.not_ge (mul_nonneg (p.pos.le.trans p.small) (pow_nonneg p.pos.le _))
  obtain ⟨E,e⟩ := nz
  exact ⟨E,mem_part.mp e⟩

theorem query (p : Parameters m q τ) (ok : Valid U m A q τ)
    (h : ∃ s L, Heavy A q τ s L) : ∃ s L, Query A q τ s L := by
  let s := Nat.find h
  have hs : ∃ L, Heavy A q τ s L := Nat.find_spec h
  let D := U.powerset.filter fun L => Heavy A q τ s L
  have mem (L) (e : Heavy A q τ s L) : L ∈ D := by
    obtain ⟨E,b,_,k⟩ := e.witness p
    exact mem_filter.mpr ⟨mem_powerset.mpr (k.1.trans (ok.edges _ b).1),e⟩
  obtain ⟨T,e⟩ := hs
  obtain ⟨L,b,max⟩ := exists_max_image D Finset.card ⟨T,mem T e⟩
  have heavy := (mem_filter.mp b).2
  refine ⟨s,L,heavy,?_,?_⟩
  · intro k n R ne
    exact le_of_not_gt fun z => Nat.find_min h n ⟨R,ne,z⟩
  intro R k
  exact le_of_not_gt fun z => (card_lt_card k).not_ge
    (max R (mem R ⟨heavy.1.mono k.1,z⟩))

theorem Query.no (p : Parameters m q τ) (ok : Valid U m A q τ) (h : Query A q τ s L) :
    Batch U m q τ A {L} L.card := by
  obtain ⟨E,b,rfl,k⟩ := h.heavy.witness p
  have sz := card_lt_card k
  refine singleton_batch p (k.1.trans (ok.edges E b).1) h.heavy.1
    (sz.le.trans (ok.edges E b).2.2) ?_ (h.low _ sz)
  intro T e sub
  exact ok.minimal E b T e ⟨sub.trans k.1,fun r => k.2 (r.trans sub)⟩
end
end AHC.Containers
