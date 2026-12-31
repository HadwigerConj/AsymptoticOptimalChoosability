import AsymptoticHadwiger.RecordTuples
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}
variable [DecidableEq V] {M : Finset (Finset V)} {G : SimpleGraph V} {rank : V → ℕ}


def pool (M : Finset (Finset V)) := M.biUnion id

structure Pieces (M : Finset (Finset V)) (S : Finset V) (k : ℕ) : Prop where
  parts : ∀ E ∈ M, E ⊆ S ∧ E.Nonempty ∧ E.card ≤ k
  disjoint : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F

/-- Each part contributes a different vertex outside A. -/
theorem Pieces.missed (h : Pieces M S k) (free : ∀ E ∈ M, ¬E ⊆ A) :
    M.card ≤ (pool M \ A).card := by
  have choice (E : ↥M) : ∃ x ∈ E.val, x ∉ A := by
    by_contra! z
    exact free _ E.property (fun _ m => z _ m)
  choose f hit off using choice
  have inj : Function.Injective f := by
    intro E F eq
    by_contra ne
    exact disjoint_left.mp (h.disjoint _ E.property _ F.property
      (fun e => ne (Subtype.ext e))) (hit E) (eq.symm ▸ hit F)
  have sub : univ.image f ⊆ pool M \ A := by
    intro x m
    obtain ⟨E,_,rfl⟩ := mem_image.mp m
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E.val,E.property,hit E⟩,off E⟩
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_coe] using card_le_card sub

theorem Pieces.inside (h : Pieces M S k) : pool M ⊆ S := by
  intro x e
  obtain ⟨E,m,u⟩ := mem_biUnion.mp e
  exact (h.parts E m).1 u

theorem Pieces.size (h : Pieces M S k) :
    M.card ≤ (pool M).card ∧ (pool M).card ≤ k*M.card := by
  constructor
  · have miss := h.missed (A:=∅) (fun E m b => by
      obtain ⟨x,u⟩ := (h.parts E m).2.1
      exact notMem_empty x (b u))
    simpa using miss
  apply card_biUnion_le.trans
  apply (sum_le_sum fun E m => (h.parts E m).2.2).trans
  simp [mul_comm]

theorem Pieces.hit (h : Pieces M S k) (few : (S \ A).card < M.card) :
    ∃ E ∈ M, E ⊆ A := by
  by_contra! no
  exact few.not_ge ((h.missed no).trans (card_le_card (sdiff_subset_sdiff h.inside Subset.rfl)))

def next (G : SimpleGraph V) (rank : V → ℕ) (U : Finset V) (v : V) :=
  U.filter fun x => rank v < rank x ∧ G.Adj v x

def missing (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.filter fun x => x ≠ v ∧ ¬G.Adj v x

def pivots (G : SimpleGraph V) (rank : V → ℕ) (U S : Finset V) (b : ℕ) :=
  S.filter fun v => (S \ next G rank U v).card ≤ 2*b

theorem first_vertices (sub : S ⊆ U) (inj : Set.InjOn rank ↑U) (len : b ≤ S.card) :
    ∃ P ⊆ S, P.card = b ∧ ∀ v ∈ P, (S.filter fun x => rank x ≤ rank v).card ≤ b := by
  induction b generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ b ih =>
    obtain ⟨x,m,least⟩ := exists_min_image S rank (card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) len))
    obtain ⟨P,k,c,d⟩ := ih ((erase_subset x S).trans sub) (by rw [card_erase_of_mem m]; omega)
    refine ⟨insert x P,insert_subset m (k.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun h => notMem_erase _ _ (k h)),c],?_⟩
    intro v e
    rcases mem_insert.mp e with rfl|l
    · have s : (S.filter fun a => rank a ≤ rank v) ⊆ {v} := by
        intro a h
        obtain ⟨u,w⟩ := mem_filter.mp h
        exact mem_singleton.mpr (inj (sub u) (sub m) (w.antisymm (least _ u)))
      exact (card_le_card s).trans (by simp)
    have s : (S.filter fun a => rank a ≤ rank v) ⊆
        insert x ((S.erase x).filter fun a => rank a ≤ rank v) := by
      intro a h
      obtain ⟨u,w⟩ := mem_filter.mp h
      by_cases eq : a = x
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,u⟩,w⟩)
    exact (card_le_card s).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (d v l) 1))
end
end AHC.Records
