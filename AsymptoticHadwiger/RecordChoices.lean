import AsymptoticHadwiger.RecordParts
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}
variable [DecidableEq V] {M : Finset (Finset V)} {G : SimpleGraph V} {rank : V → ℕ}


theorem many_pivots (sub : S ⊆ U) (inj : Set.InjOn rank ↑U) (len : b ≤ S.card)
    (dense : ∀ v ∈ S, (missing G S v).card ≤ b) :
    b ≤ (pivots G rank U S b).card := by
  obtain ⟨P,k,c,h⟩ := first_vertices sub inj len
  apply c.symm.trans_le
  apply card_le_card
  intro v m
  refine mem_filter.mpr ⟨k m,?_⟩
  have inc : S \ next G rank U v ⊆ (S.filter fun x => rank x ≤ rank v) ∪ missing G S v := by
    intro x e
    obtain ⟨u,n⟩ := mem_sdiff.mp e
    rcases le_or_gt (rank x) (rank v) with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨u,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨u,fun eq => a.ne (congrArg rank eq.symm),
      fun adj => n (mem_filter.mpr ⟨sub u,a,adj⟩)⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add (h v m) (dense v (k m))))

def outside (G : SimpleGraph V) (U S : Finset V) (M : Finset (Finset V)) :=
  (U \ S).filter fun x => ∃ E ∈ M, ∀ v ∈ E, G.Adj x v

def choices (M : Finset (Finset V)) (T : Finset V) := pool M ∩ T

def factor (k : ℕ) : ℝ := 1-1/(2*k:ℝ)

theorem factor_range (hk : 2 ≤ k) : 0 < factor k ∧ factor k < 1 := by
  have lo : (2:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 < 2*(k:ℝ) := by linarith
  have a : 1/(2*k:ℝ) < 1 := (div_lt_iff₀ p).mpr (by linarith)
  unfold factor
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

theorem Pieces.available (h : Pieces M S k) (few : (S \ T).card ≤ 2*b) (A : Finset V)
    (missed : ∀ E ∈ M, ¬ E ⊆ A) : M.card ≤ (choices M T \ A).card + 2*b := by
  have sub : pool M \ A ⊆ (choices M T \ A) ∪ (S \ T) := by
    intro x e
    obtain ⟨m,a⟩ := mem_sdiff.mp e
    by_cases u : x ∈ T
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨m,u⟩,a⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h.inside m,u⟩)
  exact (h.missed missed).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left few _)))

theorem Pieces.choices_bound (h : Pieces M S k) (few : (S \ T).card ≤ 2*b)
    (many : 8*b < M.card) : 4*b ≤ (choices M T).card := by
  have e := h.available few ∅ (fun E m l => by
    obtain ⟨x,u⟩ := (h.parts E m).2.1
    exact notMem_empty _ (l u))
  rw [sdiff_empty] at e
  omega

theorem Pieces.neighbours (h : Pieces M S k) (hk : 2 ≤ k) (few : (S \ T).card ≤ 2*b)
    (many : 8*b < M.card) (sub : T ⊆ U) (x : V) (e : x ∈ T \ (S ∪ outside G U S M)) :
    (count (choices M T) (G.Adj x):ℝ) ≤ factor k*(choices M T).card := by
  obtain ⟨u,n⟩ := mem_sdiff.mp e
  let D := choices M T
  let A := D.filter (G.Adj x)
  have free (E) (m : E ∈ M) : ¬E ⊆ A := by
    intro a
    exact n (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub u,
      fun z => n (mem_union_left _ z)⟩,E,m,fun v l => (mem_filter.mp (a l)).2⟩))
  have avail := h.available few A free
  have c : D.card ≤ k*M.card :=
    (card_le_card (show D ⊆ pool M from inter_subset_left)).trans h.size.2
  have eq : (D \ A).card + A.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have lower : (M.card:ℝ) + 2*A.card ≤ 2*D.card := by
    change M.card ≤ (D \ A).card + 2*b at avail
    exact_mod_cast (by omega : M.card + 2*A.card ≤ 2*D.card)
  have upper : (D.card:ℝ) ≤ k*M.card := by exact_mod_cast c
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  change (A.card:ℝ) ≤ factor k*D.card
  rw [factor,sub_mul,one_mul,one_div,le_sub_comm,inv_mul_le_iff₀ (by positivity)]
  linarith only [upper,mul_le_mul_of_nonneg_left lower kp.le]
end
end AHC.Records
