import AsymptoticHadwiger.RecordChoices
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}
variable [DecidableEq V] {M : Finset (Finset V)} {G : SimpleGraph V} {rank : V → ℕ}


def Good (G : SimpleGraph V) (U S T : Finset V) (M : Finset (Finset V)) (b : ℕ)
    (f : Fin l → V) :=
  (∀ i, f i ∈ S) ∧ common G (T \ (S ∪ outside G U S M)) f ≤ b

theorem Pieces.many_good (h : Pieces M S k) (hk : 2 ≤ k) (few : (S \ T).card ≤ 2*b)
    (many : 8*b < M.card) (sub : T ⊆ U) (bp : 0 < b)
    (chance : T.card * factor k ^ l ≤ (b:ℝ)/2) (G : SimpleGraph V) :
    (b:ℝ)^l/2 ≤ count (tuples T l) (Good G U S T M b) := by
  let A := choices M T
  let B := T \ (S ∪ outside G U S M)
  have nn := (factor_range hk).1.le
  have avg : (∑ f ∈ tuples A l, (common G B f:ℝ)) ≤ (tuples A l).card*((b:ℝ)/2) := by
    apply (tuples_bound G A B l nn (h.neighbours hk few many sub)).trans
    rw [mul_comm _ ((b:ℝ)/2)]
    have c : (B.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right c (pow_nonneg nn l)).trans chance) (Nat.cast_nonneg _)
  have size : b ≤ A.card := (by omega : b ≤ 4*b).trans (h.choices_bound few many)
  have lo : (b:ℝ)^l/2 ≤ (tuples A l).card/(2:ℝ) := by
    rw [tuples_card,Nat.cast_pow]
    gcongr
  apply (lo.trans (at_least_half (tuples A l) (fun f => (common G B f:ℝ)) b
    (by positivity) (fun _ => Nat.cast_nonneg _) avg)).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro f e
  obtain ⟨m,c⟩ := mem_filter.mp e
  have pick := in_tuples.mp m
  exact mem_filter.mpr ⟨in_tuples.mpr (fun i => (mem_inter.mp (pick i)).2),
    fun i => h.inside (mem_inter.mp (pick i)).1,Nat.cast_le.mp c⟩

variable {R : Finset V} {f : Fin l → V}

def faults (G : SimpleGraph V) (R : Finset V) (v : V) :=
  R.filter fun x => ¬G.Adj x v

theorem faults_size (v : V) :
    (faults G R v).card ≤ 1 + (missing G R v).card := by
  have sub : faults G R v ⊆ insert v (missing G R v) := by
    intro x m
    obtain ⟨k,n⟩ := mem_filter.mp m
    by_cases eq : x = v
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_filter.mpr ⟨k,eq,fun e => n e.symm⟩)
  rw [add_comm]
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem Good.difference (good : Good G U S T M b f) (inside : ∀ i, f i ∈ R)
    (near : (R \ T).card ≤ 2*b)
    (dense : ∀ v ∈ R, (missing G R v).card ≤ n) (slack : l*(1+n) ≤ b) :
    (R \ S).card ≤ (outside G U S M).card + 4*b := by
  let Z := outside G U S M
  let D := univ.biUnion fun i => faults G R (f i)
  let W := (T \ (S ∪ Z)).filter fun x => ∀ i, G.Adj x (f i)
  have c : W.card ≤ b := by
    have eq : W.card = common G (T \ (S ∪ Z)) f := by
      unfold W common count
      congr 1
      ext
      simp only [mem_filter]
    exact eq.trans_le good.2
  have d : D.card ≤ b := by
    apply card_biUnion_le.trans
    apply (sum_le_sum fun i _ => (faults_size (G:=G) (R:=R) (f i)).trans
      (Nat.add_le_add_left (dense _ (inside i)) 1)).trans
    simpa using slack
  have sub : R \ S ⊆ Z ∪ ((R \ T) ∪ (D ∪ W)) := by
    intro x e
    obtain ⟨r,s⟩ := mem_sdiff.mp e
    by_cases z : x ∈ Z
    · exact mem_union_left _ z
    apply mem_union_right
    by_cases t : x ∈ T
    · apply mem_union_right
      by_cases u : ∀ i, G.Adj x (f i)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,
          fun m => (mem_union.mp m).elim s z⟩,u⟩)
      push Not at u
      obtain ⟨i,a⟩ := u
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨r,a⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨r,t⟩)
  apply (card_le_card sub).trans
  have e := card_union_le Z ((R \ T) ∪ (D ∪ W))
  have a := card_union_le (R \ T) (D ∪ W)
  have g := card_union_le D W
  change _ ≤ Z.card + 4*b
  omega
end
end AHC.Records
