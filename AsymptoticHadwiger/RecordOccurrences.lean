import AsymptoticHadwiger.SharedRecords
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}
variable [DecidableEq V] {M : Finset (Finset V)} {G : SimpleGraph V} {rank : V → ℕ}
variable {h : ℕ}
namespace Data
variable {a : Data V n} {f : Fin l → V}


theorem Valid.occurrences (ok : a.Valid k t b h d) (r : Ready k b h l d) (v : V)
    (f : Fin l → V) :
    count univ (a.uses b v f) ≤ (2*t/b + 1)*(2*t) := by
  let I := univ.filter (a.uses b v f)
  let D (z : ℕ) := I.filter fun i => a.encode b i = z
  have bound (z) : (D z).card ≤ 2*t := by
    rcases (D z).eq_empty_or_nonempty with e|m
    · simp [e]
    let j := (D z).max' m
    obtain ⟨u,ej⟩ := mem_filter.mp (show j ∈ D z from max'_mem _ _)
    have sub : D z ⊆ insert j (a.prior j) := by
      intro i e
      have le : i ≤ j := le_max' _ _ e
      rcases le.eq_or_lt with eq|lt
      · exact mem_insert.mpr (.inl eq)
      obtain ⟨w,ei⟩ := mem_filter.mp e
      exact mem_insert_of_mem (ok.shared r lt (ei.trans ej.symm)
        (mem_filter.mp w).2 (mem_filter.mp u).2)
    have p := ok.few j
    have hi := (ok.length j).trans (ok.size j)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  let B := range (2*t/b+1)
  have sub : I ⊆ B.biUnion D := by
    intro i m
    have c : a.encode b i ≤ 2*t/b := Nat.div_le_div_right (ok.size i)
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le c),mem_filter.mpr ⟨m,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => bound i)).trans (by simp [B])))

def amount (a : Data V n) (b l : ℕ) (i : Fin n) (v : V) : ℝ :=
  count (tuples (a.later v) l) fun f => a.uses b v f i

theorem Valid.lower (ok : a.Valid k t b h d) (r : Ready k b h l d) (i : Fin n) :
    b*((b:ℝ)^l/2) ≤ ∑ v ∈ a.U, a.amount b l i v := by
  have sub : a.starts b i ⊆ a.U := (filter_subset _ _).trans (ok.sub i)
  calc
    _ ≤ ∑ _v ∈ a.starts b i, (b:ℝ)^l/2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ok.starts_many r i)) (by positivity)
    _ ≤ ∑ v ∈ a.starts b i, a.amount b l i v := sum_le_sum (fun _ e => ok.word_count r _ e)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _

theorem Valid.upper (ok : a.Valid k t b h d) (r : Ready k b h l d) (v : V) (e : v ∈ a.U) :
    (∑ i, a.amount b l i v) ≤ d^l*((2*t/b+1:ℕ):ℝ)*(2*t:ℝ) := by
  unfold amount
  rw [double]
  apply le_trans (sum_le_sum (fun f _ => Nat.cast_le.mpr (ok.occurrences r v f)))
  rw [sum_const,nsmul_eq_mul,tuples_card,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
  have nd := (Nat.cast_nonneg _).trans (ok.out v e)
  gcongr
  exact ok.out v e

theorem Valid.total (ok : a.Valid k t b h d) (r : Ready k b h l d) :
    n*(b*((b:ℝ)^l/2)) ≤ a.U.card*(d^l*((2*t/b+1:ℕ):ℝ)*(2*t:ℝ)) := by
  have z := sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ => ok.lower r i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at z
  apply z.trans
  apply le_trans (sum_le_sum fun v m => ok.upper r v m)
  rw [sum_const,nsmul_eq_mul]
end Data
end
end AHC.Records
