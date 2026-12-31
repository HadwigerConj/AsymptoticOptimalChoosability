import AsymptoticHadwiger.EarlierWeights
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}


abbrev Roots (S : Finset V) (t : ℕ) := (↥S) ⊕ Fin (t-S.card)

theorem roots_card (size : S.card ≤ t) : Fintype.card (Roots S t) = t := by
  unfold Roots
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  omega

/-- Weight available at one root before testing the threshold and
the list of group labels. Dummy roots contribute zero. -/
def rootWeight (G : SimpleGraph V) (S : Finset V) (t : ℕ) (w : V → ℝ) (I : Finset V) :
    Roots S t → ℝ
  | .inl j => ∑ v ∈ I, if G.Adj v j.val then w v else 0
  | .inr _ => 0

theorem root_sum (G : SimpleGraph V) (S : Finset V) (t : ℕ) (w : V → ℝ) (I : Finset V) :
    ∑ j, rootWeight G S t w I j = ∑ v ∈ I, (earlier G S v).card * w v := by
  rw [Fintype.sum_sum_type]
  simp only [rootWeight,sum_const_zero,add_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  have e := sum_attach S (fun j => if G.Adj v j then w v else 0)
  rw [show (∑ j : ↥S, if G.Adj v j.val then w v else 0) =
    ∑ j ∈ S, if G.Adj v j then w v else 0 from e,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem root_average (G : SimpleGraph V) (S I : Finset V) (z : V → ℝ)
    (ht : 0 < t) (hL : 2 ≤ L) (size : S.card ≤ t) :
    (∑ j, rootWeight G S t (adjusted G S L t z) I j) / t =
      L*((∑ v ∈ I, adjusted G S L t z v) - ∑ v ∈ I, z v) := by
  rw [root_sum,div_eq_mul_inv,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro v _
  have bound := (allowance_bounds (G:=G) ht hL size v).1
  have h : allowance G S L t v ≠ 0 := by linarith
  have eq : adjusted G S L t z v * allowance G S L t v = z v := div_mul_cancel₀ _ h
  unfold allowance at eq
  have hp : 0 < L := by linarith
  have pt : (0:ℝ) < t := by exact_mod_cast ht
  field_simp at eq ⊢
  linarith only [eq]

theorem LocalBound.average (a : LocalBound G X E m z) (ht : 0 < t) (hL : 2 ≤ L)
    (size : S.card ≤ t) (sub : I ⊆ positive X z) (legal : Legal G E I) :
    L*((∑ v ∈ I, adjusted G S L t z v)-1) ≤
      (∑ j, rootWeight G S t (adjusted G S L t z) I j) / t := by
  rw [root_average G S I z ht hL size]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (a.support sub legal).2 _) (by linarith)

theorem LocalBound.root_bounds (a : LocalBound G X E m z) (ht : 0 < t) (hL : 2 ≤ L)
    (size : S.card ≤ t) (sub : I ⊆ positive X z) (legal : Legal G E I) (j : Roots S t) :
    0 ≤ rootWeight G S t (adjusted G S L t z) I j ∧
      rootWeight G S t (adjusted G S L t z) I j ≤ 2 := by
  have pos (v) (m : v ∈ I) : 0 ≤ adjusted G S L t z v :=
    (mem_filter.mp (sub m)).2.le.trans (adjusted_bounds ht hL size (mem_filter.mp (sub m)).2.le).1
  cases j with
  | inr j => simp [rootWeight]
  | inl j =>
    simp only [rootWeight]
    exact ⟨sum_nonneg fun v m => ite_nonneg (pos v m) le_rfl,
      (sum_le_sum fun v m => show (if G.Adj v j.val then adjusted G S L t z v else 0) ≤ adjusted G S L t z v by split <;> first | exact le_rfl | exact pos v m).trans
        (a.adjusted_sum ht hL size sub legal)⟩
end
end AHC.Earlier
