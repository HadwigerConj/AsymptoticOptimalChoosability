import AsymptoticHadwiger.CoinSaving

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
variable [DecidableEq V] {U W : Finset V} {w r : V → ℝ} {θ : ℝ}

variable [Fintype V] {D : Finset β} {Y : β → Finset α → Finset V}
  {scope : β → Finset α} {rate : β → V → ℝ}

def missed (U : Finset V) (Y : β → Finset α → Finset V) (D : Finset β) (S : Finset α) :=
  U \ D.biUnion (fun i => Y i S)

omit [Fintype V] [DecidableEq α] in
theorem missed_sub (U : Finset V) (Y : β → Finset α → Finset V)
    (D : Finset β) (S : Finset α) : missed U Y D S ⊆ U := sdiff_subset

omit [Fintype V] in
theorem missed_reads (U : Finset V) (h : ∀ i ∈ D, Reads I (scope i) (Y i)) :
    Reads I (D.biUnion scope) (missed U Y D) := by
  intro S T a b e
  unfold missed
  apply congrArg (fun B => U \ B)
  exact biUnion_congr rfl fun i m =>
    h i m S T a b (fun j l => e _ (mem_biUnion.mpr ⟨i,m,l⟩))

omit [Fintype V] [DecidableEq α] in
theorem missed_insert [DecidableEq β] (U : Finset V) (Y : β → Finset α → Finset V)
    (i : β) (D : Finset β) (S : Finset α) :
    missed U Y (insert i D) S = missed U Y D S \ Y i S := by
  unfold missed
  rw [biUnion_insert]
  ext
  simp only [Finset.mem_sdiff,mem_union]
  tauto

/-- A bound on the exponential moment of the weight missed by
independent random sets. Vertices of one set need not be independent. -/
theorem missed_moment (v : Valid I p) (z : 0 ≤ θ)
    (sub : ∀ i ∈ D, scope i ⊆ I) (reads : ∀ i ∈ D, Reads I (scope i) (Y i))
    (dis : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (scope i) (scope j))
    (nn : ∀ i ∈ D, ∀ x ∈ U, 0 ≤ rate i x)
    (saving : ∀ i ∈ D, Saving I p (Y i) U θ (rate i))
    (m : ∀ x ∈ U, 0 ≤ w x ∧ w x ≤ 2) :
    avg I p (fun S => exp (θ * ∑ x ∈ missed U Y D S, w x)) ≤
      exp (θ * ∑ x ∈ U, w x*exp (-(∑ i ∈ D, rate i x))) := by
  induction D using Finset.induction_on generalizing w with
  | empty => simp [missed]
  | @insert i D no ih =>
    have l : D ⊆ insert i D := subset_insert _ _
    have e := mem_insert_self i D
    have d : Disjoint (scope i) (D.biUnion scope) := by
      apply disjoint_left.mpr
      intro c a b
      obtain ⟨j,h,k⟩ := mem_biUnion.mp b
      exact disjoint_left.mp (dis i e j (l h) (by rintro rfl; contradiction)) a k
    let w' (x : V) := w x*exp (-(rate i x))
    have m' (x : V) (h : x ∈ U) : 0 ≤ w' x ∧ w' x ≤ 2 :=
      ⟨mul_nonneg (m x h).1 (exp_pos _).le,
        (mul_le_of_le_one_right (m x h).1 (exp_le_one_iff.mpr
          (neg_nonpos.mpr (nn i e x h)))).trans (m x h).2⟩
    simp only [missed_insert]
    rw [average_block (reads i e) (missed_reads U (fun j h => reads j (l h)))
      (sub i e) d p (fun X W => exp (θ * ∑ x ∈ W \ X, w x))]
    have next := ih (fun j h => sub j (l h)) (fun j h => reads j (l h))
      (fun j h k a => dis j (l h) k (l a)) (fun j h => nn j (l h))
      (fun j h => saving j (l h)) m'
    refine le_trans (v.mono ?_) (next.trans ?_)
    · intro S _
      exact (saving i e).remove z (missed_sub U Y D S) (fun x h => m x (missed_sub U Y D S h))
    simp only [w',sum_insert no,neg_add,exp_add,mul_assoc,le_refl]

end
end AHC.Coin
