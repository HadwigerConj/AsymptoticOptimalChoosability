import AsymptoticHadwiger.TokenCost
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}


/-- The weights to be tested by finite separation. -/
def Test (G : SimpleGraph V) (Y : Finset V) (m : ℕ) (y : V → ℝ) :=
  (∀ v, 0 ≤ y v) ∧ ∀ I ⊆ Y, G.IsIndepSet ↑I → I.card ≤ m → ∑ v ∈ I, y v ≤ 1

def token (m : ℕ) (y : V → ℝ) (v : V) : V × ℕ := (v,⌊y v * (m:ℝ)^2⌋₊)

def rounded (m : ℕ) (Y : Finset V) (y : V → ℝ) :=
  (Y.filter fun v => 2/(m:ℝ) < val m (token m y v)).image (token m y)

omit [DecidableEq V] in
theorem token_value (pos : 0 < m) (h : 0 ≤ y v) :
    val m (token m y v) ≤ y v ∧ y v ≤ val m (token m y v) + 1/(m:ℝ) := by
  have a : (1:ℝ) ≤ m := by exact_mod_cast pos
  have b : 0 < (m:ℝ) := by linarith
  simp only [val,token]
  refine ⟨(div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity)),?_⟩
  rw [← sub_le_iff_le_add,(le_div_iff₀ (by positivity)),sub_mul,show (1:ℝ)/m*(m:ℝ)^2 = m by field_simp]
  linarith only [a,Nat.lt_floor_add_one (y v * (m:ℝ)^2)]

omit [DecidableEq V] in
theorem Test.limit (h : Test G Y m y) (pos : 0 < m) (e : v ∈ Y) : y v ≤ 1 := by
  classical
  simpa using h.2 {v} (singleton_subset_iff.mpr e) (by simp [SimpleGraph.IsIndepSet])
    (by rw [card_singleton]; exact pos)

theorem Test.tokens (h : Test G Y m y) (pos : 0 < m) (sub : Y ⊆ X) :
    rounded m Y y ⊆ Tokens.tokens m X := by
  intro a e
  obtain ⟨v,k,rfl⟩ := mem_image.mp e
  obtain ⟨u,b⟩ := mem_filter.mp k
  refine mem_filter.mpr ⟨mem_product.mpr ⟨sub u,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩,b⟩
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) (h.limit pos u)

theorem Test.independent (h : Test G Y m y) (pos : 0 < m) (U : Finset (V × ℕ)) :
    avoids (heavy G m U) (rounded m Y y) := by
  intro T mT sub
  obtain ⟨_,size,inj,ind,large⟩ := mem_heavy.mp mT
  have src (a) (e : a ∈ T) : a.1 ∈ Y ∧ val m a ≤ y a.1 := by
    obtain ⟨v,k,rfl⟩ := mem_image.mp (sub e)
    exact ⟨(mem_filter.mp k).1,(token_value pos (h.1 v)).1⟩
  have inc : T.image Prod.fst ⊆ Y := by
    intro v e
    obtain ⟨a,k,rfl⟩ := mem_image.mp e
    exact (src a k).1
  have b := h.2 _ inc ind (card_image_le.trans size)
  rw [sum_image inj] at b
  exact large.not_ge ((sum_le_sum fun a e => (src a e).2).trans b)

theorem Test.approx (h : Test G Y m y) (pos : 0 < m) (sub : rounded m Y y ⊆ C)
    (e : v ∈ Y) : y v ≤ weight m C v + 3/(m:ℝ) := by
  have loss := (token_value pos (h.1 v)).2
  by_cases k : 2/(m:ℝ) < val m (token m y v)
  · have a : token m y v ∈ fibre C v :=
      mem_filter.mpr ⟨sub (mem_image_of_mem _ (mem_filter.mpr ⟨e,k⟩)),rfl⟩
    have b := (winner ⟨_,a⟩ m).2.2 _ a
    exact loss.trans (add_le_add b (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))
  have nn : 0 ≤ weight m C v := by unfold weight val; positivity
  refine loss.trans ((add_le_add (le_of_not_gt k) le_rfl).trans ?_)
  rw [← add_div,show (2:ℝ)+1 = 3 by norm_num]
  exact le_add_of_nonneg_left nn
end
end AHC.Tokens
