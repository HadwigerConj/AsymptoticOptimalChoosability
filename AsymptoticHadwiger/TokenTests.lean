import AsymptoticHadwiger.TokenEstimates
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real
variable {S : Finset V} {L ξ : ℝ} {W : Finset (V → ℝ)}


def Acceptable (X : Finset V) (L ξ : ℝ) (t : ℕ) (w : V → ℝ) :=
  (∀ v ∈ X, 0 ≤ w v ∧ w v ≤ 2) ∧ (∑ v ∈ X, w v) ≤ (L+20*ξ)*t

structure Tests (G : SimpleGraph V) (X S : Finset V) (m t : ℕ) (L ξ r : ℝ)
    (W : Finset (V → ℝ)) : Prop where
  bounded : ∀ w ∈ W, Acceptable X L ξ t w
  count : log ((W.card:ℝ)+2) ≤ (t:ℝ)^(1-9*r/500)
  approx : ∀ Y ⊆ X, ∀ y, Test G Y m y →
    ∃ w ∈ W, (∑ v ∈ Y, adjusted G S L t y v) ≤ (∑ v ∈ Y, w v) + 6*Y.card/m

theorem Test.adjust (ht : 0 < t) (hL : 2 ≤ L) (size : S.card ≤ t)
    (test : Test G Y m y) (pos : 0 < m) (sub : rounded m Y y ⊆ C) :
    (∑ v ∈ Y, adjusted G S L t y v) ≤
      (∑ v ∈ Y, adjusted G S L t (weight m C) v) + 6*Y.card/m := by
  have eq : 6*Y.card/(m:ℝ) = ∑ _v ∈ Y, 6/(m:ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
  rw [eq,← sum_add_distrib]
  refine sum_le_sum ?_
  intro v e
  have b := (allowance_bounds (G:=G) ht hL size v).1
  have p : 0 < allowance G S L t v := by linarith only [b]
  rw [adjusted,adjusted,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  refine (test.approx pos sub e).trans (add_le_add le_rfl ?_)
  calc
    _ = 6/(m:ℝ)*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

omit [DecidableEq V] in
theorem record_mem (A : Finset (V × ℕ)) (sub : A ⊆ U)
    (sz : 1/(4*(m+1:ℝ))*A.card ≤ 4*m*rate t r*U.card) :
    A ∈ records U (budget m U.card (rate t r)) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 4*(m+1:ℝ))] at sz
  exact sz.trans_eq (by unfold budget; ring)

omit [DecidableEq V] in
theorem Estimates.count_image (e : Estimates t m U.card r) (f : Finset (V × ℕ) → V → ℝ)
    (sub : W ⊆ (records U (budget m U.card (rate t r))).image f) :
    log ((W.card:ℝ)+2) ≤ (t:ℝ)^(1-9*r/500) := by
  have pq := e.params.pos
  have nn : 0 ≤ budget m U.card (rate t r) := by unfold budget; positivity
  refine (Real.log_le_log (by positivity) ?_).trans
    ((record_count U pq e.params.small_one nn).trans e.count)
  exact add_le_add (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)) le_rfl
end
end AHC.Tokens
