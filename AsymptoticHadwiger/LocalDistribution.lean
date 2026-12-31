import AsymptoticHadwiger.ListDistribution
namespace AHC.Tokens
open Finset Earlier Real Filter
noncomputable section
open scoped Classical

/-- Lemma 24. The family W is chosen before the subset D, scale ψ,
palette and lists. The proof needs only the lower bound on ψ. -/
theorem local_distribution {L α ξ r φ c : ℝ} (transfer : TransferInput L α)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1)
    (hp : 0 < φ) (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (X S Y : Finset V), HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    ∃ W : Finset (V → ℝ),
      (∀ w ∈ W, (∀ v ∈ X, 0 ≤ w v ∧ w v ≤ 2) ∧ (∑ v ∈ X, w v) ≤ 3*t) ∧
      log ((W.card:ℝ)+2) ≤ (t:ℝ)^(1-9*r/500) ∧
      ∀ D ⊆ X, ∀ ψ : ℝ, φ*(log t)^(-2/ξ) ≤ ψ → Sampled X D W t ξ ψ →
      ∀ {C : Type} [DecidableEq C] (P : V → Finset C),
      (∀ v ∈ D, (L*allowance G S L t v+100*ξ)*ψ*t ≤ ((P v).card:ℝ)) →
      ∀ j : C, Distribution G ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ (D.filter fun v => j ∈ P v)
        (fun v => (1+10*ξ)/((P v).card:ℝ)) ∧
        ∀ v ∈ D, (if j ∈ P v then (1+10*ξ)/((P v).card:ℝ) else 0)
          ≤ (t:ℝ)^(-1+c/1000) := by
  have he : 0 < scaleExponent ξ r := by unfold scaleExponent; positivity
  filter_upwards [test_family transfer hL hu hd tiny int ha hr cap,scale he hc hd hp]
    with t family rates
  intro V _ _ G X S Y minor size apart degree common sub card
  obtain ⟨W,a⟩ := family G X S Y minor size apart degree common sub card
  refine ⟨W,?_,a.count,?_⟩
  · intro w mem
    obtain ⟨low,high⟩ := a.bounded w mem
    exact ⟨low,high.trans (mul_le_mul_of_nonneg_right (by linarith only [hu,tiny])
      (Nat.cast_nonneg _))⟩
  intro D inc ψ lo sample C _ P len j
  obtain ⟨dist,prob⟩ := a.lists (P:=fun v => ((P v).card:ℝ)) (rates ψ lo) hL hu hd tiny
    size (Nat.le_ceil _) (card.trans_le (min_le_left _ _)) inc sample len
    (fun _ => Nat.cast_nonneg _) (filter_subset (fun v => j ∈ P v) D)
  exact ⟨dist,fun v m => by simpa only [mem_filter,m,true_and] using prob v m⟩
end
end AHC.Tokens
