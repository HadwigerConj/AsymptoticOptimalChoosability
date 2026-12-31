import AsymptoticHadwiger.TokenTests
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real
variable {S : Finset V} {L ξ : ℝ} {W : Finset (V → ℝ)}


def EarlierEstimate (G : SimpleGraph V) (X S : Finset V) (m t : ℕ) (r L ξ : ℝ) :=
  ∀ (E : Multiset (Finset V)) (z : V → ℝ),
    (∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ m) → earlierCost t r E ≤ 2*t → LocalBound G X E m z →
    ∑ v ∈ X, adjusted G S L t z v ≤ (L+20*ξ)*t

theorem Estimates.family (e : Estimates t m (tokens m X).card r)
    (hr : 0 < r) (hL : 2 ≤ L) (size : S.card ≤ t)
    (bound : EarlierEstimate G X S m t r L ξ) :
    ∃ W, Tests G X S m t L ξ r W := by
  let U := tokens m X
  have ht : 0 < t := by exact_mod_cast (zero_lt_one.trans_le e.large)
  obtain ⟨decode,encode⟩ := containers e.params (edges G m U)
  let D := records U (budget m U.card (rate t r))
  let f (J : Finset (V × ℕ)) := adjusted G S L t (weight m (vertices U (decode J)))
  let W := (D.image f).filter (Acceptable X L ξ t)
  refine ⟨W,fun w k => (mem_filter.mp k).2,e.count_image f (filter_subset _ _),?_⟩
  intro Y sub y test
  obtain ⟨J,inc,small,inside,cost,sizes,cover⟩ := encode _ (test.tokens e.rank sub)
    (test.independent e.rank U)
  have mem : J ∈ D := record_mem J (inc.trans (test.tokens e.rank sub)) small
  let C := vertices U (decode J)
  have subC : C ⊆ tokens m X := filter_subset _ _
  have loc : LocalBound G X (project (decode J)) m (weight m C) :=
    local_bound e.rank subC cover
  have sum := bound _ _ (project_size sizes) (projection_cost e.large hr e.size cost) loc
  refine ⟨f J,mem_filter.mpr ⟨mem_image_of_mem _ mem,?_,sum⟩,test.adjust ht hL size e.rank inside⟩
  intro v k
  have low : 0 ≤ weight m C v := by unfold weight val; positivity
  have high : weight m C v ≤ 1 := (loc.range v k).elim (fun z => z.trans_le zero_le_one) And.right
  obtain ⟨a,b⟩ := adjusted_bounds (G:=G) ht hL size low
  exact ⟨low.trans a,b.trans (by linarith only [high])⟩

open Filter

theorem test_family {α : ℝ} (transfer : TransferInput L α)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (X S Y : Finset V), HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    ∃ W, Tests G X S ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ t L ξ r W := by
  have he : 0 < scaleExponent ξ r := by unfold scaleExponent; positivity
  have small : 7*scaleExponent ξ r ≤ r/10000 := by
    unfold scaleExponent
    linarith only [hr,mul_le_mul_of_nonneg_right tiny.le hr.le]
  filter_upwards [earlier_bound transfer hL hu hd tiny int ha hr cap,estimates hr cap he small]
    with t prev est
  intro V _ _ G X S Y minor size apart degree common sub card
  exact (est X size).family hr hL (card.trans_le (min_le_left _ _))
    (fun E z => prev G X S Y E z minor size apart degree common sub card)
end
end AHC.Tokens
