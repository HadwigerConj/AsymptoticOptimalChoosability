import AsymptoticHadwiger.EarlierNamedWeights
import AsymptoticHadwiger.EarlierNamedCost
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical

/-- Lemma 23. Y is the earlier set S in the paper and S is its chosen
subset S'. The estimate also holds without the upper bound on |Y|,
or the requirement that each initial exclusion lie inside X. -/
theorem earlier_bound {α L ξ r : ℝ} (transfer : TransferInput L α)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      (X S Y : Finset V) (E : Multiset (Finset V)) (z : V → ℝ),
    HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    (∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊) →
    earlierCost t r E ≤ 2*t →
    LocalBound G X E ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ z →
    ∑ v ∈ X, adjusted G S L t z v ≤ (L+20*ξ)*t := by
  filter_upwards [earlier_named transfer hL hu hd tiny int ha hr cap,
    Filter.eventually_ge_atTop 1] with t applyBound ht
  intro V _ G X S Y E z minor size apart degree common sub card sizes cost loc
  let e : V ↪ ℕ := ⟨fun x => (Fintype.equivFin V x).val,
    fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)⟩
  let w := Function.extend e z (fun _ => 0)
  have eq : ∀ v, w (e v) = z v := e.injective.extend_apply _ _
  have dis : Disjoint (Y.image e) (X.image e) := by
    refine disjoint_left.mpr ?_
    intro v b k
    obtain ⟨x,m,rfl⟩ := mem_image.mp b
    obtain ⟨y,l,s⟩ := mem_image.mp k
    exact disjoint_left.mp apart m (e.injective s ▸ l)
  rw [← named_score e eq]
  exact applyBound _ _ _ _ _ _ (named_minor e ht minor)
    (by rwa [card_image_of_injective _ e.injective]) dis (named_sparse e degree)
    (named_common e common) (image_subset_image sub)
    (by simpa only [card_image_of_injective _ e.injective] using card)
    (named_lengths e sizes)
    ((named_cost e t (fun _ m => (sizes _ m).1) r).trans_le cost)
    (named_bound e loc eq)
end
end AHC.Earlier
