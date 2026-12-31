import AsymptoticHadwiger.EarlierRelabelling
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X S Y I : Finset V} {E : Multiset (Finset V)}
  {t m : ℕ} {L ξ r : ℝ} {z : V → ℝ} (e : V ↪ ℕ)


def original (X : Finset V) (J : Finset ℕ) := X.filter fun v => e v ∈ J

theorem image_original {J : Finset ℕ} (sub : J ⊆ X.image e) :
    (original e X J).image e = J := by
  ext v
  constructor
  · intro h
    obtain ⟨x,b,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp b).2
  intro h
  obtain ⟨x,b,rfl⟩ := mem_image.mp (sub h)
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨b,h⟩,rfl⟩

theorem original_card {J : Finset ℕ} (sub : J ⊆ X.image e) :
    (original e X J).card = J.card := by
  rw [← card_image_of_injective _ e.injective,image_original e sub]

theorem named_common {K : ℕ} (h : Common G Y X K ξ t) :
    Common (G.map e) (Y.image e) (X.image e) K ξ t := by
  intro ι D P ne sub used small apart
  let Q := fun i => original e Y (P i)
  have nonempty (i) (k : i ∈ D) : (Q i).Nonempty := by
    rw [← card_pos,show (Q i).card = _ from original_card e (sub i k)]
    exact card_pos.mpr (used i k)
  have ds (i) (k : i ∈ D) (j) (m : j ∈ D) (n : i ≠ j) : Disjoint (Q i) (Q j) :=
    disjoint_left.mpr fun _ l b =>
      disjoint_left.mp (apart i k j m n) (mem_filter.mp l).2 (mem_filter.mp b).2
  obtain ⟨B,b,c,f,inj,ok⟩ := h ι D Q ne (fun _ _ => filter_subset _ _) nonempty
    (fun i k => (original_card e (sub i k)).trans_le (small i k)) ds
  refine ⟨B,b,c,e ∘ f,e.injective.comp_injOn inj,?_⟩
  intro i m
  obtain ⟨out,adj⟩ := ok i m
  have inside := sub i (mem_sdiff.mp m).1
  constructor
  · simpa [Function.comp_apply,e.injective.eq_iff] using out
  intro v l
  obtain ⟨x,k,rfl⟩ := mem_image.mp (inside l)
  exact SimpleGraph.map_adj_apply.mpr (adj _ (mem_filter.mpr ⟨k,l⟩))

theorem named_bound {z' : ℕ → ℝ} (h : LocalBound G X E m z) (eq : ∀ v, z' (e v) = z v) :
    LocalBound (G.map e) (X.image e) (E.map (fun J => J.image e)) m z' := by
  refine ⟨h.pos,?_,?_⟩
  · intro v k
    obtain ⟨x,l,rfl⟩ := mem_image.mp k
    rw [eq]
    exact h.range x l
  intro J sub leg len
  have old : Legal G E (original e X J) := by
    constructor
    · intro v b x a n edge
      exact leg.1 (mem_filter.mp b).2 (mem_filter.mp a).2 (e.injective.ne n)
        (SimpleGraph.map_adj_apply.mpr edge)
    intro I k l
    apply leg.2 _ (Multiset.mem_map_of_mem _ k)
    intro v m
    obtain ⟨x,b,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp (l b)).2
  have test := h.test _ (filter_subset _ _) old ((original_card e sub).trans_le len)
  rw [← image_original e sub,sum_image e.injective.injOn]
  simpa only [eq,original] using test

theorem named_score {z' : ℕ → ℝ} (eq : ∀ v, z' (e v) = z v) (G : SimpleGraph V)
    (X S : Finset V) (L : ℝ) (t : ℕ) :
    ∑ v ∈ X.image e, adjusted (G.map e) (S.image e) L t z' v = ∑ x ∈ X, adjusted G S L t z x := by
  rw [sum_image e.injective.injOn]
  refine sum_congr rfl ?_
  intro x _
  have adj : earlier (G.map e) (S.image e) (e x) = (earlier G S x).image e := by
    ext v
    simp only [earlier,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨u,m,rfl⟩,k⟩
      exact ⟨u,⟨m,SimpleGraph.map_adj_apply.mp k⟩,rfl⟩
    rintro ⟨u,⟨m,k⟩,rfl⟩
    exact ⟨⟨u,m,rfl⟩,SimpleGraph.map_adj_apply.mpr k⟩
  rw [adjusted,adjusted,eq,allowance,allowance,adj,card_image_of_injective _ e.injective]
end
end AHC.Earlier
