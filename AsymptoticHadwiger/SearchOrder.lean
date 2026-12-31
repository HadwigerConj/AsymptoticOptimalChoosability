import AsymptoticHadwiger.SearchRates
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

variable {r η : ℝ} {A : Finset (Roots S t)}

/-- Real roots different from and nonadjacent to an earlier root. -/
def blocked (G : SimpleGraph V) (S : Finset V) (t : ℕ) (u : V) : Finset (Roots S t) :=
  (univ.filter fun v : ↥S => v.val ≠ u ∧ ¬G.Adj u v.val).image Sum.inl

theorem blocked_size (sub : S ⊆ X) (u : V) :
    (blocked G S t u).card ≤ (X.filter fun v => v ≠ u ∧ ¬G.Adj u v).card := by
  apply card_image_le.trans
  apply card_le_card_of_injOn Subtype.val
  · intro v m
    exact mem_filter.mpr ⟨sub v.property,(mem_filter.mp m).2⟩
  exact fun _ _ _ _ e => Subtype.ext e

theorem real_allowed {J : Finset V} (A : Finset (Roots S t))
    (old : ∀ v : ↥S, v.val ∈ J → Sum.inl v ∉ A)
    {v : ↥S} (m : Sum.inl v ∈ A)
    (good : Sum.inl v ∉ J.biUnion (blocked G S t)) :
    ∀ u ∈ J, G.Adj u v.val := by
  intro u h
  by_contra no
  have ne : v.val ≠ u := fun e => old v (e.symm ▸ h) m
  exact good (mem_biUnion.mpr ⟨u,h,mem_image.mpr
    ⟨v,mem_filter.mpr ⟨mem_univ _,ne,no⟩,rfl⟩⟩)

/-- At the scales of Lemma 23, one already exposed root for each
listed group is enough for the selection rule. -/
theorem search_order (he : η < 1) (hr : 0 < r)
    (hd : 0 < ξ) (hs : ξ ≤ 1) (hL : 2 ≤ L) (hu : L ≤ 11/5) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
      {X S Y : Finset V} {m : ℕ} {z : V → ℝ},
    LocalBound G X E m z → (X.card:ℝ) ≤ (t:ℝ)^(1+η) → S.card ≤ t → S ⊆ Y →
    (∀ u ∈ Y, ((Y.filter fun v => v ≠ u ∧ ¬G.Adj u v).card:ℝ) ≤ (t:ℝ)^(1-r/5)) →
    ∀ {σ : Type} (q : Search σ (Roots S t)) {s : σ}, q.valid univ s →
    (∀ A u, q.valid A u → ξ*t ≤ (A.card:ℝ) →
      q.target A u = 0 ∨ ∃ (I J : Finset V) (b : ℝ),
        I ⊆ positive X z ∧ Legal G E I ∧ b - ξ ≤ ∑ v ∈ I, adjusted G S L t z v ∧
        q.target A u = L*(b-1) ∧ J ⊆ S ∧ (J.card:ℝ) ≤ (t:ℝ)^(r/10) ∧
        (∀ v : ↥S, v.val ∈ J → Sum.inl v ∉ A) ∧
        ∀ v : ↥S, Sum.inl v ∈ A → (∀ x ∈ J, G.Adj x v.val) →
          2*ξ ≤ rootWeight G S t (adjusted G S L t z) I (Sum.inl v) →
          rootWeight G S t (adjusted G S L t z) I (Sum.inl v) ≤ q.reward A u (Sum.inl v)) →
    ∃ u, q.valid ∅ u ∧ q.gain s - 10*ξ*t ≤ q.gain u := by
  filter_upwards [root_rates he hr hd] with t rates
  intro V G E X S Y m z loc sz size sub deg σ q s init step
  obtain ⟨ht,e,b⟩ := rates
  refine selected_weight loc ht hd hs hL hu size ((mul_le_mul_of_nonneg_left sz (by norm_num : (0:ℝ) ≤ 1024)).trans e) q init ?_
  intro A u valid large
  rcases step A u valid large with done|⟨I,J,c,inX,ok,score,target,inside,num,old,take⟩
  · exact .inl done
  refine .inr ⟨I,J.biUnion (blocked G S t),c,inX,ok,score,target,
    rejected A J (blocked G S t) hd large b num ?_,?_⟩
  · intro x m
    exact (Nat.cast_le.mpr (blocked_size (G:=G) (t:=t) sub x)).trans (deg x (sub (inside m)))
  intro j m good amt
  cases j with
  | inl v => exact take v m (real_allowed A old m good) amt
  | inr i =>
    change 2*ξ ≤ 0 at amt
    linarith only [amt,hd]
end
end AHC.Earlier
