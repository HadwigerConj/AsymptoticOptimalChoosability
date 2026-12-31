import AsymptoticHadwiger.Separation

/-! Exact finite and uniform dual formulations of the paper's weighted estimate. -/
namespace AHC
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {R : Finset V → Prop} {B : ℝ}

open Filter
variable {G : SimpleGraph V} {A : Finset V} {E : Multiset (Finset V)} {L α : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem legal_down (I : Finset V) (hi : Legal G E I) (J : Finset V) (sub : J ⊆ I) :
    Legal G E J :=
  ⟨fun _ hx _ hy => hi.1 (sub hx) (sub hy),fun K hk h => hi.2 K hk (h.trans sub)⟩

omit [Fintype V] [DecidableEq V] in
theorem legal_empty (G : SimpleGraph V) (sizes : ∀ I ∈ E, 2 ≤ I.card) :
    Legal G E ∅ := by
  refine ⟨by simp [SimpleGraph.IsIndepSet], fun J hj sub => ?_⟩
  have := (sizes J hj).trans (card_le_card sub)
  simp at this

theorem cover_of_dual (sizes : ∀ I ∈ E, 2 ≤ I.card) (pos : 0 < L) (hB : 0 < B)
    (h : ∀ w, Dual G E w → objective A L w ≤ L * B) :
    ∃ μ, Cover G A E L μ ∧ (∑ I, μ I) = B ∧ ∀ v, marginal μ v = demand A L v := by
  have nn (v) : 0 ≤ demand A L v := by unfold demand; split <;> positivity
  have t : demand A L ∈ attainable (Legal G E) B := by
    apply exact_mass hB nn (legal_empty G sizes) legal_down
    intro w hw b
    apply le_of_mul_le_mul_left _ pos
    rw [demand_sum A pos w]
    exact h w ⟨hw,b⟩
  obtain ⟨μ,m,r,total,q⟩ := t
  exact ⟨μ,⟨m,r,fun v => (q v).ge⟩,total,q⟩

theorem cover_iff_dual (sizes : ∀ I ∈ E, 2 ≤ I.card) (pos : 0 < L) (hB : 0 < B) :
    (∃ μ, Cover G A E L μ ∧ (∑ I, μ I) ≤ B) ↔
      ∀ w, Dual G E w → objective A L w ≤ L * B := by
  constructor
  · rintro ⟨μ,c,b⟩ w hw
    exact (c.dual_bound pos hw).trans (mul_le_mul_of_nonneg_left b pos.le)
  · intro h
    obtain ⟨μ,c,b,_⟩ := cover_of_dual sizes pos hB h
    exact ⟨μ,c,b.le⟩

theorem UniformDual.cover (h : UniformDual L α) (pos : 0 < L) : UniformCover L α := by
  intro ε he
  filter_upwards [h (L*ε) (by positivity),eventually_gt_atTop (0:ℕ)] with t ht tp
  intro W _ _ H C D i
  apply (cover_iff_dual (fun J hj => (i.sizes J hj).1) pos (by positivity)).mpr
  intro w d
  exact (ht W H C D i w d).trans (by apply le_of_eq; ring)

theorem weighted_iff_dual :
    Goals.weighted ↔ ∀ δ : ℝ, 0 < δ → δ ≤ 0.01 → UniformDual (2+δ) (δ^2/100) := by
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact fun δ hd hu => (h δ hd hu).cover (by positivity)

/-- The local hypothesis of Theorem 4 supplies exact demands. Each root has
mass one, each other vertex has mass one half. -/
theorem transfer_exact {t : ℕ} {b : ℝ} (hb : 0 < b) (i : Input t α G A E)
    (h : ∀ w, Dual G E w → objective A 2 w ≤ b) :
    ∃ μ, Cover G A E 2 μ ∧ (∑ I, μ I) = b/2 ∧ ∀ v, marginal μ v = demand A 2 v := by
  apply cover_of_dual (fun J hj => (i.sizes J hj).1) (by norm_num) (by positivity)
  intro w hw
  linarith [h w hw]

end
end AHC
