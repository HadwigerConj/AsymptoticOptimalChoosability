import AsymptoticHadwiger.Ramsey

/-! Finite probability spaces on independent sets. We construct the required
marginals by subtracting the smallest target probability in each independent block. -/

namespace AHC
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {m : ℕ} {S T : Finset V} {p : V → ℝ} {b d : ℝ}

def marginal (μ : Finset V → ℝ) (v : V) : ℝ :=
  ∑ I, if v ∈ I then μ I else 0

structure Supported (G : SimpleGraph V) (m : ℕ) (S : Finset V) (μ : Finset V → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ μ I
  valid : ∀ I, μ I ≠ 0 → I ⊆ S ∧ G.IsIndepSet ↑I ∧ I.card ≤ m

def Realises (G : SimpleGraph V) (m : ℕ) (S : Finset V) (p : V → ℝ) (b : ℝ) : Prop :=
  ∃ μ, Supported G m S μ ∧ (∑ I, μ I) ≤ b ∧ ∀ v ∈ S, marginal μ v = p v

def Distribution (G : SimpleGraph V) (m : ℕ) (S : Finset V) (p : V → ℝ) : Prop :=
  ∃ μ, Supported G m S μ ∧ (∑ I, μ I) = 1 ∧
    ∀ v, marginal μ v = if v ∈ S then p v else 0

theorem Supported.outside {μ : Finset V → ℝ} (h : Supported G m S μ)
    {v} (hv : v ∉ S) : marginal μ v = 0 := by
  apply sum_eq_zero
  intro I _
  split_ifs with hi
  · exact by_contra fun ne => hv ((h.valid I ne).1 hi)
  · rfl

theorem marginal_add (μ ν : Finset V → ℝ) (v : V) :
    marginal (μ + ν) v = marginal μ v + marginal ν v := by
  simp [marginal, ← sum_add_distrib, ite_add_ite]

omit [Fintype V] [DecidableEq V] in
theorem Supported.add {μ ν : Finset V → ℝ} {U : Finset V} (a : Supported G m S μ)
    (b' : Supported G m T ν) (hs : S ⊆ U) (ht : T ⊆ U) : Supported G m U (μ + ν) := by
  refine ⟨fun I => add_nonneg (a.nonneg I) (b'.nonneg I), fun I h => ?_⟩
  by_cases e : μ I = 0
  · obtain ⟨sub,x⟩ := b'.valid I (by simpa [e] using h)
    exact ⟨sub.trans ht,x⟩
  · obtain ⟨sub,x⟩ := a.valid I e
    exact ⟨sub.trans hs,x⟩

def atom (S : Finset V) (b : ℝ) (I : Finset V) := if I = S then b else 0

@[simp] theorem atom_total : ∑ I, atom S b I = b := by simp [atom]

@[simp] theorem atom_marginal (v : V) :
    marginal (atom S b) v = if v ∈ S then b else 0 := by
  unfold marginal
  rw [sum_eq_single S]
  · simp [atom]
  · intro I _ ne; simp [atom, ne]
  · simp

omit [Fintype V] in
theorem atom_valid (h : G.IsIndepSet ↑S) (hm : S.card ≤ m) (hb : 0 ≤ b) :
    Supported G m S (atom S b) := by
  constructor
  · intro I; unfold atom; split <;> simp [hb]
  · intro I ne
    have eq : I = S := by_contra fun e => ne (by simp [atom, e])
    subst I
    exact ⟨Subset.rfl,h,hm⟩

theorem Realises.probability (r : Realises G m S p b) (hb : b ≤ 1) :
    Distribution G m S p := by
  obtain ⟨μ,h,c,e⟩ := r
  have a := atom_valid (G := G) (S := ∅) (m := m) (by simp [SimpleGraph.IsIndepSet])
    (by simp) (sub_nonneg.mpr (c.trans hb))
  refine ⟨_, h.add a Subset.rfl (empty_subset S), ?_, fun v => ?_⟩
  · simp [sum_add_distrib]
  · rw [marginal_add, atom_marginal]
    by_cases hv : v ∈ S
    · simp [hv,e v hv]
    · simp [hv,h.outside hv]

theorem Realises.weaken (r : Realises G m S p b) (h : b ≤ d) : Realises G m S p d := by
  obtain ⟨μ,a,c,e⟩ := r
  exact ⟨μ,a,c.trans h,e⟩

theorem Realises.join (sub : T ⊆ S) (a : Realises G m T p b)
    (z : Realises G m (S \ T) p d) : Realises G m S p (b+d) := by
  obtain ⟨μ,h,c,e⟩ := a
  obtain ⟨ν,j,k,f⟩ := z
  refine ⟨_, h.add j sub sdiff_subset, ?_, fun v hv => ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib]
    exact add_le_add c k
  rw [marginal_add]
  by_cases ht : v ∈ T
  · rw [e v ht, j.outside (by simp [ht]), add_zero]
  · rw [h.outside ht, zero_add, f v (mem_sdiff.mpr ⟨hv,ht⟩)]

theorem block (ind : G.IsIndepSet ↑S) (size : S.card ≤ m)
    (hb : 0 ≤ b) (hp : ∀ v ∈ S, 0 ≤ p v ∧ p v ≤ b) : Realises G m S p b := by
  induction S using Finset.strongInductionOn generalizing p b with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨x,hx,lo⟩ := exists_min_image S p he
      have sub := erase_subset x S
      obtain ⟨μ,h,c,e⟩ := ih (S.erase x) (erase_ssubset hx)
        (p := fun y => p y - p x) (fun _ hx _ hy => ind (sub hx) (sub hy))
        ((card_le_card sub).trans size) (sub_nonneg.mpr (hp x hx).2)
        (fun y hy => ⟨sub_nonneg.mpr (lo y (sub hy)), sub_le_sub (hp y (sub hy)).2 le_rfl⟩)
      refine ⟨_, h.add (atom_valid ind size (hp x hx).1) sub Subset.rfl, ?_, fun v hv => ?_⟩
      · simp only [Pi.add_apply, sum_add_distrib, atom_total]; linarith
      rw [marginal_add, atom_marginal, if_pos hv]
      by_cases eq : v = x
      · subst v; rw [h.outside (notMem_erase _ _), zero_add]
      · rw [e v (mem_erase.mpr ⟨eq,hv⟩), sub_add_cancel]
    · exact ⟨_,atom_valid ind size le_rfl, by simpa using hb, fun v hv => (he ⟨v,hv⟩).elim⟩

end
end AHC
