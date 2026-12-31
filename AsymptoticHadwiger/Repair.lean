import AsymptoticHadwiger.RepairEstimate

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U : Finset ℕ} {a : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r g e : ℝ} {F : Set ι}

/-- Lemma 12. The labels may be indexed by an arbitrary set F. Here e is
the paper's ℓ and g is the real threshold denoted by G in the paper. -/
theorem Growth.repair (h : Growth G U w hit r) (out : a ∉ U)
    (he : 0 ≤ e) (gap : 2*e < g)
    (large : ∀ T ⊆ U, Meets hit F T → Joined G (insert a T) →
      g < (∑ i ∈ T, w i) - (1+r)*alpha G w (away G a T) ∧
      ∀ Y ⊆ T, G.IsIndepSet ↑Y → ¬ Meets hit F Y →
      (1+r)*(∑ i ∈ Y, w i) - (∑ i ∈ T, w i) < e)
    (small : ∀ Z ⊆ U, (∀ i ∈ Z, G.Adj a i) → G.IsIndepSet ↑Z → Z.Nonempty →
      Z.card ≤ ⌈1+1/(r-1)⌉₊ → ¬ Meets hit F Z → r*(∑ i ∈ Z, w i) < e)
    (feasible : ∃ K ⊆ U, Meets hit F K ∧ Joined G (insert a K)) :
    ∃ x ∈ U, G.Adj a x ∧ ∀ i ∈ F, hit i x := by
  classical
  let C := U.powerset.filter fun T => Meets hit F T ∧ Joined G (insert a T)
  have mem (T) : T ∈ C ↔ T ⊆ U ∧ Meets hit F T ∧ Joined G (insert a T) := by simp [C]
  obtain ⟨K,k⟩ := feasible
  obtain ⟨T,ht,lo⟩ := exists_min_image C Finset.card ⟨K,(mem _).mpr k⟩
  obtain ⟨sub,m,j⟩ := (mem _).mp ht
  have minimal (Y) (lt : Y ⊂ T) (p : Joined G (insert a Y)) : ¬Meets hit F Y :=
    fun good => (card_lt_card lt).not_ge (lo _ ((mem _).mpr ⟨lt.1.trans sub,good,p⟩))
  obtain ⟨d,b⟩ := large T sub m j
  obtain ⟨Z,zt,iz,az,heavy,size⟩ := repair_estimate h out sub j m minimal he gap d b
  have nz : Z.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at heavy
    linarith
  obtain ⟨x,hx⟩ := nz
  have light (Y) (s : Y ⊆ Z) (miss : ¬Meets hit F Y) : (∑ i ∈ Y, w i) ≤ e := by
    by_cases ne : Y.Nonempty
    · have su := s.trans (zt.trans sub)
      have k := small _ su (fun i hi => az _ (s hi))
        (fun _ u _ v => iz (s u) (s v)) ne ((card_le_card s).trans size) miss
      have nn : 0 ≤ ∑ i ∈ Y, w i := sum_nonneg fun i hi => (h.positive i (su hi)).le
      linarith [mul_le_mul_of_nonneg_right h.factor.le nn]
    · simpa [not_nonempty_iff_eq_empty.mp ne] using he
  have rest : Z.erase x ⊂ T :=
    ⟨(erase_subset _ _).trans zt,fun s => notMem_erase _ _ (s (zt hx))⟩
  have less := light _ (erase_subset x Z)
    (minimal _ rest (joined_star _ _ fun i hi => az _ (mem_erase.mp hi).2))
  refine ⟨x,sub (zt hx),az x hx,?_⟩
  intro i hi
  by_contra miss
  have one := light _ (singleton_subset_iff.mpr hx) (by
    intro sees
    obtain ⟨v,hv,t⟩ := sees i hi
    exact miss (mem_singleton.mp hv ▸ t))
  rw [sum_singleton] at one
  rw [sum_erase_eq_sub hx] at less
  linarith

end AHC.Path
