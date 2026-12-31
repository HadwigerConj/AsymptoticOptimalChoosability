import AsymptoticHadwiger.PathBounds

namespace AHC.Path
open Finset
variable {ι : Type} {n : ℕ} {w : ℕ → ℝ} {r : ℝ} {hit : ι → ℕ → Prop}

theorem no_private_internal (h : Hyp w r hit n) {i : ℕ} (lo : 0 < i) (hi : i < n) :
    ¬ Private hit 0 (n+1) i := by
  intro p
  have e := private_even h le_rfl (by simp) (mem_Ico.mpr ⟨by omega,by omega⟩)
    h.left p rfl
  have neg := score_neg h (a := 1) (b := n) (x := i) (by omega)
    (mem_Ico.mpr ⟨lo,hi⟩) (p.restrict (by omega) (by omega)) e
  exact (score_pos h).not_ge neg.le

/-- The support of any label meeting the path consists of a single endpoint
or has distinct even first and last positions. -/
theorem first_last (h : Hyp w r hit n) (j : ι) (seen : ∃ i ≤ n, hit j i) :
    ∃ a b : ℕ, b ≤ n ∧ hit j a ∧ hit j b ∧ a%2 = 0 ∧ b%2 = 0 ∧
      (∀ i ≤ n, hit j i → a ≤ i ∧ i ≤ b) ∧
      (a < b ∨ (a = b ∧ (a = 0 ∨ a = n))) := by
  classical
  let S := (range (n+1)).filter (hit j)
  obtain ⟨i,hi,hj⟩ := seen
  have non : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩⟩
  let a := S.min' non
  let b := S.max' non
  obtain ⟨ma,ha⟩ := mem_filter.mp (show a ∈ S from min'_mem S non)
  obtain ⟨mb,hb⟩ := mem_filter.mp (show b ∈ S from max'_mem S non)
  have an := mem_range.mp ma
  have bn := mem_range.mp mb
  have bounds (x) (hx : x ≤ n) (p : hit j x) : a ≤ x ∧ x ≤ b := by
    have m : x ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩
    exact ⟨min'_le _ _ m,le_max' _ _ m⟩
  have left : Private hit 0 (a+1) a := by
    refine ⟨j,ha,fun x hx p => ?_⟩
    have := mem_Ico.mp hx
    exact le_antisymm (by omega) (bounds x (by omega) p).1
  have right : Private hit b (n+1) b := by
    refine ⟨j,hb,fun x hx p => ?_⟩
    have := mem_Ico.mp hx
    exact le_antisymm (bounds x (by omega) p).2 (by omega)
  refine ⟨a,b,by omega,ha,hb,?_,?_,bounds,?_⟩
  · exact private_even h (by omega) (by simp) (by simp) (h.left.restrict le_rfl (by omega)) left rfl
  · exact private_even h le_rfl (mem_Ico.mpr ⟨by omega,by omega⟩) (by simp [bn])
      (h.right.restrict (by omega) le_rfl) right (even_length h)
  rcases (bounds a (by omega) ha).2.eq_or_lt with e | lt
  · refine Or.inr ⟨e,?_⟩
    by_contra! bad
    apply no_private_internal h (i := a) (by omega) (by omega)
    refine ⟨j,ha,fun x hx p => ?_⟩
    have := mem_Ico.mp hx
    have := bounds x (by omega) p
    omega
  · exact .inl lt

end AHC.Path
