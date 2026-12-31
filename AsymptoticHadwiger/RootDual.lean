import AsymptoticHadwiger.RootInduction
namespace AHC.RootedBound
open Finset Path State
noncomputable section
variable {G H : SimpleGraph ℕ} {U O A S T Y : Names} {w : ℕ → ℝ}
  {t a i x : ℕ} {L : ℝ}

/-- On a finite set of vertex names a feasible dual has weighted value
at most twice the order of the largest clique minor. -/
theorem numbered_dual (d : Disjoint O A) (cl : G.IsClique ↑A)
    (h : Limited G (O ∪ A) t)
    (test : ∀ I ⊆ O ∪ A, G.IsIndepSet ↑I → ∑ v ∈ I, w v ≤ 1) :
    (∑ v ∈ O, w v) + 2 * (∑ v ∈ A, w v) ≤ 2 * t := by
  have small := h.clique subset_union_right cl
  have coeff : 0 ≤ (t:ℝ) - A.card := sub_nonneg.mpr (Nat.cast_le.mpr small)
  have m : alpha G w O ≤ 1 := by
    obtain ⟨I,sub,ind,eq⟩ := opt G w O
    exact eq.ge.trans (test I (sub.trans subset_union_left) ind)
  have root (i) (hi : i ∈ A) : alpha G w (away G i O) + w i ≤ 1 := by
    obtain ⟨I,sub,ind,eq⟩ := opt G w (away G i O)
    have inside : I ⊆ O := fun _ hv => (mem_away.mp (sub hv)).1
    have out : i ∉ I := fun z => disjoint_left.mp d (inside z) hi
    have independent : G.IsIndepSet ↑(insert i I) := by
      intro x hx y hy ne e
      rcases mem_insert.mp hx with u|u <;> rcases mem_insert.mp hy with v|v
      · exact ne (u.trans v.symm)
      · exact (mem_away.mp (sub v)).2 (u ▸ e)
      · exact (mem_away.mp (sub u)).2 (v ▸ e.symm)
      · exact ind u v ne e
    have b := test _ (insert_subset (mem_union_right _ hi)
      (inside.trans subset_union_left)) independent
    rwa [sum_insert out,eq,add_comm] at b
  have z : (∑ i ∈ A, alpha G w (away G i O)) + ∑ i ∈ A, w i ≤ (A.card:ℝ) := by
    rw [← sum_add_distrib]
    simpa using sum_le_sum root
  have c : cap G O A w t + ∑ v ∈ A, w v ≤ t := by
    unfold cap
    linarith only [z,mul_le_mul_of_nonneg_left m coeff]
  have atTwo : (∑ v ∈ O, w v) ≤ 2 * cap G O A w t := by
    have sub : Set.Ioi (2:ℝ) ⊆ {l : ℝ | (∑ v ∈ O, w v) ≤ l * cap G O A w t} :=
      fun _ hl => cap_bound d cl h hl w
    have closed : IsClosed {l : ℝ | (∑ v ∈ O, w v) ≤ l * cap G O A w t} :=
      isClosed_le continuous_const (continuous_id.mul continuous_const)
    exact closure_minimal sub closed (show (2:ℝ) ∈ closure (Set.Ioi (2:ℝ)) by
      simp [closure_Ioi])
  linarith only [c,atTwo]

end
end AHC.RootedBound
