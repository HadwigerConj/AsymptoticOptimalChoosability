import AsymptoticHadwiger.RootContraction
namespace AHC.RootedBound
open Finset Path State
noncomputable section
variable {G H : SimpleGraph ℕ} {U O A S T Y : Names} {w : ℕ → ℝ}
  {t a i x : ℕ} {L : ℝ}

local notation "G₁" => shrink G a (insert a T)
local notation "O₁" => O \ T
local notation "A₁" => insert a A

theorem Step.delta (s : Step G O A w L T Y a) (d : Disjoint O A)
    (cl : G.IsClique ↑A) (h : Limited G (O ∪ A) t) :
    cap G₁ O₁ A₁ w t + (∑ v ∈ Y, w v) ≤ cap G O A w t := by
  let K := A.erase a
  have eq : insert a K = A₁ := by
    ext v
    by_cases e : v = a <;> simp [K,e]
  have small : (K.card : ℝ) + 1 ≤ t := by
    have z := (s.limited d h).clique subset_union_right (s.clique cl)
    rw [← eq,card_insert_of_notMem (show a ∉ K from notMem_erase _ _)] at z
    exact_mod_cast z
  have adj (x y) (e : G.Adj x y) : (G₁).Adj x y := shrink_edge (mem_insert_self _ _) e
  have base : alpha G₁ w O₁ ≤ alpha G w O := alpha_mono sdiff_subset adj
  have sum : (∑ i ∈ K, alpha G₁ w (away G₁ i O₁)) ≤ ∑ i ∈ K, alpha G w (away G i O) := by
    refine sum_le_sum fun i _ => alpha_mono ?_ adj
    intro x hx
    obtain ⟨o,miss⟩ := mem_away.mp hx
    exact mem_away.mpr ⟨(mem_sdiff.mp o).1,fun e => miss (adj _ _ e)⟩
  have cmp : cap G₁ O₁ K w t - alpha G₁ w O₁ ≤ cap G O K w t - alpha G w O := by
    unfold cap
    linarith only [mul_le_mul_of_nonneg_left base (show 0 ≤ (t:ℝ) - K.card - 1 by linarith),sum]
  have n : a ∉ K := notMem_erase _ _
  have diff := s.away_bound d
  rw [← eq,cap_insert n]
  by_cases m : a ∈ A
  · have old : cap G O A w t = cap G O K w t + alpha G w (away G a O) - alpha G w O := by
      simpa only [eq,insert_eq_of_mem m] using (cap_insert (G := G) (O := O) (w := w) (t := t) n)
    rw [if_pos m] at diff
    linarith only [old,diff,cmp]
  · have old : K = A := erase_eq_of_notMem m
    rw [if_neg m] at diff
    rw [old] at cmp ⊢
    linarith only [diff,cmp]

theorem cap_bound (d : Disjoint O A) (cl : G.IsClique ↑A)
    (h : Limited G (O ∪ A) t) (hl : 2 < L) (w : ℕ → ℝ) :
    ∑ v ∈ O, w v ≤ L * cap G O A w t := by
  classical
  have pn : 0 ≤ L := by linarith
  induction O using Finset.strongInductionOn generalizing G A with
  | _ O ih =>
    have small := h.clique subset_union_right cl
    by_cases ne : O.Nonempty
    swap
    · have nonneg (S : Names) : 0 ≤ alpha G w S := by
        simpa using alpha_ge (G := G) (w := w) (empty_subset S)
          (by simp [SimpleGraph.IsIndepSet])
      rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      exact mul_nonneg pn (add_nonneg
        (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr small)) (nonneg _))
        (sum_nonneg fun _ _ => nonneg _))
    have recOrd (S : Names) (s : S ⊂ O) : ∑ v ∈ S, w v ≤ L * cap G S A w t :=
      ih S s (d.mono_left s.1) cl (h.mono (union_subset_union s.1 Subset.rfl))
    by_cases pos : ∀ v ∈ O, 0 < w v
    swap
    · push Not at pos
      obtain ⟨x,hx,non⟩ := pos
      have bd := (recOrd _ (erase_ssubset hx)).trans
        (mul_le_mul_of_nonneg_left (cap_mono small (erase_subset x O) (fun _ _ e => e)) pn)
      linarith only [sum_erase_add O w hx,bd,non]
    by_cases j : Joined G O
    swap
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨C,c,jc,xc⟩ := component G hx
      have smallC : C ⊂ O := ⟨c.1,fun rev => j (Subset.antisymm c.1 rev ▸ jc)⟩
      have rest : O \ C ⊂ O := ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub hx)).2 xc⟩
      have bd := add_le_add (recOrd _ rest) (recOrd _ smallC)
      rw [sum_sdiff c.1,← mul_add,add_comm (cap G _ _ _ _)] at bd
      exact bd.trans (mul_le_mul_of_nonneg_left (cap_split small c) pn)
    let B := A.filter fun i => ∃ v ∈ O, G.Adj v i
    have sub : B ⊆ A := filter_subset _ _
    have eq : cap G O B w t = cap G O A w t :=
      cap_unused sub fun _ l e => mem_filter.mpr ⟨l,e⟩
    have db := d.mono_right sub
    have cb : G.IsClique ↑B := fun _ i _ k => cl (sub i) (sub k)
    have hb := h.mono (union_subset_union (Subset.rfl : O ⊆ O) sub)
    obtain ⟨T,Y,a,s⟩ := step_exists j db cb (fun _ i => (mem_filter.mp i).2) pos hl
    have strict : O \ T ⊂ O := by
      obtain ⟨x,hx⟩ := s.ne
      exact ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (s.sub (s.inside hx)))).2 (s.inside hx)⟩
    have recStep := ih _ strict (s.disj db) (s.clique cb) (s.limited db hb)
    have bd := mul_le_mul_of_nonneg_left (s.delta db cb hb) pn
    rw [← eq,← sum_sdiff s.sub (f := w)]
    linarith only [recStep,s.weight,bd]

end
end AHC.RootedBound
