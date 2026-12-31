import AsymptoticHadwiger.ConnectionCases
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- Deleting a private vertex of a minimal connected set. -/
theorem Growth.minimal_side (g : Growth G T w hit r)
    (j : Joined G T) (m : Meets hit F T)
    (minimal : ∀ S ⊂ T, Joined G S → ¬Meets hit F S)
    (xt : x ∈ T) (mx : Marked hit T x) :
    Joined G (T.erase x) ∨ T = {x} := by
  rcases g.minimal_path Subset.rfl j m minimal with one|⟨f,n,l,e,len,_,ma,mb⟩
  · exact Or.inr ((singleton_subset_iff.mpr xt).antisymm
      (fun _ h => mem_singleton.mpr (card_le_one.mp one.le _ h _ xt))).symm
  obtain ⟨leaf,_,_⟩ := l.ends e len g ma mb
  by_cases h : f 0 = x
  · exact Or.inl (h ▸ leaf.left.delete j)
  by_cases k : f n = x
  · exact Or.inl (k ▸ leaf.right.delete j)
  exact (g.no_three j leaf.left.1 leaf.right.1 xt ma mb mx leaf.diff h k).elim

theorem Growth.side_weight (g : Growth G T w hit r) (j : Joined G T) (m : Meets hit F T)
    (minimal : ∀ S ⊂ T, Joined G S → ¬Meets hit F S)
    (xt : x ∈ T) (mx : Marked hit T x) :
    ∃ c, Proper G T c ∧
      w x ≤ 2 * (∑ v ∈ T.filter (fun t => c t = c x), w v) - ∑ v ∈ T, w v := by
  rcases g.minimal_path Subset.rfl j m minimal with one|⟨f,n,l,e,len,_,ma,mb⟩
  · obtain ⟨u,h⟩ := card_eq_one.mp one
    obtain rfl := mem_singleton.mp (h ▸ xt : x ∈ ({u} : Finset ℕ))
    refine ⟨fun _ => true,by simp [Proper,h],?_⟩
    simp [h]; linarith
  obtain ⟨leaf,_,_⟩ := l.ends e len g ma mb
  obtain ⟨c,col⟩ := l.colours
  rw [e] at col
  have del : Joined G (T.erase x) := (g.minimal_side j m minimal xt mx).resolve_right (by
    intro eq
    have u := leaf.left.1
    have v := leaf.right.1
    rw [eq,mem_singleton] at u v
    exact leaf.diff (u.trans v.symm))
  obtain ⟨z,zt,ne,mz⟩ : ∃ z ∈ T, z ≠ x ∧ Marked hit T z := by
    by_cases h : f 0 = x
    · exact ⟨_,leaf.right.1,fun k => leaf.diff (h.trans k.symm),mb⟩
    exact ⟨_,leaf.left.1,h,ma⟩
  have eq := g.same Subset.rfl j col zt xt mz mx
  let O := T.filter (fun t => ¬c t = c x)
  have ind : G.IsIndepSet ↑O := col.side (fun k => ¬ k = c x)
    (by intro i j; cases i <;> cases j <;> cases c x <;> simp)
  have sub : O ⊆ T.erase x := by
    intro u h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨fun e => b (congrArg c e),a⟩
  have a := g.half (erase_subset _ _) del mz (mem_erase.mpr ⟨ne,zt⟩)
    sub ind (fun t => (mem_filter.mp t).2 eq)
  unfold O at a
  exact ⟨c,col,by linarith only [a,add_sum_erase T w xt,
    sum_filter_add_sum_filter_not T (fun t => c t = c x) w]⟩

end
end AHC.Path
