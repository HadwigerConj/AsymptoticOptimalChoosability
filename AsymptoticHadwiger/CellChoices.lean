import AsymptoticHadwiger.CellIncidence

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {f : V → Finset V} {q : ℝ}

/-- After i choices either q labels have been reached or at least
a new labels per choice have been reached, on average. -/
theorem choices (nd : 0 ≤ D) (d : ∀ i, ((owners C f i).card:ℝ) ≤ D)
    (total : a*C.card + D*(q+E.card) < ∑ v ∈ C, ((f v).card:ℝ)) (i : ℕ) :
    ∃ T ⊆ C, T.card ≤ i ∧ ∃ M : Finset V, (q ≤ M.card ∨ a*i ≤ M.card) ∧
      ∀ w ∈ M, w ∉ E ∧ ∃ v ∈ T, w ∈ f v := by
  induction i with
  | zero => exact ⟨∅,empty_subset _,le_rfl,∅,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨T,u,h,M,l,r⟩ := ih
    by_cases b : q ≤ M.card
    · exact ⟨T,u,h.trans (Nat.le_succ _),M,Or.inl b,r⟩
    obtain ⟨v,m,g⟩ := fresh nd d total (not_le.mp b)
    let N := f v \ (M ∪ E)
    have dis : Disjoint M N := disjoint_left.mpr fun w a c =>
      (mem_sdiff.mp c).2 (mem_union_left _ a)
    refine ⟨insert v T,insert_subset m u,(card_insert_le _ _).trans (Nat.succ_le_succ h),
      M ∪ N,Or.inr ?_,?_⟩
    · rw [card_union_of_disjoint dis]
      push_cast
      rw [mul_add,mul_one]
      exact add_le_add (l.resolve_left b) g
    intro w z
    rcases mem_union.mp z with c|c
    · obtain ⟨e,x,a,y⟩ := r w c
      exact ⟨e,x,mem_insert_of_mem a,y⟩
    obtain ⟨y,e⟩ := mem_sdiff.mp c
    exact ⟨fun a => e (mem_union_right _ a),v,mem_insert_self _ _,y⟩

theorem reach_labels (diam : Diameter G C k) (nd : 0 ≤ D)
    (d : ∀ i, ((owners C f i).card:ℝ) ≤ D)
    (total : a*C.card + D*(q+E.card) < ∑ v ∈ C, ((f v).card:ℝ))
    (pos : 0 < q) (rate : q ≤ a*s) :
    ∃ S ⊆ C, (G.induce (↑S : Set V)).Connected ∧ S.card ≤ s*(k+1) ∧
      ∃ M : Finset V, q ≤ M.card ∧ ∀ w ∈ M, w ∉ E ∧ ∃ v ∈ S, w ∈ f v := by
  obtain ⟨T,u,h,M,l,r⟩ := choices nd d total s
  have big : q ≤ M.card := l.elim id (rate.trans ·)
  have m : M.Nonempty := card_pos.mp (by exact_mod_cast pos.trans_le big)
  obtain ⟨w,z⟩ := m
  obtain ⟨v,b,_⟩ := (r w z).2
  obtain ⟨S,c,sub,size,g⟩ := diam.connect ⟨v,b⟩ u
  refine ⟨S,c,g,size.trans (Nat.mul_le_mul_right _ h),M,big,?_⟩
  intro i mi
  obtain ⟨e,y,a,t⟩ := r i mi
  exact ⟨e,y,sub a,t⟩

end
end AHC.Cells
