import AsymptoticHadwiger.CellMarks

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable {d : Sizes} {P M : V → Finset V} {q : ℝ}

variable [DecidableEq V]

theorem Marked.first (h : Marked G H A P M d) (g : Setting G H d)
    (l : A.card ≤ d.L) (c : Core G H E d C) :
    ∃ S ⊆ C, (G.induce (↑S : Set V)).Connected ∧ S.card ≤ d.size ∧
      ∃ T : Finset V, T.card = d.b ∧ T ⊆ H ∧
        ∀ w ∈ T, w ∉ full d H A M ∧ ∃ v ∈ S, G.Adj v w := by
  let f (v : V) := H.filter (G.Adj v)
  have b := g.bounds
  have ub (i : V) : ((owners C f i).card:ℝ) ≤ d.D := by
    by_cases m : i ∈ H
    · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (g.degree i m)
      intro v a
      obtain ⟨z,y⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨c.sub z,(mem_filter.mp y).2.symm⟩
    have z : owners C f i = ∅ := eq_empty_of_forall_notMem fun _ t =>
      m (mem_filter.mp (mem_filter.mp t).2).1
    rw [z,card_empty,Nat.cast_zero]
    exact b.bound.le
  have budget : d.D*((d.b:ℝ)+(full d H A M).card) < d.p/2*C.card := by
    have size : (H.card:ℝ) ≤ 2*C.card := by exact_mod_cast c.large
    have u := h.saturated l b.slots
    have lt := (mul_le_mul_of_nonneg_left (add_le_add le_rfl u) b.bound.le).trans_lt b.fresh
    linarith only [lt,mul_le_mul_of_nonneg_left size b.expand.le]
  have total : d.p/2*C.card + d.D*((d.b:ℝ)+(full d H A M).card) <
      ∑ v ∈ C, ((f v).card:ℝ) := by
    have z : d.p*C.card ≤ ∑ v ∈ C, ((f v).card:ℝ) := by
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun v a => g.expands.degree b.big (c.sub a)
    linarith only [z,budget]
  obtain ⟨S,a,con,n,T,t,u⟩ := reach_labels c.diam b.bound.le ub total
    (by exact_mod_cast b.mark : 0 < (d.b:ℝ)) b.enough
  obtain ⟨B,sub,eq⟩ := exists_subset_card_eq (by exact_mod_cast t : d.b ≤ T.card)
  refine ⟨S,a,con,n,B,eq,?_,?_⟩
  · intro w m
    obtain ⟨_,_,y⟩ := (u w (sub m)).2
    exact (mem_filter.mp y).1
  intro w m
  obtain ⟨z,v,x,y⟩ := u w (sub m)
  exact ⟨z,v,x,(mem_filter.mp y).2⟩

theorem Marked.second (h : Marked G H A P M d) (g : Setting G H d)
    (l : A.card = d.L) (c : Core G H E d C) :
    ∃ S ⊆ C, (G.induce (↑S : Set V)).Connected ∧ S.card ≤ d.size ∧
      ∃ T ⊆ A, d.q ≤ T.card ∧ ∀ i ∈ T, ∃ v ∈ S, ∃ w ∈ P i, G.Adj v w := by
  let f := owners A M
  have b := g.bounds
  have ub (i : V) : ((owners C f i).card:ℝ) ≤ d.b := by
    by_cases m : i ∈ A
    · have sub : owners C f i ⊆ M i := fun _ z => (mem_filter.mp (mem_filter.mp z).2).2
      exact Nat.cast_le.mpr ((card_le_card sub).trans (h.card _ m).le)
    have z : owners C f i = ∅ := eq_empty_of_forall_notMem fun _ t =>
      m (mem_filter.mp (mem_filter.mp t).2).1
    simp [z]
  have nn : 0 < (H.card:ℝ) := by exact_mod_cast (by have := b.big; omega : 0 < H.card)
  let a := d.marks/4/H.card
  have many : d.q ≤ a*d.s := by
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ nn]
    exact b.many
  have rate : a*C.card ≤ d.marks/4 := by
    have u : 0 ≤ a := by unfold a Sizes.marks; positivity
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card c.sub)) u).trans
      (div_mul_cancel₀ _ nn.ne').le
  have total : a*C.card + d.b*(d.q+((∅ : Finset V).card:ℝ)) <
      ∑ v ∈ C, ((f v).card:ℝ) := by
    simp only [card_empty,Nat.cast_zero,add_zero]
    exact lt_of_lt_of_le (by linarith only [rate,b.spare]) (h.retained l c)
  obtain ⟨S,a,con,n,T,t,u⟩ := reach_labels c.diam (Nat.cast_nonneg _) ub total b.target many
  refine ⟨S,a,con,n,T,?_,t,?_⟩
  · intro i m
    obtain ⟨_,_,y⟩ := (u i m).2
    exact (mem_filter.mp y).1
  intro i m
  obtain ⟨v,x,y⟩ := (u i m).2
  obtain ⟨z,r⟩ := mem_filter.mp y
  obtain ⟨w,e,adj⟩ := h.contact i z v r
  exact ⟨v,x,w,e,adj.symm⟩

end
end AHC.Cells
