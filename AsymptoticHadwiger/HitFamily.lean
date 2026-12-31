import AsymptoticHadwiger.Availability
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}

open Real

theorem Availability.hit_family (h : Availability d q y a b k) (nw : W.Nonempty)
    (sub : W ⊆ d.O) (rate : 0 < g)
    (s : ∀ T ∈ D, T ⊆ W ∧ W.card * g + b ≤ T.card)
    (initial : Ready d q y a 1 B) (space : B.card + n ≤ k)
    (time : D.card * exp (-(n*g)) < 1) :
    ∃ S ⊆ W, Disjoint B S ∧ S.card ≤ n ∧ Ready d q y a 1 (B ∪ S) ∧
      ∀ T ∈ D, (T ∩ S).Nonempty := by
  induction n generalizing D B with
  | zero =>
    have z : D.card < 1 := by
      simp only [Nat.cast_zero,zero_mul,neg_zero,exp_zero,mul_one] at time
      exact_mod_cast time
    have e := card_eq_zero.mp (show D.card = 0 by omega)
    exact ⟨∅,empty_subset _,by simp,by simp,by simpa using initial,by simp [e]⟩
  | succ n ih =>
    have u := h.bound B initial (by omega)
    obtain ⟨x,mx,z|e⟩ := many_hits nw rate s u
    · have old : x ∉ B := fresh z.1
      have tl : (unhit D x).card * exp (-(n*g)) < 1 := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right z.2 (exp_pos _).le) ?_
        rw [mul_assoc,← exp_add,add_comm (-g)]
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,neg_add] using time
      obtain ⟨S,w,ds,cs,r,t⟩ := ih (D := unhit D x)
        (fun T m => s T (mem_filter.mp m).1)
        (initial.add h.nq h.ny le_rfl (sub mx) z.1)
        (by rw [card_insert_of_notMem old]; omega) tl
      refine ⟨insert x S,insert_subset mx w,?_,?_,?_,?_⟩
      · exact disjoint_left.mpr fun i hi m =>
          (mem_insert.mp m).elim (by rintro rfl; contradiction)
            (disjoint_left.mp ds (mem_insert_of_mem hi))
      · exact (card_insert_le _ _).trans (by omega)
      · simpa [insert_union,union_insert] using r
      intro T m
      by_cases v : x ∈ T
      · exact ⟨x,mem_inter.mpr ⟨v,mem_insert_self _ _⟩⟩
      obtain ⟨i,f⟩ := t T (mem_filter.mpr ⟨m,v⟩)
      exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp f).1,mem_insert_of_mem (mem_inter.mp f).2⟩⟩
    exact ⟨∅,empty_subset _,by simp,by simp,by simpa using initial,by simp [e]⟩
end
end AHC.State.Sample
