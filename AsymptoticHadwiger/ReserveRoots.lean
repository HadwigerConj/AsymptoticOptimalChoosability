import AsymptoticHadwiger.DistinctChoices
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}
variable {ι : Type} {D : Finset ι} {K : ℕ} {r : ℝ} {P : ι → Finset V}

/-- Match the exceptional groups to the roots held in reserve. -/
theorem reserve [Nonempty V] (sub : S ⊆ X)
    (degree : ∀ v ∈ X, ((X.filter fun u => u ≠ v ∧ ¬G.Adj v u).card:ℝ) ≤ (t:ℝ)^(1-r/5))
    (inside : ∀ i ∈ D, P i ⊆ S) (small : ∀ i ∈ D, (P i).card ≤ K)
    (room : D.card + K*(t:ℝ)^(1-r/5) ≤ (X \ S).card) :
    ∃ f : ι → V, Set.InjOn f ↑D ∧ ∀ i ∈ D, f i ∈ X \ S ∧ ∀ v ∈ P i, G.Adj v (f i) := by
  let bad := fun v => X.filter fun u => u ≠ v ∧ ¬G.Adj v u
  let T := fun i => (X \ S) \ ((P i).biUnion bad)
  have many (i) (m : i ∈ D) : D.card ≤ (T i).card := by
    have u : (((P i).biUnion bad).card:ℝ) ≤ K*(t:ℝ)^(1-r/5) := by
      calc
        _ ≤ ((∑ v ∈ P i, (bad v).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
        _ ≤ ∑ _v ∈ P i, (t:ℝ)^(1-r/5) := by
          rw [Nat.cast_sum]
          exact sum_le_sum fun v a => degree v (sub (inside i m a))
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small i m)) (by positivity)
    have c : (X \ S).card ≤ (T i).card + ((P i).biUnion bad).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro x a
      by_cases b : x ∈ (P i).biUnion bad
      · exact mem_union_right _ b
      exact mem_union_left _ (mem_sdiff.mpr ⟨a,b⟩)
    have e : ((X \ S).card:ℝ) ≤ (T i).card + ((P i).biUnion bad).card := by exact_mod_cast c
    exact Nat.cast_le.mp (by linarith only [room,u,e] : (D.card:ℝ) ≤ (T i).card)
  obtain ⟨f,inj,ok⟩ := distinct_choices T many
  refine ⟨f,inj,?_⟩
  intro i a
  obtain ⟨b,h⟩ := mem_sdiff.mp (ok i a)
  refine ⟨b,?_⟩
  intro v m
  by_contra e
  obtain ⟨x,n⟩ := mem_sdiff.mp b
  have ne : f i ≠ v := fun k => n (k.symm ▸ inside i a m)
  exact h (mem_biUnion.mpr ⟨v,m,mem_filter.mpr ⟨x,ne,e⟩⟩)
end
end AHC.Earlier
