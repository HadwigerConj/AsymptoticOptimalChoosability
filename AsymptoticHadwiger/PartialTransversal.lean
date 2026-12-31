import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {k t n : ℕ} {σ ξ γ C ε : ℝ}

/-- Hall's theorem with a real bound on the number of exceptions. -/
theorem partial_transversal [DecidableEq V] [Nonempty V] (a : ι → Finset V) (z : ℝ) (hz : 0 ≤ z)
    (hall : ∀ I ⊆ D, (I.card:ℝ) ≤ (I.biUnion a).card + z) :
    ∃ B ⊆ D, (B.card:ℝ) ≤ z ∧ ∃ f : ι → V,
      Set.InjOn f ↑(D \ B) ∧ ∀ i ∈ D \ B, f i ∈ a i := by
  let N := ⌊z⌋₊
  let b (i : ↥D) := (a i.val).disjSum (univ : Finset (Fin N))
  have enough (s : Finset ↥D) : s.card ≤ (s.biUnion b).card := by
    rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    let I := s.image Subtype.val
    have sub : I ⊆ D := by
      intro x m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      exact j.property
    have u := hall I sub
    have eq : I.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [eq] at u
    have inc : (I.biUnion a).disjSum (univ : Finset (Fin N)) ⊆ s.biUnion b := by
      rintro (v|r) m
      · obtain ⟨x,hx,hv⟩ := mem_biUnion.mp (inl_mem_disjSum.mp m)
        obtain ⟨j,mj,rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨j,mj,inl_mem_disjSum.mpr hv⟩
      exact mem_biUnion.mpr ⟨i,hi,inr_mem_disjSum.mpr (mem_univ _)⟩
    apply le_trans _ (card_le_card inc)
    rw [card_disjSum,card_univ,Fintype.card_fin]
    have lt : (s.card:ℝ) < ((I.biUnion a).card:ℝ) + N + 1 := by
      have h : z < (N:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  obtain ⟨p,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' b).mp enough
  let v := Classical.arbitrary V
  let q (i : ι) := if m : i ∈ D then p ⟨i,m⟩ else Sum.inl v
  have valid (i : ι) (m : i ∈ D) : q i ∈ (a i).disjSum (univ : Finset (Fin N)) := by
    simpa only [q,dif_pos m] using ok ⟨i,m⟩
  have distinct : Set.InjOn q ↑D := by
    intro i m j h e
    simp only [q,dif_pos (show i ∈ D from m),dif_pos (show j ∈ D from h)] at e
    exact congrArg Subtype.val (inj e)
  let B := D.filter fun i => ∃ r, q i = Sum.inr r
  have sub : B ⊆ D := filter_subset _ _
  have num : B.card ≤ N := by
    have inc : B.image q ⊆ (univ : Finset (Fin N)).image (Sum.inr : Fin N → V ⊕ Fin N) := by
      intro x m
      obtain ⟨i,h,rfl⟩ := mem_image.mp m
      obtain ⟨r,e⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨r,mem_univ _,e.symm⟩
    rw [← card_image_of_injOn (distinct.mono (show (↑B:Set ι) ⊆ ↑D from sub))]
    simpa using (card_le_card inc).trans card_image_le
  let f (i : ι) := Sum.elim id (fun _ => v) (q i)
  have left (i : ι) (m : i ∈ D \ B) : q i = Sum.inl (f i) := by
    unfold f
    cases e : q i with
    | inl => rfl
    | inr r => exact ((mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,r,e⟩)).elim
  refine ⟨B,sub,(Nat.cast_le.mpr num).trans (Nat.floor_le hz),f,?_,?_⟩
  · intro i m j h e
    exact distinct (mem_sdiff.mp m).1 (mem_sdiff.mp h).1
      ((left i m).trans ((congrArg Sum.inl e).trans (left j h).symm))
  intro i m
  have hm := valid i (mem_sdiff.mp m).1
  rw [left i m] at hm
  exact inl_mem_disjSum.mp hm
end
end AHC.Levels
