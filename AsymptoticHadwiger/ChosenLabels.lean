import AsymptoticHadwiger.FinishOrdering

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

def pairCovers (L : ℕ → ℕ → Prop) (P : Names) (b u v : ℕ) :=
  ∀ j, PrivateAt L P b j → L j u ∨ L j v

/-- The same definition works whether or not some member of A
covers the private labels at b together with u. -/
def chosenLabels (L : ℕ → ℕ → Prop) (P A : Names) (J : Set ℕ) (b u : ℕ) :=
  {j ∈ J | PrivateAt L P b j ∧ ¬L j u ∧ ∀ v ∈ A, L j v → pairCovers L P b u v}

def profileLe (L : ℕ → ℕ → Prop) (v x : ℕ) := ∀ j, L j v → L j x

theorem largest_profile (ne : A.Nonempty)
    (chain : ∀ x ∈ A, ∀ v ∈ A, profileLe L x v ∨ profileLe L v x) :
    ∃ v ∈ A, ∀ x ∈ A, profileLe L x v := by
  let f (v : ℕ) : Set ℕ := {j | L j v}
  obtain ⟨v,m,g⟩ := Finset.exists_maximalFor f A ne
  refine ⟨v,m,fun x h => ?_⟩
  rcases chain x h v m with e|e
  · exact e
  have a : f v ⊆ f x := fun {j} k => e j k
  exact fun _ k => g h a k

theorem Patterns.chosen_nonempty (pat : Patterns d L C J k)
    (pc : P ⊆ C) (bp : b ∈ P) (size : P.card + 2 ≤ k)
    (uc : u ∈ C) (ac : A ⊆ C) (partialU : ¬CoversAt L P b u)
    (chain : ∀ x ∈ A, ∀ v ∈ A, profileLe L x v ∨ profileLe L v x) :
    (chosenLabels L P A J b u).Nonempty := by
  let W := A.filter fun v => ¬pairCovers L P b u v
  have bound : ∃ v ∈ C, ¬pairCovers L P b u v ∧ ∀ x ∈ W, profileLe L x v := by
    by_cases ne : W.Nonempty
    · obtain ⟨v,m,t⟩ := largest_profile ne (fun x l y r =>
        chain x (mem_filter.mp l).1 y (mem_filter.mp r).1)
      exact ⟨v,ac (mem_filter.mp m).1,(mem_filter.mp m).2,t⟩
    exact ⟨u,uc,fun h => partialU (fun j l => (h _ l).elim id id),
      fun x m => (ne ⟨x,m⟩).elim⟩
  obtain ⟨v,vc,no,top⟩ := bound
  unfold pairCovers at no
  push Not at no
  obtain ⟨j,r,a,c,t⟩ := pat.pair_miss (insert_subset uc (insert_subset vc pc)) bp size no
  refine ⟨j,r,a,c,fun x m hit => ?_⟩
  by_contra bad
  exact t (top x (mem_filter.mpr ⟨m,bad⟩) j hit)

end
end AHC.State.Sample
