import AsymptoticHadwiger.RetainClasses
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

def realises (d : Data) (i : ℕ) : Option (Code X k) → Prop
  | none => True
  | some a => ∀ j, (∃ v ∈ (a.1 j).val, d.G.Adj v i) ↔ j ∈ a.2.1

theorem representatives (d : Data) (k : ℕ) (cl : ∀ v ∈ C, κ v ∈ X) :
    ∃ B : Names, Patterns d (classProfile d κ) C ↑B k ∧ B.card ≤ Fintype.card (Code X k) + 1 := by
  have pick (a : Option (Code X k)) : ∃ j : ℕ, ∀ i ∈ d.A, realises d i a →
      j ∈ d.A ∧ realises d j a := by
    by_cases h : ∃ i ∈ d.A, realises d i a
    · obtain ⟨j,m,h⟩ := h
      exact ⟨j,fun _ _ _ => ⟨m,h⟩⟩
    exact ⟨0,fun i m b => (h ⟨i,m,b⟩).elim⟩
  choose f spec using pick
  let B := d.A ∩ univ.image f
  have into (a : Option (Code X k)) (m : f a ∈ d.A) : f a ∈ B :=
    mem_inter.mpr ⟨m,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨B,⟨fun _ m => (mem_inter.mp m).1,fun _ _ _ h => h.1,?_⟩,?_⟩
  · intro S sub size i m
    by_cases ne : S.Nonempty
    · obtain ⟨a,e,r⟩ := record d (filter_subset (classProfile d κ i) S) ne size
        (fun x h => cl _ (sub h))
      have eq (j) (l : j ∈ d.A) (u) :
          classProfile d κ j (e u) ↔ ∃ v ∈ (a.1 u).val, d.G.Adj v j := by
        rw [classProfile,r.classes u,and_iff_right l]
      have h : realises d i (some a) := by
        change ∀ j, _ ↔ _
        intro j
        rw [← eq _ m,← r.path,mem_filter,and_iff_right (r.inside j)]
      obtain ⟨act,t⟩ := spec _ i m h
      refine ⟨⟨_,into _ act⟩,?_⟩
      intro x b
      obtain ⟨u,rfl⟩ := r.onto x b
      change classProfile d κ (f (some a)) (e u) ↔ _
      exact (eq _ act u).trans ((t u).trans ((h u).symm.trans (eq _ m u).symm))
    refine ⟨⟨_,into none (spec none i m trivial).1⟩,fun x b => (ne ⟨x,b⟩).elim⟩
  exact (card_le_card (inter_subset_right : B ⊆ univ.image f)).trans
    (card_image_le.trans (by simp))

end Shapes
end
end AHC.State.Sample
