import AsymptoticHadwiger.ShortLists

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {α : Type} {I : Finset α} {req : α → ℕ → Prop}

/-- Select one active witness to each feasible prescription. The
union of their exceptional sets is independent of subsequent choices. -/
theorem select_witnesses (vld : Extremal p F U d) (ny : 0 ≤ y) (nr : 0 ≤ p.ρ)
    (active : ∀ a ∈ I, ∀ j, req a j → j ∈ d.A) :
    ∃ Z : Names, (Z.card:ℝ) ≤ I.card * (y * (p.R*p.ρ)) ∧
      ∀ a ∈ I, (∃ j, req a j) →
        ∃ j, req a j ∧ exceptional d p.q y j ⊆ Z := by
  let T := I.filter fun a => ∃ j, req a j
  have good (a) (m : a ∈ T) := (mem_filter.mp m).2
  choose! f h using good
  let Z := T.biUnion fun a => exceptional d p.q y (f a)
  have size (a) (m : a ∈ T) :=
    exceptional_card vld ny (active a (mem_filter.mp m).1 (f a) (h a m))
  refine ⟨Z,?_,?_⟩
  · have c := sum_le_sum (s:=T) size
    rw [← Nat.cast_sum,sum_const,nsmul_eq_mul] at c
    exact (Nat.cast_le.mpr card_biUnion_le).trans (c.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)))
  intro a m e
  have k : a ∈ T := mem_filter.mpr ⟨m,e⟩
  exact ⟨f a,h a k,fun _ r => mem_biUnion.mpr ⟨a,k,r⟩⟩

end
end AHC.State.Sample
