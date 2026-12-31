import AsymptoticHadwiger.PreparedEnd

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

def shortLists (D : Finset Names) (k : ℕ) :=
  D.powerset.filter fun S => S.card ≤ k

theorem in_shortLists : E ∈ shortLists D k ↔ E ⊆ D ∧ E.card ≤ k := by
  simp [shortLists]

theorem list_count (D : Finset Names) (k : ℕ) :
    (shortLists D k).card ≤ (D.card + 1)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a h b r
    have e := (in_shortLists.mp h).2
    have f := (in_shortLists.mp r).2
    simp only [nonpos_iff_eq_zero,card_eq_zero] at e f
    exact e.trans f.symm
  | succ k ih =>
    let V := shortLists D k
    let T := D.biUnion fun W => V.image (insert W)
    have sub : shortLists D (k+1) ⊆ T ∪ V := by
      intro S m
      obtain ⟨s,l⟩ := in_shortLists.mp m
      by_cases h : S.card ≤ k
      · exact mem_union_right _ (in_shortLists.mpr ⟨s,h⟩)
      obtain ⟨W,w⟩ := card_pos.mp (show 0 < S.card by omega)
      have r : S.erase W ∈ V := in_shortLists.mpr ⟨(erase_subset _ _).trans s,
        by have := card_erase_add_one w; omega⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨W,s w,
        mem_image.mpr ⟨S.erase W,r,insert_erase w⟩⟩)
    have small : T.card ≤ D.card * V.card := by
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (s:=D) (g:=fun _ => V.card)
        (fun W _ => (card_image_le (f:=insert W) (s:=V)))
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (small.trans (Nat.mul_le_mul_left _ ih)) ih

end
end AHC.State.Sample
