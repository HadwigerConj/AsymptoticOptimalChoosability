import AsymptoticHadwiger.DeleteShapes
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

/-- Repeat a deletion until it leaves the minimum order unchanged.
Only the existence of a small witness after the total allowed loss is used. -/
theorem unchanged {r b : ℝ} (hb : 0 ≤ b) (budget : ((k:ℝ)+1)*b ≤ r)
    (full : Names → Prop) (step : Names → Names → Prop)
    (prune : ∀ D ⊆ C, ∃ E : Names, (E.card:ℝ) ≤ b ∧ step (D \ E) D)
    (exist : ∀ E : Names, (E.card:ℝ) ≤ r → ∃ S ⊆ C \ E, full S ∧ S.card ≤ k) :
    ∃ A D P : Names, A ⊆ D ∧ D ⊆ C ∧ ((C \ A).card:ℝ) ≤ r ∧
      step A D ∧ P ⊆ A ∧ full P ∧ P.card ≤ k ∧ ∀ T ⊆ D, full T → P.card ≤ T.card := by
  by_contra bad
  have increase (n : ℕ) (hn : n ≤ k+1) :
      ∃ E : Names, (E.card:ℝ) ≤ n*b ∧ ∀ T ⊆ C \ E, full T → n ≤ T.card := by
    induction n with
    | zero => exact ⟨∅,by simp,fun _ _ _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨F,m,h⟩ := ih (by omega)
      obtain ⟨E,l,s⟩ := prune _ (sdiff_subset : C \ F ⊆ C)
      have size : ((F ∪ E).card:ℝ) ≤ ((n+1:ℕ):ℝ)*b := by
        have g : ((F ∪ E).card:ℝ) ≤ (F.card:ℝ) + E.card := by exact_mod_cast card_union_le F E
        push_cast
        linarith only [m,l,g]
      have le : ((F ∪ E).card:ℝ) ≤ r := size.trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((n+1:ℕ):ℝ) ≤ k+1) hb).trans budget)
      refine ⟨F ∪ E,size,?_⟩
      intro T sub y
      by_contra! small
      have eq : C \ (F ∪ E) = (C \ F) \ E := by ext; simp; tauto
      rw [eq] at sub
      have loss : (C \ ((C \ F) \ E)) ⊆ F ∪ E := by
        rw [← eq]
        intro v m
        obtain ⟨vc,no⟩ := mem_sdiff.mp m
        exact by_contra fun j => no (mem_sdiff.mpr ⟨vc,j⟩)
      exact bad ⟨_,_,T,sdiff_subset,sdiff_subset,(Nat.cast_le.mpr (card_le_card loss)).trans le,
        s,sub,y,by omega,fun V a b => (Nat.le_of_lt_succ small).trans (h V a b)⟩
  obtain ⟨E,l,h⟩ := increase (k+1) le_rfl
  rw [Nat.cast_add,Nat.cast_one] at l
  obtain ⟨S,s,f,u⟩ := exist E (l.trans budget)
  exact (Nat.not_succ_le_self k) ((h S s f).trans u)

end Shapes
end
end AHC.State.Sample
