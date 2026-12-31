import AsymptoticHadwiger.LevelRules

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι : Type} [Fintype V] {l l' : V → ℕ} {S T : Finset V}
  {j q : ℕ} {x : V} {c M : ℝ}

/-- L is the upper set at the target level. U is the upper
set h levels above it. -/
structure System (V : Type) where
  rate : ℝ
  nonneg : 0 ≤ rate
  valid : Finset V → Finset V → Finset V → Prop
  done : Finset V → Finset V → Prop
  empty : ∀ L U, valid L U ∅
  mono : ∀ {L U L' U' S}, L ⊆ L' → U ⊆ U' → valid L U S → valid L' U' S
  bound : ∀ {L U S}, valid L U S → (S.card:ℝ) ≤ rate * U.card
  step : ∀ {L U S}, U ⊆ L → valid L U S → ¬ done L U →
    ∃ T, T.Nonempty ∧ Disjoint T L ∧ valid (L ∪ T) U (S ∪ T)

def System.rule (R : System V) (h : ℕ) (pc : 0 < c) : Rule V c where
  cost := R.rate / c^h
  valid l j := R.valid (upper l j) (upper l (j+h))
  done l j := R.done (upper l j) (upper l (j+h))
  empty _ _ := R.empty _ _
  mono le ok := R.mono (increase le _) (increase le _) ok
  bound := by
    intro l j S M _ valid top
    have rate := R.nonneg
    calc
      _ ≤ c^j*(R.rate*(upper l (j+h)).card) :=
        mul_le_mul_of_nonneg_left (R.bound valid) (by positivity)
      _ = R.rate/c^h*mass c l (j+h) := by unfold mass; rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (top _) (by positivity)
  step := by
    intro l j S _ valid fail
    obtain ⟨T,ne,out,ok⟩ := R.step (nested _ (Nat.le_add_right j h)) valid fail
    have low : ∀ v ∈ T, l v < j := fun _ m => lt_of_not_ge fun e =>
      disjoint_left.mp out m (mem_upper.mpr e)
    have le := promote_le low
    exact ⟨T,ne,low,R.mono (union_subset (increase le _) (promoted _ _ _)) (increase le _) ok⟩
end
end AHC.Levels
