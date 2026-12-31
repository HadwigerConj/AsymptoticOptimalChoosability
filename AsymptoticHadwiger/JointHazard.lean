import AsymptoticHadwiger.Hazard
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α : Type} {A : Finset α} {k : α → ℝ} {P Q : α → Prop}

theorem hazard_congr (h : ∀ i ∈ A, P i ↔ Q i) : hazard A k P = hazard A k Q := by
  apply sum_congr rfl
  intro i hi
  rw [h i hi]

theorem hazard_mono (nn : ∀ i ∈ A, 0 ≤ k i) (h : ∀ i ∈ A, P i → Q i) :
    hazard A k P ≤ hazard A k Q := by
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (nn i hi)
  by_cases b : P i
  · rw [flag_true b,flag_true (h i hi b)]
  rw [flag_false b]
  exact flag_nn _

theorem hazard_union (A : Finset α) (k : α → ℝ) (P Q : α → Prop) :
    hazard A k (fun i => P i ∨ Q i) =
      hazard A k P + hazard A k Q - hazard A k (fun i => P i ∧ Q i) := by
  unfold hazard
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : P i <;> by_cases b : Q i <;> simp [flag,a,b]

theorem hazard_any {β : Type} (nn : ∀ i ∈ A, 0 ≤ k i) (B : Finset β) (E : β → α → Prop) :
    hazard A k (fun i => ∃ j ∈ B, E j i) ≤ ∑ j ∈ B, hazard A k (E j) := by
  unfold hazard
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (nn i hi)
  by_cases h : ∃ j ∈ B, E j i
  · rw [flag_true h]
    obtain ⟨j,hj,v⟩ := h
    exact (flag_true v).symm.le.trans (single_le_sum (f := fun j => flag (E j i))
      (fun _ _ => flag_nn _) hj)
  rw [flag_false h]
  exact sum_nonneg fun _ _ => flag_nn _

variable {U : α → Finset ℕ} {V B : Finset ℕ} {τ d : ℝ}

def hit (U : α → Finset ℕ) (B : Finset ℕ) (i : α) := ∃ v ∈ B, v ∈ U i

structure Rates (A : Finset α) (k : α → ℝ) (U : α → Finset ℕ) (V : Finset ℕ)
    (τ d : ℝ) : Prop where
  nn : ∀ i ∈ A, 0 ≤ k i
  single : ∀ v ∈ V, hazard A k (fun i => v ∈ U i) = τ
  pair : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → hazard A k (fun i => v ∈ U i ∧ w ∈ U i) ≤ d

theorem Rates.upper (h : Rates A k U V τ d) (s : B ⊆ V) :
    hazard A k (hit U B) ≤ B.card * τ := by
  refine (hazard_any h.nn B (fun v i => v ∈ U i)).trans ?_
  rw [sum_congr rfl (g := fun _ => τ) (fun v m => h.single v (s m))]
  simp

theorem Rates.lower (h : Rates A k U V τ d) (nd : 0 ≤ d) (s : B ⊆ V) :
    B.card * τ - (B.card : ℝ)^2 * d ≤ hazard A k (hit U B) := by
  induction B using Finset.induction_on with
  | empty => simp [hazard,hit,flag]
  | insert v B n ih =>
    have sv := s (mem_insert_self v B)
    have sb := (subset_insert v B).trans s
    have eq : hazard A k (hit U (insert v B)) =
        hazard A k (fun i => v ∈ U i ∨ hit U B i) := by
      apply hazard_congr
      intros
      simp [hit]
    have over : hazard A k (fun i => v ∈ U i ∧ hit U B i) ≤ B.card * d := by
      have step := hazard_any h.nn B (fun w i => v ∈ U i ∧ w ∈ U i)
      refine le_trans (hazard_mono h.nn ?_) (step.trans ?_)
      · rintro i _ ⟨hv,w,m,hw⟩
        exact ⟨w,m,hv,hw⟩
      refine (sum_le_sum (g := fun _ => d)
        (fun w m => h.pair v sv w (sb m) (by rintro rfl; contradiction))).trans ?_
      simp
    rw [eq,hazard_union,h.single v sv,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    linarith only [ih sb,over,nd,mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) nd]
end
end AHC.Coin
