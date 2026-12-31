import AsymptoticHadwiger.CellSpan

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {f : V → Finset V} {q : ℝ}

def owners (C : Finset V) (f : V → Finset V) (i : V) := C.filter fun v => i ∈ f v

theorem incidence (C : Finset V) (f : V → Finset V) (B : Finset V) :
    ∑ v ∈ C, ((f v ∩ B).card:ℝ) = ∑ i ∈ B, ((owners C f i).card:ℝ) := by
  have eq := Records.double C B (fun v i => i ∈ f v)
  have s (v : V) : Records.count B (fun i => i ∈ f v) = (f v ∩ B).card := by
    unfold Records.count
    apply congrArg Finset.card
    ext i
    simp [and_comm]
  simp only [s] at eq
  refine eq.trans (sum_congr rfl fun i _ => ?_)
  rw [owners, count_eq]

theorem total_incidence (sub : ∀ v ∈ C, f v ⊆ B) :
    ∑ v ∈ C, ((f v).card:ℝ) = ∑ i ∈ B, ((owners C f i).card:ℝ) := by
  rw [← incidence]
  exact sum_congr rfl fun v m => by rw [inter_eq_left.mpr (sub v m)]

theorem remaining (d : ∀ i, ((owners C f i).card:ℝ) ≤ D) (B : Finset V) :
    ∑ v ∈ C, ((f v).card:ℝ) ≤ (∑ v ∈ C, ((f v \ B).card:ℝ)) + D*B.card := by
  have u : ∑ i ∈ B, ((owners C f i).card:ℝ) ≤ D*B.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => d i
  rw [← incidence] at u
  refine le_trans ?_ (add_le_add le_rfl u)
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have e : f v ⊆ (f v \ B) ∪ (f v ∩ B) := by
    intro i m
    by_cases h : i ∈ B
    · exact mem_union_right _ (mem_inter.mpr ⟨m,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,h⟩)
  exact_mod_cast (card_le_card e).trans (card_union_le _ _)

theorem fresh (nd : 0 ≤ D) (d : ∀ i, ((owners C f i).card:ℝ) ≤ D)
    (total : a*C.card + D*(q+E.card) < ∑ v ∈ C, ((f v).card:ℝ))
    (small : (X.card:ℝ) < q) :
    ∃ v ∈ C, a ≤ ((f v \ (X ∪ E)).card:ℝ) := by
  by_contra! h
  have s : (∑ v ∈ C, ((f v \ (X ∪ E)).card:ℝ)) ≤ a*C.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun v m => (h v m).le
  have l : ((X ∪ E).card:ℝ) ≤ q+E.card :=
    (show ((X ∪ E).card:ℝ) ≤ X.card+(E.card:ℝ) by exact_mod_cast card_union_le X E).trans
      (add_le_add small.le le_rfl)
  exact total.not_ge ((remaining d (X ∪ E)).trans (add_le_add s (mul_le_mul_of_nonneg_left l nd)))

end
end AHC.Cells
