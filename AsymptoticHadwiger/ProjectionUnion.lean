import AsymptoticHadwiger.ProjectionSplit
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {q θ : ℝ} {E B : Images} {P Q T J : Names}

@[simp] theorem bill_add (q : ℝ) (T : Names) (E B : Images) :
    bill q T (E+B) = bill q T E + bill q T B := by simp [bill]

@[simp] theorem cost_add (q : ℝ) (E B : Images) :
    cost q (E+B) = cost q E + cost q B := by simp [cost]

@[simp] theorem incidence_add (q : ℝ) (x : ℕ) (E B : Images) :
    incidence q x (E+B) = incidence q x E + incidence q x B := by simp [incidence]

theorem incidence_nn (hq : 0 ≤ q) (x : ℕ) (E : Images) : 0 ≤ incidence q x E := by
  simpa [loadOn] using load_nn hq {x} E

theorem load_mono (hq : 0 ≤ q) (s : T ⊆ Q) (b : E ≤ B) : loadOn q T E ≤ loadOn q Q B := by
  obtain ⟨C,rfl⟩ := exists_add_of_le b
  exact (sum_le_sum_of_subset_of_nonneg s (fun x _ _ => incidence_nn hq x E)).trans
    (sum_le_sum fun i _ => by rw [incidence_add]; exact le_add_of_nonneg_right (incidence_nn hq i C))

theorem bill_projection (hq : 0 ≤ q) (one : q ≤ 1) (P T : Names) (E : Images) :
    bill q T E ≤ bill q (T ∩ P) E + bill q (T \ P) E +
      bill q (T \ P) (project P E) + loadOn q (T \ P) (project P E) := by
  induction E using Multiset.induction_on with
  | empty => simp [bill,project,loadOn,incidence]
  | cons J E ih =>
    by_cases m : (J ∩ P).Nonempty
    · have z : project P (J ::ₘ E) = (J \ P) ::ₘ project P E := by simp [project,m]
      rw [z,load_cons]
      simp only [bill,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      linarith only [ih,charge_hit hq one J P T,charge_nn hq (T \ P) J]
    · rw [show project P (J ::ₘ E) = project P E by simp [project,m]]
      simp only [bill,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      linarith only [ih,no_hit (q := q) m T,charge_nn hq (T ∩ P) J]

theorem Pass.original (h : Pass q θ (E+B) Q) (hq : 0 ≤ q) : Pass q θ E Q := by
  intro T s c
  have r := h T s c
  rw [bill_add] at r
  exact (le_add_of_nonneg_right (bill_nn hq T B)).trans r

/-- One family B may contain the projections for several prescribed sets. -/
theorem Pass.insert_set (h : Pass q θ (E + keep B) Q) (hq : 0 ≤ q) (one : q ≤ 1)
    (ht : 0 ≤ θ) (inside : Pass q θ E P) (inc : project P E ≤ B)
    (small : loadOn q Q B ≤ θ) : Pass q θ E (P ∪ Q) := by
  intro T s c
  have sub : T \ P ⊆ Q := fun _ i => (mem_union.mp (s (mem_sdiff.mp i).1)).resolve_left
    (mem_sdiff.mp i).2
  by_cases inT : (T ∩ P).Nonempty
  · by_cases outT : (T \ P).Nonempty
    · have out := h.bound ht sub outT
      rw [bill_add,bill_keep] at out
      have b : bill q (T \ P) (project P E) ≤ bill q (T \ P) B := by
        obtain ⟨C,rfl⟩ := exists_add_of_le inc
        rw [bill_add]
        exact le_add_of_nonneg_right (bill_nn hq _ _)
      have a := inside.bound ht (show T ∩ P ⊆ P from inter_subset_right) inT
      have k : ((T \ P).card:ℝ) + (T ∩ P).card = T.card := by
        have eq : T \ P = T \ (T ∩ P) := by ext; simp
        rw [eq]
        exact_mod_cast card_sdiff_add_card_eq_card (show T ∩ P ⊆ T from inter_subset_left)
      linarith only [a,out,b,(load_mono hq sub inc).trans small,bill_projection hq one P T E,
        congrArg (fun y : ℝ => θ*y) k]
    exact inside _ (fun i hi => by
      by_contra n
      exact outT ⟨i,mem_sdiff.mpr ⟨hi,n⟩⟩) c
  · exact h.original hq _ (fun i hi => (mem_union.mp (s hi)).resolve_left
      (fun u => inT ⟨i,mem_inter.mpr ⟨hi,u⟩⟩)) c

end
end AHC.State
