import AsymptoticHadwiger.CoinTogether

namespace AHC.Coin
open Finset Real
noncomputable section
open scoped Classical
variable {α β γ V : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
variable [DecidableEq V] {U W : Finset V} {w r : V → ℝ} {θ : ℝ}

variable {X : Finset α → Finset V} {out : V → Finset V} {ξ b m a N : ℝ}

def keep (out : V → Finset V) (H : Finset V) :=
  H.filter (fun v => ∀ y ∈ out v, y ∉ H)

theorem keep_bound (h : Valid I p) (v : V) (d : ((out v).card:ℝ)*b ≤ ξ)
    (ind : ∀ y ∈ out v,
      prob I p (fun S => v ∈ X S ∧ y ∈ X S) ≤ chance I p X v*b) :
    (1-ξ)*chance I p X v ≤ chance I p (fun S => keep out (X S)) v := by
  let E (y : V) (S : Finset α) := v ∈ X S ∧ y ∈ X S
  let D (S : Finset α) := ∃ y ∈ out v, E y S
  have l : prob I p D ≤ chance I p X v * ξ := by
    apply (h.union_bound (out v) E).trans
    apply (sum_le_sum ind).trans
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left d (prob_nn h _)
  have e := h.except (fun S => v ∈ X S) D
  calc
    _ ≤ chance I p X v - prob I p D := by linarith only [l]
    _ ≤ _ := e.trans (prob_mono h (by
      intro S _ z
      exact mem_filter.mpr ⟨z.1,fun y a r => z.2 ⟨y,a,z.1,r⟩⟩))

/-- Sufficient conditions for a single trial. They use only the
cell size of the sample, the crossing outdegrees and pair probabilities
between different cells. -/
structure CellTrial (I : Finset α) (p : α → ℝ) (X : Finset α → Finset V)
    (out : V → Finset V) (m a b : ℝ) : Prop where
  valid : Valid I p
  degree : ∀ v, ((out v).card:ℝ) ≤ a
  block : ∀ v, ∃ H : Finset V, Disjoint (out v) H ∧
    (∀ S ⊆ I, ((H ∩ X S).card:ℝ) ≤ m) ∧
    ∀ y, y ∉ H → prob I p (fun S => v ∈ X S ∧ y ∈ X S) ≤ chance I p X v*b

theorem CellTrial.saving (h : CellTrial I p X out m a b)
    (z : 0 ≤ θ) (nn : 0 ≤ b) (erase : a*b ≤ ξ)
    (size : (U.card:ℝ) ≤ N) (small : θ*(2*m+2*N*b) ≤ ξ) :
    Saving I p (fun S => keep out (X S)) U θ (fun v => (1-2*ξ)*chance I p X v) := by
  refine saving_of_second h.valid z (fun _ _ => filter_subset _ _) ?_ ?_ small
  · intro v _
    obtain ⟨H,d,_,e⟩ := h.block v
    exact keep_bound h.valid v ((mul_le_mul_of_nonneg_right (h.degree v) nn).trans erase)
      (fun y r => e y (disjoint_left.mp d r))
  intro W sub w box v _
  obtain ⟨H,_,l,e⟩ := h.block v
  have k : (W.card:ℝ) ≤ N := (Nat.cast_le.mpr (card_le_card sub)).trans size
  apply (together h.valid nn l (fun y _ => e y) box).trans
  apply mul_le_mul_of_nonneg_right _ (prob_nn h.valid _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (by norm_num)) nn)

end
end AHC.Coin
