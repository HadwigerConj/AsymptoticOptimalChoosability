import AsymptoticHadwiger.CellLawRoots
import AsymptoticHadwiger.BoundedLocal

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Earlier
variable {a L : ℝ} {W : Finset (V → ℝ)}

omit [Fintype V] [DecidableEq V] in
theorem count_empty (tp : 1 ≤ t) : log (((∅ : Finset (V → ℝ)).card:ℝ)+2) ≤
    (t:ℝ)^(1-9*u.r i/500) := by
  simp only [card_empty,Nat.cast_zero,zero_add]
  apply le_trans _ (one_le_rpow (by exact_mod_cast tp)
    (by linarith only [u.r_le i] : (0:ℝ) ≤ 1-9*u.r i/500))
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem clique_cells {s : ℕ} (hs : 3 ≤ s)
    (gap : u.η i < 1/(2*(s:ℝ)-3)) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {l : V → ℕ} {D q : ℕ} {X : Finset V}, Levelled (u.scales D) G l t →
      G.CliqueFree s → (X.card:ℝ) ≤ (t:ℝ)^(1+u.η i) →
      u.CellLaw i G l t q 1 X ∅ := by
  have a : 0 < u.η i := by
    have := u.exponent_pos i
    unfold α at this
    linarith
  filter_upwards [bounded_local_subset hs a u.pos (u.φ_pos i) (u.c_pos i) gap,
    eventually_gt_atTop (1:ℕ)] with t law ht
  intro V _ _ G l D q X level free size
  refine ⟨by simp,u.count_empty i (le_of_lt ht),?_⟩
  intro Y sub ok ψ hψ _ C _ P len j
  have lg : 0 < log t := log_pos (by exact_mod_cast ht)
  have hp := u.φ_pos i
  have nn : 0 ≤ ψ := le_trans (by positivity) hψ
  apply law V C G free Y ((Nat.cast_le.mpr (card_le_card sub)).trans size) P ψ hψ _ j
  intro v m
  have b := (ok v m).2.1
  rw [mul_right_comm _ ψ]
  exact (mul_le_mul_of_nonneg_right (u.need_lower level
    (show l v ≤ q by omega) le_rfl) nn).trans (len v m)

end
end AHC.Schedule
