import AsymptoticHadwiger.BoundedLocal
import AsymptoticHadwiger.Colouring

namespace AHC
open Filter Real Finset

/-- A stronger bound in the small-order case of Theorem 2. This does not
require a minor hypothesis. The exponent saving is η/16. -/
theorem small_graphs {s : ℕ} (hs : 3 ≤ s) {η : ℝ} (hη : 0 < η)
    (small : η < 1/(2*(s : ℝ)-3)) :
    ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree s → (Fintype.card V : ℝ) ≤ (t : ℝ)^(1+η) →
        Choosable G ⌈(t : ℝ)^((1:ℝ)-η/16)⌉₊ := by
  classical
  obtain _ | s := s
  · omega
  let e := η/8
  have ep : 0 < e := by unfold e; positivity
  have et : 8*e ≤ η := by unfold e; linarith
  have sl : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  push_cast at small
  rw [lt_div_iff₀ (by linarith)] at small
  have gap : (η+2*e)*(s : ℝ) ≤ 1-2*e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr sl) (show 0 ≤ η - 2*e by linarith)]
  have lim : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : 0 < η/16 := by positivity
  have decay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1+η)/(η/16)) 1 one_pos
  filter_upwards [lim.eventually (eventually_gt_atTop 1),
    lim.eventually ((tendsto_rpow_atTop ep).eventually_ge_atTop 3),
    lim.eventually ((tendsto_rpow_atTop a).eventually
      (decay.eventually (gt_mem_nhds zero_lt_one)))] with t ht big tail
  change 1 < (t : ℝ) at ht
  have tp : 0 < (t : ℝ) := by linarith
  obtain ⟨k,hk,km,cost⟩ := block_budget ht ep big et gap
  intro V _ G free size
  apply colour_of_marginals (m := ⌈(t : ℝ)^(2*η)⌉₊)
    (Real.rpow_nonneg tp.le (-1+e))
  · intro U
    have card : (U.card : ℝ) ≤ (t : ℝ)^(1+η) :=
      le_trans (by exact_mod_cast card_le_univ U) size
    apply (ramsey_mass (S := U) free hk km (Real.rpow_nonneg tp.le (-1+e))
      (p := fun _ => (t : ℝ)^(-1+e)) (fun _ _ => ⟨by positivity, le_rfl⟩)).probability
    exact le_trans (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_right card (by positivity)) le_rfl) (by positivity)) cost
  · change ((t : ℝ)^(η/16))^((1+η)/(η/16)) * exp (-1*((t : ℝ)^(η/16))) < 1 at tail
    rw [← Real.rpow_mul tp.le, mul_div_cancel₀ _ a.ne'] at tail
    apply lt_of_le_of_lt _ tail
    apply mul_le_mul size _ (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    apply le_trans (mul_le_mul_of_nonpos_left (Nat.le_ceil _) (neg_nonpos.mpr (by positivity)))
    rw [neg_mul, ← Real.rpow_add tp, show -1+e+(1-η/16) = η/16 by unfold e; ring]
    simp

end AHC
