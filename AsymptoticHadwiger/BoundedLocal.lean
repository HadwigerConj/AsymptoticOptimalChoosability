import AsymptoticHadwiger.Blocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lemma 29. The choice of block size below avoids using an asymptotic
chromatic-number estimate as a separate input. -/
namespace AHC
open Real Filter Finset

theorem block_budget {t η e : ℝ} {s : ℕ} (ht : 1 < t) (he : 0 < e)
    (big : 3 ≤ t ^ e) (a : 8*e ≤ η) (gap : (η + 2*e) * s ≤ 1 - 2*e) :
    ∃ k : ℕ, 0 < k ∧ k ≤ ⌈t^(2*η)⌉₊ ∧
      (t^(1+η) / k + (k : ℝ)^s) * t^(-1+e) ≤ 1 := by
  have tp : 0 < t := by linarith
  let k := ⌊t^(η+2*e)⌋₊
  have high : (k : ℝ) ≤ t^(η+2*e) := Nat.floor_le (by positivity)
  have low : t^(η+2*e) ≤ 2*(k : ℝ) := by
    have ge := Real.rpow_le_rpow_of_exponent_le ht.le (show e ≤ η+2*e by linarith)
    have h : t^(η+2*e) < (k : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have pos : (0 : ℝ) < k := by linarith [Real.rpow_pos_of_pos tp (η+2*e)]
  refine ⟨k, by exact_mod_cast pos, Nat.cast_le (α := ℝ) |>.mp
    (high.trans ((Real.rpow_le_rpow_of_exponent_le ht.le (by linarith : η+2*e ≤ 2*η)).trans
      (Nat.le_ceil _))), ?_⟩
  have term : t^(1+η) / k ≤ 2 * t^(1-2*e) := by
    apply (div_le_iff₀ pos).mpr
    have h := mul_le_mul_of_nonneg_left low (Real.rpow_nonneg tp.le (1-2*e))
    rw [← Real.rpow_add tp, show 1-2*e+(η+2*e) = 1+η by ring] at h
    linarith
  have rem : (k : ℝ)^s ≤ t^(1-2*e) := by
    apply le_trans (pow_le_pow_left₀ pos.le high s)
    rw [← Real.rpow_mul_natCast tp.le]
    exact Real.rpow_le_rpow_of_exponent_le ht.le gap
  calc
    _ ≤ (3 * t^(1-2*e)) * t^(-1+e) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 3 / t^e := by
      rw [mul_assoc, ← Real.rpow_add tp, show 1-2*e+(-1+e) = -e by ring,
        Real.rpow_neg tp.le, div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr big

private theorem list_bound {t ξ φ ψ e n : ℝ}
    (ht : 1 < t) (hx : 0 < ξ) (hf : 0 < φ)
    (lg : (Real.log t)^(2/ξ) ≤ (100*ξ*φ/(1+10*ξ))*t^e)
    (hψ : φ * (Real.log t)^(-2/ξ) ≤ ψ) (hn : 100*ξ*ψ*t ≤ n) :
    0 ≤ (1+10*ξ)/n ∧ (1+10*ξ)/n ≤ t^(-1+e) := by
  have tp : 0 < t := by linarith
  have lp := Real.log_pos ht
  rw [neg_div, Real.rpow_neg lp.le] at hψ
  have sp : 0 < ψ := lt_of_lt_of_le (by positivity) hψ
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨by positivity, (div_le_iff₀ np).mpr ?_⟩
  have z : 1+10*ξ ≤ 100*ξ*(φ * ((Real.log t)^(2/ξ))⁻¹)*t^e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at lg
    rw [show 100*ξ*(φ * ((Real.log t)^(2/ξ))⁻¹)*t^e =
      (100*ξ*φ*t^e)/((Real.log t)^(2/ξ)) by ring]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ ≤ 100*ξ*ψ*t^e := z.trans (by gcongr)
    _ = t^(-1+e)*(100*ξ*ψ*t) := by
      rw [Real.rpow_add tp, Real.rpow_neg_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- The size bound is needed only on the selected vertex set. -/
theorem bounded_local_subset {s : ℕ} (hs : 3 ≤ s) {η ξ φ c : ℝ}
    (hη : 0 < η) (hx : 0 < ξ) (hf : 0 < φ) (hc : 0 < c)
    (small : η < 1 / (2 * (s : ℝ) - 3)) :
    ∀ᶠ t : ℕ in atTop, ∀ (V C : Type) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : SimpleGraph V), G.CliqueFree s →
      ∀ S : Finset V, (S.card : ℝ) ≤ (t : ℝ)^(1+η) →
      ∀ (P : V → Finset C) (ψ : ℝ),
      φ * (Real.log t)^(-2/ξ) ≤ ψ →
      (∀ v ∈ S, 100*ξ*ψ*t ≤ ((P v).card : ℝ)) →
      ∀ j : C, Distribution G ⌈(t : ℝ)^(2*η)⌉₊ (S.filter fun v => j ∈ P v)
        (fun v => (1+10*ξ)/((P v).card : ℝ)) ∧
        ∀ v ∈ S, (if j ∈ P v then (1+10*ξ)/((P v).card : ℝ) else 0)
          ≤ (t : ℝ)^(-1+c/1000) := by
  obtain _ | s := s
  · omega
  let e := min (η/8) (c/1000)
  have ep : 0 < e := by unfold e; positivity
  have et : 8*e ≤ η := by linarith [show e ≤ η/8 from min_le_left _ _]
  have sl : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  push_cast at small
  rw [lt_div_iff₀ (by linarith)] at small
  have gap : (η+2*e)*(s : ℝ) ≤ 1-2*e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr sl) (show 0 ≤ η - 2*e by linarith)]
  have lim : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logbd := (isLittleO_log_rpow_rpow_atTop (2/ξ) ep).def
    (show 0 < 100*ξ*φ/(1+10*ξ) by positivity)
  filter_upwards [lim.eventually (eventually_gt_atTop 1),
    lim.eventually ((tendsto_rpow_atTop ep).eventually_ge_atTop 3),
    lim.eventually logbd] with t ht big lg
  change 1 < (t : ℝ) at ht
  have tp : 0 < (t : ℝ) := by linarith
  change ‖(Real.log (t : ℝ))^(2/ξ)‖ ≤ _ * ‖(t : ℝ)^e‖ at lg
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos ht).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg tp.le _)] at lg
  obtain ⟨k,hk,km,cost⟩ := block_budget ht ep big et gap
  intro V C _ _ _ G free S size P ψ hψ hP j
  have hprob := fun v hv => list_bound ht hx hf lg hψ (hP v hv)
  constructor
  · let U := S.filter fun v => j ∈ P v
    have hcard : (U.card : ℝ) ≤ (t : ℝ)^(1+η) :=
      le_trans (by exact_mod_cast (card_le_card (show U ⊆ S from filter_subset _ _))) size
    apply (ramsey_mass (S := U) free hk km (Real.rpow_nonneg tp.le (-1+e))
      (p := fun v => (1+10*ξ)/((P v).card : ℝ))
      (fun v hv => hprob v (mem_filter.mp hv).1)).probability
    exact le_trans (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_right hcard (by positivity)) le_rfl) (by positivity)) cost
  · intro v hv
    split
    · exact (hprob v hv).2.trans (Real.rpow_le_rpow_of_exponent_le ht.le
        (by linarith [show e ≤ c/1000 from min_le_right _ _]))
    · positivity

/-- Lemma 29, uniform in the graph, palette, vertex subset and lists. The
eligible set for colour j is the filter of the chosen vertices listing j. -/
theorem bounded_local {s : ℕ} (hs : 3 ≤ s) {η ξ φ c : ℝ}
    (hη : 0 < η) (hx : 0 < ξ) (hf : 0 < φ) (hc : 0 < c)
    (small : η < 1 / (2 * (s : ℝ) - 3)) :
    ∀ᶠ t : ℕ in atTop, ∀ (V C : Type) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : SimpleGraph V), G.CliqueFree s →
      (Fintype.card V : ℝ) ≤ (t : ℝ)^(1+η) →
      ∀ (S : Finset V) (P : V → Finset C) (ψ : ℝ),
      φ * (Real.log t)^(-2/ξ) ≤ ψ →
      (∀ v ∈ S, 100*ξ*ψ*t ≤ ((P v).card : ℝ)) →
      ∀ j : C, Distribution G ⌈(t : ℝ)^(2*η)⌉₊ (S.filter fun v => j ∈ P v)
        (fun v => (1+10*ξ)/((P v).card : ℝ)) ∧
        ∀ v ∈ S, (if j ∈ P v then (1+10*ξ)/((P v).card : ℝ) else 0)
          ≤ (t : ℝ)^(-1+c/1000) := by
  filter_upwards [bounded_local_subset hs hη hx hf hc small] with t h
  intro V C _ _ _ G free size S
  exact h V C G free S (le_trans (by exact_mod_cast card_le_univ S) size)

end AHC
