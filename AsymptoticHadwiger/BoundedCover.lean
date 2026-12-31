import AsymptoticHadwiger.Minors
import AsymptoticHadwiger.ThinBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AHC
open Filter Finset Real

/-- A special case of Theorem 3 with an explicit error. Outside the root
clique we exclude K₂₀₁ as a subgraph. In fact every vertex receives unit mass. -/
theorem bounded_cover :
    ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (A : Finset V) (E : Multiset (Finset V))
      (α : ℝ), α ≤ 0.001 → Input t α G A E → NoClique G (univ \ A) 201 →
      UnitMass G E univ (t + 3 * (t : ℝ)^(0.999 : ℝ)) := by
  have lim : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_gt_atTop 1),
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.05)).eventually_ge_atTop 5),
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.002)).eventually_ge_atTop 2)]
    with t ht big hk
  change 1 < (t : ℝ) at ht
  intro V _ _ G A E α small data free
  have sizes := fun J h => (data.sizes J h).1
  have loss := (loss_bound ht sizes).trans (mul_le_mul_of_nonneg_left data.total (by positivity))
  have n := data.small.trans (rpow_le_rpow_of_exponent_le ht.le
    (show 1+α ≤ 1.001 by linarith))
  obtain ⟨k,pos,room,bd⟩ := thinning_budget ht big hk n loss
  have p : (t : ℝ)^(-0.5 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
  have outside := legal_blocks (s := 200) free pos sizes (by positivity) p room
  have root : (A.card : ℝ) ≤ t := by exact_mod_cast data.minor.clique_card data.clique
  exact ((unit_singletons G A sizes).join (subset_univ _) outside).weaken (add_le_add root bd)

/-- The two conclusions together, with the same uniform quantifiers as
in Theorem 3 and the extra clique restriction outside A. -/
theorem bounded_weighted {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.01) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (A : Finset V) (E : Multiset (Finset V)),
      Input t (δ^2/100) G A E → NoClique G (univ \ A) 201 →
      (∃ μ, Cover G A E (2+δ) μ ∧ (∑ I, μ I) ≤ (1+ε)*t) ∧
      ∀ w, Dual G E w → objective A (2+δ) w ≤ (2+δ+ε)*t := by
  have lim : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pos : 0 < 2+δ := by linarith
  filter_upwards [bounded_cover,lim.eventually (eventually_gt_atTop 1),
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).eventually_ge_atTop
      ((2+δ)*3/ε))] with t ht tp large
  change 1 < (t : ℝ) at tp
  change (2+δ)*3/ε ≤ (t : ℝ)^(0.001 : ℝ) at large
  intro V _ _ G A E data free
  obtain ⟨μ,nn,ok,total,m⟩ := ht V G A E _ (by nlinarith) data free
  have cover : Cover G A E (2+δ) μ := by
    refine ⟨nn,ok,fun v => le_trans ?_ (m v (mem_univ v))⟩
    unfold demand
    split
    · exact le_rfl
    · exact (div_le_one pos).mpr (by linarith)
  have err := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
    (rpow_nonneg (Nat.cast_nonneg (α := ℝ) t) (0.999 : ℝ))
  rw [mul_right_comm _ ε,← rpow_add (by linarith : 0 < (t : ℝ)),
      show (0.001:ℝ)+0.999 = 1 by norm_num,rpow_one] at err
  constructor
  · refine ⟨μ,cover,?_⟩
    linarith [mul_nonneg hd.le (rpow_nonneg (Nat.cast_nonneg (α := ℝ) t) (0.999 : ℝ)),
      rpow_nonneg (Nat.cast_nonneg (α := ℝ) t) (0.999 : ℝ)]
  · intro w d
    apply le_trans (cover.dual_bound pos d)
    linarith [mul_le_mul_of_nonneg_left total pos.le]

end AHC
