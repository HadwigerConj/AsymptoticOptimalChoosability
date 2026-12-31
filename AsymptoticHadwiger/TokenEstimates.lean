import AsymptoticHadwiger.TokenRates
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real Filter

theorem counts {η δ : ℝ} (ht : 1 ≤ (t:ℝ)) (he : 0 < η)
    (small : 7*η ≤ δ) (big : 16 ≤ (t:ℝ)^η)
    (hm : m = ⌈(t:ℝ)^(2*η)⌉₊) :
    0 < m ∧ (m:ℝ)+1 ≤ (t:ℝ)^δ ∧
    ∀ {V : Type} (X : Finset V), (X.card:ℝ) ≤ (t:ℝ)^(1+η) →
      ((tokens m X).card:ℝ) ≤ (t:ℝ)^(1+δ) := by
  have pt := zero_lt_one.trans_le ht
  have a : 1 ≤ (t:ℝ)^(2*η) := one_le_rpow ht (by positivity)
  have z : (m:ℝ)+1 ≤ (t:ℝ)^(3*η) := by
    have b : (m:ℝ) < (t:ℝ)^(2*η)+1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
    have c := mul_le_mul_of_nonneg_left big (zero_le_one.trans a)
    rw [← rpow_add pt,show 2*η+η = 3*η by ring] at c
    linarith only [a,b,c]
  refine ⟨by rw [hm]; exact Nat.ceil_pos.mpr (by positivity),
    z.trans (rpow_le_rpow_of_exponent_le ht (by linarith)),?_⟩
  intro W X size
  have sq : ((m^2+1:ℕ):ℝ) ≤ (t:ℝ)^(6*η) := by
    have b := pow_le_pow_left₀ (by positivity) z 2
    rw [← rpow_mul_natCast pt.le] at b
    push_cast at b ⊢
    rw [show 3*η*2 = 6*η by ring] at b
    linarith only [b,Nat.cast_nonneg (α:=ℝ) m]
  apply (Nat.cast_le.mpr (token_count m X)).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul size sq (Nat.cast_nonneg _) (by positivity)).trans
  rw [← rpow_add pt]
  exact rpow_le_rpow_of_exponent_le ht (by linarith)

theorem estimates {η : ℝ} (hr : 0 < r) (cap : r ≤ 1) (he : 0 < η)
    (small : 7*η ≤ r/10000) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} (X : Finset V),
      (X.card:ℝ) ≤ (t:ℝ)^(1+η) →
      Estimates t ⌈(t:ℝ)^(2*η)⌉₊ (tokens ⌈(t:ℝ)^(2*η)⌉₊ X).card r := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : 0 < r/10000 := by positivity
  have logs := (isLittleO_log_rpow_rpow_atTop 1 hd).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [lim.eventually (eventually_ge_atTop 1),
    lim.eventually ((tendsto_rpow_atTop he).eventually_ge_atTop 16),
    lim.eventually logs] with t ht big log
  change 1 ≤ (t:ℝ) at ht
  change 16 ≤ (t:ℝ)^η at big
  change ‖(Real.log (t:ℝ))^(1:ℝ)‖ ≤ 1*‖(t:ℝ)^(r/10000)‖ at log
  rw [one_mul,rpow_one,Real.norm_of_nonneg (log_nonneg ht),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at log
  obtain ⟨rank,sz,num⟩ := counts ht he small big rfl
  intro W X size
  exact rates ht hr cap rfl (big.trans (rpow_le_rpow_of_exponent_le ht
    (by linarith))) log rank sz (num X size)
end
end AHC.Tokens
