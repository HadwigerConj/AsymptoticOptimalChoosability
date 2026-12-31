import AsymptoticHadwiger.LocalConcentrate
import AsymptoticHadwiger.RecordParameters

namespace AHC.Local
open Finset Coin Cells Real
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] [DecidableEq ι] {F : SimpleGraph V}
  {r n : ℕ} {D ε : ℝ} {I : Finset ι} {p : ι → ℝ} {f : ι → Finset V}
  {E : Finset ι → V → Prop} {L : V → Finset β} {A : Finset β}

open Filter

theorem log_budget (s : ℕ) {K b : ℝ} (k : 0 < K) (a : 0 < b) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ K*(log t)^s → ∀ n : ℕ, t ≤ n →
      log 4 + ((r+r:ℕ):ℝ)*log (1+(t:ℝ)^b) ≤ ε*n/8 := by
  let C := log 4 + 2*K*(1+b)
  have l4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have c : 0 < C := by unfold C; positivity
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have sm := (isLittleO_log_rpow_rpow_atTop ((s+1:ℕ):ℝ) (zero_lt_one : (0:ℝ)<1)).def
    (div_pos e (show 0 < 8*C by positivity))
  filter_upwards [lim.eventually sm, Records.log_times.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with t short big ht
  intro r h n tn
  have tp : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have p : 1 ≤ (t:ℝ) := by linarith only [tp]
  have u := zero_lt_one.trans_le p
  change 1 ≤ log (t:ℝ) at big
  change ‖(log (t:ℝ))^((s+1:ℕ):ℝ)‖ ≤ _ * ‖(t:ℝ)^(1:ℝ)‖ at short
  have lp := zero_lt_one.trans_le big
  rw [rpow_natCast,rpow_one,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg u.le,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at short
  have q : log (1+(t:ℝ)^b) ≤ (1+b)*log t := by
    have one := one_le_rpow p a.le
    have bnd : 1+(t:ℝ)^b ≤ (t:ℝ)*(t:ℝ)^b := by
      nlinarith only [one,mul_le_mul_of_nonneg_right tp (zero_le_one.trans one)]
    apply (log_le_log (by positivity) bnd).trans
    rw [log_mul u.ne' (by positivity),log_rpow u]
    exact le_of_eq (by ring)
  have term := mul_le_mul (add_le_add h h) q (log_nonneg
    (le_add_of_nonneg_right (by positivity))) (by positivity)
  have base := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := s+1) big) l4
  have step := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr tn) e.le
  unfold C at short
  rw [pow_succ] at short base
  rw [Nat.cast_add]
  linarith only [term,base,step,short]

end
end AHC.Local
