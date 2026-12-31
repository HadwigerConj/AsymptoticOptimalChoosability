import AsymptoticHadwiger.CellBalanced
import AsymptoticHadwiger.LocalRegions

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real Filter Local
variable [DecidableEq V] [Fintype V] {α K : ℝ}

theorem Scale.base (h : Scale t z) : 1 + t*z ≤ (t:ℝ)^3 := by
  have l : 1 ≤ z := by linarith only [h.large]
  have a : z ≤ (t:ℝ) := le_trans (by simpa using pow_le_pow_right₀ l (by decide : 1 ≤ 13)) h.small
  have b : 2 ≤ (t:ℝ) := by linarith only [a,h.large]
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg (t:ℝ))
  have e := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) t)
  nlinarith only [c,e,b,sq_nonneg ((t:ℝ)-2)]

theorem Scale.order (h : Scale t z) (degrees : Bounded G univ (t*z))
    (short : Short G r H) : log H.card ≤ 3*r*log t := by
  have p := h.pos
  have u := h.positive
  rcases H.eq_empty_or_nonempty with e|⟨x,m⟩
  · subst H
    simp only [card_empty,Nat.cast_zero,log_zero]
    exact mul_nonneg (by positivity) (log_natCast_nonneg _)
  have sub : H ⊆ disk G univ x r := by
    intro y a
    exact mem_disk.mpr ⟨mem_univ _,(short _ m _ a).steps (fun _ _ => mem_univ _)⟩
  have l := (Nat.cast_le.mpr (card_le_card sub)).trans
    (disk_upper degrees (by positivity) r (mem_univ x))
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,m⟩
  have le := log_le_log hp (l.trans (pow_le_pow_left₀ (by positivity) h.base r))
  rw [log_pow,log_pow] at le
  push_cast at le
  linarith only [le]

theorem scales (a : 0 < α) (s : 13*α ≤ 1) (p : 0 < K) :
    ∀ᶠ t : ℕ in atTop, Scale t ((t:ℝ)^α) ∧
      3*(K*log t)*log t < (t:ℝ)^α/64 := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have sm := (isLittleO_log_rpow_rpow_atTop 2 a).def
    (by positivity : 0 < 1/(1024+256*K))
  filter_upwards [lim.eventually sm,Records.log_times.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with t low l ht
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  change ‖(log (t:ℝ))^(2:ℝ)‖ ≤ 1/(1024+256*K)*‖(t:ℝ)^α‖ at low
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_natCast,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at low
  have hi : ((t:ℝ)^α)^13 ≤ t := by
    rw [← rpow_mul_natCast (by positivity)]
    exact (rpow_le_rpow_of_exponent_le one
      (show α*((13:ℕ):ℝ) ≤ (1:ℝ) by push_cast; linarith only [s])).trans (rpow_one _).le
  have b : log t ≤ log t ^ 2 := by nlinarith only [l]
  have f : 0 < K*(log t)^2 := mul_pos p (pow_pos (zero_lt_one.trans_le l) _)
  refine ⟨⟨ht,l,?_,hi⟩,?_⟩ <;> linarith only [b,low,f,l]

theorem Scale.region (h : Scale t z) (minor : HadAtMost G t)
    (degrees : Bounded G univ (t*z)) (short : Short G r H) (diam : (r:ℝ) ≤ K*log t)
    (small : 3*(K*log t)*log t < z/64) (large : t*z^100 < H.card) :
    Balanced G H (t/z^2) := by
  apply h.cut minor (degrees.sub (subset_univ H)) large
  exact (h.order degrees short).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left diam (by norm_num))
      (log_natCast_nonneg _)) small)

end
end AHC.Cells
