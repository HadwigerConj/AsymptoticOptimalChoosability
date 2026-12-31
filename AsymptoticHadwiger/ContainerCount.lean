import AsymptoticHadwiger.ContainerAlgorithm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}

open Real
variable {B : ℝ}

def records (U : Finset V) (B : ℝ) := U.powerset.filter fun J => (J.card:ℝ) ≤ B

omit [DecidableEq V] in
theorem record_count (U : Finset V) (pq : 0 < q) (small : q ≤ 1) (nn : 0 ≤ B) :
    log (((records U B).card:ℝ)+2) ≤ 2 + U.card*q + B*(-log q) := by
  have sub : records U B ⊆ U.powerset := filter_subset _ _
  have eq : mass q U.powerset = (1+q)^U.card := by
    simpa only [prod_const,mass] using (prod_one_add (f:=fun _ => q) U).symm
  have bound : (records U B).card * q^B ≤ (1+q)^U.card := by
    rw [← eq]
    apply le_trans _ (mass_mono pq.le sub)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro E e
    exact (Real.rpow_le_rpow_of_exponent_ge pq small (mem_filter.mp e).2).trans_eq
      (Real.rpow_natCast _ _)
  have pow : (1:ℝ) ≤ (1+q)^U.card := one_le_pow₀ (by linarith)
  have low : q^B ≤ 1 := Real.rpow_le_one pq.le small nn
  have prod : ((records U B).card+2:ℝ)*q^B ≤ 3*(1+q)^U.card := by
    linarith only [bound,pow,low]
  have compare := Real.log_le_log (by positivity) prod
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow pq,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow] at compare
  linarith only [compare,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+q))
      (Nat.cast_nonneg (α:=ℝ) U.card)]
end
end AHC.Containers
