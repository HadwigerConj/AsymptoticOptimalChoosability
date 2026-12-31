import AsymptoticHadwiger.TokenRounding
import AsymptoticHadwiger.ContainerCount
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}

open Real
variable {N : ℕ} {η δ : ℝ}

def budget (m N : ℕ) (q : ℝ) : ℝ := 16*m*(m+1:ℝ)*q*N

structure Estimates (t m N : ℕ) (r : ℝ) : Prop where
  large : 1 ≤ (t:ℝ)
  rank : 0 < m
  params : Parameters m (rate t r) (1/(4*(m+1:ℝ)))
  size : (t:ℝ)^(-r/500)*N ≤ t
  count : 2 + N*rate t r + budget m N (rate t r)*(-log (rate t r)) ≤ (t:ℝ)^(1-9*r/500)

theorem rates (ht : 1 ≤ (t:ℝ)) (hr : 0 < r) (cap : r ≤ 1) (d : δ = r/10000)
    (big : 16 ≤ (t:ℝ)^δ) (logs : log t ≤ (t:ℝ)^δ)
    (rank : 0 < m) (sz : (m:ℝ)+1 ≤ (t:ℝ)^δ) (size : (N:ℝ) ≤ (t:ℝ)^(1+δ)) :
    Estimates t m N r := by
  have pt := zero_lt_one.trans_le ht
  have pq : 0 < rate t r := rpow_pos_of_pos pt _
  have nn := Nat.cast_nonneg (α:=ℝ) m
  have small : rate t r ≤ 1/(4*(m+1:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ rate t r*((t:ℝ)^δ*(t:ℝ)^δ) := by gcongr; linarith only [big]
      _ ≤ 1 := by
        unfold rate
        rw [← rpow_add pt,← rpow_add pt]
        apply rpow_le_one_of_one_le_of_nonpos ht
        linarith
  refine ⟨ht,rank,⟨pq,small,by rw [mul_one_div_cancel (by positivity)]⟩,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ (t:ℝ)^(-r/500))).trans
    rw [← rpow_add pt]
    exact (rpow_le_rpow_of_exponent_le ht (by linarith : -r/500+(1+δ) ≤ 1)).trans_eq (rpow_one _)
  have logq : -log (rate t r) ≤ (t:ℝ)^δ := by
    unfold rate
    rw [log_rpow pt]
    linarith only [logs,log_nonneg ht,mul_le_mul_of_nonneg_right cap (log_nonneg ht)]
  let a := 1-9*r/500-δ
  have p : 0 ≤ (t:ℝ)^a := by positivity
  have two : 2 ≤ (t:ℝ)^a := by
    apply le_trans (by norm_num : (2:ℝ) ≤ 16)
    exact big.trans (rpow_le_rpow_of_exponent_le ht (by unfold a; linarith))
  have one : N*rate t r ≤ (t:ℝ)^a := by
    apply (mul_le_mul_of_nonneg_right size pq.le).trans
    unfold rate
    rw [← rpow_add pt]
    exact rpow_le_rpow_of_exponent_le ht (by unfold a; linarith)
  have last : budget m N (rate t r)*(-log (rate t r)) ≤ (t:ℝ)^a := by
    apply (mul_le_mul_of_nonneg_left logq (by unfold budget; positivity)).trans
    calc
      _ ≤ (t:ℝ)^δ*(t:ℝ)^δ*(t:ℝ)^δ*rate t r*(t:ℝ)^(1+δ)*(t:ℝ)^δ := by
        unfold budget
        have z : (m:ℝ) ≤ (t:ℝ)^δ := by linarith only [sz]
        gcongr
      _ ≤ _ := by
        unfold rate
        simp only [← rpow_add pt]
        exact rpow_le_rpow_of_exponent_le ht (by unfold a; linarith)
  calc
    _ ≤ (t:ℝ)^a*(t:ℝ)^δ := by
      linarith only [two,one,last,p,mul_le_mul_of_nonneg_left big p]
    _ = _ := by rw [← rpow_add pt]; unfold a; rw [sub_add_cancel]
end
end AHC.Tokens
