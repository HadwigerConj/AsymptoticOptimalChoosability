import AsymptoticHadwiger.Slack
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}


def removes (e : α → Names) : α ⊕ ℕ → Names := Sum.elim e (fun v => {v})

def rate (F : Finset α) (e : α → Names) (a : α → ℝ) (τ l : ℝ) : α ⊕ ℕ → ℝ :=
  Sum.elim (fun i => τ/l * a i) (fun v => τ - τ/l * degree F e a {v})

theorem rate_sum (F : Finset α) (V : Names) (e : α → Names) (a : α → ℝ) (τ l : ℝ)
    (P : Names → Prop) :
    hazard (F.disjSum V) (rate F e a τ l) (fun j => P (removes e j)) =
    τ/l * hazard F a (fun i => P (e i)) +
    ∑ v ∈ V, (τ - τ/l * degree F e a {v}) * flag (P {v}) := by
  simp only [hazard,sum_disjSum,rate,removes,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]

theorem Slack.rates (h : Slack V F e a r q l) (nt : 0 ≤ τ) (pl : 0 < l) :
    Rates (F.disjSum V) (rate F e a τ l) (removes e) V τ (τ*q) := by
  have k := div_nonneg nt pl.le
  have eq := div_mul_cancel₀ τ pl.ne'
  constructor
  · rintro (i|v) m
    · exact mul_nonneg k (h.nn i (inl_mem_disjSum.mp m))
    have b : degree F e a {v} ≤ l := by simpa [price] using h.bound _ (singleton_nonempty v)
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left b k).trans eq.le)
  · intro v hv
    rw [rate_sum F V e a τ l (fun B => v ∈ B),← degree_single]
    simp [flag,mul_ite,hv]
  · intro v _ w _ n
    rw [rate_sum F V e a τ l (fun B => v ∈ B ∧ w ∈ B),← degree_pair]
    have z (x : ℕ) : ¬ (v ∈ ({x} : Names) ∧ w ∈ ({x} : Names)) := by
      simp only [mem_singleton]
      exact fun t => n (t.1.trans t.2.symm)
    simp only [flag_false (z _),mul_zero,sum_const_zero,add_zero]
    have b : degree F e a {v,w} ≤ l*q := by
      simpa [price,n] using h.bound _ (insert_nonempty v {w})
    exact (mul_le_mul_of_nonneg_left b k).trans (by rw [← mul_assoc,eq])

theorem Slack.removes_rank (h : Slack V F e a r q l) (hr : 1 ≤ r) :
    ∀ j ∈ F.disjSum V, (removes e j).card ≤ r := by
  rintro (i|v) m
  · exact (h.rank i (inl_mem_disjSum.mp m)).2
  simpa [removes] using hr
end
end AHC.Matching
