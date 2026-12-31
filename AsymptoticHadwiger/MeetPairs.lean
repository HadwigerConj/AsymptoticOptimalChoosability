import AsymptoticHadwiger.MissingColours

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}

/-- Number of common neighbours sufficient to meet all ordered
pair requests in the contraction argument of Norin and Postle. -/
def quota (m : ℕ) := ⌈(m:ℝ)*(2*log m+1)⌉₊

theorem quota_bound (pm : 0 < m) :
    (m:ℝ)*m*exp (-(quota m:ℝ)/m) < 1 := by
  have p : 0 < (m:ℝ) := by positivity
  apply (log_lt_log_iff (by positivity) one_pos).mp
  rw [log_mul (by positivity) (by positivity),log_mul p.ne' p.ne',log_exp,log_one]
  have h : -(quota m:ℝ)/m ≤ -(2*log m+1) := by
    rw [div_le_iff₀ p,neg_mul,mul_comm _ (m:ℝ)]
    exact neg_le_neg (Nat.le_ceil _)
  linarith

theorem meet_pairs [Fintype V] (p : 0 < m) (F : Fin m → Fin m → Finset V)
    (large : ∀ i j, quota m ≤ (F i j).card) :
    ∃ f : V → Fin m, ∀ i j, ∃ x ∈ F i j, f x = i := by
  obtain ⟨f,h⟩ := few_absent (univ : Finset (Fin m × Fin m))
    (fun e => F e.1 e.2) Prod.fst p (fun e _ => large e.1 e.2)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  have small := h.trans_lt (quota_bound p)
  refine ⟨f,?_⟩
  intro i j
  by_contra! fail
  have low := card_pos.mpr (show (univ.filter (fun e : Fin m × Fin m =>
    absent (F e.1 e.2) e.1 f)).Nonempty from ⟨(i,j),mem_filter.mpr ⟨mem_univ _,fail⟩⟩)
  exact small.not_ge (by exact_mod_cast low)
end
end AHC.Levels
