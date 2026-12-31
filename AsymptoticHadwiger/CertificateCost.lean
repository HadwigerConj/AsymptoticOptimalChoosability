import AsymptoticHadwiger.InitialState
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

/-- Double-count all charged incidences on a specified set. -/
theorem total_incidence (p : Params) (S : Names) (E : Images)
    (size : ∀ I ∈ E, I.card ≤ p.R) :
    ∑ x ∈ S, incidence p.q x E ≤ p.R * cost p.q E := by
  induction E using Multiset.induction_on with
  | empty => simp [incidence,cost]
  | cons I E ih =>
    have b := ih (fun _ hi => size _ (Multiset.mem_cons_of_mem hi))
    have c : ((S ∩ I).card : ℝ) ≤ p.R :=
      Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (size I (by simp)))
    have h : 0 ≤ price p.q I := pow_nonneg p.hq _
    simp only [incidence,cost,Multiset.map_cons,Multiset.sum_cons,sum_add_distrib,
      sum_ite_mem,sum_const,nsmul_eq_mul,mul_add] at b ⊢
    exact add_le_add (mul_le_mul_of_nonneg_right c h) b

theorem Valid.cert_cost (v : Valid p F U d) :
    (d.cert.card : ℝ) * p.ρ ≤ p.R * cost p.q d.E := by
  have b := total_incidence p d.cert d.E (fun I hi => (v.images I hi).2.2)
  apply le_trans _ b
  simpa using sum_le_sum (s := d.cert) (fun i h => (v.cert i h).2.2.le)

/-- Absorb the certificate reward directly in the image penalty. -/
theorem Valid.score_bound (v : Valid p F U d)
    (rho : 0 < p.ρ) (small : 2 * p.R ≤ p.β * p.ρ) :
    score p U d ≤ value p d + 2 * p.β * U.card := by
  have nn : 0 ≤ cost p.q d.E :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.hq _))
      (cost_lower p d.E (fun I h => (v.images I h).2.2))
  have pay : 2 * (d.cert.card : ℝ) ≤ p.β * cost p.q d.E := by
    apply le_of_mul_le_mul_right _ rho
    linarith only [v.cert_cost,mul_le_mul_of_nonneg_right small nn]
  unfold score value
  linarith only [pay,mul_nonneg p.hb.le (Nat.cast_nonneg (α := ℝ) d.live.card),
    mul_nonneg p.hb.le (Nat.cast_nonneg (α := ℝ) d.O.card),
    mul_nonneg p.hx (Nat.cast_nonneg (α := ℝ) d.marks.card),
    mul_nonneg p.ha (Nat.cast_nonneg (α := ℝ) d.A.card)]

end
end AHC.State
