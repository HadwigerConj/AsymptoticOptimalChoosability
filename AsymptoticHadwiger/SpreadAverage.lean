import AsymptoticHadwiger.SpreadCover
import AsymptoticHadwiger.OptimalRows
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {S : Names} {D : Finset Names} {μ : Names → ℝ} {g : ℕ → ℝ}
  {R : Names → Prop} {K L z s : ℝ}

/-- Average equal-mass covers, forbidding a set once half of its final
allowance has been used. -/
theorem Robust.spread (rob : Robust S R g K D (s*z) (2*K*(L^2*z)))
    {r : ℕ} (size : ∀ I ∈ D, 2 ≤ I.card ∧ I.card ≤ r) (len : ∀ Q, R Q → (Q.card:ℝ) ≤ L)
    (hs : 0 < s) (one : s ≤ 1) (hz : 0 ≤ z) (small : L*z ≤ 1) (pos : 0 ≤ K) :
    ∃ μ, FixedMass S R g K μ ∧ ∀ I ∈ D, throughSet S μ I ≤ price s I := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*K/s^r)
  have mp : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have cap (I) (h : I ∈ D) : 2*K ≤ m * price s I := by
    apply ((div_lt_iff₀ (by positivity : 0 < s^r)).mp hm).le.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le one
      ((Nat.sub_le _ _).trans (size _ h).2)) mp.le
  obtain ⟨μ,h,b⟩ := rob.stack (fun I l => (size _ l).1) len hz small pos mp cap m le_rfl
  refine ⟨(m:ℝ)⁻¹ • μ,?_,?_⟩
  · have a := h.scale (inv_nonneg.mpr mp.le)
    rwa [inv_smul_smul₀ mp.ne',inv_mul_cancel_left₀ mp.ne'] at a
  intro I hI
  rw [through_scale,inv_mul_le_iff₀ mp]
  exact b I hI

theorem ExactRows.pad (r : ExactRows p d μ) (k : value p d ≤ K) :
    ∃ ν, FixedMass d.live (Row p d) (due p d) K ν := by
  let a := K - value p d
  have nn : 0 ≤ a := sub_nonneg.mpr k
  let ν := fun Q : Names => μ Q + if Q = ∅ then a else 0
  refine ⟨ν,?_,?_,?_,?_⟩
  · intro Q h
    unfold ν
    exact add_nonneg (r.nn _ h) (by split; exact nn; exact le_rfl)
  · intro Q h nz
    by_cases e : Q = ∅
    · subst Q
      exact row_empty p d
    exact r.support Q h (by simpa [ν,e] using nz)
  · simp [ν,sum_add_distrib,r.total,a]
  · intro i hi
    rw [← r.marginal _ hi]
    apply sum_congr rfl
    intro Q _
    by_cases e : Q = ∅
    · simp [e]
    simp [ν,e]

theorem FixedMass.mono {R' : Names → Prop} (h : FixedMass S R g K μ)
    (sub : ∀ Q, R Q → R' Q) : FixedMass S R' g K μ :=
  ⟨h.nn,fun Q a n => sub Q (h.support Q a n),h.total,h.exactAt⟩

end
end AHC.State
