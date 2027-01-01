import AsymptoticHadwiger.ErrorConcentration
import AsymptoticHadwiger.ErrorRoundEstimates
import AsymptoticHadwiger.ColouringTheorems

/-! Uniform rounding at the threshold (17.5). -/
namespace AHC.Quantitative
open Real Schedule
noncomputable section
open scoped Classical
variable {x b : ℝ} {t : ℕ} {u : Schedule}

theorem Parameters.round_bounds (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) (hb : Size (capital x) b 100000) (i : Fin u.L) :
    u.Bounds i t b := by
  have s := p.scales hx
  have B := budget hx ht
  obtain ⟨k,w,n,a,c⟩ := s.reserve B i
  have g : 1/log (log t) ≤ 1-u.r i/100 := by
    linarith only [B.lower ((s.ratio i).div (s.num 1000)),u.r_le i]
  have cost := B.part_cost (((s.num 3).mul hb).mono (by decide))
    ((s.num 1).mono (by decide)) g
  rw [one_mul] at cost
  exact ⟨hb.pos,B.pos,s.limit_cap B i,s.erasure B i,s.second B i,k,w,n,a,c,cost,
    s.round_loss B i,p.final_neighbours hx ht i⟩

/-- Input to the deterministic activation and colouring algorithm. -/
def PreparedLists (x : ℝ) (t : ℕ) {u : Schedule} (A : u.Timing) (b : ℝ) : Prop :=
  ∀ {V C : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V), HadAtMost G t →
    ∀ lists : V → Finset C, (∀ v, (lists v).card = u.listSize (coeff x) t) →
      Nonempty (A.Input G lists (coeff x) t b)

/-- At every precision, prepared lists of bounded locality suffice. -/
theorem Parameters.colour (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) {A : u.Timing}
    (tol : Size (capital x) A.tolerance 10000) (hb : Size (capital x) b 100000)
    (prepare : PreparedLists x t A b) : FiniteBound x t := by
  have xp : 1200 ≤ x := by linarith
  have s := p.scales hx
  have B := budget hx ht
  have big : 1 ≤ u.ε*t := by
    exact (div_le_iff₀' u.positive).mp
      ((B.upper s.epsilon.recip).trans (B.log_le.trans (log_le_self (Nat.cast_nonneg _))))
  have cheap : Timing.Input.Affordable A t b := by
    have h := B.part_cost (hb.mono (by decide))
      (((tol.pow 2).div (s.num 32)).mono (by decide)) (B.lower (s.num 1))
    simpa only [rpow_one,neg_mul,Timing.Input.Affordable] using h
  obtain ⟨low,hi⟩ := coeff_range xp
  have lo : 1 ≤ coeff x := by linarith only [low]
  intro V _ G minor
  have h : Choosable G (u.listSize (coeff x) t) := by
    apply finite_lists
    intro C _ _ lists size
    obtain ⟨T⟩ := prepare G minor lists size
    exact T.colour lo hi hb.pos cheap big (T.rounds lo hi minor (p.round_bounds hx ht hb))
  have z : 0 ≤ coeff x+1000*u.ξ := by linarith only [lo,u.pos]
  have bnd : (u.listSize (coeff x) t:ℝ) ≤ (coeff x+1000*u.ξ)*t :=
    Nat.floor_le (mul_nonneg z (Nat.cast_nonneg _))
  rw [p.accuracy] at bnd
  exact (Nat.cast_le.mpr (listChromatic_le_iff.mpr h)).trans
    (bnd.trans (mul_le_mul_of_nonneg_right (coeff_slack xp) (Nat.cast_nonneg _)))

end
end AHC.Quantitative
