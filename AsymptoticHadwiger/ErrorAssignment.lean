import AsymptoticHadwiger.ErrorTiming
import AsymptoticHadwiger.ErrorLocalBudget
import AsymptoticHadwiger.WindowAssignment

/-! Assignment to windows with an explicit rate for the simultaneous tests. -/
namespace AHC.Quantitative
open Real Schedule Finset Levels
noncomputable section
open scoped Classical

variable {H K : ℝ} {t : ℕ} {u : Schedule} {A : u.Timing}
variable (s : Scales H u) (B : Budget H t)
include s

theorem assignment_rate (cl : Clock H A) : ∃ ρ : ℝ, Size H ρ 200 ∧ u.Rates A.ω ρ := by
  obtain ⟨j,_,b⟩ := exists_min_image univ u.margin ⟨u.first,mem_univ _⟩
  have a : Size H (u.margin j) 3 := (s.xi.mul (s.share j)).div (s.num 2)
  let z := min (A.ω^2/32) ((u.margin j)^2/64)
  have sz := ((cl.error.pow 2).div (s.num 32)).minimum ((a.pow 2).div (s.num 64))
  refine ⟨z,sz.mono (by decide),min_le_left _ _,fun i => ?_⟩
  have h : z ≤ (u.margin j)^2/64 := min_le_right _ _
  linarith only [h,pow_le_pow_left₀ a.pos.le (b i (mem_univ _)) 2]

include B

theorem slot_cost {ρ : ℝ} (rate : Size H ρ 200) :
    (Fintype.card u.Slot:ℝ)*((1+(t:ℝ))*exp (-(ρ*t))) ≤ exp (-(ρ/2*t)) := by
  have n : (Fintype.card u.Slot:ℝ) ≤ (u.L:ℝ)*u.maxB := by
    have b := sum_le_sum (s := univ) (fun i _ => u.B_max i)
    simpa [Schedule.Slot,Fintype.card_sigma] using (Nat.cast_le (α:=ℝ)).mpr b
  let C := 2*((u.L:ℝ)*u.maxB+1)
  have c : Size H C 5 := (s.num 2).mul ((s.count.mul s.max).add (s.num 1))
  have q := c.add (s.num 1)
  have g := rate.div (s.num 2)
  have h := B.log_gap q.pos g.pos (B.upper (q.div g))
    (show 1/log (log t) ≤ 1-0 by simpa using B.lower (s.num 1))
  rw [rpow_zero,mul_one,rpow_one] at h
  have b := B.time.le
  have f : (Fintype.card u.Slot:ℝ)*(1+t) ≤ C*t := by
    have a := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (Fintype.card u.Slot))
    unfold C
    linarith only [a,b,mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) t)]
  have ht := zero_lt_one.trans B.time
  have cp := c.pos
  have z : C*t ≤ exp (ρ/2*t) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul cp.ne' ht.ne']
    linarith only [h,log_le_self cp.le,mul_le_mul_of_nonneg_left B.log_one cp.le]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (f.trans z) (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem assign_windows (cl : Clock H A) (sk : Size H K 1000) (h : u.Spaced) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {D r : ℕ} (G F : SimpleGraph V)
      (l : V → ℕ), Levelled (u.scales D) G l t → Cells.Bounded F univ ((t:ℝ)^A.exponent) →
      (r:ℝ) ≤ K*log t → ∀ C : u.Checks V t, C.Nearby G F l A.M r →
        ∃ z, u.Satisfies C G l A.M A.ω z := by
  obtain ⟨ρ,sr,rate⟩ := assignment_rate s cl
  have loss (i : Fin u.L) : (t:ℝ)^(1-9*u.r i/500) ≤ ρ*t := by
    have a := B.compare sr.pos (B.upper sr.recip)
      (show 1/log (log t) ≤ 1-(1-9*u.r i/500) by
        linarith only [B.lower ((s.ratio i).div (s.num 100)),u.r_pos i])
    simpa only [rpow_one] using a
  have over := slot_cost s B sr
  have bound := local_budget s B 1 (by decide) (sk.mono (by decide)) (cl.degree.mono (by decide))
    (((s.num 4).mul sr).mono (by decide))
  have tp := B.pos
  have p := A.exponent_pos
  have o := A.pos
  have small := A.tiny
  have mix := A.mix
  intro V _ _ D r G F l level deg rad C near
  obtain ⟨draw⟩ := u.assign h level tp
  apply Local.avoid draw _ deg (by positivity) (C.local near)
    (C.total h level tp draw o small mix rate loss over)
  have a := bound r (by simpa using rad) t le_rfl
  linarith only [a]

end
end AHC.Quantitative
