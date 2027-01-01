import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.CountRecords

/-! Uniform tuple lengths and the overhead in Lemma 25. -/
namespace AHC.Quantitative
open Real Records Finset
noncomputable section
open scoped Classical
variable {H F K D γ : ℝ} {u : Schedule} {k t : ℕ}

theorem Size.abs_log {a : ℝ} {n : ℕ} (s : Size H a n) : |log a| ≤ a + 1/a := by
  have p := s.pos
  have l := log_le_self (one_div_pos.mpr p).le
  rw [one_div,log_inv] at l
  rw [one_div]
  exact abs_le.mpr ⟨by linarith only [l,p],by linarith only [log_le_self p.le,inv_pos.mpr p]⟩

variable (s : Scales H u) (B : Budget H t)
include s B

theorem overhead_bound (sk : Size H (k:ℝ) 2) (sf : Size H F 10) (sc : Size H K 20)
    (g : Size H γ 2) : K*(F*log t)^entries k t ≤ (t:ℝ)^γ := by
  have m := (sc.add sc.recip).add ((((s.num 4).mul sk).add (s.num 1)).mul
    ((sf.add sf.recip).add (s.num 1)))
  have up : multiplier k K F ≤ log (log t) := by
    apply le_trans _ (B.upper m)
    exact add_le_add sc.abs_log (mul_le_mul_of_nonneg_left
      (add_le_add sf.abs_log le_rfl) (by positivity))
  have big := B.log_one
  have h : 1 ≤ log (log t) := by linarith only [B.large]
  have p := sf.pos
  have q := sc.pos
  have v := zero_lt_one.trans B.time
  have a := B.log_pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow v]
  refine (overhead_log k p q big h).trans ?_
  have z := zero_lt_one.trans_le h
  calc
    _ ≤ log (log t)*(log (log t))^2 := mul_le_mul_of_nonneg_right up (sq_nonneg _)
    _ ≤ 1/log (log t)*log t := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ z]
      linarith only [B.log_four,show 0 ≤ (log (log t))^4 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right (B.lower g) a.le

theorem decay_bound (hk : 2 ≤ k) (sd : Size H D 4) :
    2*D*168*log t*factor k^entries k t ≤ 1 := by
  have pd := sd.pos
  have h := B.log_one
  have large := (B.upper (((s.num 2).mul sd).mul (s.num 168))).trans B.log_le
  have pl := zero_lt_one.trans_le h
  have pk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have p := (factor_range hk).1
  have decay : factor k^entries k t ≤ ((log t)^2)⁻¹ := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_inv,log_pow,Nat.cast_ofNat]
    have le : log (factor k) ≤ -1/(2*k) := by
      have z := log_le_sub_one_of_pos p
      rw [show factor k - 1 = -1/(2*k) by unfold factor; ring] at z
      exact z
    apply (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [show 4*(k:ℝ)*log (log t) ≤ (entries k t:ℝ) from Nat.le_ceil _]
  apply (mul_le_mul_of_nonneg_left decay (by positivity)).trans
  rw [← div_eq_mul_inv,div_le_one (by positivity),pow_two]
  exact mul_le_mul_of_nonneg_right large pl.le

theorem records_ready (sk : Size H (k:ℝ) 2) (hk : 2 ≤ k)
    {σ : ℝ} (ss : Size H σ 3) (sg : Size H γ 2) (high : γ < 1) :
    (t:ℝ) ≤ 16/σ*width σ t ∧ 8*(width σ t:ℝ) ≤ σ*t ∧
      Data.Ready k (width σ t) (holes γ t) (entries k t) (bound 168 t) := by
  have hs := ss.pos
  have low := sg.pos
  have sd := (s.num 16).div ss
  have pd := sd.pos
  have pc : (0:ℝ) < 168 := by norm_num
  have ht := B.time.le
  have large := (B.upper sd).trans (B.log_le.trans (log_le_self (Nat.cast_nonneg _)))
  have len : 1 ≤ log (log t) := by linarith only [B.large]
  have dec := decay_bound s B hk sd
  have q := ((s.num 2).mul sd).mul (((s.num 4).mul sk).add (s.num 1))
  have step := B.polylog q.recip.pos (B.upper q.recip.recip) (B.upper (s.num 1)) (B.lower sg)
  rw [rpow_one,one_div,le_inv_mul_iff₀ q.pos,mul_assoc] at step
  have a := (mul_le_mul_of_nonneg_left ((entries_upper k len).trans
    (mul_le_mul_of_nonneg_left B.log_le (by positivity))) (by positivity : 0 ≤ 2*(16/σ))).trans step
  have n := entries_lower (t:=t) hk len
  obtain ⟨bp,big,upper⟩ := width_bounds hs large
  have slack := hole_bound pd ht low high big a
  have near : holes γ t ≤ width σ t :=
    (show holes γ t ≤ 1+holes γ t by omega).trans
      ((Nat.le_mul_of_pos_left _ n).trans slack)
  refine ⟨big,upper,bp,hk,near,slack,?_⟩
  have pos := (factor_range hk).1
  have step : 168*t*log t ≤ 168*(16/σ*width σ t)*log t :=
    mul_le_mul (mul_le_mul_of_nonneg_left big pc.le) le_rfl (log_natCast_nonneg _)
      (by positivity)
  apply (mul_le_mul_of_nonneg_right step (pow_nonneg pos.le (entries k t))).trans
  linarith only [mul_le_mul_of_nonneg_right dec (Nat.cast_nonneg (α:=ℝ) (width σ t))]

theorem count (sk : Size H (k:ℝ) 2) (hk : 2 ≤ k) {σ : ℝ} (ss : Size H σ 3)
    (sg : Size H γ 2) (high : γ < 1) :
    ∀ {V : Type} [DecidableEq V] {n : ℕ} (a : Data V n),
      Hypotheses a t k σ γ 168 (log t) → (n:ℝ) ≤ (t:ℝ)^γ*a.U.card := by
  have pc : (0:ℝ) < 168 := by norm_num
  have sd := (s.num 16).div ss
  have pd := sd.pos
  have cfg := records_ready s B sk hk ss sg high
  have overhead := overhead_bound s B sk (((s.num 168).mul sd).mono (by decide))
    ((((s.num 4).mul sd).mul (((s.num 2).mul sd).add (s.num 1))).mono (by decide)) sg
  intro V _ n a u
  obtain ⟨big,upper,r⟩ := cfg
  have ok : a.Valid k t (width σ t) (holes γ t) (bound 168 t) := by
    refine ⟨u.order,u.out,u.sub,u.size,u.pieces,
      fun i v m => Nat.le_floor (u.dense i v m),
      fun i j ij v m => Nat.le_floor (u.still i j ij v m),?_⟩
    intro i
    have z := u.few i
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [z,upper]
  exact estimate pc pd r.pos big overhead (ok.total r)

end
end AHC.Quantitative
