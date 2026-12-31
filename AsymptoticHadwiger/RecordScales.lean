import AsymptoticHadwiger.RecordOverhead
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}

open Real Filter
variable {D F K ε : ℝ}


variable {h : ℕ}

def width (σ : ℝ) (t : ℕ) := ⌊σ*t/8⌋₊
def holes (γ : ℝ) (t : ℕ) := ⌊(t:ℝ)^(1-γ)⌋₊
def bound (C : ℝ) (t : ℕ) := C*t*log t

theorem width_bounds (hs : 0 < σ) (large : 16/σ ≤ (t:ℝ)) :
    0 < width σ t ∧ (t:ℝ) ≤ 16/σ*width σ t ∧ 8*(width σ t:ℝ) ≤ σ*t := by
  have c := (div_le_iff₀ hs).mp large
  have lo : σ*t/8 < (width σ t:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨Nat.floor_pos.mpr (by linarith only [c]),?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith only [lo,c]
  unfold width
  linarith only [Nat.floor_le (show 0 ≤ σ*t/8 by positivity)]

theorem hole_bound (pd : 0 < D) (ht : 1 ≤ (t:ℝ)) (_low : 0 < γ) (high : γ < 1)
    (big : (t:ℝ) ≤ D*b) (allow : 2*D*l ≤ (t:ℝ)^γ) :
    l*(1+holes γ t) ≤ b := by
  have pos := zero_lt_one.trans_le ht
  have nn : 1 ≤ (t:ℝ)^(1-γ) := one_le_rpow ht (by linarith)
  have floor : (holes γ t:ℝ) ≤ (t:ℝ)^(1-γ) := Nat.floor_le (zero_le_one.trans nn)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ pd
  calc
    _ ≤ 2*D*l*(t:ℝ)^(1-γ) := by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add nn floor)
        (mul_nonneg pd.le (Nat.cast_nonneg (α:=ℝ) l))]
    _ ≤ (t:ℝ)^γ*(t:ℝ)^(1-γ) :=
      mul_le_mul_of_nonneg_right allow (zero_le_one.trans nn)
    _ = (t:ℝ) := by rw [← rpow_add pos,show γ+(1-γ) = 1 by ring,rpow_one]
    _ ≤ _ := big

theorem ready (hs : 0 < σ) (hk : 2 ≤ k) (pc : 0 < C) (low : 0 < γ) (high : γ < 1) :
    ∀ᶠ t : ℕ in atTop,
      (t:ℝ) ≤ 16/σ*width σ t ∧ 8*(width σ t:ℝ) ≤ σ*t ∧
      Data.Ready k (width σ t) (holes γ t) (entries k t) (bound C t) := by
  have pd : 0 < 16/σ := by positivity
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop 1,lim.eventually_ge_atTop (16/σ),
    (tendsto_log_atTop.comp log_times).eventually_ge_atTop 1,allowance k pd low,decay hk pc pd] with t ht large len a dec
  have n := entries_lower (t:=t) hk len
  obtain ⟨bp,big,upper⟩ := width_bounds hs large
  have slack := hole_bound pd ht low high big a
  have near : holes γ t ≤ width σ t :=
    (show holes γ t ≤ 1+holes γ t by omega).trans
      ((Nat.le_mul_of_pos_left _ n).trans slack)
  refine ⟨big,upper,bp,hk,near,slack,?_⟩
  have pos := (factor_range hk).1
  have step : C*t*log t ≤ C*(16/σ*width σ t)*log t :=
    mul_le_mul (mul_le_mul_of_nonneg_left big pc.le) le_rfl (log_natCast_nonneg _)
      (by positivity)
  apply (mul_le_mul_of_nonneg_right step (pow_nonneg pos.le (entries k t))).trans
  linarith only [mul_le_mul_of_nonneg_right dec (Nat.cast_nonneg (α:=ℝ) (width σ t))]

theorem bin_count (bp : 0 < b) (big : (t:ℝ) ≤ D*b) :
    ((2*t/b + 1:ℕ):ℝ) ≤ 2*D+1 := by
  have a : ((2*t/b:ℕ):ℝ)*b ≤ 2*t := by exact_mod_cast Nat.div_mul_le_self (2*t) b
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add ?_ le_rfl
  apply le_of_mul_le_mul_right _ (by exact_mod_cast bp : (0:ℝ) < b)
  linarith only [a,big]
end
end AHC.Records
