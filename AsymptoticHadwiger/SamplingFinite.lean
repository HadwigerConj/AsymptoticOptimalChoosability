import AsymptoticHadwiger.SamplingPowers
import AsymptoticHadwiger.DualBox
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}

variable {ι : Type} {L : Finset ι} {W' : ι → Names} {D' : ι → Finset Names}

theorem draw_size (hz : 3000 ≤ z) :
    (3:ℝ) * ⌈z^80⌉₊ ≤ 4*z^80 := by
  have pz : 0 < z := by linarith
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ z^80),
    power_large hz (by decide : 0 < 80)]

theorem sample_space (hz : 3000 ≤ z) (len : (L.card:ℝ) ≤ z^2)
    (size : (B.card:ℝ) ≤ z) :
    B.card + L.card * (3*⌈z^80⌉₊) ≤ ⌊z^90⌋₊ := by
  have pz : 0 < z := by linarith
  apply Nat.le_floor
  push_cast
  have h := mul_le_mul len (draw_size hz) (by positivity) (by positivity)
  rw [mul_left_comm (z^2),← pow_add] at h
  linarith only [h,size,power_gap hz (by decide : 1 < 90) (by norm_num : (2:ℝ) ≤ 3000),
    power_gap hz (by decide : 2+80 < 90) (by norm_num : (8:ℝ) ≤ 3000)]

theorem sample_many (hz : 3000 ≤ z) (h : Extremal p F U d)
    (nr : 0 ≤ p.ρ) (hr : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z)
    (small : (U.card:ℝ) ≤ z^1001)
    (initial : Sampled d p.q (z^120) B) (few : (2:ℝ)^B.card ≤ z)
    (len : (L.card:ℝ) ≤ z^2)
    (r : ∀ i ∈ L, Region d (W' i) (z^940))
    (large : ∀ i ∈ L, ∀ T ∈ D' i, T ⊆ W' i ∧ z^940 ≤ T.card)
    (count : ∀ i ∈ L, ((D' i).card:ℝ) ≤ z^2000) :
    Joint d p.q (z^120) L W' D' B (4*z^80) := by
  have pz : 0 < z := by linarith
  have f : Availability d p.q (z^120) z (z^400) ⌊z^90⌋₊ :=
    choices hz h (by positivity) le_rfl nr hr rank (by decide) (by decide)
  have w (i) (m : i ∈ L) : ((W' i).card:ℝ) ≤ z^1001 := by
    have j : (W' i) ⊆ U :=
      (r i m).sub.trans (subset_union_left.trans h.toValid.live_sub)
    exact (Nat.cast_le.mpr (card_le_card j)).trans small
  have sz : (B.card:ℝ) ≤ z := by
    have s : (B.card:ℝ) < 2^B.card := by exact_mod_cast Nat.lt_two_pow_self (n := B.card)
    exact s.le.trans few
  exact f.joint r large (by positivity : 0 < 1/z^70)
    (fun i m => margin hz (w i m)) (fun i m => tries hz (w i m) (count i m))
    (initial.start few zero_le_one) (sample_space hz len sz) _ (draw_size hz)
end
end AHC.State.Sample
