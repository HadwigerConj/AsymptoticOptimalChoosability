import AsymptoticHadwiger.ColourParts
import AsymptoticHadwiger.LocalRegions
import AsymptoticHadwiger.LevelEstimates

namespace AHC.Local
open Finset Coin Cells
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {r d l n t : ℕ} {D ζ : ℝ} {f : V → Finset V} {x y z : V} {H : Finset V}
  {L : V → Finset β} {A : Finset β}

open Filter Real

theorem colour_partitions {K b ω : ℝ} (k : 0 < K) (a : 0 < b) (o : 0 < ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ K*log t →
      ∃ d : ℕ, (d:ℝ) ≤ C*(log t)^2 ∧
        ∀ {V β : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
          HadAtMost G t → Bounded G univ ((t:ℝ)^b) →
          ∀ n : ℕ, t ≤ n → n ≤ 5*t → ∀ L : V → Finset β, (∀ x, (L x).card = n) →
            ∃ P, GoodParts G L r d t ω P := by
  obtain ⟨M,m,h⟩ := local_partition (show 0 < ω/10 by positivity)
  refine ⟨M*K + 2*K,by positivity,?_⟩
  filter_upwards [h,log_budget 2 (mul_pos m k) a (show 0 < ω/5 by positivity),
    Levels.log_gap k zero_lt_one (zero_lt_one : (0:ℝ) < 1),
    Records.log_times.eventually_ge_atTop 1] with t part budget bound big
  intro r hr
  have rt : r ≤ t := by
    rw [rpow_zero,rpow_one,mul_one,one_mul] at bound
    exact_mod_cast hr.trans bound
  obtain ⟨d,l,hd,hl,T⟩ := part r rt
  have rel : M*r*log t ≤ M*K*(log t)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr m.le)
      (log_natCast_nonneg t)]
  have size : (r:ℝ) ≤ K*(log t)^2 := by
    apply hr.trans
    apply mul_le_mul_of_nonneg_left _ k.le
    change 1 ≤ log (t:ℝ) at big
    nlinarith only [big]
  refine ⟨r+d+r,?_,?_⟩
  · push_cast
    linarith only [hd,rel,size]
  intro V β _ _ F minor deg n low upper L cards
  have inc (x : V) : L x ⊆ univ.biUnion L :=
    fun y b => mem_biUnion.mpr ⟨x,mem_univ _,b⟩
  exact colour_parts o (T F minor).some deg (by positivity) inc cards upper
    (budget l (hl.trans rel) n low)

theorem parts_size {b C : ℝ} (a : 0 < b) (h : 2 ≤ (t:ℝ))
    (diam : (d:ℝ) ≤ C * (log t)^2)
    (deg : Bounded G univ ((t:ℝ)^b)) (P : Parts G d) (x : V) :
    ((P.part x).card:ℝ) ≤ exp (C*(1+b)*(log t)^3) := by
  have p : 1 ≤ (t:ℝ) := by linarith only [h]
  have tp := zero_lt_one.trans_le p
  apply (P.size deg (by positivity) x).trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp]
  have small : log (1+(t:ℝ)^b) ≤ (1+b)*log t := by
    have one := one_le_rpow p a.le
    have bnd : 1+(t:ℝ)^b ≤ (t:ℝ)*(t:ℝ)^b := by
      nlinarith only [one,mul_le_mul_of_nonneg_right h (zero_le_one.trans one)]
    apply (log_le_log (by positivity) bnd).trans
    rw [log_mul tp.ne' (by positivity),log_rpow tp]
    exact le_of_eq (by ring)
  have l := log_natCast_nonneg t
  apply (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) d)).trans
  apply (mul_le_mul_of_nonneg_right diam (show 0 ≤ (1+b)*log t by positivity)).trans
  exact le_of_eq (by ring)

end
end AHC.Local
