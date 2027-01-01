import AsymptoticHadwiger.ErrorScales
import AsymptoticHadwiger.LocalBudget
import AsymptoticHadwiger.LocalRegions

/-! Bounds on local dependencies, for radii of order log t and (log t)^2. -/
namespace AHC.Quantitative
open Real
noncomputable section
variable {H K b ε : ℝ} {u : Schedule} {t : ℕ} (s : Scales H u) (B : Budget H t)
include s B

theorem local_budget (q : ℕ) (small : q ≤ 2)
    (sk : Size H K 100000) (sa : Size H b 100000) (se : Size H ε 100000) :
    ∀ r : ℕ, (r:ℝ) ≤ K*(log t)^q → ∀ n : ℕ, t ≤ n →
      log 4 + ((r+r:ℕ):ℝ)*log (1+(t:ℝ)^b) ≤ ε*n/8 := by
  have k := sk.pos
  have a := sa.pos
  have e := se.pos
  have sc := (s.num 4).add (((s.num 2).mul sk).mul ((s.num 1).add sa))
  have c := sc.pos
  have deg : (↑(q+1:ℕ):ℝ) ≤ log (log t) := by
    have l : (q:ℝ) ≤ 2 := by exact_mod_cast small
    push_cast
    linarith only [l,B.large]
  have short := B.polylog (div_pos e (show 0 < 8*(4+2*K*(1+b)) by positivity))
    (B.upper (se.div ((s.num 8).mul sc)).recip) deg (B.lower (s.num 1))
  intro r h n tn
  have tp : 2 ≤ (t:ℝ) := by exact_mod_cast B.two
  have p := B.time.le
  have v := zero_lt_one.trans B.time
  have big := B.log_one
  have lp := B.log_pos
  rw [rpow_natCast,rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at short
  have d : log (1+(t:ℝ)^b) ≤ (1+b)*log t := by
    have one := one_le_rpow p a.le
    have bnd : 1+(t:ℝ)^b ≤ (t:ℝ)*(t:ℝ)^b := by
      nlinarith only [one,mul_le_mul_of_nonneg_right tp (zero_le_one.trans one)]
    apply (log_le_log (by positivity) bnd).trans
    rw [log_mul v.ne' (by positivity),log_rpow v]
    exact le_of_eq (by ring)
  have term := mul_le_mul (add_le_add h h) d (log_nonneg
    (le_add_of_nonneg_right (by positivity))) (by positivity)
  have base := one_le_pow₀ (n := q+1) big
  have step := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr tn) e.le
  rw [pow_succ] at short base
  rw [Nat.cast_add]
  linarith only [term,base,step,short,log_le_self (by norm_num : (0:ℝ) ≤ 4)]

theorem local_region {r : ℕ} (e : Size H ε 1000) (l : ε ≤ 1) (h : r ≤ t) :
    Local.AtScale t r (5100/ε) ε := by
  apply Local.partition_bound e.pos l _ h
  exact (B.upper ((s.num 300).div e)).trans (B.log_le.trans (log_le_self (Nat.cast_nonneg _)))

end
end AHC.Quantitative
