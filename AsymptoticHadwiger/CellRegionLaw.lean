import AsymptoticHadwiger.CellLaw
import AsymptoticHadwiger.CellRates

namespace AHC.Schedule
open Finset Filter Real Cells Local
noncomputable section
variable (u : Schedule) (i : Fin u.L)

theorem ε_small : u.ε ≤ 1 := by
  unfold ε
  linarith only [u.small]

theorem degree_cap {t : ℕ} (l : 1 ≤ (t:ℝ)) :
    (t:ℝ)^(1+u.β i) ≤ t*(t:ℝ)^(u.α i) := by
  have p := zero_lt_one.trans_le l
  rw [rpow_add p,rpow_one]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply rpow_le_rpow_of_exponent_le l
  unfold β
  linarith only [u.c_small i,u.c_pos i]

/-- The law inside a region of weak diameter at most K log t.
Its support consists of sets partitionable into cells with the required
sizes and crossing outdegrees. -/
theorem region_law {K : ℝ} (p : 0 < K) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      HadAtMost G t → Bounded G univ ((t:ℝ)^(1+u.β i)) →
      ∀ (H : Finset V) (r : ℕ), (r:ℝ) ≤ K*log t → Short G r H →
      pointMass (1-u.ε/8) H ∈
        attainable (Eligible G H ((t:ℝ)^(1+u.η i)) ((t:ℝ)^(1-u.c i/4))) 1 := by
  filter_upwards [Cells.scales (u.exponent_pos i) (u.exponent_small i) p,
    u.cell_cost i,eventually_gt_atTop (1:ℕ)] with t h c l
  intro V _ _ G minor d H r diam sh
  have tp : 1 < (t:ℝ) := by exact_mod_cast l
  have t0 := zero_lt_one.trans tp
  have q : 1 < (t:ℝ)^(u.c i) := one_lt_rpow tp (u.c_pos i)
  have degree : Bounded G univ (t*(t:ℝ)^(u.α i)) :=
    fun x m => (d x m).trans (u.degree_cap i tp.le)
  have eq : (t:ℝ)^(1+u.η i) = t*((t:ℝ)^(u.α i))^100 := by
    rw [rpow_add t0,rpow_one,← rpow_mul_natCast t0.le]
    have l : u.α i * ((100:ℕ):ℝ) = u.η i := by unfold α; push_cast; ring
    rw [l]
  rw [eq]
  have cut : Divides G H (t*((t:ℝ)^(u.α i))^100) (t/(t:ℝ)^(u.α i)) :=
    fun _ s => h.1.subsets minor degree sh diam h.2 s
  exact law (d.sub (subset_univ H)) cut q u.width_pos (by positivity) (by positivity)
    (div_nonneg u.positive.le (by norm_num)) c u.rounding_budget
    (by linarith only [u.ε_small])

end
end AHC.Schedule
