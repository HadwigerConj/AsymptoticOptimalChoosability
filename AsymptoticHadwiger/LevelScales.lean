import AsymptoticHadwiger.LevelEstimates

namespace AHC.Levels
open Finset Filter Real
noncomputable section
open scoped Classical
variable {V ι : Type} {t w k D j : ℕ} {a b d γ ξ C ε : ℝ}

/-- Only two strict exponent inequalities are needed at each
scale. The offset h is H minus one and γ is r divided by five. -/
structure Scales (ι : Type) where
  b : ℝ
  ξ : ℝ
  k : ℕ
  D : ℕ
  w : ι → ℕ
  h : ι → ℕ
  β : ι → ℝ
  γ : ι → ℝ
  pos : 0 < b
  small : 0 < ξ
  cap : ξ ≤ 1
  rank : 2 ≤ k
  low : ∀ i, 0 < γ i
  high : ∀ i, γ i < 1
  degree : ∀ i, b*w i < β i
  records : ∀ i, γ i + γ i < b*h i

namespace Scales
variable (p : Scales ι)

def base (t : ℕ) := (t:ℝ)^p.b
def localDegree (t : ℕ) (i : ι) := (t:ℝ)^(1+p.β i)
def longDegree (t : ℕ) := (t:ℝ)^(3+p.b*((2*p.D+1:ℕ):ℝ))
def size (t : ℕ) (i : ι) := (t:ℝ)^p.γ i

structure Ready (t : ℕ) (ε : ℝ) : Prop where
  ht : 0 < t
  hl : 1 ≤ log (t:ℝ)
  base : 2 ≤ p.base t
  count : ∀ i, RecordBound p.k t (p.γ i) (p.ξ^3)
  degree : ∀ i, degreeCost (p.base t) (p.w i) t (p.localDegree t i) ≤ ε
  extra : degreeCost (p.base t) (2*p.D+1) t (p.longDegree t) ≤ ε
  single : largeRate 1 p.ξ t / p.base t ^ 1 ≤ ε
  large : ∀ i, largeRate (p.size t i) p.ξ t / p.base t ^ p.h i ≤ ε
  stars : ∀ i, recordRate (p.γ i) t / p.base t ^ p.h i ≤ ε

theorem ready [Fintype ι] (pe : 0 < ε) : ∀ᶠ t : ℕ in atTop, p.Ready t ε := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have scale : ∀ᶠ t : ℕ in atTop, ∀ i,
      RecordBound p.k t (p.γ i) (p.ξ^3) ∧
      degreeCost (p.base t) (p.w i) t (p.localDegree t i) ≤ ε ∧
      largeRate (p.size t i) p.ξ t / p.base t ^ p.h i ≤ ε ∧
      recordRate (p.γ i) t / p.base t ^ p.h i ≤ ε := by
    rw [Filter.eventually_all]
    intro i
    exact (record_bound (pow_pos p.small 3) (p.low i) (p.high i) p.rank).and
      ((degree_small pe (p.degree i)).and
        ((large_small pe p.small ((lt_add_of_pos_right _ (p.low i)).trans (p.records i))).and
          (record_small pe (p.low i) (p.records i))))
  have single := large_small (b:=p.b) (w:=1) (γ:=0) pe p.small (by simpa using p.pos)
  have extra := degree_small (b:=p.b) (w:=2*p.D+1) pe
    (lt_add_of_pos_left (p.b*((2*p.D+1:ℕ):ℝ)) (show (0:ℝ) < 2 by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℕ),Records.log_times.eventually_ge_atTop 1,
    lim.eventually ((tendsto_rpow_atTop p.pos).eventually_ge_atTop 2),scale,single,extra]
    with t ht hl large u v w
  refine ⟨ht,hl,large,fun i => (u i).1,fun i => (u i).2.1,?_,?_,
    fun i => (u i).2.2.1,fun i => (u i).2.2.2⟩
  · unfold longDegree base
    rw [show (3:ℝ) + p.b*((2*p.D+1:ℕ):ℝ) =
        1+(2+p.b*((2*p.D+1:ℕ):ℝ)) by ring]
    exact w
  rw [rpow_zero] at v
  exact v
end Scales
end
end AHC.Levels
