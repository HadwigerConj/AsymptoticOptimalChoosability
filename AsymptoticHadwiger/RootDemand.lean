import AsymptoticHadwiger.RootNeighbours
import AsymptoticHadwiger.CellRates

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Earlier

theorem neighbour_error :
    ∀ᶠ t : ℕ in atTop, u.τ*t + (t:ℝ)^(1-u.r i/10) + ⌈u.ξ^2*t⌉₊ ≤ u.ξ*t := by
  have p := u.pos
  have a : u.τ ≤ u.ξ^2 :=
    pow_le_pow_of_le_one p.le (by linarith only [u.small]) (by decide : 2 ≤ 50)
  have small : u.ξ^2 ≤ u.ξ/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left u.small.le p.le,sq_nonneg u.ξ,p]
  have d : 0 < u.ξ/4 := by positivity
  filter_upwards [term_bound d (show 1-u.r i/10 < 1 by linarith only [u.r_pos i]),
    term_bound d (zero_lt_one : (0:ℝ)<1)] with t h g
  rw [rpow_one] at h g
  rw [rpow_zero] at g
  have n := Nat.cast_nonneg (α:=ℝ) t
  linarith only [h,g,mul_le_mul_of_nonneg_right a n,mul_le_mul_of_nonneg_right small n,
    Nat.ceil_lt_add_one (show 0 ≤ u.ξ^2*t by positivity)]

/-- A common lower bound for the lists of a vertex in all its cells.
This expression also applies when L = 1. -/
def need (G : SimpleGraph V) (l : V → ℕ) (t q : ℕ) (L : ℝ) (v : V) :=
  (L+102*u.ξ)*t - (above G l v q).card

omit [DecidableEq V] in
theorem need_lower {L : ℝ} (level : Levelled (u.scales D) G l t)
    (a : l v ≤ q) (b : 1 ≤ L) : 100*u.ξ*t ≤ u.need G l t q L v := by
  unfold need
  have n := Nat.cast_nonneg (α:=ℝ) t
  linarith only [u.above_size level v a,mul_le_mul_of_nonneg_right b n,
    mul_nonneg u.pos.le n]

variable {u} {i : Fin u.L} (R : u.Roots i G l q t H)

theorem Roots.need {L : ℝ} (p : 0 < L) (tp : 0 < t) (s : S ⊆ R.roots)
    (card : S.card = min t (R.roots.card - ⌈u.ξ^2*t⌉₊))
    (m : v ∈ H) (use : i ∈ u.usable G l t v)
    (a : l v + u.delay i ≤ q) (b : q ≤ l v + u.B i)
    (err : u.τ*t + (t:ℝ)^(1-u.r i/10) + ⌈u.ξ^2*t⌉₊ ≤ u.ξ*t) :
    (L*Earlier.allowance G S L t v + 100*u.ξ)*t ≤ u.need G l t q L v := by
  have z : L*Earlier.allowance G S L t v*t = L*t - (earlier G S v).card := by
    unfold Earlier.allowance
    field_simp
  unfold Schedule.need
  rw [add_mul,z]
  linarith only [err,R.neighbours s card m use a b]

end
end AHC.Schedule
