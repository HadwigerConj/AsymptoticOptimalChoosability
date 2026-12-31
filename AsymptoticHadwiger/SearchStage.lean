import AsymptoticHadwiger.RestoreWeights
import AsymptoticHadwiger.SearchOrder
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


/-- Data fixed throughout a search. S denotes the real roots S' of Lemma 23. -/
structure Plan where
  G : SimpleGraph ℕ
  X : Names
  S : Names
  z : ℕ → ℝ
  initial : Images
  L : ℝ
  ξ : ℝ
  r : ℝ
  t : ℕ
  m : ℕ
  K : ℕ

namespace Plan
variable (p : Plan)
def support := positive p.X p.z
def w := adjusted p.G p.S p.L p.t p.z
def g := p.ξ*p.r/1000
def s := (p.t:ℝ)^(-p.g/8)
def u := (p.t:ℝ)^(p.r/100)
def cap (l : ℕ) : ℝ := 2-p.ξ*l
def power (l : ℕ) : ℝ := p.r/40 + p.g*l
def base (l : ℕ) := (p.t:ℝ)^(-p.power l)

structure Sound : Prop where
  loc : LocalBound p.G p.X p.initial p.m p.z
  rootSize : p.S.card ≤ p.t
  apart : Disjoint p.S p.X
  positive : 0 < p.ξ
  integral : p.ξ*p.K = 1
  low : 2 ≤ p.L
  high : p.L ≤ 11/5
  rate : 0 < p.r
  bounds : SearchBounds p.t p.m p.ξ p.r p.g p.s p.u
  sizes : ∀ J ∈ p.initial, 2 ≤ J.card ∧ J.card ≤ p.m
  cost : State.cost (p.base 0) p.initial ≤ 2*p.t

namespace Sound
variable {p} {l : ℕ} (h : p.Sound)
include h

theorem time : 0 < p.t := by exact_mod_cast (zero_lt_one.trans_le h.bounds.large)

theorem pos (l : ℕ) : 0 < p.base l := Real.rpow_pos_of_pos (zero_lt_one.trans_le h.bounds.large) _

theorem step (l : ℕ) : p.base (l+1) = p.base l * p.s^8 := by
  have pos := zero_lt_one.trans_le h.bounds.large
  unfold base Plan.s power
  rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
  congr 1
  push_cast
  ring

theorem allowed (k : l ≤ p.K) : p.ξ*l ≤ 1 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k) h.positive.le).trans_eq h.integral

theorem exponent (k : l ≤ p.K) : p.power l ≤ 13*p.r/500 := by
  unfold power g
  linarith only [mul_le_mul_of_nonneg_right (h.allowed k) h.rate.le]

theorem levels (k : l ≤ p.K) : 1 ≤ p.cap l ∧ p.cap l ≤ 2 := by
  unfold cap
  exact ⟨by linarith only [h.allowed k],sub_le_self _ (mul_nonneg h.positive.le (Nat.cast_nonneg _))⟩

theorem finish : p.cap p.K = 1 := by unfold cap; rw [h.integral]; norm_num

theorem weights (v : ℕ) (e : v ∈ p.support) : 0 ≤ p.w v ∧ p.w v ≤ 2 := by
  obtain ⟨u,a⟩ := mem_filter.mp e
  obtain ⟨b,c⟩ := adjusted_bounds (z:=p.z) (G:=p.G) h.time h.low h.rootSize a.le
  exact ⟨a.le.trans b,c.trans (by linarith only [((h.loc.range v u).resolve_left a.ne').2])⟩
end Sound
end Plan

structure Stage where
  U : Names
  W : Names
  A : Names
  φ : ℕ → ℕ
  E : Images
  stamp : ℕ → ℝ
  count : ℕ
  l : ℕ
  loss : ℝ

namespace Stage
variable (p : Plan) (d : Stage)

/-- Vertices in U are either available (W) or assigned to a label in A. -/
structure Valid : Prop where
  inside : d.U ⊆ p.support
  avail : d.W ⊆ d.U
  labels : d.A ⊆ p.S
  fixed : ∀ v ∈ d.W, d.φ v = v
  free : ∀ v ∈ d.U, d.φ v ∉ d.A → v ∈ d.W
  range : ∀ a ∈ d.A, p.cap d.l ≤ d.stamp a ∧ d.stamp a ≤ 2
  level : d.l ≤ p.K
  record : Record p.G p.initial p.w p.m d.U d.A d.φ d.E (p.cap d.l) d.stamp
  ledger : Ledger p.t p.ξ (p.base d.l) d.E d.count d.l d.loss
  whereAt : ∀ J ∈ d.E, J ⊆ d.A ∪ d.W
  size : ∀ J ∈ d.E, 2 ≤ J.card ∧ J.card ≤ p.m ∧ (J ∩ d.A).card ≤ 1
end Stage
end
end AHC.Earlier
