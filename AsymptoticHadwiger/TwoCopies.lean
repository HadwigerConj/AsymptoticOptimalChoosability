import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.RowCopy
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

open Filter

namespace RowCopy
variable (c c' : RowCopy p d y δ L C T J' v g l₀)

/-- The two conclusions in the form in which they are used:
an effective miss at the first end, and a contact with an even
position other than the first end in at least one copy. -/
def result :=
  (∃ i ∈ misses d c.S, ∀ t ∈ c.atStart, ¬L i t) ∧ (c.contact ∨ c'.contact)

theorem combine
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (one : c.conclusions) (two : c'.conclusions)
    (label : misses d c.S ∪ J' ⊆ c.labels) (kept : misses d c.S ⊆ c'.labels)
    (same : ∀ i, PrivateAt L c.S (c.f 0) i → PrivateAt L c'.S (c'.f 0) i)
    (safe : ∀ t ∈ c'.S, t ∉ exceptions d p.q y c.S)
    (mass : rounded p d v ≤ (p.L-1) * ∑ t ∈ T, rounded p d t) : c.result c' := by
  have m := one.1 label
  refine ⟨m,?_⟩
  by_contra! bad
  obtain ⟨l,miss,no⟩ := m
  obtain ⟨b₁,_⟩ := one.2.2 bad.1
  obtain ⟨b₂,off⟩ := two.2.2 bad.2
  have s := c.config
  have pri := same l (s.private_on_copy miss)
  have a := (s.miss_data miss).2.1
  have z : ∃ t ∈ c.S, t ∈ exceptional d p.q y l :=
    ⟨_,s.ps (s.path.line.inside 0 (Nat.zero_le _)),a⟩
  have left : c.atStart ⊆ T := filter_subset _ _
  have sub : c.atStart ∩ c'.atStart ⊆ T := inter_subset_left.trans left
  have joint := c'.config.overlap c'.row test vld room c'.gain off pri
    (fun _ b => avoids (safe _ b) miss.1 z) miss.1 (kept miss) sub
    (fun _ b => (mem_filter.mp (mem_inter.mp b).2).2)
    (fun _ b => no _ (mem_inter.mp b).1)
    (fun _ b => avoids (c.row.extra _ (sub b)).safe miss.1 z)
  have pos (t) (m : t ∈ T) :=
    (p.hb.trans (vld.rounded_lower room (s.setup.rules.sub (c.row.extra t m).inside))).le
  have limit : rounded p d v + l₀ < 2*g := by linarith only [s.gains.half,c.small]
  exact mass.not_gt (two_bounds pos (zero_le_one.trans s.gains.factor.le)
    b₁ b₂ joint left limit)

theorem insertion_mass (hd : 0 < δ) (hs : δ ≤ 0.01)
    (one : c.conclusions)
    (mass : rounded p d v - δ * rounded p d (c.f c.n) / 8 ≤ ∑ t ∈ T, rounded p d t) :
    rounded p d v ≤ (p.L-1) * ∑ t ∈ T, rounded p d t := by
  have s := c.config
  have path := s.path
  have b := path.line.inside c.n le_rfl
  have a := path.line.inside 0 (Nat.zero_le _)
  have ne : c.f c.n ≠ c.f 0 := fun e =>
    (Nat.ne_of_gt path.len) (path.line.inj _ le_rfl 0 (Nat.zero_le _) e)
  have ratio := (path.growth.private_route (parity_sides path.line path.eq).joined
    b a path.right path.left ne).1
  have bound : rounded p d (c.f c.n) < 4*rounded p d v :=
    by linarith only [ratio,s.gains.half,s.gains.slack,one.2.1]
  have pos := mul_pos hd (path.growth.positive _ b)
  rw [s.setup.rate]
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 1+δ))
  linarith only [mul_lt_mul_of_pos_left bound hd,mul_le_mul_of_nonneg_right hs pos.le,pos]
end RowCopy

/-- Lemma 20. The order and gain estimates, row projection and copy
properties are the data fixed before the lemma. The error in the row
mass can be as large as δ/8 times the original last weight. -/
theorem two_copies_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C T : Names} {J : Set ℕ} {v : ℕ} {g l : ℝ}
      (c c' : RowCopy p d y δ L C T J v g l),
    misses d c.S ∪ J ⊆ c.labels → misses d c.S ⊆ c'.labels →
    (∀ i, PrivateAt L c.S (c.f 0) i → PrivateAt L c'.S (c'.f 0) i) →
    (∀ t ∈ c'.S, t ∉ exceptions d p.q y c.S) →
    rounded p d v - δ * rounded p d (c.f c.n) / 8 ≤ (∑ t ∈ T, rounded p d t) →
    c.result c' := by
  filter_upwards [rates₀.big,rates₀.room hd hs,RowCopy.estimates_of_rates hd hs rates₀]
    with t big room prev
  intro ht p y F U d vld small L C T J v g l c c' label kept same safe mass
  have sz := (scale_budget hd hs ht big small).2.2.2.2.2
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have one := prev ht vld small c
  exact c.combine c' test vld (room ht) one (prev ht vld small c') label kept same safe
    (c.insertion_mass hd hs one mass)

theorem two_copies (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C T : Names} {J : Set ℕ} {v : ℕ} {g l : ℝ}
      (c c' : RowCopy p d y δ L C T J v g l),
    misses d c.S ∪ J ⊆ c.labels → misses d c.S ⊆ c'.labels →
    (∀ i, PrivateAt L c.S (c.f 0) i → PrivateAt L c'.S (c'.f 0) i) →
    (∀ t ∈ c'.S, t ∉ exceptions d p.q y c.S) →
    rounded p d v - δ * rounded p d (c.f c.n) / 8 ≤ (∑ t ∈ T, rounded p d t) →
    c.result c' :=
  two_copies_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
