import AsymptoticHadwiger.ProfileRules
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


/-- Ordinary boundary after omissions Z. -/
def fringe (d : Data) (H Z : Names) :=
  d.O.filter fun v => v ∉ H ∧ v ∉ Z ∧ ∃ x ∈ H, d.G.Adj x v

structure PairTests (p : Params) (d : Data) (Y : Names) (D : Finset Names) (b : ℝ) : Prop where
  few : ∀ x ∈ Y, ((nonadj d.G Y x).card:ℝ) ≤ b
  tests : ∀ S ∈ D, S ⊆ d.live ∧ Pass p.q p.θ d.E S
  pair : ∀ Q, Row p d Q → ∀ x ∈ Y, x ∈ Q → ∀ y ∈ Y, y ∈ Q → x ≠ y →
    (∀ S ∈ D, Pass p.q p.θ d.E (S ∪ {x,y})) → False

structure CutCosts (p : Params) (y b cost : ℝ) (Z : Names) (D : Finset Names) : Prop where
  nb : 0 ≤ b
  price : ∑ S ∈ D, S.card * (p.ρ + p.θ) ≤ p.q*cost
  maxCost : cost ≤ (p.t:ℝ)^(0.9:ℝ)
  budget : Z.card + (p.R*cost)/(p.θ/2) + (b^2 + (y * (p.R * p.ρ))^2) ≤
    (p.t:ℝ)^(0.99998:ℝ)

theorem PairTests.mono (t : PairTests p d Y D b) (s : W ⊆ Y) : PairTests p d W D b :=
  ⟨fun x m => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s))).trans (t.few x (s m)),
    t.tests,fun Q r x m u y n => t.pair Q r x (s m) u y (s n)⟩

theorem ProfileRules.no_cut (prof : ProfileRules p d y C L)
    (vld : Extremal p F U d) (cut : Boundary.NoCut p U d) (test : TestBounds p y z)
    (pt : 0 < p.θ) (fees : CutCosts p y b cost Z D)
    (pairs : PairTests p d Y D b) (sub : H ⊆ C) (ne : H.Nonempty)
    (inside : fringe d H Z ⊆ C) (fam : fringe d H Z ⊆ Y)
    (common : ∀ x ∈ fringe d H Z, ∀ i, (∃ v ∈ H, L i v) → L i x)
    (out : ∃ x ∈ d.O, x ∉ H ∧ x ∉ fringe d H Z ∧ x ∉ Z) : False := by
  let I := d.A.filter fun i => ∃ v ∈ H, L i v
  have con (x) (m : x ∈ fringe d H Z) (i) (u : i ∈ I) :=
    common x m i (mem_filter.mp u).2
  have t := pairs.mono fam
  have a := prof.family inside (show I ⊆ d.A from filter_subset _ _) t.few con
  have r := prof.row_tests inside con t.tests t.pair
  refine a.boundary_test vld cut (zero_le_one.trans test.py) fees.nb test.pq pt r fees.price
    fees.maxCost fees.budget (sub.trans prof.sub) ne ?_ ?_ out ?_ ?_
  · exact disjoint_left.mpr fun _ m l => (mem_filter.mp l).2.1 m
  · exact disjoint_left.mpr fun _ l m => (mem_filter.mp l).2.2.1 m
  · intro x m u n e
    by_cases k : u ∈ H
    · exact Or.inl k
    by_cases j : u ∈ Z
    · exact Or.inr (.inr j)
    exact Or.inr (.inl (mem_filter.mpr ⟨n,k,j,x,m,e⟩))
  intro x m i n e
  exact mem_filter.mpr ⟨n,x,m,prof.sees _ (sub m) _ n e⟩
end
end AHC.State.Sample
