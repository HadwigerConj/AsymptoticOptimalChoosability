import AsymptoticHadwiger.ClassContacts
import AsymptoticHadwiger.FamilyIsolation
import AsymptoticHadwiger.LightProfiles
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

variable {K : ℕ → Names}

def classProfile (d : Data) (K : ℕ → Names) (i x : ℕ) :=
  i ∈ d.A ∧ ∃ u ∈ K x, d.G.Adj u i

structure ProfileRules (p : Params) (d : Data) (y : ℝ) (C : Names)
    (L : ℕ → ℕ → Prop) : Prop where
  sub : C ⊆ d.O
  active : ∀ x ∈ C, ∀ i, L i x → i ∈ d.A
  sees : ∀ x ∈ C, ∀ i ∈ d.A, d.G.Adj x i → L i x
  actual : ∀ x ∈ C, ∀ i, L i x → x ∉ exceptional d p.q y i → d.G.Adj x i
  separate : ∀ x ∈ C, ∀ i, L i x → ∀ T, Row p d T → x ∈ T → i ∉ T

theorem TestBounds.class_rules (h : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) (budget : y * (p.R * p.ρ) < a)
    (inside : ∀ x ∈ C, x ∈ K x) (reg : ∀ x ∈ C, Region d (K x) a)
    (same : ∀ x ∈ C, ∀ u ∈ K x, ∀ v ∈ K x, rounded p d u = rounded p d v) :
    ProfileRules p d y C (classProfile d K) := by
  have get (x) (m : x ∈ C) (i) (q : classProfile d K i x) :=
    (reg x m).contact h vld room budget (same x m) q.1 q.2 x (inside x m)
  exact ⟨fun x m => (reg x m).sub (inside x m),fun _ _ _ u => u.1,
    fun x m _ u e => ⟨u,x,inside x m,e⟩,
    fun x m i q => (get x m i q).1,fun x m i q => (get x m i q).2⟩

theorem ProfileRules.rep_growth (prof : ProfileRules p d y C L)
    (h : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (hr : 2 < p.L) (s : Sampled d p.q y S) (sub : S ⊆ C)
    (labels : J' ⊆ ↑d.A) (safe : ∀ i ∈ J', ∀ x ∈ C, x ∉ exceptional d p.q y i) :
    Growth d.G S (rounded p d) (restricted L J') (p.L-1) := by
  apply h.representatives vld room s hr labels (fun i m x u => safe i m x (sub u))
  exact fun i m x u =>
    ⟨fun t => prof.actual x (sub u) i t (safe i m x (sub u)),prof.sees x (sub u) i (labels m)⟩

theorem ProfileRules.effective_growth (prof : ProfileRules p d y C L)
    (h : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (hr : 2 < p.L) (s : Sampled d p.q y S) (sub : S ⊆ C)
    (pat : Patterns d L C J' k) (safe : ∀ i ∈ J', ∀ x ∈ C, x ∉ exceptional d p.q y i)
    (size : S.card ≤ k) :
    Growth d.G S (rounded p d) L (p.L-1) :=
  pat.small_growth sub size (prof.rep_growth h vld room hr s sub pat.active safe)

theorem ProfileRules.family (prof : ProfileRules p d y C L)
    (s : W ⊆ C) (labels : I ⊆ d.A)
    (few : ∀ x ∈ W, ((nonadj d.G W x).card:ℝ) ≤ b)
    (common : ∀ x ∈ W, ∀ i ∈ I, L i x) :
    Family d p.q y b W I :=
  ⟨s.trans prof.sub,labels,few,fun x m i u => prof.actual x (s m) i (common x m i u)⟩

theorem ProfileRules.row_tests (prof : ProfileRules p d y C L) (s : W ⊆ C)
    (common : ∀ x ∈ W, ∀ i ∈ I, L i x)
    (tests : ∀ S ∈ D, S ⊆ d.live ∧ Pass p.q p.θ d.E S)
    (pair : ∀ Q, Row p d Q → ∀ x ∈ W, x ∈ Q → ∀ y ∈ W, y ∈ Q → x ≠ y →
      (∀ S ∈ D, Pass p.q p.θ d.E (S ∪ {x,y})) → False) :
    RowTests p d W I D :=
  ⟨tests,fun Q r x m u i k => prof.separate x (s m) i (common x m i k) Q r u,pair⟩
end
end AHC.State.Sample
