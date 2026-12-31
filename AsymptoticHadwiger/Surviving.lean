import AsymptoticHadwiger.SmallCover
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

variable {l : ℕ}

/-- Properties of the ordinary neighbours of v in a surviving row
for one copy. J lists the labels included in the projection. -/
structure Surviving (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C S T : Names) (a v : ℕ) (J : Set ℕ) : Prop where
  indep : d.G.IsIndepSet ↑T
  extra : ∀ x ∈ T, Additional p d y C S x
  omitted : ∀ x ∈ T, ¬Substitute p d y L C S a x
  adjacent : ∀ x ∈ T, d.G.Adj v x
  pair : ∀ x ∈ T, Sampled d p.q y (insert v (insert x S))
  plain : ∀ B ⊆ insert v S, Row p d B → ∀ K ⊆ T, Pass p.q p.θ d.E (B ∪ K)
  labels : ∀ i ∈ J, ∀ B ⊆ S, Row p d (insert i B) →
    ∀ K ⊆ T, Pass p.q p.θ d.E (insert i (B ∪ K))

def adjacentSet (d : Data) (T : Names) (a : ℕ) :=
  T.filter (fun x => d.G.Adj a x)

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

variable {A' : Set ℕ}
variable (row : Surviving p d y L C S T (f 0) v A')
include row

theorem project_growth
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (gain : excess p d (S.erase j) (I₀.erase (f 0)) = -l₀)
    (sub : K ⊆ T) (touch : ∀ t ∈ K, d.G.Adj (f 0) t)
    (off : ∀ t ∈ K, ∀ u ∈ I₀.erase (f 0), ¬d.G.Adj u t)
    (bk : B ⊆ K) (active : l ∈ d.A) (keep : l ∈ A')
    (contact : ∃ u ∈ S.erase j ∪ K, d.G.Adj u l)
    (miss : ∀ t ∈ I₀.erase (f 0) ∪ B, ¬d.G.Adj t l)
    (safe : ∀ t ∈ I₀.erase (f 0) ∪ B, t ∉ exceptional d p.q y l) :
    p.L * (∑ t ∈ B, rounded p d t) < (∑ t ∈ K, rounded p d t) + l₀ := by
  let I := I₀.erase (f 0)
  have base : I ⊆ S.erase j := (erase_subset _ _).trans s.first
  have bs := base.trans (erase_subset _ _)
  have ind : d.G.IsIndepSet ↑I := s.ind0.mono (erase_subset _ _)
  have proj := row.labels l keep I bs (test.label_row vld (s.sampled.mono bs) ind active
    (fun _ m => miss _ (mem_union_left _ m)) (fun _ m => safe _ (mem_union_left _ m)))
    B (bk.trans sub)
  have con := s.del.attach_many (s.pj (s.path.line.inside 0 (Nat.zero_le _))) touch
  have all : Supports p d y (S.erase j ∪ K) (I ∪ B) {l} :=
    Or.inr ⟨l,active,rfl,contact,miss,safe⟩
  have ord : K ⊆ d.O := fun _ m => s.setup.rules.sub (row.extra _ (sub m)).inside
  have is := independent_across ind (row.indep.mono (show (↑B : Set ℕ) ⊆ ↑T from bk.trans sub))
    (fun _ h _ m => off _ (bk m) _ h)
  have bound := all.bound test vld room (union_subset
    ((erase_subset _ _).trans s.sampled.sub) ord) con (union_subset_union base bk)
    is (Or.inr (by rwa [singleton_union]))
  have dis : Disjoint (S.erase j) K := disjoint_right.mpr fun _ m t =>
    (row.extra _ (sub m)).out (mem_erase.mp t).2
  rw [sum_union dis,sum_union (dis.mono base bk)] at bound
  unfold excess at gain
  unfold I at bound
  linarith only [bound,gain]

theorem cover_weight
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sub : K ⊆ T) (touch : ∀ t ∈ K, d.G.Adj (f 0) t)
    (meet : Path.Meets L (misses d S) K) :
    excess p d S I₀ < ∑ t ∈ K, rounded p d t := by
  have full (i) (l : i ∈ d.A) : ∃ t ∈ S ∪ K, d.G.Adj t i := by
    by_cases e : ∃ t ∈ S, d.G.Adj t i
    · obtain ⟨u,m,h⟩ := e
      exact ⟨u,mem_union_left _ m,h⟩
    push Not at e
    obtain ⟨u,m,h⟩ := meet i ⟨l,e⟩
    exact ⟨u,mem_union_right _ m,(row.extra _ (sub m)).actual s.setup.rules s.path s.ps
      ⟨l,fun t a => e t (s.ps a)⟩ h⟩
  have con := s.conn.attach_many (s.ps (s.path.line.inside 0 (Nat.zero_le _))) touch
  have ord : K ⊆ d.O := fun _ m => s.setup.rules.sub (row.extra _ (sub m)).inside
  have isub := s.first.trans (erase_subset _ _)
  have bound := (show Supports p d y (S ∪ K) I₀ ∅ from Or.inl ⟨rfl,full⟩).bound
    test vld room (union_subset s.sampled.sub ord) con (isub.trans subset_union_left)
    s.ind0 (Or.inl (s.sampled.mono isub))
  have dis : Disjoint S K := disjoint_right.mpr fun _ m => (row.extra _ (sub m)).out
  rw [sum_union dis] at bound
  unfold excess
  linarith only [bound]
end Designations
end
end AHC.State.Sample
