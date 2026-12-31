import AsymptoticHadwiger.PairBound
import AsymptoticHadwiger.SubstituteBounds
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


def excess (p : Params) (d : Data) (S I : Names) :=
  p.L*(∑ u ∈ I, rounded p d u) - ∑ u ∈ S, rounded p d u

/-- Two additional neighbours of u. -/
structure NeighbourPair (d : Data) (C : Names) (u x v : ℕ) : Prop where
  xs : x ∈ d.O
  vs : v ∈ d.O
  out : x ∉ C
  away : v ∉ C
  ne : x ≠ v
  left : d.G.Adj u x
  right : d.G.Adj u v

/-- A designation on a connected subset of the configuration,
to which both neighbours can be added. -/
structure PairDesignation (p : Params) (d : Data) (y : ℝ) (C : Names) (u x v : ℕ)
    (S I B : Names) : Prop where
  sub : S ⊆ C
  conn : Joined d.G S
  base : u ∈ S
  inside : I ⊆ S
  ind : d.G.IsIndepSet ↑I
  off : ∀ k ∈ I, ¬d.G.Adj k x ∧ ¬d.G.Adj k v
  support : Supports p d y (insert x (insert v S)) (insert x (insert v I)) B

def PairBudget (p : Params) (d : Data) (y : ℝ) (C : Names) (x v : ℕ)
    (D : Finset Names) : Prop :=
  Sampled d p.q y (insert x (insert v C)) ∨
    ∀ K ∈ D, Pass p.q p.θ d.E (K ∪ {x,v})

theorem PairDesignation.bound (des : PairDesignation p d y C u x v S I B)
    (pair : NeighbourPair d C u x v) (no : ¬d.G.Adj x v)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sub : C ⊆ d.O) (budget : PairBudget p d y C x v D) (checked : B ∪ I ∈ D) :
    (p.L-1)*(rounded p d x+rounded p d v) + excess p d S I < 0 := by
  have h := des.support.pair_bound test vld room (des.sub.trans sub) des.conn pair.xs pair.vs
    (fun a => pair.out (des.sub a)) (fun a => pair.away (des.sub a)) pair.ne no
    ⟨_,des.base,pair.left⟩ ⟨_,des.base,pair.right⟩ des.inside des.ind des.off
    (budget.imp (fun a => a.mono (insert_subset_insert _ (insert_subset_insert _ des.sub)))
      (fun a => a _ checked))
  unfold excess
  linarith only [h]

theorem PairDesignation.swap (des : PairDesignation p d y C u x v S (I.erase u) ∅)
    (pair : NeighbourPair d C u x v) (no : ¬d.G.Adj x v)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sub : C ⊆ d.O) (budget : PairBudget p d y C x v D) (checked : I.erase u ∈ D)
    (inside : u ∈ I) :
    (p.L-1)*(rounded p d x+rounded p d v) + excess p d S I < p.L*rounded p d u := by
  have h := des.bound pair no test vld room sub budget (by rwa [empty_union])
  unfold excess at *
  rw [← add_sum_erase _ _ inside]
  linarith only [h]
end
end AHC.State.Sample
