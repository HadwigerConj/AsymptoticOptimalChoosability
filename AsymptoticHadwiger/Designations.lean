import AsymptoticHadwiger.EndBounds
import AsymptoticHadwiger.PairAdjacent
import AsymptoticHadwiger.ProjectedPairs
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


/-- The configuration just before Lemma 18. Here P is D, W is Q⁺,
j is the partial vertex, u is the last vertex of Q, and S is D+p+Q.
The two even designations are I₀ and I₁. The union of the odd positions
of the two paths is I₂. All weights retain the original scale. -/
structure Designations (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P W S : Names) (J : Set ℕ) (f : ℕ → ℕ) (n i j u : ℕ)
    (I₀ I₁ I₂ : Names) (H₀ l₀ m₀ ω g : ℝ) : Prop where
  setup : LightSetup p d y δ L C P J ⌈6/δ⌉₊ f n
  small : S.card + 1 ≤ ⌈6/δ⌉₊
  eq : S = insert j P ∪ W
  inside : S ⊆ C
  sampled : Sampled d p.q y S
  last : u ∈ W
  dis : Disjoint (insert j P) W
  out : j ∉ P
  attach : ∀ k ∈ P.erase (f n), d.G.Adj k j ↔ k = f (n-1)
  edge : d.G.Adj (f n) j
  inc : ∀ a, L a j → L a (f n)
  part : ∃ a, PrivateAt L P (f n) a ∧ ¬L a j
  chosen : i ∈ J
  priv : PrivateAt L P (f n) i
  miss : ∀ t ∈ W, ¬L i t
  con : Joined d.G W
  link : ∃ t ∈ W, d.G.Adj t (f n)
  off : ∀ v ∈ insert j (P.erase (f n)), ∀ t ∈ W, ¬d.G.Adj v t
  safe : ∀ v ∈ insert j W, v ∉ exceptions d p.q y P
  cover : ∀ a, PrivateAt L P (f n) a → L a j ∨ ∃ t ∈ W.erase u, L a t
  conn : Joined d.G S
  del : Joined d.G (S.erase j)
  drop : Joined d.G (S.erase u)
  both : Joined d.G ((S.erase u).erase j)
  first : I₀ ⊆ S.erase j
  second : I₁ ⊆ S.erase u
  odd : I₂ ⊆ (S.erase u).erase j
  at0 : f 0 ∈ I₀
  at1 : f 0 ∈ I₁
  even0 : I₀ ⊆ parity f n 0 ∪ W
  even1 : I₁ ⊆ insert j (parity f n 0 ∪ W)
  odd2 : I₂ ⊆ parity f n 1 ∪ W
  ind0 : d.G.IsIndepSet ↑I₀
  ind1 : d.G.IsIndepSet ↑I₁
  ind2 : d.G.IsIndepSet ↑I₂
  maximum : g = max (excess p d S I₀) (excess p d (S.erase u) I₁)
  gains : SubstituteBounds (p.L-1) (rounded p d (f 0)) (excess p d S I₀)
    H₀ l₀ g m₀ ω (rounded p d j)
  evenGain : -excess p d P ((parity f n 0).erase (f 0)) = H₀+l₀
  oddGain : excess p d ((P.erase (f 0)).erase (f n)) (parity f n 1) = (p.L-1)*m₀
  bothGain : excess p d ((S.erase u).erase j) I₂ = -(rounded p d (f 0)+(p.L-1)*ω)

def Substitute (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C S : Names) (a v : ℕ) : Prop :=
  Additional p d y C S v ∧ d.G.Adj a v ∧ ∀ k ∈ misses d S, L k v
end
end AHC.State.Sample
