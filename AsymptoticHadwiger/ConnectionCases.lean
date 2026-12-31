import AsymptoticHadwiger.Attachment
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

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

variable {l x₁ x₂ : ℕ}

/-- Lemma 19(i) up to the two remaining possibilities for a neighbour.
The path from v to x can be arbitrarily long. Only the patterns on
the original configuration and those two vertices are needed. -/
theorem connection_cases
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (app : ∀ z l, RouteData p d y L C P W J' f n j z i l →
      ∃ b, PrivateAt L P (f n) b ∧ ¬L b j ∧ ∀ t ∈ W, ¬L b t)
    (size : S.card + 2 ≤ ⌈6/δ⌉₊)
    (member : Substitute p d y L C S (f 0) v)
    (small : rounded p d v ≤ rounded p d (f 0))
    (extra : Additional p d y C S x) (outside : ¬Substitute p d y L C S (f 0) x)
    (mates : EndMates p d y L C P (f 0) (f n) x x₁ x₂)
    (priv : PrivateAt L P (f 0) l) (seen : L l x) (miss : ∀ t ∈ W, ¬L l t)
    (link : LightLink d.G T (rounded p d) L δ v x)
    (inside : T ⊆ C) (sample : Sampled d p.q y (T ∪ S)) :
    (∀ t ∈ P.erase (f 0), ¬d.G.Adj t x) ∧
    ((∃ t ∈ W, d.G.Adj t x) → ¬d.G.Adj (f 0) x ∧
      ∀ k, PrivateAt L P (f 0) k → (∀ t ∈ W, ¬L k t) → L k x) ∧
    (d.G.Adj x j → ¬d.G.Adj (f 0) x ∧ ∀ k, L k j → L k x) := by
  have info := s.info test vld room (app v) member
  obtain ⟨ev,av,_⟩ := member
  have gr := s.setup.rules.rep_growth test vld room (by linarith only [s.gains.factor])
    sample (union_subset inside s.inside) s.setup.pat.active s.setup.safe
  rw [s.setup.rate] at gr
  have inc := s.lighter (s.extra_growth test vld room ev) av small
  have vl := info.all l priv
  have far := (s.off_path test vld room ev av priv vl).1
  have off := s.off_return (app v) ev av priv vl miss
  obtain ⟨rest,w⟩ := s.link_neighbours link gr size ev.inside extra.inside ev.out
    info.all inc extra priv seen miss far off
  refine ⟨?_,?_,?_⟩
  · intro t h e
    have eq : t = f 1 := by_contra fun ne => rest _ (mem_erase.mpr ⟨ne,h⟩) e
    exact outside (s.first_attachment test vld room extra mates priv seen rest (eq ▸ e))
  · intro touch
    refine ⟨?_,w touch⟩
    intro edge
    obtain ⟨t,m,e⟩ := touch
    exact s.off_return (app x) extra edge priv seen miss _ m e
  intro e
  have cor := s.partial_attachment (s.extra_growth test vld room extra) extra priv seen e
  exact ⟨fun h => outside (cor.2 h),cor.1⟩
end Designations
end
end AHC.State.Sample
