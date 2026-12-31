import AsymptoticHadwiger.NewHeavy
import AsymptoticHadwiger.CountNew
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

variable {loss : Names} {pieces : Finset Names}

/-- Reached pieces seeing a label private at the original first
vertex that is missed by the return path beyond the old last end. -/
def reachedNew (G : SimpleGraph ℕ) (L : ℕ → ℕ → Prop) (P W : Names) (a v : ℕ)
    (pieces : Finset Names) (h : ℝ) :=
  pieces.filter fun B => h ≤ (hood G B v).card ∧
    ∃ l, PrivateAt L P a l ∧ (∀ t ∈ W, ¬L l t) ∧ ∃ x ∈ B, L l x

namespace Designations
variable (s : Designations p d (z^120) δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

theorem new_count (space : SamplingSpace p U z)
    (test : TestBounds p (z^120) z) (vld : Extremal p F U d) (room : Room p)
    (hs : δ ≤ 0.01) (cut : Boundary.NoCut p U d) (pt : 0 < p.θ)
    (member : Substitute p d (z^120) L C S (f 0) v)
    (large : rounded p d (f n)/2 < rounded p d v)
    (high : ∀ t ∈ S.erase (f 0), δ*rounded p d (f n) ≤ rounded p d t)
    (heavy : ∀ t, Substitute p d (z^120) L C S (f 0) t → g < rounded p d t)
    (connect : ∀ x, Additional p d (z^120) C S x → Sampled d p.q (z^120) (insert v (insert x S)) →
      ¬Substitute p d (z^120) L C S (f 0) x →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ L l x) →
      LightPath p d (z^120) δ L C S v x (f n) → ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x)
    (part : MovedPieces p d (z^120) L C S N loss (f 0) pieces)
    (keep : f 1 ∉ loss) (init : Sampled d p.q (z^120) N) (base : insert v S ⊆ N)
    (few : (2:ℝ)^(N.card+2) ≤ z)
    (fees : CutCosts p (z^120) b cost (omissions d p.q (z^120) N loss (f 0)) D)
    (pairs : PairTests p d (substitutes p d (z^120) L C S (f 0)) D b)
    (info : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g)
    (lighter : rounded p d v ≤ rounded p d (f 0))
    (order : rounded p d (f 0) ≤ rounded p d (f n))
    (many : (2:ℝ)^⌈6/δ⌉₊ ≤ z)
    (number : (pieces.card:ℝ) ≤ z^2)
    (reg : ∀ R ∈ pieces, Region d R (z^945))
    (freq : ∀ R ∈ pieces, ∀ l ∈ d.A, (contact L R l).Nonempty → z^945 ≤ (contact L R l).card)
    (thick : ∀ R ∈ pieces, ∀ x ∈ R,
      z^945 ≤ ((R.filter fun u => rounded p d u = rounded p d x).card:ℝ)) :
    (reachedNew d.G L P W (f 0) v pieces (z^945)).card < ⌈19/δ^2⌉₊ := by
  have sub : reachedNew d.G L P W (f 0) v pieces (z^945) ⊆ pieces := filter_subset _ _
  apply s.count_new space test vld room hs member info lighter order many
    ((Nat.cast_le.mpr (card_le_card sub)).trans number)
    (fun R h T a => part.apart R (sub h) T (sub a))
    (fun R h x a => (part.inside R (sub h) x a).2.2)
    (fun R h => reg R (sub h)) (fun R h => (mem_filter.mp h).2.1)
    (fun R h => thick R (sub h))
  intro B m
  obtain ⟨k,adj,l,priv,miss,hit⟩ := mem_filter.mp m
  refine s.new_heavy space test vld room hs cut pt member large high heavy connect
    part keep init base few fees pairs k (reg B k) adj (freq B k) ⟨l,⟨priv.1,?_⟩,hit⟩
  intro t h e
  rw [s.eq] at h
  rcases mem_union.mp h with m|m
  · rcases mem_insert.mp m with rfl|a
    · have eq := priv.2 _ (s.path.line.inside n le_rfl) (s.inc l e)
      exact ((Nat.ne_of_gt s.path.len) (s.path.line.inj n le_rfl 0 (Nat.zero_le _) eq)).elim
    exact priv.2 _ a e
  exact (miss t m e).elim
end Designations
end
end AHC.State.Sample
