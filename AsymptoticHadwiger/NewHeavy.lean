import AsymptoticHadwiger.MovedPieces
import AsymptoticHadwiger.SubstituteTests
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
namespace Designations
variable (s : Designations p d (z^120) δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


theorem new_heavy (space : SamplingSpace p U z)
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
    (m : B ∈ pieces) (reg : Region d B (z^945))
    (adj : z^945 ≤ (hood d.G B v).card)
    (freq : ∀ i ∈ d.A, (contact L B i).Nonempty → z^945 ≤ (contact L B i).card)
    (seen : ∃ l, PrivateAt L S (f 0) l ∧ ∃ u ∈ B, L l u) :
    ∃ t ∈ B, δ*rounded p d (f n)/3 ≤ rounded p d t := by
  by_contra! light
  let bad := failed d p.q (z^120) N
  let Z := omissions d p.q (z^120) N loss (f 0)
  have bc : B ⊆ C := fun _ k => (part.inside B m _ k).1.inside
  have access : Accessible d p.q (z^120) L {v} (S.erase (f 0)) B (z^945) := by
    refine ⟨reg,fun _ h _ k => (part.inside B m _ k).2.2 _ h,?_,freq,
      fun i _ t r => s.setup.rules.actual t (bc r) i⟩
    refine adj.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro t h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,v,mem_singleton_self _,(mem_filter.mp h).2⟩
  have bd := space.failed_le vld init few
  have lt : (bad.card:ℝ) < B.card := by
    have h := adj.trans (Nat.cast_le.mpr (card_le_card
      (show hood d.G B v ⊆ B from filter_subset _ _)))
    unfold bad
    linarith only [h,bd,power_gap space.large (by decide : 400 < 945)
      (by norm_num : (2:ℝ) ≤ 3000),power_large space.large (by decide : 0 < 400)]
  obtain ⟨r,u',t⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  have boundary (x) (a : x ∈ fringe d (B \ bad) Z) :
      Substitute p d (z^120) L C S (f 0) x ∧ ∀ l, (∃ t ∈ B, L l t) → L l x := by
    obtain ⟨extra,cases,sx,o,k,e,safe⟩ := part.boundary m a
    have so : Sampled d p.q (z^120) (insert o N) :=
      by_contra fun ns => safe (mem_filter.mpr ⟨reg.sub k,ns⟩)
    obtain ⟨T,sam⟩ := space.crossing vld access k e few sx so
    have sample : PieceSample d p.q (z^120) L (insert v S) B T v x :=
      { sam with sampled := sam.sampled.mono (insert_subset_insert x (union_subset_union base Subset.rfl)) }
    exact s.light_fringe test vld room hs member large high heavy connect (part.inside _ m)
      light seen extra cases sample
  have one := s.ps (s.path.line.inside 1 s.path.len)
  have diff : f 1 ≠ f 0 := fun e =>
    Nat.one_ne_zero (s.path.line.inj 1 s.path.len 0 (Nat.zero_le _) e)
  have ext : f 1 ∉ Z := by
    intro a
    have fail := (mem_union.mp ((mem_insert.mp a).resolve_left diff)).resolve_left keep
    have no := (mem_filter.mp fail).2
    rw [insert_eq_of_mem (base (mem_insert_of_mem one))] at no
    exact no init
  refine s.setup.rules.no_cut vld cut test pt fees pairs (H:=B \ bad) (sdiff_subset.trans bc)
    ⟨r,mem_sdiff.mpr ⟨u',t⟩⟩ (fun _ a => (boundary _ a).1.1.inside)
    (fun _ a => mem_filter.mpr ⟨(boundary _ a).1.1.inside,(boundary _ a).1⟩) ?_
    ⟨_,s.sampled.sub one,fun a => (part.inside _ m _ (mem_sdiff.mp a).1).1.out one,
      fun a => (boundary _ a).1.1.out one,ext⟩
  rintro x a l ⟨t,h,e⟩
  exact (boundary x a).2 l ⟨t,(mem_sdiff.mp h).1,e⟩
end Designations
end
end AHC.State.Sample
