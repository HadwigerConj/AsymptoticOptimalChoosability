import AsymptoticHadwiger.ReachedPartition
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

variable {pieces : Finset Names} {loss : Names}


def reached (G : SimpleGraph ℕ) (L : ℕ → ℕ → Prop) (P : Names) (v : ℕ)
    (pieces : Finset Names) (a : ℝ) :=
  pieces.filter fun W => a ≤ (hood G W v).card ∧ ∃ x ∈ W, SharesAt L P v x

theorem OutsidePieces.access (part : OutsidePieces d C O' loss pieces)
    (prof : ProfileRules p d y C L) (inD : W ∈ pieces)
    (reg : Region d W a) (adj : a ≤ (hood d.G W v).card)
    (freq : ∀ i ∈ d.A, (contact L W i).Nonempty → a ≤ (contact L W i).card) :
    Accessible d p.q y L {v} O' W a := by
  refine ⟨reg,fun u t x b e => part.off W inD x b (.inr ⟨u,t,e⟩),?_,freq,
    fun i _ x m => prof.actual x (part.sub W inD m) i⟩
  refine adj.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x h
  obtain ⟨m,e⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,v,mem_singleton_self _,e⟩

theorem LightSetup.reached_heavy (l : LightSetup p d (z^120) δ L C P J' k f n)
    (space : SamplingSpace p U z) (vld : Extremal p F U d) (room : Room p)
    (test : TestBounds p (z^120) z) (cut : Boundary.NoCut p U d) (pt : 0 < p.θ)
    (part : OutsidePieces d C (parity f n 1) loss pieces)
    (keep : f (n-1) ∉ loss) (few : (2:ℝ)^(P.card+2) ≤ z)
    (fees : CutCosts p (z^120) b cost (omissions d p.q (z^120) P loss (f n)) D)
    (pairs : PairTests p d Y D b)
    (retain : ∀ x ∈ C, x ∉ loss → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x → x ∈ Y)
    (m : W ∈ reached d.G L P (f n) pieces (z^945))
    (reg : Region d W (z^945))
    (freq : ∀ i ∈ d.A, (contact L W i).Nonempty → z^945 ≤ (contact L W i).card) :
    ∃ u ∈ W, δ*rounded p d (f n)/3 ≤ rounded p d u := by
  obtain ⟨inD,adj,x,w,i,privateI,hit⟩ := mem_filter.mp m
  have access := part.access l.rules inD reg adj freq
  have bd := space.failed_le vld l.first.sample few
  let bad := failed d p.q (z^120) P
  have lt : (bad.card:ℝ) < W.card := by
    have h := adj.trans (Nat.cast_le.mpr (card_le_card
      (show hood d.G W (f n) ⊆ W from filter_subset _ _)))
    unfold bad
    linarith only [h,bd,power_gap space.large (by decide : 400 < 945)
      (by norm_num : (2:ℝ) ≤ 3000),power_large space.large (by decide : 0 < 400)]
  obtain ⟨r,u,t⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  obtain ⟨odd,ne⟩ := l.first.penultimate
  refine l.heavy test vld room cut pt fees pairs (part.sub _ inD) privateI ⟨x,w,hit⟩
    (H := W \ bad) sdiff_subset ⟨r,mem_sdiff.mpr ⟨u,t⟩⟩
    (fun a => part.off _ inD _ (mem_sdiff.mp a).1 (.inl odd)) ?_ ?_
  · intro a
    have fail := (mem_union.mp ((mem_insert.mp a).resolve_left ne)).resolve_left keep
    have no := (mem_filter.mp fail).2
    rw [insert_eq_of_mem (l.first.line.inside _ (Nat.sub_le n 1))] at no
    exact no l.first.sample
  intro j a
  obtain ⟨jc,diff,cl,lossJ,ok,t',b,e,s⟩ := part.fringe inD a
  have initial : Sampled d p.q (z^120) (insert t' P) :=
    by_contra fun ns => s (mem_filter.mpr ⟨reg.sub b,ns⟩)
  exact ⟨jc,diff,cl,space.crossing vld access b e few ok initial,retain j jc lossJ⟩
end
end AHC.State.Sample
