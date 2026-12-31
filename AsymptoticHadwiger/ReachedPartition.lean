import AsymptoticHadwiger.PrescribedPieces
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


def closeTo (G : SimpleGraph ℕ) (O : Names) (x : ℕ) :=
  x ∈ O ∨ ∃ v ∈ O, G.Adj v x

/-- The partition outside N[O]. The loss set may include vertices
removed from the end family as well as domain and partition losses. -/
structure OutsidePieces (d : Data) (C O loss : Names) (pieces : Finset Names) : Prop where
  sub : ∀ W ∈ pieces, W ⊆ C
  off : ∀ W ∈ pieces, ∀ x ∈ W, ¬closeTo d.G O x
  apart : Separated d.G pieces
  cover : ∀ x ∈ d.O, x ∉ loss → x ∈ C ∧ (closeTo d.G O x ∨ ∃ W ∈ pieces, x ∈ W)

def failed (d : Data) (q y : ℝ) (P : Names) :=
  d.O.filter fun x => ¬Sampled d q y (insert x P)

def omissions (d : Data) (q y : ℝ) (P loss : Names) (v : ℕ) :=
  insert v (loss ∪ failed d q y P)

theorem SamplingSpace.failed_le (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) P) (few : (2:ℝ)^(P.card+2) ≤ z) :
    ((failed d p.q (z^120) P).card:ℝ) ≤ z^400 := by
  have nz : 0 < z := by linarith only [space.large]
  have a := choices space.large vld (by positivity : 0 ≤ z^120) le_rfl space.nonneg
    space.rho space.rank (le_refl 1) (by decide : 1 + 246 ≤ 400)
  have b : (2:ℝ)^P.card ≤ z :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ _)).trans few
  have sm : (P.card:ℝ) < 2^P.card := by exact_mod_cast Nat.lt_two_pow_self (n := P.card)
  have sz : P.card ≤ ⌊z^1⌋₊ := Nat.le_floor (by rw [pow_one]; exact sm.le.trans b)
  have r := sample.start b zero_le_one
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.bound P r sz)
  intro x m
  obtain ⟨u,f⟩ := mem_filter.mp m
  exact by_contra fun n => f (r.add a.nq a.ny le_rfl u n).toSampled

theorem OutsidePieces.fringe (part : OutsidePieces d C O' loss pieces)
    (inD : W ∈ pieces)
    (m : x ∈ fringe d (W \ failed d q y P) (omissions d q y P loss v)) :
    x ∈ C ∧ v ≠ x ∧ closeTo d.G O' x ∧ x ∉ loss ∧ Sampled d q y (insert x P) ∧
      ∃ u ∈ W, d.G.Adj x u ∧ u ∉ failed d q y P := by
  obtain ⟨o,out,keep,i,a,e⟩ := mem_filter.mp m
  obtain ⟨iw,s⟩ := mem_sdiff.mp a
  have nl : x ∉ loss := fun l => keep (mem_insert_of_mem (mem_union_left _ l))
  have ok : x ∉ failed d q y P := fun l => keep (mem_insert_of_mem (mem_union_right _ l))
  obtain ⟨c,h⟩ := part.cover x o nl
  refine ⟨c,fun eq => keep (mem_insert.mpr (.inl eq.symm)),?_,nl,
    by_contra fun n => ok (mem_filter.mpr ⟨o,n⟩),i,iw,e.symm,s⟩
  rcases h with r|⟨T,t,j⟩
  · exact r
  by_cases eq : W = T
  · subst T
    exact (out (mem_sdiff.mpr ⟨j,ok⟩)).elim
  exact ((part.apart W inD T t eq i iw x j).2 e).elim

theorem FirstPath.penultimate (l : FirstPath d q y L P f n w r) :
    f (n-1) ∈ parity f n 1 ∧ f (n-1) ≠ f n := by
  have even : n%2 = 0 := even_length (l.line.number l.growth l.len l.left l.right).toHyp
  have pos := l.len
  refine ⟨in_parity.mpr ⟨n-1,Nat.sub_le _ _,by omega,rfl⟩,?_⟩
  intro eq
  have := l.line.inj _ (Nat.sub_le n 1) _ le_rfl eq
  omega
end
end AHC.State.Sample
