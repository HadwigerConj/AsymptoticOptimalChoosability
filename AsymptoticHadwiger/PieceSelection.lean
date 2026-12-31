import AsymptoticHadwiger.LightPiece
import AsymptoticHadwiger.SamplingFinite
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


structure SamplingSpace (p : Params) (U : Names) (z : ℝ) : Prop where
  large : 3000 ≤ z
  nonneg : 0 ≤ p.ρ
  rho : p.ρ ≤ z
  rank : (p.R:ℝ) ≤ z
  order : (U.card:ℝ) ≤ z^1001

theorem SamplingSpace.targets (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (L : ℕ → ℕ → Prop) (P Z W : Names) :
    ((Sample.targets d L P Z W).card:ℝ) ≤ z^2000 := by
  have n : (d.A.card:ℝ) ≤ z^1001 := (Nat.cast_le.mpr (card_le_card
    (vld.active.trans (subset_union_right.trans vld.toValid.live_sub)))).trans space.order
  refine (Nat.cast_le.mpr (targets_count _ _ _ _ _)).trans ?_
  push_cast
  linarith only [n,power_large space.large (by decide : 0 < 1001),
    power_gap space.large (by decide : 1001 < 2000) (by norm_num : (2:ℝ) ≤ 3000)]

theorem Meets.at_end (r : Meets d (W \ Z) (targets d L {v} Z W) S) :
    (∃ u ∈ S, d.G.Adj u v) ∧
      ∀ i ∈ d.A, (∃ t ∈ W, L i t) → ∃ t ∈ S, L i t := by
  constructor
  · obtain ⟨u,m⟩ := r.hit _ (mem_insert_self _ _)
    obtain ⟨h,k⟩ := mem_inter.mp m
    obtain ⟨x,l,e⟩ := (mem_filter.mp (mem_sdiff.mp h).1).2
    obtain rfl := mem_singleton.mp l
    exact ⟨u,k,e.symm⟩
  rintro i m ⟨u,t,e⟩
  have l : (contact L W i).Nonempty := ⟨u,mem_filter.mpr ⟨t,e⟩⟩
  obtain ⟨x,s⟩ := r.hit _ (mem_insert_of_mem (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨m,l⟩,rfl⟩))
  obtain ⟨a,b⟩ := mem_inter.mp s
  exact ⟨x,b,(mem_filter.mp (mem_sdiff.mp a).1).2⟩

theorem SamplingSpace.select (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (initial : Sampled d p.q (z^120) B) (few : (2:ℝ)^B.card ≤ z)
    (pieces : ∀ W ∈ D, Accessible d p.q (z^120) L {v} O' W (z^945))
    (count : (D.card:ℝ) ≤ z^2) (loss : z^940 + (Z.card:ℝ) ≤ z^945) :
    Joint d p.q (z^120) D (fun W => W \ Z) (Sample.targets d L {v} Z) B (4*z^80) := by
  have nz : 0 < z := by linarith only [space.large]
  apply sample_many space.large vld space.nonneg space.rho space.rank space.order initial few count
  · exact fun W m => (pieces W m).region.delete (by positivity) loss
  · exact fun W m => targets_large (pieces W m).adj (pieces W m).many loss
  exact fun W _ => space.targets vld _ _ _ _

theorem SamplingSpace.crossing (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (reg : Accessible d p.q (z^120) L {v} O' W (z^945))
    (u : i ∈ W) (edge : d.G.Adj x i) (few : (2:ℝ)^(P.card+2) ≤ z)
    (a : Sampled d p.q (z^120) (insert x P)) (b : Sampled d p.q (z^120) (insert i P)) :
    ∃ S, PieceSample d p.q (z^120) L P W S v x := by
  let B := insert x (insert i P)
  have k : B.card ≤ P.card + 2 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1)
  have small : (2:ℝ)^B.card ≤ z := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k).trans few
  have one : 1 ≤ z := by linarith only [space.large]
  have count : (({W} : Finset Names).card:ℝ) ≤ z^2 := by
    rw [card_singleton,Nat.cast_one]
    exact one_le_pow₀ one
  have loss : z^940 + ((∅ : Names).card:ℝ) ≤ z^945 := by
    simp only [card_empty,Nat.cast_zero,add_zero]
    exact pow_le_pow_right₀ one (by decide)
  obtain ⟨T,s,_,c⟩ := space.select vld (a.pair b edge) small
    (fun V m => (mem_singleton.mp m).symm ▸ reg) count loss
  obtain ⟨A,t,h,_⟩ := c W (mem_singleton_self _)
  have j := h.adjoin (singleton_subset_iff.mpr (show i ∈ W \ ∅ by simpa using u))
  obtain ⟨r,l⟩ := j.at_end
  refine ⟨A ∪ {i},j.sub.trans sdiff_subset,s.mono ?_,j.joined,r,⟨i,by simp,edge.symm⟩,l⟩
  intro w m
  simp only [mem_insert,mem_union,mem_singleton] at m ⊢
  rcases m with h|h|h|h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inr h))
  · exact .inr (t h)
  exact .inl (.inr (.inl h))
end
end AHC.State.Sample
