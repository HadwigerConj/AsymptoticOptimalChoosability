import AsymptoticHadwiger.ExitSetup

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

variable {pieces : Finset Names}

structure ExitDraw (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (C O M Z B Y R : Names) (D : Finset Names) (b : ℕ)
    (V : Names → Names) (g : Names → ℕ) : Prop where
  fixed : B ⊆ R
  sub : R ⊆ B ∪ (C \ Z)
  sample : Sampled d p.q (z^120) R
  mem : ∀ W ∈ D, g W ∈ R
  gate : ∀ W ∈ D, ∃ u ∈ V W, ExitEdge d O M Z Y W (g W) u
  sets : ∀ W ∈ D, V W ⊆ R
  meets : ∀ W ∈ D, Meets d (W \ Z) (targets d L {b} Z W) (V W)

theorem ExitSetup.draw {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (eq : p = paperParams δ hd t ht) (ez : z = scale t)
    (s : ExitSetup p d z L C O M Z B Y pieces D E b)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (test : TestBounds p (z^120) z) (pt : 0 < p.θ) :
    ∃ R V g, ExitDraw p d z L C O M Z B Y R D b V g := by
  obtain ⟨T,bt,sub,sz,sa,edges⟩ := s.edges hd ht eq ez space vld cut test pt
  choose! g mem u inside edge using edges
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) sz).trans s.few
  have n : D.card ≤ B.card + 2*D.card := by omega
  have count : (D.card:ℝ) ≤ z^2 := by
    have b : (D.card:ℝ) < 2^D.card := by exact_mod_cast Nat.lt_two_pow_self (n:=D.card)
    have l := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) n).trans s.few
    exact (b.le.trans l).trans (by nlinarith only [space.large])
  obtain ⟨X,samp,_,hits⟩ := space.select vld sa few s.access count s.cost
  choose! Q qsub meet _ using hits
  let V (W : Names) := Q W ∪ {u W}
  have ok (W) (m : W ∈ D) : Meets d (W \ Z) (targets d L {b} Z W) (V W) :=
    (meet W m).adjoin (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨(edge W m).inside,(edge W m).safe⟩))
  let R := T ∪ D.biUnion V
  have small : R ⊆ T ∪ X := by
    refine union_subset subset_union_left ?_
    intro v r
    obtain ⟨W,m,k⟩ := mem_biUnion.mp r
    rcases mem_union.mp k with l|l
    · exact mem_union_right _ (qsub _ m l)
    rw [mem_singleton.mp l]
    exact mem_union_left _ (inside _ m)
  refine ⟨R,V,g,bt.trans subset_union_left,union_subset sub ?_,samp.mono small,
    fun W m => mem_union_left _ (mem W m),?_,?_,ok⟩
  · intro v r
    obtain ⟨W,m,k⟩ := mem_biUnion.mp r
    obtain ⟨a,l⟩ := mem_sdiff.mp ((ok W m).sub k)
    exact mem_union_right _ (mem_sdiff.mpr ⟨s.part.sub W (s.pieces_sub m) a,l⟩)
  · exact fun W m => ⟨_,mem_union_right _ (mem_singleton_self _),edge W m⟩
  exact fun W m _ k => mem_union_right _ (mem_biUnion.mpr ⟨W,m,k⟩)

end
end AHC.State.Sample
