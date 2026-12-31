import AsymptoticHadwiger.ExitCosts
import AsymptoticHadwiger.JointExitEdges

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

/-- The set M contains the partition and family losses. Only Z and
the vertices failing individual sampling have to be removed inside a piece. -/
structure ExitSetup (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (C O M Z B Y : Names) (pieces D E : Finset Names) (b : ℕ) : Prop where
  rules : ProfileRules p d (z^120) C L
  part : OutsidePieces d C O M pieces
  outside : ∃ x ∈ O, x ∈ d.O
  pieces_sub : D ⊆ pieces
  access : ∀ W ∈ D, Accessible d p.q (z^120) L {b} O W (z^945)
  sample : Sampled d p.q (z^120) B
  few : (2:ℝ)^(B.card + 2*D.card) ≤ z
  losses : (M.card:ℝ) ≤ z^994
  cost : z^940 + (Z.card:ℝ) ≤ z^945
  pairs : PairTests p d Y E (z^300+1)
  count : E.card ≤ 2
  small : ∀ S ∈ E, S.card ≤ B.card+1
  common : ∀ W ∈ D, ∀ v ∈ Y, ∀ j, AHC.Path.contact L W j → L j v

theorem ExitSetup.edges {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (eq : p = paperParams δ hd t ht) (ez : z = scale t)
    (s : ExitSetup p d z L C O M Z B Y pieces D E b)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (test : TestBounds p (z^120) z) (pt : 0 < p.θ) :
    ∃ R, B ⊆ R ∧ R ⊆ B ∪ (C \ Z) ∧ R.card ≤ B.card + 2*D.card ∧
      Sampled d p.q (z^120) R ∧
      ∀ W ∈ D, ∃ v ∈ R, ∃ u ∈ R, ExitEdge d O M Z Y W v u := by
  subst p z
  apply joint_exits s.sample
  intro R sub size samp W m
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) size).trans s.few
  have costs := exit_costs hd ht space vld samp few s.losses s.cost s.count
    (fun S a => (s.small S a).trans (Nat.add_le_add_right (card_le_card sub) 1)) O
  have ne := space.cut_inside vld samp few (s.access _ m).region s.cost
  obtain ⟨x,o,w⟩ := s.outside
  obtain ⟨v,u,e,c,_,j⟩ := s.part.exit_edge s.rules vld cut test pt s.pairs (s.pieces_sub m)
    o w costs ne (s.common W m)
  exact ⟨v,u,e,c,s.part.sub W (s.pieces_sub m) e.inside,j⟩

end
end AHC.State.Sample
