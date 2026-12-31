import AsymptoticHadwiger.CoverUsable
import AsymptoticHadwiger.ForcedContact
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}


/-- The partition, retained families and row tests at the end supplied by
Lemma 13. W includes the partial profiles at the odd positions and H is
the subfamily attaching only at the penultimate position. -/
structure EndPartition (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (C P A Y W H M : Names) (pieces : Finset Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  part : OutsidePieces d C (parity f n 1) M pieces
  regions : ∀ R ∈ pieces, Region d R (z^945)
  freq : ∀ R ∈ pieces, ∀ i ∈ d.A, (contact L R i).Nonempty → z^945 ≤ (contact L R i).card
  number : (pieces.card:ℝ) ≤ z^2
  losses : (M.card:ℝ) ≤ z^994
  families : NearFamilies p d (z^120) L C P A Y W M f n
  keep : ∀ x ∈ C, x ∉ M → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x →
      x ∈ Y ∨ x ∈ H
  profiles : PartialProfiles d z L C P W f n
  attach : PartialFamily d z L P W H f n
  left : LeftFamily p d (z^120) L P A f n
  inside : A ⊆ C
  many : ManyCopies L A (z^900)
  right : ∀ v ∈ Y, ∀ j, L j (f n) → L j v
  subRight : Y ⊆ C
  retained : f (n-1) ∉ M
  thick : ∀ R ∈ pieces, ∀ x ∈ R,
    z^945 ≤ ((R.filter fun u => rounded p d u = rounded p d x).card:ℝ)
  pairs : ∃ E, PairTests p d (Y ∪ H) E (z^300+1) ∧ E.card ≤ 2 ∧ ∀ S ∈ E, S.card ≤ P.card+1

variable {r : ℕ}

theorem EndPartition.choose (m : EndPartition p d z L C P A Y W H M pieces f n)
    (s : EndSpace p d z δ L C P J k f n)
    (mn : MinimumOrder d p.q (z^120) L C P) (mates : MateSupply p d L C z)
    (supply : InsertionSupply d (f n) Y (z^996))
    (pre : PreparedEnd d p.q (z^120) L C P N (f n) pieces r)
    (miss : i ∈ misses d P) (pr : PrivateAt L P (f n) i)
    (small : (reached d.G L P (f n) pieces (z^945)).card ≤ r)
    (no : ∀ R ∈ reached d.G L P (f n) pieces (z^945), ¬AHC.Path.contact L R i) :
    ∃ j B x u b h, EndSelection p d z δ L C P B A W J k f n x j h u b ∧
      (∀ R ∈ reached d.G L P (f n) pieces (z^945), ¬AHC.Path.contact L R j) ∧
      (chosenLabels L P A J (f n) u).Nonempty := by
  obtain ⟨F,U,space,ext⟩ := s.space
  have one : 1 ≤ z := by linarith only [space.large]
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show P.card+2 ≤ P.card+3 by omega)).trans s.few
  have ins := supply.available space ext s.setup.first.sample few
    (m.losses.trans (pow_le_pow_right₀ one (by decide : 994 ≤ 995))) m.number le_rfl
  have seen := s.partial_contact m.part m.keep ins m.profiles m.attach pre miss pr small no
  obtain ⟨h,t,a⟩ := s.setup.pat.private_copy s.setup.sub
    (s.setup.first.line.inside 0 (Nat.zero_le _))
    ((Nat.le_add_right _ _).trans s.size) s.setup.first.left
  obtain ⟨j,B,x,u,b,e,_,g,c⟩ := s.select_with_label mn mates m.left m.inside m.many
    m.profiles m.attach h.property ⟨t,a⟩ pre miss pr (filter_subset _ _) small no seen
  exact ⟨j,B,x,u,b,h.val,e,g,c⟩

end
end AHC.State.Sample
