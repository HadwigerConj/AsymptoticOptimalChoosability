import AsymptoticHadwiger.ExitContradiction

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

/-- Section 11 from the chosen path and end families of Section 6
and the profile inclusion for usable pieces. -/
theorem finish_ordering {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (eq : p = paperParams δ hd t ht) (ez : z = scale t)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (test : OrderTests p d (z^120) δ z k)
    (c : Comparison p d (z^120) δ L C P B J k f n x i h)
    (part : OutsidePieces d C (parity f n 1) M pieces) (sub : D ⊆ pieces)
    (access : ∀ W ∈ D, Accessible d p.q (z^120) L {f n} (parity f n 1) W (z^945))
    (l : Reserved p d (z^120) P Z i x)
    (fam : GateClasses d L C P A Y M Z K f n)
    (choices : ∀ R, B ⊆ R → R ⊆ B ∪ (C \ Z) → Sampled d p.q (z^120) R →
      EndChoices p d (z^120) L P R (A ∩ R) J K f n x h u b)
    (s : ChosenPieces L P K D (f n) i) (omitX : ∀ q ∈ K, ¬L q x)
    (right : ∀ v ∈ Y, ∀ j, L j (f n) → L j v)
    (pairs : PairTests p d Y E (z^300+1))
    (count : E.card ≤ 2) (small : ∀ S ∈ E, S.card ≤ B.card+1)
    (few : (2:ℝ)^(B.card + 2*D.card) ≤ z) (losses : (M.card:ℝ) ≤ z^994)
    (cost : z^940 + (Z.card:ℝ) ≤ z^945) : False := by
  have path := c.setup.first
  have out := path.line.inside 1 path.len
  have init : ExitSetup p d z L C (parity f n 1) M Z B Y pieces D E (f n) :=
    ⟨c.setup.rules,part,⟨_,in_parity.mpr ⟨1,path.len,rfl,rfl⟩,path.sample.sub out⟩,
      sub,access,c.sample,few,losses,cost,pairs,count,small,fun W m v a j k =>
        right v a j (s.inclusion W m j k)⟩
  have pos : 0 < p.θ := by
    rw [eq]
    change 0 < (t:ℝ)^(-(0.005:ℝ))
    have : 0 < (t:ℝ) := by linarith
    positivity
  obtain ⟨R,V,g,r⟩ := init.draw hd ht eq ez space vld cut test.bounds pos
  exact r.contradiction c test part sub l fam (choices R r.fixed r.sub r.sample) s omitX

end
end AHC.State.Sample
