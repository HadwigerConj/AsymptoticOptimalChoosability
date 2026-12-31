import AsymptoticHadwiger.BadPiece
import AsymptoticHadwiger.ReachedCount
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

variable {t : ℕ}

theorem EndPartition.short_list
    (hd : 0 < δ) (ht : 1 < (t:ℝ)) (eq : p = paperParams δ hd t ht) (ez : z = scale t)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (cut : Boundary.NoCut p U d)
    (m : EndPartition p d z L C P A Y W H M pieces f n)
    (s : EndSpace p d z δ L C P J k f n)
    (pre : PreparedEnd d p.q (z^120) L C P N (f n) pieces ⌈7/δ^2⌉₊)
    (miss : i ∈ misses d P) (pr : PrivateAt L P (f n) i)
    (none : ∀ R ∈ pieces, z^945 ≤ (hood d.G R (f n)).card → ∀ x ∈ R, ¬L i x) :
    (reached d.G L P (f n) pieces (z^945)).card < ⌈7/δ^2⌉₊ := by
  subst p z
  have one : 1 ≤ scale t := by linarith only [space.large]
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show P.card+2 ≤ P.card+3 by omega)).trans s.few
  have pt : 0 < (paperParams δ hd t ht).θ :=
    Real.rpow_pos_of_pos (by linarith : 0 < (t:ℝ)) _
  obtain ⟨D,pairs,count,rows⟩ := m.pairs
  have fee := piece_costs hd ht space vld s.setup.first.sample few
    (m.losses.trans (pow_le_pow_right₀ one (by decide : 994 ≤ 995))) count rows (f n)
  have bp := s.setup.first.line.inside n le_rfl
  exact s.setup.reached_count space vld s.room s.tests cut pt m.part m.retained few fee
    pairs (fun x c n h => mem_union.mpr (m.keep x c n h))
    (pre.preselection (s.setup.sub bp) bp) miss pr none m.number m.regions m.freq m.thick

/-- The data for the new contact in Section 8, including the avoidance
conditions that allow an extension of the joint sample. -/
def BeyondEnd (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P A W : Names) (J : Set ℕ) (k : ℕ) (f : ℕ → ℕ) (n : ℕ) (pieces : Finset Names) :=
  ∃ j B x u b h, EndSelection p d z δ L C P B A W J k f n x j h u b ∧
    ∃ R ∈ pieces, ¬AHC.Path.contact L R j ∧
    ∃ q ∈ chosenLabels L P A J (f n) u, ∃ v,
      Entry p d z L P R (f n) x j q v ∧ profileLe L v (f n) ∧
      ∃ y ∈ R, ¬profileLe L y (f n)

end
end AHC.State.Sample
