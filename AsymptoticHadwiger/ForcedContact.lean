import AsymptoticHadwiger.SelectWithLabel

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

/-- If every chosen label is present in a usable piece, the
ordering argument forces one of the pieces to have a new contact. -/
theorem EndSelection.new_contact {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (eq : p = paperParams δ hd t ht) (ez : z = scale t)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (test : OrderTests p d (z^120) δ z k)
    (s : EndSpace p d z δ L C P J k f n)
    (e : EndSelection p d z δ L C P B A W J k f n x i h u b)
    (w : PartialProfiles d z L C P W f n)
    (left : LeftFamily p d (z^120) L P A f n)
    (r : NearFamilies p d (z^120) L C P A Y W M f n)
    (part : OutsidePieces d C (parity f n 1) M pieces) (sub : D ⊆ pieces)
    (access : ∀ T ∈ D, Accessible d p.q (z^120) L {f n} (parity f n 1) T (z^945))
    (labels : K = chosenLabels L P A J (f n) u) (ne : K.Nonempty)
    (cover : ∀ j ∈ K, ∃ T ∈ D, AHC.Path.contact L T j)
    (useful : ∀ T ∈ D, ∃ j ∈ K, AHC.Path.contact L T j)
    (no : ∀ T ∈ D, ¬AHC.Path.contact L T i)
    (right : ∀ v ∈ Y, ∀ j, L j (f n) → L j v)
    (pairs : PairTests p d Y E (z^300+1))
    (count : E.card ≤ 2) (small : ∀ S ∈ E, S.card ≤ P.card+1)
    (few : (2:ℝ)^(P.card + 3 + 2*D.card) ≤ z) (losses : (M.card:ℝ) ≤ z^994) :
    ∃ T ∈ D, ∃ v ∈ T, ∃ j, L j v ∧ ¬L j (f n) := by
  subst K
  by_contra! inc
  obtain ⟨Z,res,cost⟩ := s.reserve e.comp.priv x
  have path := (subset_insert x P).trans res.path
  have families := r.gates s.setup e.largest path
  have pc := (subset_insert x P).trans e.comp.fixed
  have sz := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_right e.bound (2*D.card))).trans few
  refine finish_ordering hd ht eq ez space vld cut test e.comp part sub access res families
    (e.choice.to_endChoices left e.comp (w.odd u e.largest.1) e.good res)
    ⟨ne,fun j m => m.2.1,cover,useful,no,?_⟩ (fun _ m => e.choice.absent m)
    right pairs count (fun S m => (small S m).trans (Nat.add_le_add_right (card_le_card pc) 1))
    sz losses cost
  rintro T m j ⟨v,a,l⟩
  exact inc T m v a j l

end
end AHC.State.Sample
