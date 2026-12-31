import AsymptoticHadwiger.PartialContact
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

variable {r : ℕ}

/-- A partial vertex sees the original actual miss from Lemma 13.
The label supplied by the table can differ from that miss. -/
theorem EndSpace.partial_contact (s : EndSpace p d z δ L C P J k f n)
    (part : OutsidePieces d C (parity f n 1) M pieces)
    (keep : ∀ x ∈ C, x ∉ M → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x →
      x ∈ Y ∨ x ∈ H)
    (ins : CanInsert p d z (f n) Y P M pieces)
    (w : PartialProfiles d z L C P W f n) (fml : PartialFamily d z L P W H f n)
    (pre : PreparedEnd d p.q (z^120) L C P N (f n) pieces r)
    (miss : i ∈ misses d P) (pr : PrivateAt L P (f n) i)
    (small : (reached d.G L P (f n) pieces (z^945)).card ≤ r)
    (no : ∀ R ∈ reached d.G L P (f n) pieces (z^945), ¬AHC.Path.contact L R i) :
    AHC.Path.contact L H i := by
  have bp := s.setup.first.line.inside n le_rfl
  have bc := s.setup.sub bp
  have hc := fml.sub.trans w.sub
  have choose (x) (c : x ∈ C) :
      ∃ j, PrivateAt L P (f n) j ∧ (L j x ↔ L i x) ∧ AHC.Path.contact L H j := by
    obtain ⟨j,priv,adj,avoid,eq,_⟩ :=
      pre.from_miss s.setup.rules bc bp miss pr (filter_subset _ _) small no c
    exact ⟨j,priv,eq,s.partial_for part keep ins priv adj avoid⟩
  obtain ⟨_,_,_,v,vh,_⟩ := choose _ bc
  obtain ⟨u,m,top⟩ := s.largest fml.many hc
    (fun x a => w.odd x (fml.sub a)) (fun x a => w.misses x (fml.sub a)) ⟨v,vh⟩
  obtain ⟨j,p,eq,x,a,t⟩ := choose u (hc m)
  exact ⟨u,m,eq.mp (top x a (show j ∈ endProfile L P (f n) x from ⟨p,t⟩)).2⟩

end
end AHC.State.Sample
