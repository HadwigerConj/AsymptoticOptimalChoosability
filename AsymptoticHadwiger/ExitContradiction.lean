import AsymptoticHadwiger.RetainedGate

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

theorem ExitDraw.contradiction
    (r : ExitDraw p d z L C (parity f n 1) M Z B Y R D (f n) V g)
    (c : Comparison p d (z^120) δ L C P B J k f n x i h)
    (test : OrderTests p d (z^120) δ z k)
    (part : OutsidePieces d C (parity f n 1) M pieces) (sub : D ⊆ pieces)
    (l : Reserved p d (z^120) P Z i x)
    (fam : GateClasses d L C P A Y M Z K f n)
    (m : EndChoices p d (z^120) L P R (A ∩ R) J K f n x h u b)
    (s : ChosenPieces L P K D (f n) i) (omitX : ∀ q ∈ K, ¬L q x) : False := by
  have path := c.setup.first
  obtain ⟨ends,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have hs (W) (a : W ∈ D) : ¬AHC.Path.contact L W h :=
    fun hit => ends.diff (c.start.2 _ ends.right.1 (s.inclusion W a h hit)).symm
  have lab (q) (b : q ∈ K) : q ∈ d.A := c.setup.pat.active (m.labels b)
  have sep : Separated d.G D := fun W a T l => part.apart W (sub a) T (sub l)
  choose! q qk hits using s.usable
  refine (c.extend_draw l r).ordering (D:=D) (V:=V) (g:=g) (l:=q)
    test m s.ne ?_ qk ?_ (fun W a T b => r.separation sep a b) ?_
  · intro W a
    exact r.final_sample l a (s.misses _ a) (hs _ a) (m.labels (qk W a))
      (lab _ (qk W a)) (s.priv _ (qk W a)) (hits W a) (omitX _ (qk W a))
  · exact fun W a => r.retained part l a (sub a) c.sub fam (qk W a)
  intro j b
  obtain ⟨W,a,hit⟩ := s.cover j b
  exact ⟨W,a,(r.meets W a).at_end.2 j (lab j b) hit⟩

end
end AHC.State.Sample
