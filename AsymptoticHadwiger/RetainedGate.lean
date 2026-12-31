import AsymptoticHadwiger.FinalSamples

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

/-- Classification of neighbours of the odd positions after discarding
small classes. A and Y are the two full end families. -/
structure GateClasses (d : Data) (L : ℕ → ℕ → Prop)
    (C P A Y M Z : Names) (K : Set ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop where
  classify : ∀ v ∈ C, v ∉ M → v ∉ Z → v ∉ Y → reaches d.G v (parity f n 1) →
    ¬FullAt d.G L P (f n) (f (n-1)) v ∧
    (FullAt d.G L P (f 0) (f 1) v → v ∈ A) ∧
    ∀ q ∈ K, L q v → SharesAt L P (f 0) v

theorem ExitDraw.retained
    (r : ExitDraw p d z L C (parity f n 1) M Z B Y R D (f n) V g)
    (part : OutsidePieces d C (parity f n 1) M pieces)
    (l : Reserved p d (z^120) P Z i x) (m : W ∈ D) (w : W ∈ pieces)
    (sub : B ⊆ C) (fam : GateClasses d L C P A Y M Z K f n) (qk : q ∈ K) :
    RetainedGate p d (z^120) L P R (V W) (A ∩ R) f n x (g W) q := by
  obtain ⟨u,a,e⟩ := r.gate W m
  have vc := (r.sub.trans (union_subset sub sdiff_subset)) (r.mem W m)
  obtain ⟨right,left,share⟩ := fam.classify _ vc e.outside e.fresh e.notFull e.odd
  refine ⟨⟨r.mem W m,fun h => e.fresh (l.path h),?_,e.odd,⟨u,a,e.edge⟩,
    fun h => e.fresh (l.pathLabels h)⟩,right,
    fun h => mem_inter.mpr ⟨left h,r.mem W m⟩,share q qk⟩
  intro t
  obtain ⟨v,a,b⟩ := e.odd
  exact part.off _ w _ (mem_sdiff.mp ((r.meets W m).sub t)).1 (.inr ⟨v,a,b.symm⟩)

structure ChosenPieces (L : ℕ → ℕ → Prop) (P : Names) (K : Set ℕ)
    (D : Finset Names) (b i : ℕ) : Prop where
  ne : K.Nonempty
  priv : ∀ j ∈ K, PrivateAt L P b j
  cover : ∀ j ∈ K, ∃ W ∈ D, AHC.Path.contact L W j
  usable : ∀ W ∈ D, ∃ j ∈ K, AHC.Path.contact L W j
  misses : ∀ W ∈ D, ¬AHC.Path.contact L W i
  inclusion : ∀ W ∈ D, ∀ j, AHC.Path.contact L W j → L j b

end
end AHC.State.Sample
