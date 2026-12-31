import AsymptoticHadwiger.EndSpace

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

/-- The retained classes of neighbours of the odd positions that
see some, but not all, of the private labels at the last end. -/
structure PartialProfiles (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (C P W : Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  sub : W ⊆ C
  many : ManyCopies L W (z^900)
  odd : ∀ v ∈ W, reaches d.G v (parity f n 1)
  misses : ∀ v ∈ W, ¬SharesAt L P (f 0) v
  shares : ∀ v ∈ W, SharesAt L P (f n) v
  partialEnd : ∀ v ∈ W, ¬CoversAt L P (f n) v

def LargestAt (L : ℕ → ℕ → Prop) (P W : Names) (b u : ℕ) :=
  u ∈ W ∧ ∀ v ∈ W, endProfile L P b v ⊆ endProfile L P b u

theorem PartialProfiles.maximal (w : PartialProfiles d z L C P W f n)
    (s : EndSpace p d z δ L C P J k f n) (ne : W.Nonempty) :
    ∃ u, LargestAt L P W (f n) u := s.largest w.many w.sub w.odd w.misses ne

theorem LargestAt.copy (m : LargestAt L P W b u)
    (l : v ∈ W) (eq : ∀ j, L j u ↔ L j v) :
    LargestAt L P W b v :=
  ⟨l,fun x a j b => ⟨b.1,(eq j).mp (m.2 x a b).2⟩⟩

theorem LargestAt.none (m : LargestAt L P W b u)
    (l : v ∈ W) (a : j ∈ chosenLabels L P A J b u) : ¬L j v :=
  fun h => a.2.2.1 (m.2 v l (show j ∈ endProfile L P b v from ⟨a.2.1,h⟩)).2

structure NearFamilies (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C P A Y W M : Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  retain : ∀ v ∈ C, v ∉ M → v ∉ P → reaches d.G v (parity f n 1) →
    Sampled d p.q y (insert v P) ∧
    (FullAt d.G L P (f n) (f (n-1)) v → v ∈ Y) ∧
    (FullAt d.G L P (f 0) (f 1) v → v ∈ A) ∧
    (SharesAt L P (f n) v → ¬CoversAt L P (f n) v →
      ¬SharesAt L P (f 0) v → v ∈ W)

theorem NearFamilies.gates (r : NearFamilies p d y L C P A Y W M f n)
    (l : LightSetup p d y δ L C P J k f n)
    (m : LargestAt L P W (f n) u) (pz : P ⊆ Z) :
    GateClasses d L C P A Y M Z (chosenLabels L P A J (f n) u) f n := by
  constructor
  intro v a t no outside e
  obtain ⟨s,right,left,w⟩ := r.retain v a t (fun h => no (pz h)) e
  refine ⟨fun h => outside (right h),left,?_⟩
  intro q k hit
  by_contra bad
  apply m.none (A:=A) (J:=J) (v:=v) _ k hit
  refine w ⟨q,k.2.1,hit⟩ ?_ bad
  intro full
  have path := l.first
  obtain ⟨_,_,b⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  obtain ⟨x,r,h⟩ := e
  exact outside (right ((l.minimum v a s).replace b.leaf b.conn
    (fun i _ => b.skip i) ⟨x,path.odd_inside.1 r,h.symm⟩ full))

end
end AHC.State.Sample
