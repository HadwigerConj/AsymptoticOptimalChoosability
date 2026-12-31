import AsymptoticHadwiger.DrawExitSamples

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

/-- No vertex of a sample or new boundary vertex is taken from Z.
The old sample can include some prescribed vertices of the pieces. -/
structure Reserved (p : Params) (d : Data) (y : ℝ) (P Z : Names) (i x : ℕ) : Prop where
  path : insert x P ⊆ Z
  label : exceptional d p.q y i ⊆ Z
  pathLabels : exceptions d p.q y P ⊆ Z

theorem Comparison.extend_draw (c : Comparison p d (z^120) δ L C P B J k f n x i h)
    (l : Reserved p d (z^120) P Z i x)
    (r : ExitDraw p d z L C O M Z B Y R D b V g) :
    Comparison p d (z^120) δ L C P R J k f n x i h := by
  have sub : R ⊆ C := r.sub.trans (union_subset c.sub sdiff_subset)
  refine ⟨c.setup,c.capacity,sub,c.fixed.trans r.fixed,r.sample,c.out,c.attach,c.bx,c.inc,
    c.partialEnd,c.priv,c.sees,?_,c.rep,c.start,c.good⟩
  intro t m e
  exact (mem_union.mp (r.sub m)).elim (fun a => c.safe t a e)
    (fun a => (mem_sdiff.mp a).2 (l.label e))

theorem ExitDraw.final_sample
    (r : ExitDraw p d z L C O M Z B Y R D b V g)
    (l : Reserved p d (z^120) P Z i x) (m : W ∈ D)
    (miss : ¬AHC.Path.contact L W i) (avoid : ¬AHC.Path.contact L W h)
    (rep : q ∈ J) (lab : q ∈ d.A) (pr : PrivateAt L P b q)
    (hit : AHC.Path.contact L W q) (absent : ¬L q x) :
    FinalSample p d (z^120) L P R (V W) J b x i h q := by
  have t := r.meets _ m
  obtain ⟨⟨v,u,e⟩,all⟩ := t.at_end
  have sub := t.sub.trans sdiff_subset
  refine ⟨r.sets W m,t.joined,disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp (t.sub b)).2 (l.path a)),⟨v,u,e.symm⟩,?_,?_,rep,pr,all q lab hit,
    absent,fun _ a b => (mem_sdiff.mp (t.sub a)).2 (l.pathLabels b)⟩
  · rintro ⟨x,a,b⟩
    exact miss ⟨x,sub a,b⟩
  rintro ⟨x,a,b⟩
  exact avoid ⟨x,sub a,b⟩

theorem ExitDraw.separation (r : ExitDraw p d z L C O M Z B Y R D b V g)
    (sep : Separated d.G D) (m : W ∈ D) (l : T ∈ D) (ne : W ≠ T) :
    Disjoint (V W) (V T) ∧ ∀ v ∈ V W, ¬reaches d.G v (V T) := by
  have a := (r.meets W m).sub.trans sdiff_subset
  have b := (r.meets T l).sub.trans sdiff_subset
  refine ⟨disjoint_left.mpr (fun _ x y => (sep _ m _ l ne _ (a x) _ (b y)).1 rfl),?_⟩
  rintro v x ⟨u,y,e⟩
  exact (sep _ m _ l ne _ (a x) _ (b y)).2 e

end
end AHC.State.Sample
