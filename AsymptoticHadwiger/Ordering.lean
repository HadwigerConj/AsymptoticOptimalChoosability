import AsymptoticHadwiger.StartOfPiece

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}

/-- Section 11. Jointly sampled pieces covering the chosen labels
cannot have the boundary edges furnished by the separator argument. -/
theorem Comparison.ordering {κ : Type} {D : Finset κ} {V : κ → Names} {g l : κ → ℕ}
    (c : Comparison p d y δ L C P B J k f n x i h)
    (t : OrderTests p d y δ z k)
    (m : EndChoices p d y L P B A J K f n x h u b)
    (ne : K.Nonempty)
    (s : ∀ a ∈ D, FinalSample p d y L P B (V a) J (f n) x i h (l a))
    (chosen : ∀ a ∈ D, l a ∈ K)
    (gate : ∀ a ∈ D, RetainedGate p d y L P B (V a) A f n x (g a) (l a))
    (sep : ∀ a ∈ D, ∀ o ∈ D, a ≠ o →
      Disjoint (V a) (V o) ∧ ∀ v ∈ V a, ¬reaches d.G v (V o))
    (cover : ∀ j ∈ K, ∃ a ∈ D, AHC.Path.contact L (V a) j) :
    False := by
  obtain ⟨F,U,vld⟩ := t.extremal
  let R := insert i J
  let K' : Set R := {j | j.val ∈ K}
  let h' : R := ⟨h,Set.mem_insert_of_mem _ c.rep⟩
  have init (a) (r : a ∈ D) := c.initial_vertex t m (s a r) (chosen a r) (gate a r)
  have start (a) (r : a ∈ D) :
      PieceStart d.G (restricted L R) B K' h' (V a) (g a) := by
    obtain ⟨va,miss,_⟩ := init a r
    exact ⟨(s a r).sub,(gate a r).mem,(s a r).con,(gate a r).link,
      (m.full _ va).1 _ c.start,(s a r).avoid,fun j k => miss _ k⟩
  have clique (a) (r : a ∈ D) (o) (e : o ∈ D) :=
    m.clique _ (init a r).1 _ (init o e).1
  obtain ⟨q,hq⟩ := ne
  obtain ⟨a,ad,_⟩ := cover q hq
  have all (j : R) (jk : j ∈ K') :
      ∃ o ∈ D, AHC.Path.contact (restricted L R) (V o) j := cover _ jk
  obtain ⟨o,e,full⟩ := (c.growth t.bounds vld t.room).one_piece
    (show D.Nonempty from ⟨a,ad⟩) start clique sep all
  obtain ⟨j,jk,miss⟩ := (init o e).2.2
  exact miss (full ⟨j,Set.mem_insert_of_mem i (m.labels jk)⟩ jk)

end
end AHC.State.Sample
