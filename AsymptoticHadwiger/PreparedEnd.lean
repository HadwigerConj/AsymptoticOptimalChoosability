import AsymptoticHadwiger.ReserveLabels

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

/-- A prescription specifies a list of pieces and the status of one
profile. The selected label has no exceptional vertex on the final path. -/
structure PreparedEnd (d : Data) (rate y : ℝ) (L : ℕ → ℕ → Prop)
    (C P N : Names) (b : ℕ) (pieces : Finset Names) (k : ℕ) : Prop where
  avoidFixed : b ∉ exceptions d rate y N
  choose : ∀ D ⊆ pieces, D.card ≤ k → ∀ x ∈ C, ∀ i,
    Prescribed d rate y L N P b D i →
    ∃ j, Prescribed d rate y L N P b D j ∧ (L j x ↔ L i x) ∧
      ∀ v ∈ P, v ∉ exceptional d rate y j

theorem PreparedEnd.preselection {rate : ℝ} (pre : PreparedEnd d rate y L C P N b pieces k)
    (bc : b ∈ C) (bp : b ∈ P) : Preselection d rate y L N P b pieces k := by
  have labels (D : Finset Names) : ∃ j, D ⊆ pieces → D.card ≤ k →
      (∃ i, Prescribed d rate y L N P b D i) →
      Prescribed d rate y L N P b D j ∧ b ∉ exceptional d rate y j := by
    by_cases e : D ⊆ pieces ∧ D.card ≤ k ∧ ∃ i, Prescribed d rate y L N P b D i
    · obtain ⟨s,t,i,h⟩ := e
      obtain ⟨j,r,_,a⟩ := pre.choose D s t b bc i h
      exact ⟨j,fun _ _ _ => ⟨r,a _ bp⟩⟩
    exact ⟨0,fun s t i => (e ⟨s,t,i⟩).elim⟩
  choose f a using labels
  exact ⟨pre.avoidFixed,f,a⟩

theorem PreparedEnd.from_miss (pre : PreparedEnd d p.q y L C P N b pieces k)
    (prof : ProfileRules p d y C L) (bc : b ∈ C) (bp : b ∈ P)
    (miss : i ∈ misses d P) (pr : PrivateAt L P b i)
    (sub : D ⊆ pieces) (small : D.card ≤ k)
    (no : ∀ W ∈ D, ¬AHC.Path.contact L W i) (m : x ∈ C) :
    ∃ j, PrivateAt L P b j ∧ d.G.Adj b j ∧ (∀ W ∈ D, ¬AHC.Path.contact L W j) ∧
      (L j x ↔ L i x) ∧ ∀ v ∈ P, v ∉ exceptional d p.q y j := by
  have bad : b ∈ exceptional d p.q y i :=
    by_contra fun t => miss.2 b bp (prof.actual b bc i pr.1 t)
  have fixed (v) (t : v ∈ N) (e : v ∈ exceptional d p.q y i) :=
    avoids pre.avoidFixed miss.1 ⟨v,t,e⟩ bad
  obtain ⟨j,⟨h,r,_⟩,a,t⟩ := pre.choose D sub small x m i
    ⟨pr,fun W m v n l => no W m ⟨_,n,l⟩,fixed⟩
  refine ⟨j,h,prof.actual _ bc _ h.1 (t _ bp),?_,a,t⟩
  rintro W m ⟨v,l,k⟩
  exact r W m v l k

end
end AHC.State.Sample
