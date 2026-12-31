import AsymptoticHadwiger.ExcludePrepared
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

/-- Allow repetitions so that one finite type works for every order up to k. -/
abbrev Code (X : Finset Names) (k : ℕ) :=
  (Fin k → ↥X) × Finset (Fin k) × Finset (Fin k × Fin k) × Finset (Fin k × Fin k)

structure Records (d : Data) (κ : ℕ → Names) (a : Code X k) (S P : Names)
    (e : Fin k → ℕ) : Prop where
  sub : P ⊆ S
  inside : ∀ i, e i ∈ S
  onto : ∀ v ∈ S, ∃ i, e i = v
  classes : ∀ i, κ (e i) = (a.1 i).val
  path : ∀ i, e i ∈ P ↔ i ∈ a.2.1
  equal : ∀ i j, e i = e j ↔ (i,j) ∈ a.2.2.1
  edges : ∀ i j, d.G.Adj (e i) (e j) ↔ (i,j) ∈ a.2.2.2

theorem record (d : Data) (ps : P ⊆ S) (ne : S.Nonempty) (size : S.card ≤ k)
    (c : ∀ v ∈ S, κ v ∈ X) : ∃ a : Code X k, ∃ e, Records d κ a S P e := by
  haveI : Nonempty ↥S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin k) by simpa using size)
  let e := fun i => (Function.invFun g i).val
  have inside (i) : e i ∈ S := (Function.invFun g i).property
  let a : Code X k := (fun i => ⟨κ (e i),c _ (inside i)⟩,
    univ.filter (fun i => e i ∈ P),
    univ.filter (fun ij => e ij.1 = e ij.2),
    univ.filter (fun ij => d.G.Adj (e ij.1) (e ij.2)))
  refine ⟨a,e,ps,inside,?_,fun _ => rfl,by simp [a],by simp [a],by simp [a]⟩
  intro v m
  exact ⟨g ⟨v,m⟩,congrArg Subtype.val (Function.leftInverse_invFun g.injective ⟨v,m⟩)⟩

def factor (k : ℕ) := Fintype.card
  (Finset (Fin k) × Finset (Fin k × Fin k) × Finset (Fin k × Fin k))

theorem count (X : Finset Names) (k : ℕ) :
    Fintype.card (Code X k) = X.card ^ k * factor k := by
  unfold Code factor
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

end Shapes
end
end AHC.State.Sample
