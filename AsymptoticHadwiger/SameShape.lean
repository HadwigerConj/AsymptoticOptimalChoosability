import AsymptoticHadwiger.SampleShapes
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

variable {a : Code X k} {e h' : Fin k → ℕ}

theorem Records.matching (u : Records d κ a S P e) (v : Records d κ a T W h') :
    ∃ σ : ℕ → ℕ, Set.InjOn σ (↑S : Set ℕ) ∧
      (∀ x ∈ S, ∀ y ∈ S, d.G.Adj (σ x) (σ y) ↔ d.G.Adj x y) ∧
      (∀ x ∈ S, κ (σ x) = κ x) ∧ S.image σ = T ∧ P.image σ = W := by
  let σ := fun x => if hx : x ∈ S then h' (u.onto _ hx).choose else 0
  have eq (i) : σ (e i) = h' i := by
    dsimp [σ]
    rw [dif_pos (u.inside i)]
    exact (v.equal _ _).mpr ((u.equal _ _).mp (u.onto _ (u.inside i)).choose_spec)
  refine ⟨σ,?_,?_,?_,?_,?_⟩
  · intro x hx y hy j
    obtain ⟨i,rfl⟩ := u.onto x hx
    obtain ⟨l,rfl⟩ := u.onto y hy
    rw [eq,eq] at j
    exact (u.equal _ _).mpr ((v.equal _ _).mp j)
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := u.onto x hx
    obtain ⟨l,rfl⟩ := u.onto y hy
    rw [eq,eq,v.edges,u.edges]
  · intro x hx
    obtain ⟨i,rfl⟩ := u.onto x hx
    rw [eq,v.classes,u.classes]
  · ext x
    constructor
    · intro hx
      obtain ⟨y,m,rfl⟩ := mem_image.mp hx
      obtain ⟨i,rfl⟩ := u.onto y m
      rw [eq]
      exact v.inside i
    intro hx
    obtain ⟨i,rfl⟩ := v.onto x hx
    exact mem_image.mpr ⟨_,u.inside i,eq i⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,m,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl⟩ := u.onto y (u.sub m)
    rw [eq]
    exact (v.path _).mpr ((u.path _).mp m)
  intro hx
  obtain ⟨i,rfl⟩ := v.onto x (v.sub hx)
  exact mem_image.mpr ⟨e i,(u.path i).mpr ((v.path i).mp hx),eq i⟩

end Shapes
end
end AHC.State.Sample
