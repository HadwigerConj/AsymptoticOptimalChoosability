import AsymptoticHadwiger.ShapeCount
import AsymptoticHadwiger.RepeatedMinimum
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

set_option maxRecDepth 4096 in
/-- After discarding at most z^620 vertices, choose nested domains
and a minimum sampled connected set meeting all active labels. -/
theorem select (p : Params) (d : Data) (L : ℕ → ℕ → Prop) (hz : 0 ≤ z)
    (budget : ((k:ℝ)+1)*(Fintype.card (Code X k) * z^600) ≤ z^620)
    (cl : ∀ v ∈ C, κ v ∈ X)
    (exist : ∀ E : Names, (E.card:ℝ) ≤ z^620 → ∃ S ⊆ C \ E,
      Sampled d p.q (z^120) S ∧ Joined d.G S ∧ Path.Meets L (↑d.A) S ∧ S.card ≤ k) :
    ∃ A D P : Names, A ⊆ D ∧ D ⊆ C ∧ ((C \ A).card:ℝ) ≤ z^620 ∧
      Repeated p d z A D κ k ∧ P ⊆ A ∧ Sampled d p.q (z^120) P ∧ Joined d.G P ∧
      Path.Meets L (↑d.A) P ∧ P.card ≤ k ∧ MinimumOrder d p.q (z^120) L D P := by
  let full := fun S => Sampled d p.q (z^120) S ∧ Joined d.G S ∧ Path.Meets L (↑d.A) S
  obtain ⟨A,D,P,s,w,l,r,a,⟨u,v,m⟩,n,h⟩ :=
    unchanged (b:=(Fintype.card (Code X k):ℝ) * z^600) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _)) budget full (fun A D => Repeated p d z A D κ k)
      (fun D sub => prune p d z k (fun x b => cl x (sub b))) (by
        intro E le
        obtain ⟨S,e,b,j,f,t⟩ := exist E le
        exact ⟨S,e,⟨b,j,f⟩,t⟩)
  exact ⟨A,D,P,s,w,l,r,a,u,v,m,n,fun T x y j f => h T x ⟨y,j,f⟩⟩

end Shapes
end
end AHC.State.Sample
