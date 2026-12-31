import AsymptoticHadwiger.SameShape
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

def Found (p : Params) (d : Data) (z : ℝ) (D : Names) (κ : ℕ → Names)
    (a : Code X k) (E : Names) :=
  ∃ S ⊆ D, ∃ P, ∃ e, Records d κ a S P e ∧ Sampled d p.q (z^120) S ∧
    (∀ v ∈ S \ P, v ∉ exceptions d p.q (z^120) P) ∧ Disjoint S E

theorem prune (p : Params) (d : Data) (z : ℝ) (k : ℕ)
    (cl : ∀ v ∈ D, κ v ∈ X) :
    ∃ E : Names, (E.card:ℝ) ≤ Fintype.card (Code X k) * z^600 ∧
      Repeated p d z (D \ E) D κ k := by
  have cut (a : Code X k) : ∃ E : Names, (E.card:ℝ) ≤ z^600 ∧
      (Found p d z D κ a E → ∀ B : Names, (B.card:ℝ) ≤ z^600 → Found p d z D κ a B) := by
    by_cases all : ∀ B : Names, (B.card:ℝ) ≤ z^600 → Found p d z D κ a B
    · exact ⟨∅,by simp; positivity,fun _ => all⟩
    push Not at all
    obtain ⟨E,h,m⟩ := all
    exact ⟨E,h,fun f => (m f).elim⟩
  choose A size useCut using cut
  let E := univ.biUnion A
  refine ⟨E,?_,?_⟩
  · have b : (E.card:ℝ) ≤ ↑(∑ a, (A a).card) := Nat.cast_le.mpr card_biUnion_le
    rw [Nat.cast_sum] at b
    exact b.trans ((sum_le_sum (fun a _ => size a)).trans_eq (by simp))
  intro S sub ne small sample P ps safe B bd
  have sd := sub.trans sdiff_subset
  obtain ⟨a,e,u⟩ := record d ps ne small (fun x m => cl _ (sd m))
  have dis : Disjoint S (A a) :=
    disjoint_left.mpr fun v m l => (mem_sdiff.mp (sub m)).2
      (mem_biUnion.mpr ⟨a,mem_univ _,l⟩)
  obtain ⟨T,td,W,g,h,s,r,o⟩ := useCut a ⟨S,sd,P,e,u,sample,safe,dis⟩ B bd
  obtain ⟨σ,inj,adj,cls,i,j⟩ := u.matching h
  refine ⟨σ,inj,adj,cls,?_⟩
  rw [i,j]
  exact ⟨td,s,r,o⟩

end Shapes
end
end AHC.State.Sample
