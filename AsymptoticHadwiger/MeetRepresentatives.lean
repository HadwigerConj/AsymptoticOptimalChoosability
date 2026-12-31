import AsymptoticHadwiger.ShortFullSample
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Shapes
variable {D E : Names} {κ : ℕ → Names} {X : Finset Names}

theorem meet (space : SamplingSpace p U z) (ext : Extremal p F U d)
    (rules : ProfileRules p d (z^120) C L) (act : B ⊆ d.A) (count : (B.card:ℝ) ≤ z^21)
    (reg : Region d C (z^940))
    (large : ∀ i ∈ d.A, z^940 ≤ ((hood d.G C i).card:ℝ)) :
    ∃ S ⊆ C, Sampled d p.q (z^120) S ∧ Joined d.G S ∧
      Path.Meets (restricted L ↑B) Set.univ S := by
  have one : 1 ≤ z := by linarith only [space.large]
  obtain ⟨x,h⟩ := reg.ne
  have init := (sampled_single p.q (z^120) (reg.sub h)).mono (empty_subset _)
  let V := B.image (hood d.G C)
  have size : (V.card:ℝ) ≤ z^2000 :=
    (Nat.cast_le.mpr card_image_le).trans (count.trans (pow_le_pow_right₀ one (by decide)))
  have small : (2:ℝ)^(∅ : Names).card ≤ z := by simpa using one
  have len : (({x} : Names).card:ℝ) ≤ z^2 := by
    rw [card_singleton,Nat.cast_one]
    exact one_le_pow₀ one
  have big (T) (m : T ∈ V) : T ⊆ C ∧ z^940 ≤ (T.card:ℝ) := by
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact ⟨filter_subset _ _,large _ (act u)⟩
  obtain ⟨T,s,_,get⟩ := sample_many (W':=fun _ => C) (D':=fun _ => V)
    space.large ext space.nonneg space.rho space.rank space.order init small len
    (fun _ _ => reg) (fun _ _ => big) (fun _ _ => size)
  obtain ⟨S,b,j,_⟩ := get x (mem_singleton_self _)
  refine ⟨S,j.sub,s.mono (b.trans subset_union_right),j.joined,?_⟩
  intro i _
  obtain ⟨v,m⟩ := j.hit _ (mem_image_of_mem (hood d.G C) i.property)
  obtain ⟨vc,adj⟩ := mem_filter.mp (mem_inter.mp m).1
  exact ⟨v,(mem_inter.mp m).2,rules.sees v vc i.val (act i.property) adj.symm⟩

end Shapes
end
end AHC.State.Sample
