import AsymptoticHadwiger.PrivateLeaf
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Growth.compare_light (g : Growth G U w hit (1+δ)) (conn : Joined G U)
    (aU : a ∈ U) (bU : b ∈ U) (ne : a ≠ b)
    (small : ∀ x ∈ U, x ≠ a → x ≠ b → w x ≤ δ*w a)
    (same : ∀ x ∈ U, x ≠ a → x ≠ b → ∀ j, hit j x → hit j a ∧ hit j b) :
    (∀ i, hit i a → hit i b) ∨ (∀ i, hit i b → hit i a) := by
  by_contra! bad
  obtain ⟨⟨i,m,t⟩,j,k,l⟩ := bad
  have ma : Marked hit U a := by
    refine ⟨i,m,fun x h u => by_contra fun d => t ?_⟩
    exact (same _ h d (fun e => t (e ▸ u)) _ u).2
  have mb : Marked hit U b := by
    refine ⟨j,k,fun x h u => by_contra fun d => l ?_⟩
    exact (same _ h (fun e => l (e ▸ u)) d _ u).1
  exact g.adj_excluded aU bU ma mb (g.force_edge conn ma mb aU bU ne
    (fun x h e d => small x h e.ne.symm d))
end
end AHC.Path
