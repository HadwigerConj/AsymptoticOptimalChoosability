import AsymptoticHadwiger.ComparePieces

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

/-- If pieces with pairwise adjacent or identical starting vertices
cover the label set, one of the pieces covers it alone. -/
theorem Growth.one_piece {κ : Type} {D : Finset κ} {B : κ → Finset ℕ}
    {f : κ → ℕ} {K : Set ι} (g : Growth G U w L r) (ne : D.Nonempty)
    (a : ∀ l ∈ D, PieceStart G L U K h (B l) (f l))
    (cl : ∀ l ∈ D, ∀ o ∈ D, f l = f o ∨ G.Adj (f l) (f o))
    (sep : ∀ l ∈ D, ∀ o ∈ D, l ≠ o →
      Disjoint (B l) (B o) ∧ ∀ v ∈ B l, ¬reaches G v (B o))
    (cover : ∀ i ∈ K, ∃ l ∈ D, contact L (B l) i) :
    ∃ l ∈ D, ∀ i ∈ K, contact L (B l) i := by
  let A (l : κ) : Set ι := {i | i ∈ K ∧ contact L (B l) i}
  obtain ⟨l,ld,maximal⟩ := Finset.exists_maximalFor A D ne
  refine ⟨l,ld,?_⟩
  intro i m
  obtain ⟨o,od,t⟩ := cover i m
  by_cases eq : l = o
  · exact eq.symm ▸ t
  obtain ⟨dis,anti⟩ := sep l ld o od eq
  rcases PieceStart.compare g (a l ld) (a o od) (cl l ld o od) dis anti with e|e
  · have incl : A l ⊆ A o := fun {j} z => ⟨z.1,e j z.1 z.2⟩
    have other : A o ⊆ A l := maximal od incl
    exact (other (show i ∈ A o from ⟨m,t⟩)).2
  exact e i m t

end
end AHC.Path
