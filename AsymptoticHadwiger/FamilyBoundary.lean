import AsymptoticHadwiger.PairCollection
import AsymptoticHadwiger.Boundary
namespace AHC.State
open Finset
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {H W S T I J P Y Z : Names} {x y i j : ℕ} {q a b z : ℝ}
  {G : SimpleGraph ℕ} {f : ℕ → ℕ}


def familyBoundary (H I P : Names) (f : ℕ → ℕ) : Boundary := ⟨H,I,P,f⟩

theorem Family.boundary (fam : Family d p.q a b W I) (v : Valid p F U d)
    (sub : H ⊆ d.O) (dis : Disjoint H W) (col : PairCollection d.G W I W P f) :
    (familyBoundary H I P f).Paired d := by
  let B := familyBoundary H I P f
  have ord : P ⊆ W := subset_union_left.trans col.sub
  have one (i) : i ∈ B.part i := B.self_part i
  have adj (i) (m : i ∈ P) (j) (k : j ∈ B.labels) (n : i ≠ j) :
      (B.graph d).Adj i j := by
    have t : j ∈ W ∪ I := union_subset_union ord Subset.rfl k
    rcases (col.good i m).2 j t with e|e
    · exact ⟨n,i,one _,j,one _,e⟩
    have h : f i ∈ B.part i := by
      change f i ∈ if i ∈ P then ({i,f i} : Names) else {i}
      simp [m]
    exact ⟨n,f i,h,j,one _,e⟩
  refine ⟨sub,col.sub.trans fam.sub,fam.active,dis.mono_right col.sub,col.disjoint,col.back,
    fun i m => (col.good i m).1,?_⟩
  intro i m j k n
  rcases mem_union.mp m with r|r
  · exact adj _ r j k n
  rcases mem_union.mp k with t|t
  · exact (adj _ t i m n.symm).symm
  exact ⟨n,i,one _,j,one _,v.actual _ (v.active (fam.active r)) _
    (v.active (fam.active t)) (v.clique _ (fam.active r) _ (fam.active t) n)⟩

theorem Family.pair (fam : Family d p.q a b W I) (v : Extremal p F U d)
    (na : 0 ≤ a) (nb : 0 ≤ b) (sub : H ⊆ d.O) (dis : Disjoint H W) :
    ∃ B : Boundary, B.Paired d ∧ B.H = H ∧ B.I = I ∧ B.paired ⊆ W ∧
      ((W \ B.paired).card:ℝ) ≤ b^2 + (a * (p.R * p.ρ))^2 := by
  obtain ⟨P,f,c,e⟩ := fam.pairing v na nb Subset.rfl
  exact ⟨_,fam.boundary v.toValid sub dis c,rfl,rfl,c.sub,e⟩
end
end AHC.State
