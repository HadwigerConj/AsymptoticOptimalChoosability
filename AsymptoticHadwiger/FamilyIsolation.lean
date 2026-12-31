import AsymptoticHadwiger.FamilyProjection
namespace AHC.State
open Finset
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {H W S T I J P Y Z : Names} {x y i j : ℕ} {q a b z : ℝ}
  {G : SimpleGraph ℕ} {f : ℕ → ℕ}
variable {R : Images} {C : Finset Names} {Q : Names}


structure RowTests (p : Params) (d : Data) (W I : Names) (C : Finset Names) : Prop where
  tests : ∀ S ∈ C, S ⊆ d.live ∧ Pass p.q p.θ d.E S
  cross : ∀ Q, Row p d Q → ∀ x ∈ W, x ∈ Q → ∀ i ∈ I, i ∉ Q
  pair : ∀ Q, Row p d Q → ∀ x ∈ W, x ∈ Q → ∀ y ∈ W, y ∈ Q → x ≠ y →
    (∀ S ∈ C, Pass p.q p.θ d.E (S ∪ {x,y})) → False

theorem RowTests.separate (h : RowTests p d W I C) (v : Valid p F U d) (sub : I ⊆ d.A)
    (proj : ∀ S ∈ C, project S d.E ≤ R) : Isolated p d (lightRows p R W) I R := by
  intro Q row pass
  apply card_le_one.mpr
  intro x mx y my
  obtain ⟨m,u⟩ := mem_inter.mp mx
  obtain ⟨n,w⟩ := mem_inter.mp my
  by_contra ne
  rcases mem_union.mp u with a|a <;> rcases mem_union.mp w with b|b
  · apply h.pair Q row x (mem_filter.mp a).1 m y (mem_filter.mp b).1 n ne
    exact fun S k => pair_test pass (h.tests S k).2 (proj S k) m n a b ne
  · exact h.cross Q row x (mem_filter.mp a).1 m y b n
  · exact h.cross Q row y (mem_filter.mp b).1 n x a m
  exact row.label x m (v.active (sub a)) y n (v.active (sub b)) (v.clique x (sub a) y (sub b) ne)

theorem Family.restrict (fam : Family d q a b W I) (s : S ⊆ W) : Family d q a b S I :=
  ⟨s.trans fam.sub,fam.active,fun x m =>
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s))).trans (fam.few x (s m)),
    fun x m => fam.common x (s m)⟩

theorem Family.boundary_test (fam : Family d p.q a b W I) (v : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (na : 0 ≤ a) (nb : 0 ≤ b) (pq : 0 < p.q) (pt : 0 < p.θ)
    (rows : RowTests p d W I C) (price : ∑ S ∈ C, S.card * (p.ρ + p.θ) ≤ p.q*z)
    (maxCost : z ≤ (p.t:ℝ)^(0.9:ℝ))
    (budget : Z.card + (p.R*z)/(p.θ/2) + (b^2 + (a * (p.R * p.ρ))^2) ≤ (p.t:ℝ)^(0.99998:ℝ))
    (sub : H ⊆ d.O) (ne : H.Nonempty) (dis : Disjoint H W) (valid : Disjoint W Z)
    (out : ∃ x ∈ d.O, x ∉ H ∧ x ∉ W ∧ x ∉ Z)
    (outside : ∀ x ∈ H, ∀ y ∈ d.O, d.G.Adj x y → y ∈ H ∨ y ∈ W ∨ y ∈ Z)
    (labels : ∀ x ∈ H, ∀ i ∈ d.A, d.G.Adj x i → i ∈ I) : False := by
  obtain ⟨R,adm,pr,c⟩ := projections v rows.tests
  have ub := le_of_mul_le_mul_left (c.trans price) pq
  let A := lightRows p R W
  let T := Z ∪ (W \ A)
  have s : A ⊆ W := filter_subset _ _
  have loss : ((W \ A).card:ℝ) ≤ (p.R*z)/(p.θ/2) := by
    apply (le_div_iff₀ (by positivity : 0 < p.θ/2)).mpr
    exact (discarded adm W).trans (mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg _))
  have size : (T.card:ℝ) ≤ (Z.card:ℝ) + (W \ A).card := by exact_mod_cast card_union_le Z (W \ A)
  refine (fam.restrict s).no_cut v cut na nb (Z:=T) (by linarith only [budget,size,loss])
    sub ne (dis.mono_right s) ?_ ?_ ?_ labels adm (ub.trans maxCost)
    (rows.separate v.toValid fam.active pr)
  · exact disjoint_union_right.mpr ⟨valid.mono_left s,disjoint_left.mpr
      fun _ m k => (mem_sdiff.mp k).2 m⟩
  · obtain ⟨x,m,h,u,l⟩ := out
    exact ⟨x,m,h,fun t => u (s t),by simp [T,l,u]⟩
  intro x m y k e
  have u := outside x m y k e
  simp only [T,mem_union,mem_sdiff]
  tauto
end
end AHC.State
