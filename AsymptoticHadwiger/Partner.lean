import AsymptoticHadwiger.Sampling
namespace AHC.State
open Finset
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {H W S T I J P Y Z : Names} {x y i j : ℕ} {q a b z : ℝ}
  {G : SimpleGraph ℕ} {f : ℕ → ℕ}


def nonadj (G : SimpleGraph ℕ) (W : Names) (x : ℕ) := W.filter fun v => ¬G.Adj x v

/-- A pair dominates the whole family W as well as its common labels I. -/
def GoodPair (G : SimpleGraph ℕ) (W I : Names) (x y : ℕ) :=
  G.Adj x y ∧ ∀ v ∈ W ∪ I, G.Adj x v ∨ G.Adj y v

structure Family (d : Data) (q a b : ℝ) (W I : Names) : Prop where
  sub : W ⊆ d.O
  active : I ⊆ d.A
  few : ∀ x ∈ W, ((nonadj d.G W x).card:ℝ) ≤ b
  common : ∀ x ∈ W, ∀ i ∈ I, x ∉ Sample.exceptional d q a i → d.G.Adj x i

theorem Family.next (fam : Family d p.q a b W I) (v : Extremal p F U d)
    (na : 0 ≤ a) (nb : 0 ≤ b) (s : S ⊆ W) (m : x ∈ S)
    (big : b^2 + (a * (p.R * p.ρ))^2 < S.card) :
    ∃ y ∈ S, GoodPair d.G W I x y := by
  let A := nonadj d.G W x
  let B := A.biUnion (nonadj d.G W)
  have t := sum_le_sum (s:=A) fun i k => fam.few i (mem_filter.mp k).1
  rw [← Nat.cast_sum,sum_const,nsmul_eq_mul] at t
  have r : (B.card:ℝ) ≤ b^2 := by
    rw [sq]
    exact (Nat.cast_le.mpr card_biUnion_le).trans (t.trans
      (mul_le_mul_of_nonneg_right (fam.few _ (s m)) nb))
  let C := Sample.shared d p.q a x
  have u : ((B ∪ C).card:ℝ) ≤ (B.card:ℝ) + C.card := by exact_mod_cast card_union_le B C
  obtain ⟨y,my,n⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp
    (u.trans_lt ((add_le_add r (Sample.shared_size v na (fam.sub (s m)))).trans_lt big)))
  have hit (i) (k : i ∈ W) (e : ¬d.G.Adj x i) : d.G.Adj i y := by
    by_contra bad
    exact n (mem_union_left _ (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨k,e⟩,mem_filter.mpr ⟨s my,bad⟩⟩))
  refine ⟨y,my,hit x (s m) (fun e => e.ne rfl),?_⟩
  intro i k
  by_cases e : d.G.Adj x i
  · exact Or.inl e
  right
  rcases mem_union.mp k with w|l
  · exact (hit i w e).symm
  have old := of_not_not (mt (fam.common _ (s m) i l) e)
  apply fam.common _ (s my) i l
  intro bad
  exact n (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨fam.active l,old⟩,bad⟩))
end
end AHC.State
