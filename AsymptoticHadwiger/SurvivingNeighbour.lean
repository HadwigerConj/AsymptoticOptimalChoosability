import AsymptoticHadwiger.InsertionBound
import AsymptoticHadwiger.ReachedPartition
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {loss : Names}

/-- An ordinary common neighbour outside the family and the fixed sample.
Every piece containing this neighbour is reached. -/
theorem surviving_neighbour (space : SamplingSpace p U z) (e : Extremal p F U d)
    (init : Sampled d p.q (z^120) N) (few : (2:ℝ)^(N.card+2) ≤ z)
    (many : (N.card:ℝ) + loss.card + z^400 + pieces.card * z^945 <
      (commonOutside d v j B).card) :
    ∃ x ∈ d.O, d.G.Adj v x ∧ d.G.Adj x j ∧ x ∉ B ∧ x ∉ N ∧ x ∉ loss ∧
      Sampled d p.q (z^120) (insert x N) ∧
      ∀ R ∈ pieces, x ∈ R → z^945 ≤ (hood d.G R v).card := by
  let bad (R : Names) := if ((hood d.G R v).card:ℝ) < z^945 then hood d.G R v else ∅
  let H := pieces.biUnion bad
  have hc : (H.card:ℝ) ≤ pieces.card * z^945 := by
    calc
      _ ≤ ((∑ R ∈ pieces, (bad R).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _ ∈ pieces, z^945 := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro R _
        dsimp only [bad]
        split
        · exact le_of_lt ‹_›
        rw [card_empty,Nat.cast_zero]
        exact pow_nonneg (by linarith only [space.large] : 0 ≤ z) _
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  let Z := N ∪ loss ∪ failed d p.q (z^120) N ∪ H
  have b : (Z.card:ℝ) ≤ (N.card:ℝ) + loss.card + z^400 + pieces.card * z^945 := by
    have union (X Y : Names) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card :=
      by exact_mod_cast card_union_le X Y
    exact (union _ H).trans (add_le_add ((union _ _).trans
      (add_le_add (union _ _) (space.failed_le e init few))) hc)
  obtain ⟨x,m,u⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp (b.trans_lt many))
  obtain ⟨h,out⟩ := mem_sdiff.mp m
  obtain ⟨a,l⟩ := mem_inter.mp h
  obtain ⟨o,edge⟩ := mem_neighbours.mp a
  simp only [Z,mem_union,not_or] at u
  refine ⟨x,o,edge.symm,(mem_neighbours.mp l).2,out,u.1.1.1,u.1.1.2,
    by_contra fun n => u.1.2 (mem_filter.mpr ⟨o,n⟩),?_⟩
  intro R h m
  by_contra! small
  apply u.2
  refine mem_biUnion.mpr ⟨R,h,?_⟩
  rw [show bad R = hood d.G R v by exact if_pos small]
  exact mem_filter.mpr ⟨m,edge.symm⟩

end
end AHC.State.Sample
