import AsymptoticHadwiger.NeighbourBlocks
import AsymptoticHadwiger.BipartiteExcess

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

def classOf (U : Finset V) (f : V → Fin m) (j : Fin m) :=
  U.filter fun v => f v = j

omit [DecidableEq V] in
theorem class_sum (U : Finset V) (f : V → Fin m) :
    ∑ j, (classOf U f j).card = U.card := by
  apply Nat.cast_injective (R:=ℝ)
  simp only [Nat.cast_sum,classOf,← sum_boole]
  rw [sum_comm]
  simp

omit [DecidableEq V] in
theorem Family.restrict (h : Family G U P) (inc : A ⊆ U) : Family G A P :=
  ⟨fun _ m => h.connected _ (inc m),
    fun _ m _ n ne => h.separate _ (inc m) _ (inc n) ne⟩

theorem Family.colour_bound [Fintype V] (h : Family G U P) (minor : HadAtMost G t)
    (ht : 0 < t) (L : V → Fin (2*t) → Finset V)
    (blocks : ∀ x ∈ U, Blocks (links G P U x) (L x) (3*m))
    (f : V → Fin m) (j : Fin m) :
    t*U.card ≤ (budget t + t)*(classOf U f j).card + ∑ x ∈ U, missed (L x) f j := by
  let B := classOf U f j
  let A := U \ B
  have sub : B ⊆ U := filter_subset _ _
  have a : A ⊆ U := sdiff_subset
  have dis : Disjoint A B := sdiff_disjoint
  have cost := (h.restrict (union_subset a sub)).bipartite dis minor ht
  have per (x) (e : x ∈ A) : t ≤ excess t (links G P B x).card + missed (L x) f j := by
    have many := (blocks x (a e)).hit f j
    have eq : ((links G P U x).filter fun v => f v = j) = links G P B x := by
      ext v
      simp [links,B,classOf,and_comm,and_assoc]
    rw [eq] at many
    unfold excess
    omega
  have sum := sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm A.card] at sum
  have miss := sum_le_sum_of_subset (f:=fun x => missed (L x) f j) a
  have eq : A.card + B.card = U.card := card_sdiff_add_card_eq_card sub
  change t*U.card ≤ (budget t+t)*B.card + _
  rw [← eq,mul_add,add_mul]
  omega
end
end AHC.Levels
