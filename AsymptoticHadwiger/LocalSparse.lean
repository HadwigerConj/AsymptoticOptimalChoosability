import AsymptoticHadwiger.LocalOverlap
import AsymptoticHadwiger.LocalCapture

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable [Fintype V]

/-- At every cut the earlier parts visible from a remaining component,
including the part at the cut itself, form a small bag. Each part
has few vertices near any fixed vertex in its remaining graph. -/
structure ThinOrder (F : SimpleGraph V) (o : V → ℕ) (t : ℕ) : Prop where
  width : ∀ v k, k ≤ o v → (bag F o v k).card ≤ t
  size : ∀ v j r, (points F o v j r).card ≤ t * (2*r+1)

variable [DecidableEq V]

open scoped Classical in
def cover (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) : Finset (Finset V) :=
  univ.filter fun P => ∃ k w, P = cluster F o r (k,w)

omit [DecidableEq V] in
theorem mem_cover {P : Finset V} : P ∈ cover F o r ↔ ∃ k w, P = cluster F o r (k,w) := by
  classical
  simp [cover]

def block (F : SimpleGraph V) (o : V → ℕ) (v : V) (r k : ℕ) :=
  (bag F o v k).biUnion (fun j => (points F o v j (4*r)).image fun w => cluster F o r (k,w))

theorem through_blocks (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (v : V) :
    through (cover F o r) v ⊆ (ranks F o r v).biUnion (block F o v r) := by
  intro P m
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨k,w,rfl⟩ := mem_cover.mp a
  have h := mem_cluster.mp b
  exact mem_biUnion.mpr ⟨k,h.rank,mem_biUnion.mpr ⟨o w,h.active.mem,
    mem_image.mpr ⟨w,mem_points.mpr ⟨rfl,h.reach⟩,rfl⟩⟩⟩

theorem ThinOrder.block_bound (h : ThinOrder F o t) (le : k ≤ o v) (r : ℕ) :
    (block F o v r k).card ≤ t * (t * (2*(4*r)+1)) := by
  apply card_biUnion_le.trans
  refine (sum_le_sum fun j _ => card_image_le.trans (h.size v j (4*r))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h.width v k le)

def multiplicity (t r : ℕ) := (t+1)*(4*r+1) * (t * (t * (2*(4*r)+1)))

theorem ThinOrder.sparse (h : ThinOrder F o t) (r : ℕ) :
    Sparse F r (8*r) (multiplicity t r) (cover F o r) := by
  constructor
  · intro P m
    obtain ⟨k,w,rfl⟩ := mem_cover.mp m
    exact cluster_short F o r (k,w)
  · intro v
    apply (card_le_card (through_blocks F o r v)).trans
    apply card_biUnion_le.trans
    refine (sum_le_sum fun _ m => h.block_bound (mem_ranks.mp m).1 r).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (rank_bound (h.width v) r)
  · intro v
    obtain ⟨k,w,p⟩ := capture F o r v
    exact ⟨_,mem_cover.mpr ⟨k,w,rfl⟩,p⟩

end
end AHC.Local
