import AsymptoticHadwiger.SurvivingWeight
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)
variable {Q A : Names} {D : Images} {r : ℝ}

/-- Conditions imposed before a surviving row is chosen. -/
def eligible (v w : ℕ) :=
  Additional p d (z^120) C c.S w ∧ ¬Substitute p d (z^120) L C c.S (c.f 0) w ∧
  Sampled d p.q (z^120) (insert v (insert w c.S))

def prescribed (v : ℕ) (K : Set ℕ) (D : Images) :=
  (∀ B ⊆ insert v c.S, Row p d B → project B d.E ≤ D) ∧
  ∀ i ∈ K, ∀ B ⊆ c.S, Row p d (insert i B) → project (insert i B) d.E ≤ D

theorem survives (ret : Retained p d D r Q) (test : c.prescribed v K D)
    (allow : ∀ w ∈ Q ∩ neighbours d v, c.eligible v w) :
    Surviving p d (z^120) L C c.S (Q ∩ neighbours d v) (c.f 0) v K := by
  have neigh (w) (h : w ∈ Q ∩ neighbours d v) :=
    mem_neighbours.mp (mem_inter.mp h).2
  refine ⟨?_,fun w m => (allow w m).1,fun w m => (allow w m).2.1,
    fun w m => (neigh w m).2.symm,fun w m => (allow w m).2.2,?_,?_⟩
  · intro a b w k _ e
    exact ret.row.edge _ (mem_inter.mp b).1 (neigh _ b).1 _ (mem_inter.mp k).1
      (mem_union_left _ (neigh _ k).1) e
  · intro B m h T sub
    exact (ret.insert B h.pass (test.1 _ m h)).mono
      (union_subset_union Subset.rfl (sub.trans inter_subset_left))
  intro i l B m h T sub
  rw [← insert_union]
  exact (ret.insert _ h.pass (test.2 i l B m h)).mono
    (union_subset_union Subset.rfl (sub.trans inter_subset_left))

end ReturnCopy
end
end AHC.State.Sample
