import AsymptoticHadwiger.PathPair
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem ends : TwoLeaves d.G P (f 0) (f n) (f 1) (f (n-1)) :=
  (a.path.line.ends a.path.eq a.path.len a.path.growth a.path.left a.path.right).1

theorem other : TwoLeaves d.G T (f n) (g m) (g 1) (g (m-1)) :=
  a.start ▸ (a.line.ends a.eq a.len a.gr a.mark a.right).1

theorem con : Joined d.G W := by rw [a.beyond]; exact a.other.left.delete a.other.joined

theorem link : ∃ v ∈ W, d.G.Adj v (f n) := by
  have e := a.other.left.2.2.1
  rw [a.beyond]
  exact ⟨_,mem_erase.mpr ⟨e.ne.symm,a.other.left.2.1⟩,e.symm⟩

theorem wp : P ∪ T = P ∪ W := by
  rw [a.tw,union_insert,← insert_union,insert_eq_of_mem a.bp]

theorem wo : S.erase x = P ∪ W := by
  rw [a.all,insert_union,erase_insert (notMem_union.mpr ⟨a.out,a.xw⟩)]

theorem without : (S.erase (g m)).erase x = P ∪ W.erase (g m) := by
  rw [erase_right_comm,a.wo,erase_union_distrib,erase_eq_of_notMem a.up]

theorem missing : (S.erase (g m)).erase x = P ∪ T.erase (g m) := by
  rw [erase_right_comm,a.wo,← a.wp,erase_union_distrib,erase_eq_of_notMem a.up]

theorem del : Joined d.G (S.erase x) := by
  rw [a.wo,← a.wp]
  exact a.ends.joined.common a.other.joined a.bp a.bt

theorem both : Joined d.G ((S.erase (g m)).erase x) := by
  rw [a.missing]
  exact a.ends.joined.common (a.other.right.delete a.other.joined)
    a.bp (mem_erase.mpr ⟨a.ub.symm,a.bt⟩)

theorem conn : Joined d.G S := by
  have h := a.del
  rw [a.wo] at h
  rw [a.all,insert_union]
  exact h.add (mem_union_left _ a.bp) a.edge

theorem drop : Joined d.G (S.erase (g m)) := by
  have h := a.both
  have mb : f n ∈ (S.erase (g m)).erase x :=
    mem_erase.mpr ⟨a.edge.ne,mem_erase.mpr ⟨a.ub.symm,a.ps a.bp⟩⟩
  have e := h.add mb a.edge
  rwa [insert_erase (mem_erase.mpr ⟨fun (eq : x = g m) => a.xt (eq.symm ▸ a.ut),a.xs⟩)] at e

theorem joinedOdd : Joined d.G ((P.erase (f 0)) ∪ W.erase (g m)) := by
  have h := (a.ends.left.delete a.ends.joined).common (a.other.right.delete a.other.joined)
    (mem_erase.mpr ⟨a.ab.symm,a.bp⟩) (mem_erase.mpr ⟨a.ub.symm,a.bt⟩)
  rwa [a.tw,erase_insert_of_ne a.ub.symm,union_insert,← insert_union,
    insert_eq_of_mem (mem_erase.mpr ⟨a.ab.symm,a.bp⟩)] at h

end PathPair
end
end AHC.State.Sample
