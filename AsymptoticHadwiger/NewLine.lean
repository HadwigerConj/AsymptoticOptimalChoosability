import AsymptoticHadwiger.NewStart
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace NewStart
variable {w : ℕ}
variable (b : NewStart d P f n v w)
include b

theorem ordered (lt : i < j) (le : j ≤ n) :
    swapStart f v w i ≠ swapStart f v w j ∧
    (d.G.Adj (swapStart f v w i) (swapStart f v w j) ↔ i+1 = j) := by
  by_cases h : 2 ≤ i
  · rw [keep h,keep (show 2 ≤ j by omega),b.old.adj i (by omega) j le]
    exact ⟨fun e => lt.ne (b.old.inj _ (by omega) _ le e),by omega⟩
  by_cases k : 2 ≤ j
  · rw [keep k]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨fun e => b.left ((show v = f j from e).symm ▸ b.old.inside _ le),
        iff_of_false (b.first _ k le) (by omega)⟩
    exact ⟨fun e => b.next ((show w = f j from e).symm ▸ b.old.inside _ le),(b.second _ k le).trans (by omega)⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  exact ⟨b.edge.ne,iff_of_true b.edge rfl⟩

theorem line : Line d.G (newPath P f v w) (swapStart f v w) n := by
  refine ⟨fun i h => b.path_eq ▸ mem_vertices.mpr ⟨i,h,rfl⟩,?_,?_⟩
  · intro i t j s e
    exact le_antisymm (le_of_not_gt fun h => (b.ordered h t).1 e.symm)
      (le_of_not_gt fun h => (b.ordered h s).1 e)
  intro i t j s
  rcases lt_trichotomy i j with h|rfl|h
  · rw [(b.ordered h s).2]
    omega
  · exact iff_of_false (by simp) (by omega)
  rw [SimpleGraph.adj_comm,(b.ordered h t).2]
  omega

theorem end_eq : swapStart f v w n = f n := keep b.len

theorem evens : (parity (swapStart f v w) n 0).erase v ⊆ (parity f n 0).erase (f 0) := by
  intro u h
  obtain ⟨ne,e⟩ := mem_erase.mp h
  obtain ⟨i,t,a,rfl⟩ := in_parity.mp e
  have h : i ≠ 0 := fun eq => ne (by rw [eq]; rfl)
  have k : 2 ≤ i := by omega
  rw [keep k]
  exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (b.tail k t)).2).1,
    in_parity.mpr ⟨i,t,a,rfl⟩⟩

end NewStart
end
end AHC.State.Sample
