import AsymptoticHadwiger.Relocation
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Relocation
variable {w : ℕ}
  (a : PathPair p d y L P T W S f g n m x)
  (b : Relocation p d y L C P W S f n x v w)
include a b

theorem avoid : ∀ t ∈ (parity (swapStart f v w) n 0).erase (swapStart f v w n),
    ¬d.G.Adj t x := by
  rw [b.start.end_eq]
  intro t h
  obtain ⟨ne,m⟩ := mem_erase.mp h
  by_cases e : t = v
  · exact e.symm ▸ b.partialOff
  exact a.avoid _ (mem_erase.mpr ⟨ne,(mem_erase.mp (b.start.evens (mem_erase.mpr ⟨e,m⟩))).2⟩)

theorem off : ∀ t ∈ insert x ((newPath P f v w).erase (swapStart f v w n)),
    ∀ u ∈ W, ¬d.G.Adj t u := by
  rw [b.start.end_eq]
  intro t m
  rcases mem_insert.mp m with rfl|h
  · exact a.off _ (mem_insert_self _ _)
  obtain ⟨ne,k⟩ := mem_erase.mp h
  rcases mem_insert.mp k with rfl|h
  · exact b.vw
  rcases mem_insert.mp h with rfl|h
  · exact b.ww
  exact a.off _ (mem_insert_of_mem (mem_erase.mpr ⟨ne,(mem_erase.mp (mem_erase.mp h).2).2⟩))

theorem clean : ∀ t ∈ insert x W, t ∉ exceptions d p.q y {v,swapStart f v w n} := by
  rw [b.start.end_eq]
  intro t m h
  obtain ⟨r,e,l⟩ := mem_biUnion.mp h
  rcases mem_insert.mp e with rfl|h
  · obtain ⟨i,k,z⟩ := mem_biUnion.mp l
    exact avoids b.first.safe (mem_filter.mp k).1 ⟨t,a.incident m,z⟩ (mem_filter.mp k).2
  obtain rfl := mem_singleton.mp h
  exact b.safe _ m (mem_biUnion.mpr ⟨_,a.bp,l⟩)

end Relocation
end
end AHC.State.Sample
