import AsymptoticHadwiger.PairTests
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

theorem after : P ⊆ S.erase (g m) := fun _ t => mem_erase.mpr
  ⟨fun e => a.up (e ▸ t),a.ps t⟩

theorem incident : insert x W ⊆ S := insert_subset a.xs a.ws

variable (low : (p.L-1)*mid p d f n < rounded p d x)
  (prof : ProfileRules p d y C L) (sub : S ⊆ C)
  (safe : ∀ t ∈ insert x W, t ∉ exceptions d p.q y {f 0,f n})
include low prof sub safe

theorem missed (b : i ∈ misses d (S.erase (g m))) : PrivateAt L P (f 0) i := by
  have e : i ∈ misses d P := ⟨b.1,fun u m => b.2 u (a.after m)⟩
  obtain ⟨v,k,l,h⟩ := a.path.private_miss e
  rcases mem_insert.mp k with rfl|mem
  · exact ⟨l,h⟩
  obtain rfl := mem_singleton.mp mem
  have bad : f n ∈ exceptional d p.q y i := by_contra fun t =>
    e.2 _ a.bp (a.path.actual _ e.1 _ a.bp l t)
  have off (t) (r : t ∈ insert x W) (ne : t ≠ g m) (hit : L i t) : False := by
    have s := a.incident r
    exact b.2 _ (mem_erase.mpr ⟨ne,s⟩) (prof.actual _ (sub s) _ hit
      (avoids (safe _ r) b.1 ⟨_,mem_insert_of_mem (mem_singleton_self _),bad⟩))
  rcases a.covers low ⟨l,h⟩ with xh|⟨v,t,xh⟩
  · exact (off _ (mem_insert_self _ _) (fun w => a.xt (w.symm ▸ a.ut)) xh).elim
  exact (off _ (mem_insert_of_mem (mem_erase.mp t).2) (mem_erase.mp t).1 xh).elim

theorem private_all (b : i ∈ misses d S) : PrivateAt L S (f 0) i := by
  have e := a.missed low prof sub safe (i:=i) ⟨b.1,fun t r => b.2 _ (mem_erase.mp r).2⟩
  have bad : f 0 ∈ exceptional d p.q y i := by_contra fun t =>
    b.2 _ (a.ps a.ap) (a.path.actual _ b.1 _ a.ap e.1 t)
  refine ⟨e.1,fun v m h => ?_⟩
  by_cases t : v ∈ P
  · exact e.2 v t h
  have r : v ∈ insert x W := by
    rw [a.all] at m
    exact (mem_union.mp m).elim (fun q => mem_insert.mpr (.inl ((mem_insert.mp q).resolve_right t)))
      mem_insert_of_mem
  exact (b.2 _ m (prof.actual _ (sub m) _ h
    (avoids (safe _ r) b.1 ⟨_,mem_insert_self _ _,bad⟩))).elim

end PathPair
end
end AHC.State.Sample
