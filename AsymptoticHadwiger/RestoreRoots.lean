import AsymptoticHadwiger.RestoreCell
import AsymptoticHadwiger.SearchOutcome
import AsymptoticHadwiger.Distribution

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G J : SimpleGraph V} {P : V → Set V}
  {X D L S U : Finset V} {t n k : ℕ} {r ξ : ℝ} {x y : V}

namespace Retained
variable (R : Retained G J L U)

theorem common (off : Disjoint X L) (h : Earlier.Common J S ∅ k ξ t) :
    Earlier.Common (R.restore X) S X k ξ t := by
  intro ι D P n s a b d
  obtain ⟨B,m,small,f,inj,hit⟩ := h ι D P n s a b d
  refine ⟨B,m,small,f,inj,?_⟩
  intro i e
  obtain ⟨o,g⟩ := hit i e
  obtain ⟨v,w⟩ := a i (mem_sdiff.mp e).1
  have r : f i ∉ X := fun z => R.outside off z (R.support _ _ (g v w).symm)
  exact ⟨fun l => (mem_union.mp l).elim (fun z => o (mem_union_left _ z)) r,
    fun y u => .inl (g y u)⟩

theorem sparse [DecidableEq V] (h : Dense J S t (r/5)) (X : Finset V) :
    Earlier.Run.Sparse (R.restore X) S t r := by
  intro v m
  apply le_trans _ (h v m)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y e
  simp only [mem_filter] at e
  obtain ⟨a,b,c⟩ := e
  exact mem_filter.mpr ⟨a,b,fun z => c (.inl z)⟩

theorem allowance (off : Disjoint X L) (s : S ⊆ U) (m : x ∈ X) (a : ℝ) (t : ℕ) :
    Earlier.allowance (R.restore X) S a t x = Earlier.allowance G S a t x := by
  have eq : Earlier.earlier (R.restore X) S x = Earlier.earlier G S x := by
    ext y
    simp only [Earlier.earlier,mem_filter]
    exact and_congr_right fun n => R.contact off m (s n)
  rw [Earlier.allowance,Earlier.allowance,eq]

theorem distribution [Fintype V] [DecidableEq V] (off : Disjoint X L) (s : S ⊆ X)
    {p : V → ℝ} (h : Distribution (R.restore X) n S p) : Distribution G n S p := by
  obtain ⟨μ,a,b,c⟩ := h
  refine ⟨μ,⟨a.nonneg,?_⟩,b,c⟩
  intro I m
  obtain ⟨i,w,k⟩ := a.valid I m
  refine ⟨i,?_,k⟩
  intro x e y f ne j
  exact w e f ne ((R.within off (s (i e)) (s (i f))).mpr j)

end Retained
end
end AHC.Levels
