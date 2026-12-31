import AsymptoticHadwiger.NewLine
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

theorem tail_eq : tailSet (newPath P f v w) (swapStart f v w) = tailSet P f := by
  have left : v ∉ insert w (tailSet P f) :=
    fun e => (mem_insert.mp e).elim b.edge.ne fun h => b.left (mem_erase.mp (mem_erase.mp h).2).2
  have next : w ∉ tailSet P f := fun h => b.next (mem_erase.mp (mem_erase.mp h).2).2
  change ((insert v (insert w (tailSet P f))).erase v).erase w = _
  rw [erase_insert left,erase_insert next]

theorem tail_out : v ∉ tailSet P f :=
  fun h => b.left (mem_erase.mp (mem_erase.mp h).2).2

theorem preserved (a : PrivateAt L P (f n) i)
    (first : profileLe L v (f 0)) (next : profileLe L w v) :
    PrivateAt L (newPath P f v w) (swapStart f v w n) i := by
  have n2 := b.len
  have no : ¬L i v := fun e => (by omega : 0 ≠ n)
    (b.old.inj 0 (by omega) n le_rfl (a.2 _ (b.old.inside 0 (by omega)) (first i e)))
  rw [b.end_eq]
  refine ⟨a.1,fun t m h => ?_⟩
  have h' := (mem_insert.mp m).resolve_left (fun e => no (e ▸ h))
  have mt := (mem_insert.mp h').resolve_left (fun e => no (next _ (e ▸ h)))
  exact a.2 _ (mem_erase.mp (mem_erase.mp mt).2).2 h

theorem witnessed (a : PrivateAt L P (f 0) i)
    (first : CoversAt L P (f 0) v) (next : ¬L i w) :
    PrivateAt L (newPath P f v w) v i := by
  refine ⟨first _ a,fun t m h => (mem_insert.mp m).resolve_right fun k => ?_⟩
  have mt := (mem_insert.mp k).resolve_left (fun e => next (e ▸ h))
  obtain ⟨j,hj,nj,rfl⟩ := b.index mt
  exact (by omega : j ≠ 0)
    (b.old.inj _ nj _ (by omega) (a.2 _ (b.old.inside j nj) h))

end NewStart
end
end AHC.State.Sample
