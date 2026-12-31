import AsymptoticHadwiger.ReserveHistory
namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}

namespace History

def empty (U : Finset V) (N : V → Finset V) (k t : ℕ) (γ σ : ℝ) :
    History U ∅ N k t γ σ where
  time := fun _ => 0
  distinct := by simp
  atBirth := fun _ => ⊥
  support := by simp
  sub := by simp
  size := by simp
  still := by simp
  fails := by simp

def add (h : History U B N k t γ σ) {x : V} (free : x ∉ B)
    (sub : N x ⊆ U) (size : (N x).card ≤ 2*t)
    (support : ∀ u v, J.Adj u v → u ∈ U)
    (stable : ∀ y ∈ B, Dense J (N y) t γ)
    (dense : Dense J (N x) t γ) (fail : ¬ Enough J U B N (N x) k (σ*t)) :
    History U (insert x B) N k t γ σ := by
  let last := B.sup h.time + 1
  let time := Function.update h.time x last
  let birth := Function.update h.atBirth x J
  have tx : time x = last := Function.update_self _ _ _
  have bx : birth x = J := Function.update_self _ _ _
  have ne (y : V) (m : y ∈ B) : y ≠ x := fun e => free (e ▸ m)
  have old (y : V) (m : y ∈ B) : time y = h.time y := Function.update_of_ne (ne y m) _ _
  have graph (y : V) (m : y ∈ B) : birth y = h.atBirth y := Function.update_of_ne (ne y m) _ _
  have lt (y : V) (m : y ∈ B) : time y < time x := by
    rw [old y m,tx]
    exact Nat.lt_succ_of_le (le_sup m)
  refine ⟨time,?_,birth,?_,?_,?_,?_,?_⟩
  · intro y a z b eq
    rcases mem_insert.mp a with rfl|m <;> rcases mem_insert.mp b with rfl|n
    · rfl
    · exact ((lt _ n).ne' eq).elim
    · exact ((lt _ m).ne eq).elim
    rw [old _ m,old _ n] at eq
    exact h.distinct m n eq
  · intro y a
    rcases mem_insert.mp a with e|m
    · rw [e,bx]; exact support
    rw [graph _ m]
    exact h.support y m
  · intro y a
    rcases mem_insert.mp a with e|m
    · rw [e]; exact sub
    exact h.sub y m
  · intro y a
    rcases mem_insert.mp a with e|m
    · rw [e]; exact size
    exact h.size y m
  · intro y a z b le
    rcases mem_insert.mp b with e|n
    · rw [e,bx]
      rcases mem_insert.mp a with r|m
      · rw [r]; exact dense
      exact stable y m
    rcases mem_insert.mp a with e|m
    · rw [e] at le
      exact (not_le.mpr (lt _ n) le).elim
    rw [old y m,old z n] at le
    rw [graph z n]
    exact h.still y m z n le
  intro y a
  rcases mem_insert.mp a with r|m
  · have b : before (insert x B) time x = B := by
      ext z
      rw [before,mem_filter,mem_insert]
      exact ⟨fun p => p.1.resolve_left (fun e => p.2.ne (congrArg time e)),
        fun u => ⟨Or.inr u,lt z u⟩⟩
    rw [r,bx,b]
    exact fail
  have b : before (insert x B) time y = before B h.time y := by
    ext z
    simp only [before,mem_filter,mem_insert]
    constructor
    · rintro ⟨e|u,l⟩
      · rw [e] at l
        exact (lt_asymm l (lt y m)).elim
      rw [old z u,old y m] at l
      exact ⟨u,l⟩
    rintro ⟨u,l⟩
    rw [old z u,old y m]
    exact ⟨Or.inr u,l⟩
  rw [graph _ m,b]
  exact h.fails y m
end History
end
end AHC.Levels
