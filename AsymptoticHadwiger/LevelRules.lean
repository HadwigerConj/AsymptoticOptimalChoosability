import AsymptoticHadwiger.Basic
import Mathlib.Data.Fintype.BigOperators

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι : Type} [Fintype V] {l l' : V → ℕ} {S T : Finset V}
  {j q : ℕ} {x : V} {c M : ℝ}

def upper (l : V → ℕ) (j : ℕ) := univ.filter fun x => j ≤ l x

@[simp] theorem mem_upper : x ∈ upper l j ↔ j ≤ l x := by simp [upper]

theorem increase (le : l ≤ l') (j : ℕ) : upper l j ⊆ upper l' j :=
  fun x m => mem_upper.mpr ((mem_upper.mp m).trans (le x))

theorem nested (l : V → ℕ) (le : j ≤ q) : upper l q ⊆ upper l j :=
  fun _ m => mem_upper.mpr (le.trans (mem_upper.mp m))

def promote (l : V → ℕ) (T : Finset V) (j : ℕ) (x : V) :=
  if x ∈ T then j else l x

omit [Fintype V] in
theorem promote_le (low : ∀ v ∈ T, l v < j) : l ≤ promote l T j := by
  intro v
  unfold promote
  split
  · exact (low _ (by assumption)).le
  exact le_rfl

theorem promoted (l : V → ℕ) (T : Finset V) (j : ℕ) :
    T ⊆ upper (promote l T j) j := by
  intro v e
  simp [promote,e]

def mass (c : ℝ) (l : V → ℕ) (j : ℕ) := c^j * (upper l j).card

/-- The support of a rule at j contains the vertices whose current
level j is justified by the rule. A support can be retained when
other vertices are promoted. -/
structure Rule (V : Type) [Fintype V] (c : ℝ) where
  cost : ℝ
  valid : (V → ℕ) → ℕ → Finset V → Prop
  done : (V → ℕ) → ℕ → Prop
  empty : ∀ l j, valid l j ∅
  mono : ∀ {l l' j S}, l ≤ l' → valid l j S → valid l' j S
  bound : ∀ {l j S M}, 0 < j → valid l j S → (∀ q, mass c l q ≤ M) →
    c^j * S.card ≤ cost * M
  step : ∀ {l j S}, 0 < j → valid l j S → ¬ done l j →
    ∃ T, T.Nonempty ∧ (∀ v ∈ T, l v < j) ∧ valid (promote l T j) j (S ∪ T)

variable {r : ι → Rule V c}

def Supported (r : ι → Rule V c) (l : V → ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → ∃ S : ι → Finset V, (∀ i, (r i).valid l j (S i)) ∧
    ∀ v, l v = j → ∃ i, v ∈ S i

theorem supported_zero (r : ι → Rule V c) : Supported r (fun _ => 0) := by
  intro j pos
  exact ⟨fun _ => ∅,fun i => (r i).empty _ _,fun _ e => (pos.ne e).elim⟩

theorem Supported.improve (h : Supported r l) (pos : 0 < j)
    (i : ι) (fail : ¬ (r i).done l j) :
    ∃ l', Supported r l' ∧ (∑ v, l v) < ∑ v, l' v := by
  obtain ⟨S,ok,cov⟩ := h j pos
  obtain ⟨T,ne,low,valid⟩ := (r i).step pos (ok i) fail
  have le := promote_le low
  refine ⟨promote l T j,?_,?_⟩
  · intro q pq
    by_cases eq : q = j
    · subst q
      refine ⟨fun a => if a = i then S i ∪ T else S a,?_,?_⟩
      · intro a
        dsimp only
        split
        · subst a
          exact valid
        exact (r a).mono le (ok a)
      intro v e
      by_cases m : v ∈ T
      · exact ⟨i,by simp [m]⟩
      obtain ⟨a,u⟩ := cov v (by simpa [promote,m] using e)
      refine ⟨a,?_⟩
      dsimp only
      split
      · subst a
        exact mem_union_left _ u
      exact u
    obtain ⟨R,z,w⟩ := h q pq
    refine ⟨R,fun a => (r a).mono le (z a),?_⟩
    intro v e
    have out : v ∉ T := fun m => eq (by simpa [promote,m] using e.symm)
    exact w v (by simpa [promote,out] using e)
  obtain ⟨v,m⟩ := ne
  exact sum_lt_sum (fun x _ => le x) ⟨v,mem_univ _,by simpa [promote,m] using low v m⟩
end
end AHC.Levels
