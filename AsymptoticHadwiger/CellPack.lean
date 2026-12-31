import AsymptoticHadwiger.CellMarks

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable {d : Sizes} {P M : V → Finset V} {q : ℝ}

variable [DecidableEq V]

/-- Branch sets are indexed by one chosen member of each set. -/
structure Pack (G : SimpleGraph V) (H U : Finset V) (P : V → Finset V) (d : Sizes) :
    Prop where
  root : ∀ i ∈ U, i ∈ P i
  sub : ∀ i ∈ U, P i ⊆ H
  small : ∀ i ∈ U, (P i).card ≤ d.size
  connected : ∀ i ∈ U, (G.induce (↑(P i) : Set V)).Connected
  separate : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (P i) (P j)

omit [DecidableEq V] in
theorem Pack.family (h : Pack G H U P d) : Family G U (fun i => ↑(P i)) :=
  ⟨h.connected,fun i m j l ne => disjoint_coe.mpr (h.separate i m j l ne)⟩

theorem Pack.core (h : Pack G H U P d) (g : Setting G H d)
    (small : U.card ≤ 2*d.L) : ∃ C, Core G H (U.biUnion P) d C := by
  have s : U.biUnion P ⊆ H := by
    intro x m
    obtain ⟨i,a,b⟩ := mem_biUnion.mp m
    exact h.sub _ a b
  apply g.find_core s
  refine card_biUnion_le.trans ((sum_le_sum h.small).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ small

theorem Pack.fresh (h : Pack G H U P d) (c : Core G H (U.biUnion P) d C)
    (s : S ⊆ C) (m : x ∈ S) : x ∉ U :=
  fun a => disjoint_left.mp c.off (s m) (mem_biUnion.mpr ⟨x,a,h.root x a⟩)

theorem Pack.add (h : Pack G H U P d) (c : Core G H (U.biUnion P) d C)
    (s : S ⊆ C) (m : x ∈ S) (con : (G.induce (↑S : Set V)).Connected) (l : S.card ≤ d.size) :
    Pack G H (insert x U) (change P x S) d := by
  have no := h.fresh c s m
  have sep (j) (a : j ∈ U) : Disjoint S (P j) :=
    disjoint_left.mpr fun _ b t => disjoint_left.mp c.off (s b) (mem_biUnion.mpr ⟨j,a,t⟩)
  constructor
  · intro i a
    rcases mem_insert.mp a with rfl|u
    · rwa [change_self]
    rw [change_old u no]
    exact h.root i u
  · intro i a
    rcases mem_insert.mp a with rfl|u
    · rw [change_self]
      exact s.trans c.sub
    rw [change_old u no]
    exact h.sub i u
  · intro i a
    rcases mem_insert.mp a with rfl|u
    · rwa [change_self]
    rw [change_old u no]
    exact h.small i u
  · intro i a
    rcases mem_insert.mp a with rfl|u
    · rwa [change_self]
    rw [change_old u no]
    exact h.connected i u
  intro i a j b ne
  rcases mem_insert.mp a with rfl|u
  · have v := (mem_insert.mp b).resolve_left ne.symm
    rw [change_self,change_old v no]
    exact sep _ v
  rcases mem_insert.mp b with rfl|v
  · rw [change_old u no,change_self]
    exact (sep _ u).symm
  rw [change_old u no,change_old v no]
  exact h.separate _ u _ v ne

theorem Marked.change_out (h : Marked G H A P M d) (no : x ∉ A) (S : Finset V) :
    Marked G H A (change P x S) M d := by
  refine ⟨h.card,h.sub,?_,h.load⟩
  intro i a
  rw [change_old a no]
  exact h.contact i a

end
end AHC.Cells
