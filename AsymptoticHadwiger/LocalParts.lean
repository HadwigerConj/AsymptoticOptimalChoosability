import AsymptoticHadwiger.LocalSlots
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {r d n : ℕ}
  {v w u : V} {A : Finset (Finset V)} {S T : Finset (ℕ × Finset V)}
  {x y : ℕ × Finset V} {P Q : Finset V}

def Close (F : SimpleGraph V) (r : ℕ) (v w : V) : Prop := F.edist v w ≤ r

omit [Fintype V] [DecidableEq V] in
theorem self : Close F r v v := by simp [Close]

omit [Fintype V] [DecidableEq V] in
theorem Close.symm (h : Close F r v w) : Close F r w v := by
  unfold Close
  rw [SimpleGraph.edist_comm]
  exact h

omit [Fintype V] [DecidableEq V] in
theorem Close.add (h : Close F r v w) (g : Close F d w u) : Close F (r+d) v u := by
  unfold Close
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add h g)

def Short (F : SimpleGraph V) (d : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, Close F d v w

/-- The empty value at v means that v was discarded. -/
structure Separated (F : SimpleGraph V) (r d : ℕ) (f : V → Finset V) : Prop where
  owner : ∀ v, (f v).Nonempty → v ∈ f v
  same : ∀ v w, w ∈ f v → f v = f w
  diam : ∀ v, Short F d (f v)
  apart : ∀ v w, Close F r v w → (f v).Nonempty → (f w).Nonempty → f v = f w

open scoped Classical in
def near (F : SimpleGraph V) (r : ℕ) (A : Finset (Finset V)) (v : V) :=
  A.filter fun P => ∃ w ∈ P, Close F r v w

def through (A : Finset (Finset V)) (v : V) := A.filter (v ∈ ·)

omit [Fintype V] [DecidableEq V] in
theorem mem_near : P ∈ near F r A v ↔ P ∈ A ∧ ∃ w ∈ P, Close F r v w := by
  classical
  exact mem_filter

omit [Fintype V] in
theorem through_sub : through A v ⊆ near F r A v := by
  intro P m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_near.mpr ⟨a,v,b,self⟩

def Takes (F : SimpleGraph V) (r : ℕ) (A : Finset (Finset V)) (S : Finset (ℕ × Finset V))
    (v : V) (x : ℕ × Finset V) : Prop := v ∈ x.2 ∧ Wins S (near F r A v) x

omit [Fintype V] in
theorem Takes.label (h : Takes F r A S v x) : x.2 ∈ A := (mem_near.mp h.2.mem.2).1

omit [Fintype V] in
theorem Takes.agree (h : Takes F r A S v x) (g : Takes F r A S w y)
    (a : Close F r v w) : x = y :=
  h.2.agree g.2 (mem_near.mpr ⟨g.label,w,g.1,a⟩) (mem_near.mpr ⟨h.label,v,h.1,a.symm⟩)

open scoped Classical in
def part (F : SimpleGraph V) (r : ℕ) (A : Finset (Finset V)) (S : Finset (ℕ × Finset V))
    (v : V) : Finset V :=
  univ.filter fun w => ∃ x, Takes F r A S v x ∧ Takes F r A S w x

theorem mem_part : w ∈ part F r A S v ↔ ∃ x, Takes F r A S v x ∧ Takes F r A S w x := by
  classical
  simp only [part,mem_filter,mem_univ,true_and]

theorem Takes.survive (h : Takes F r A S v x) : (part F r A S v).Nonempty :=
  ⟨v,mem_part.mpr ⟨x,h,h⟩⟩

theorem winner (m : (part F r A S v).Nonempty) : ∃ x, Takes F r A S v x := by
  obtain ⟨_,b⟩ := m
  obtain ⟨x,h,_⟩ := mem_part.mp b
  exact ⟨x,h⟩

theorem Takes.test (h : Takes F r A S v x) : w ∈ part F r A S v ↔ Takes F r A S w x := by
  refine ⟨fun m => ?_,fun g => mem_part.mpr ⟨x,h,g⟩⟩
  obtain ⟨y,f,g⟩ := mem_part.mp m
  rwa [h.agree f self]

theorem Takes.eq (h : Takes F r A S v x) (g : Takes F r A S w x) :
    part F r A S v = part F r A S w := by
  ext u
  rw [h.test,g.test]

theorem separated (short : ∀ P ∈ A, Short F d P) (S : Finset (ℕ × Finset V)) (r : ℕ) :
    Separated F r d (part F r A S) := by
  constructor
  · intro v m
    obtain ⟨_,h⟩ := winner m
    exact h.test.mpr h
  · intro v w m
    obtain ⟨_,h,g⟩ := mem_part.mp m
    exact h.eq g
  · intro v w m u b
    obtain ⟨x,h,g⟩ := mem_part.mp m
    exact short _ h.label _ g.1 _ (h.test.mp b).1
  · intro v w a m b
    obtain ⟨x,h⟩ := winner m
    obtain ⟨y,g⟩ := winner b
    rw [h.agree g a] at h
    exact h.eq g

end
end AHC.Local
