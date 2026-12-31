import AsymptoticHadwiger.PeelSample
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}

open AHC.Path
variable {p' : Params} {A' : Finset Names} {C : Names} {G : SimpleGraph ℕ}

/-- Each part is closed under adjacency in W. -/
structure Parts (G : SimpleGraph ℕ) (W : Names) (D : Finset Names) : Prop where
  ne : ∀ C ∈ D, C.Nonempty
  closed : ∀ C ∈ D, ClosedPart G W C
  apart : ∀ C ∈ D, ∀ J ∈ D, C ≠ J → Disjoint C J
  cover : ∀ x ∈ W, ∃ C ∈ D, x ∈ C

theorem Parts.separated (p : Parts G W D) (i : I ∈ D) (j : J ∈ D) (e : I ≠ J)
    (u : x ∈ I) (w : v ∈ J) : ¬G.Adj x v := fun g =>
  disjoint_left.mp (p.apart I i J j e) ((p.closed I i).2 x u v ((p.closed J j).1 w) g) w

theorem Availability.reps (f : Availability d q y a b k) (na : 0 ≤ a)
    (p : Parts d.G W D) (sub : W ⊆ d.O) (wide : ∀ C ∈ D, b < C.card)
    (s : A' ⊆ D) (cap : A'.card ≤ k) :
    ∃ S, Ready d q y a 1 S ∧ d.G.IsIndepSet ↑S ∧ S.card = A'.card ∧
      ∀ v ∈ S, ∃ I ∈ A', v ∈ I := by
  induction A' using Finset.induction_on with
  | empty => exact ⟨∅,empty_ready _ _ _ na,by simp [SimpleGraph.IsIndepSet],rfl,by simp⟩
  | insert C E n ih =>
    have m := s (mem_insert_self _ _)
    have t := (subset_insert C E).trans s
    rw [card_insert_of_notMem n] at cap
    obtain ⟨S,r,ind,sz,rep⟩ := ih t (by omega)
    obtain ⟨x,mx,nx⟩ := exists_mem_notMem_of_card_lt_card
      (Nat.cast_lt.mp ((f.bound S r (by omega)).trans_lt (wide C m)))
    have off : ∀ j ∈ S, ¬ d.G.Adj x j := by
      intro j mj
      obtain ⟨I,u,w⟩ := rep j mj
      exact p.separated m (t u) (by rintro rfl; contradiction) mx w
    refine ⟨insert x S,r.add f.nq f.ny le_rfl (sub ((p.closed C m).1 mx)) nx,?_,?_,?_⟩
    · intro i hi j hj ne e
      rcases mem_insert.mp hi with rfl|z <;> rcases mem_insert.mp hj with rfl|w
      · exact ne rfl
      · exact off _ w e
      · exact off _ z e.symm
      exact ind z w ne e
    · rw [card_insert_of_notMem (fresh nx),card_insert_of_notMem n,sz]
    intro i hi
    rcases mem_insert.mp hi with rfl|w
    · exact ⟨C,mem_insert_self _ _,mx⟩
    obtain ⟨J,j,z⟩ := rep i w
    exact ⟨J,mem_insert_of_mem j,z⟩

theorem Parts.limit (p : Parts d.G W D) (sub : W ⊆ d.O)
    (f : Availability d p'.q y a b k) (na : 0 ≤ a) (v : Extremal p' F U d)
    (test : TestBounds p' y z) (wide : ∀ C ∈ D, b < C.card) (cap : ⌊1/p'.β⌋₊ + 1 ≤ k) :
    D.card ≤ ⌊1/p'.β⌋₊ := by
  by_contra! more
  obtain ⟨E,s,card⟩ := exists_subset_card_eq (show ⌊1/p'.β⌋₊ + 1 ≤ D.card by omega)
  obtain ⟨S,r,ind,e,_⟩ := f.reps na p sub wide s (by omega)
  have h := test.card v r.toSampled ind
  rw [e,card,Nat.cast_add,Nat.cast_one] at h
  exact (Nat.lt_floor_add_one _).not_ge h
end
end AHC.State.Sample
