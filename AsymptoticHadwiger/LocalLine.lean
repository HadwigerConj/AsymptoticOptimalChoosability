import AsymptoticHadwiger.LocalSteps

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable {f : ℕ → V}

/-- Vertices at indices strictly below m form the part of a walk in U.
Its endpoint at index m may belong to a previously chosen part. -/
structure Line (F : SimpleGraph V) (U : Set V) (m : ℕ) (f : ℕ → V) : Prop where
  inside : ∀ i < m, f i ∈ U
  edge : ∀ i < m, F.Adj (f i) (f (i+1))

theorem Steps.line (p : Steps F U m v w) :
    ∃ f, Line F U m f ∧ f 0 = v ∧ f m = w := by
  induction p with
  | nil => exact ⟨fun _ => _,⟨fun i hi => by omega,fun i hi => by omega⟩,rfl,rfl⟩
  | @cons v x w n a e q ih =>
    obtain ⟨f,h,b,c⟩ := ih
    let g : ℕ → V := fun i => Nat.casesOn i v f
    refine ⟨g,⟨?_,?_⟩,rfl,c⟩
    · intro i l
      cases i with
      | zero => exact a
      | succ i => exact h.inside i (by omega)
    · intro i l
      cases i with
      | zero => exact (show F.Adj v (f 0) by rwa [b])
      | succ i => exact h.edge i (by omega)

theorem Line.segment (h : Line F U m f) (l : i+n ≤ m) :
    Steps F U n (f i) (f (i+n)) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    rw [show i+n.succ = i+1+n by omega]
    exact .cons (h.inside i (by omega)) (h.edge i (by omega)) (ih (by omega))

theorem Line.left (h : Line F U m f) (l : i ≤ m) :
    Steps F U i (f 0) (f i) := by
  simpa using h.segment (i := 0) (n := i) (by omega)

theorem Line.right (h : Line F U m f) (l : i ≤ m) :
    Steps F U (m-i) (f i) (f m) := by
  simpa [Nat.add_sub_of_le l] using h.segment (i := i) (n := m-i) (by omega)

/-- Two vertices of a shortest walk reached in r steps from a common
vertex occur within 2r steps of one another. -/
theorem Line.span (h : Line F U m f)
    (short : ∀ n, Steps F U n (f 0) (f m) → m ≤ n)
    (a : i < m) (b : j < m)
    (p : ∃ n ≤ r, Steps F U n v (f i)) (q : ∃ n ≤ r, Steps F U n v (f j)) :
    j ≤ i + 2*r := by
  obtain ⟨s,hs,p⟩ := p
  obtain ⟨t,ht,q⟩ := q
  have l := short _ ((((h.left a.le).append (p.reverse (h.inside i a))).append q).append
    (h.right b.le))
  omega

variable [DecidableEq V]

def body (m : ℕ) (f : ℕ → V) := (range m).image f

theorem Line.body_size (h : Line F U m f)
    (short : ∀ n, Steps F U n (f 0) (f m) → m ≤ n)
    {P : Finset V} (s : P ⊆ body m f)
    (nearby : ∀ w ∈ P, ∃ n ≤ r, Steps F U n v w) : P.card ≤ 2*r+1 := by
  let I := (range m).filter (fun i => f i ∈ P)
  have sub : P ⊆ I.image f := by
    intro w b
    obtain ⟨i,a,rfl⟩ := mem_image.mp (s b)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨a,b⟩,rfl⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  by_cases e : I.Nonempty
  · let i := I.min' e
    have mi : i ∈ I := min'_mem I e
    obtain ⟨a,b⟩ := mem_filter.mp mi
    have l : I ⊆ Icc i (i+2*r) := by
      intro j g
      obtain ⟨c,d⟩ := mem_filter.mp g
      exact mem_Icc.mpr ⟨min'_le I j g,h.span short (mem_range.mp a) (mem_range.mp c)
        (nearby _ b) (nearby _ d)⟩
    refine (card_le_card l).trans ?_
    rw [Nat.card_Icc]
    omega
  simp [not_nonempty_iff_eq_empty.mp e]

end
end AHC.Local
