import AsymptoticHadwiger.MinorModel

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}

def Link (G : SimpleGraph V) (P : V → Set V) (x y : V) :=
  ∃ v ∈ P x, ∃ w ∈ P y, G.Adj v w

theorem Link.symm (e : Link G P x y) : Link G P y x := by
  obtain ⟨a,b,c,d,w⟩ := e
  exact ⟨c,d,a,b,w.symm⟩

theorem Link.enlarge (e : Link G P x y) {i j : V} (p : P x ⊆ Q i) (q : P y ⊆ Q j) :
    Link G Q i j := by
  obtain ⟨a,b,c,d,w⟩ := e
  exact ⟨a,p b,c,q d,w⟩

structure Family (G : SimpleGraph V) (U : Finset V) (P : V → Set V) : Prop where
  connected : ∀ x ∈ U, (G.induce (P x)).Connected
  separate : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (P x) (P y)

def bundle (P : V → Set V) (X : Finset V) : Set V :=
  {v | ∃ i ∈ X, v ∈ P i}

theorem bundled (P : V → Set V) (h : x ∈ X) : P x ⊆ bundle P X :=
  fun _ m => ⟨x,h,m⟩

namespace Family

theorem trivial (U : Finset V) (G : SimpleGraph V) : Family G U (fun x => {x}) :=
  ⟨fun _ _ => SimpleGraph.Connected.of_subsingleton,
   fun _ _ _ _ e => Set.disjoint_singleton.mpr e⟩

theorem disjoint (h : Family G U P) (a : A ⊆ U) (b : B ⊆ U) (off : Disjoint A B) :
    Disjoint (bundle P A) (bundle P B) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨x,m,u⟩ ⟨y,n,v⟩
  have ne : x ≠ y := fun e => disjoint_left.mp off m (e.symm ▸ n)
  exact Set.disjoint_left.mp (h.separate x (a m) y (b n) ne) u v

theorem star (h : Family G U P) (s : X ⊆ U) (m : x ∈ X)
    (touch : ∀ y ∈ X, y ≠ x → Link G P x y) :
    (G.induce (bundle P X)).Connected := by
  have same (i : V) (a : i ∈ X) (v w : bundle P X) (b : v.val ∈ P i) (c : w.val ∈ P i) :
      (G.induce (bundle P X)).Reachable v w :=
    ((h.connected i (s a)).preconnected ⟨_,b⟩ ⟨_,c⟩).map (G.induceHomOfLE (bundled P a)).toHom
  obtain ⟨v⟩ := (h.connected x (s m)).nonempty
  let r : bundle P X := ⟨v.val,bundled P m v.property⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨r,?_⟩
  intro w
  obtain ⟨y,n,a⟩ := w.property
  by_cases eq : y = x
  · subst y
    exact same x m r w v.property a
  obtain ⟨u,b,z,c,e⟩ := touch y n eq
  let i : bundle P X := ⟨u,bundled P m b⟩
  let j : bundle P X := ⟨z,bundled P n c⟩
  have step : (G.induce (bundle P X)).Adj i j := e
  exact (same x m r i v.property b).trans (step.reachable.trans (same y n j w c a))

theorem combine (h : Family G U P) (D : Finset V) (groups : V → Finset V)
    (sub : ∀ i ∈ D, groups i ⊆ U)
    (hub : ∀ i ∈ D, ∃ x ∈ groups i, ∀ y ∈ groups i, y ≠ x → Link G P x y)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (groups i) (groups j)) :
    Family G D (fun i => bundle P (groups i)) := by
  constructor
  · intro i a
    obtain ⟨_,m,e⟩ := hub i a
    exact h.star (sub i a) m e
  exact fun i a j b ne => h.disjoint (sub i a) (sub j b) (sep i a j b ne)
end Family
end
end AHC.Levels
