import AsymptoticHadwiger.MissingColours

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

def Blocks (N : Finset V) (L : Fin n → Finset V) (s : ℕ) : Prop :=
  (∀ i, L i ⊆ N) ∧ (∀ i, (L i).card = s) ∧
    (∀ i j, i ≠ j → Disjoint (L i) (L j))

theorem choose_blocks (big : n*s ≤ X.card) : ∃ L, Blocks X (n:=n) L s := by
  have enough : Fintype.card (Fin n × Fin s) ≤ Fintype.card ↥X := by simpa using big
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le enough
  let f (i : Fin n) (j : Fin s) := (g (i,j)).val
  have inj {i k : Fin n} {j l : Fin s} (e : f i j = f k l) : i = k ∧ j = l :=
    Prod.mk.inj (g.injective (Subtype.ext e))
  refine ⟨fun i => univ.image (f i),?_,?_,?_⟩
  · intro i v m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact (g (i,j)).property
  · intro i
    have one : Function.Injective (f i) := fun _ _ eq => (inj eq).2
    rw [card_image_of_injective _ one,card_univ,Fintype.card_fin]
  intro i j ne
  apply disjoint_left.mpr
  intro v a b
  obtain ⟨p,_,rfl⟩ := mem_image.mp a
  obtain ⟨q,_,e⟩ := mem_image.mp b
  exact ne (inj e.symm).1

def missed (L : Fin n → Finset V) (f : V → Fin m) (j : Fin m) :=
  (univ.filter fun i => absent (L i) j f).card

theorem Blocks.hit {L : Fin n → Finset V} (h : Blocks X L s)
    (f : V → Fin m) (j : Fin m) :
    n ≤ (X.filter fun v => f v = j).card + missed L f j := by
  let I := univ.filter fun i => ¬ absent (L i) j f
  have get (i : ↥I) : ∃ v ∈ L i.val, f v = j := by
    have z : ¬ absent (L i.val) j f := (mem_filter.mp i.property).2
    unfold absent at z
    push Not at z
    exact z
  choose g mem val using get
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    exact disjoint_left.mp (h.2.2 _ _ (fun e => ne (Subtype.ext e))) (mem a) (eq.symm ▸ mem b)
  have sub : univ.image g ⊆ X.filter fun v => f v = j := by
    intro v m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨h.1 _ (mem i),val i⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le
  have eq : missed L f j + I.card = n := by
    unfold missed I
    conv_rhs => rw [← Fintype.card_fin n,← card_univ]
    exact card_filter_add_card_filter_not (s:=univ) (p:=fun i => absent (L i) j f)
  omega
end
end AHC.Levels
