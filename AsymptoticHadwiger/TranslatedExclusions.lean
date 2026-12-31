import AsymptoticHadwiger.RecordDecrease
import AsymptoticHadwiger.EarlierTerminal
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {G : SimpleGraph ℕ} {U H X R : Names} {φ : ℕ → ℕ} {f level : ℝ} {w stamp : ℕ → ℝ}
  {E₀ : Images}

abbrev Nodes (A W : Names) := ↥A ⊕ ↥W
def nameOf : Nodes A W → ℕ := Sum.elim Subtype.val Subtype.val

def relabel (A W J : Names) : Finset (Nodes A W) :=
  univ.filter fun v => nameOf v ∈ J

def translated (A W : Names) (E : Images) := E.map (relabel A W)

variable {F : Finset (Nodes A W)}

theorem names_injective (sep : Disjoint A W) :
    Function.Injective (nameOf (A:=A) (W:=W)) := by
  rintro (a|v) (b|u) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (disjoint_left.mp sep a.property ((show a.val = u.val from e).symm ▸ u.property)).elim
  · exact (disjoint_left.mp sep b.property ((show v.val = b.val from e) ▸ v.property)).elim
  exact congrArg Sum.inr (Subtype.ext e)

@[simp] theorem mem_relabel {v : Nodes A W} : v ∈ relabel A W J ↔ nameOf v ∈ J := by
  simp [relabel]

theorem relabel_image (sub : J ⊆ A ∪ W) :
    (relabel A W J).image nameOf = J := by
  ext x
  constructor
  · intro h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    exact mem_relabel.mp m
  intro h
  rcases mem_union.mp (sub h) with l|r
  · exact mem_image.mpr ⟨.inl ⟨x,l⟩,mem_relabel.mpr h,rfl⟩
  exact mem_image.mpr ⟨.inr ⟨x,r⟩,mem_relabel.mpr h,rfl⟩

theorem translated_avoids (sep : Disjoint A W)
    (avoid : ∀ K ∈ translated A W E, ¬K ⊆ F) (sub : J ⊆ F.image nameOf) :
    ∀ K ∈ E, ¬K ⊆ J := by
  intro K h c
  apply avoid _ (Multiset.mem_map.mpr ⟨K,h,rfl⟩)
  intro v e
  obtain ⟨u,k,eq⟩ := mem_image.mp (sub (c (mem_relabel.mp e)))
  exact names_injective sep eq ▸ k

theorem relabel_card (sep : Disjoint A W) (sub : J ⊆ A ∪ W) :
    (relabel A W J).card = J.card := by
  rw [← card_image_of_injective _ (names_injective sep),relabel_image sub]

theorem translated_cost (sep : Disjoint A W) (sub : ∀ J ∈ E, J ⊆ A ∪ W) (q : ℝ) :
    exclusionCost q (translated A W E) = State.cost q E := by
  induction E using Multiset.induction_on with
  | empty => simp [exclusionCost,translated,State.cost]
  | @cons J E ih =>
    have eq := relabel_card sep (sub J (Multiset.mem_cons_self _ _))
    have z := ih (fun K h => sub K (Multiset.mem_cons_of_mem h))
    simp [translated,exclusionCost,State.cost,price,eq] at z ⊢
    exact z

@[simp] theorem in_groupRoots {v : Nodes A W} :
    v ∈ groupRoots ↥A W ↔ ∃ a : ↥A, Sum.inl a = v := by
  simp [groupRoots]

theorem translated_bounds (sep : Disjoint A W)
    (sub : ∀ J ∈ E, J ⊆ A ∪ W)
    (sizes : ∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ m ∧ (J ∩ A).card ≤ 1) :
    ∀ K ∈ translated A W E, 2 ≤ K.card ∧ K.card ≤ m ∧ (K ∩ groupRoots ↥A W).card ≤ 1 := by
  intro K e
  obtain ⟨J,h,rfl⟩ := Multiset.mem_map.mp e
  rw [relabel_card sep (sub J h)]
  obtain ⟨l,b,o⟩ := sizes J h
  refine ⟨l,b,?_⟩
  rw [← card_image_of_injective _ (names_injective sep)]
  apply le_trans (card_le_card _) o
  intro x c
  obtain ⟨v,g,rfl⟩ := mem_image.mp c
  obtain ⟨u,r⟩ := mem_inter.mp g
  obtain ⟨a,rfl⟩ := in_groupRoots.mp r
  exact mem_inter.mpr ⟨mem_relabel.mp u,a.property⟩
end
end AHC.Earlier
