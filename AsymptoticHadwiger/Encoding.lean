import AsymptoticHadwiger.Minors
import AsymptoticHadwiger.ImageCost
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {V : Type} {G : SimpleGraph V} {f : ℕ → V} {t : ℕ}

/-- Pull a graph back to numbered names. Names outside U are isolated. -/
def encode (G : SimpleGraph V) (U : Names) (f : ℕ → V) : SimpleGraph ℕ where
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj (f x) (f y)
  symm := ⟨fun _ _ e => ⟨e.2.1,e.1,e.2.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2.2.ne rfl⟩

theorem encode_minor (ht : 1 ≤ t) (h : HadAtMost G t) (inj : Set.InjOn f ↑U) :
    HadAtMost (encode G U f) t := by
  intro n b
  by_cases hn : n ≤ 1
  · exact hn.trans ht
  have inside (i : Fin n) (x) (hx : x ∈ b.branch i) : x ∈ U := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨y,hy,z,_,edge⟩ := b.touch ne.symm
    by_cases eq : x = y
    · exact eq.symm ▸ edge.1
    have different : (⟨x,hx⟩ : b.branch i) ≠ ⟨y,hy⟩ := fun e => eq (congrArg Subtype.val e)
    obtain ⟨u,e⟩ := ((b.connected i) ⟨x,hx⟩ ⟨y,hy⟩).nonempty_neighborSet_left different
    exact e.1
  apply h
  refine {
    branch := fun i => f '' b.branch i
    connected := ?_
    disjoint := ?_
    touch := ?_ }
  · intro i
    let g : (encode G U f).induce (b.branch i) →g G.induce (f '' b.branch i) :=
      { toFun := fun v => ⟨f v.val,v.val,v.property,rfl⟩
        map_rel' := fun e => e.2.2 }
    apply SimpleGraph.Connected.map g _ (b.connected i)
    rintro ⟨_,v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have same := inj (inside j y hy) (inside i x hx) eq
    exact Set.disjoint_left.mp (b.disjoint ne) hx (same ▸ hy)
  · intro i j ne
    obtain ⟨x,hx,y,hy,e⟩ := b.touch ne
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,e.2.2⟩

variable [Fintype V]
structure Numbering (V : Type) [Fintype V] where
  g : V → ℕ
  f : ℕ → V
  left : Function.LeftInverse f g

def Numbering.make (V : Type) [Fintype V] [Nonempty V] : Numbering V :=
  let g : V → ℕ := fun v => (Fintype.equivFin V v).val
  ⟨g,Function.invFun g, Function.leftInverse_invFun
    (Fin.val_injective.comp (Fintype.equivFin V).injective)⟩

namespace Numbering
variable (b : Numbering V)
def names := univ.image b.g
def graph (G : SimpleGraph V) := encode G b.names b.f
theorem right (x) (hx : x ∈ b.names) : b.g (b.f x) = x := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  rw [b.left v]

theorem inj : Set.InjOn b.f ↑b.names :=
  fun x hx y hy e => (b.right x hx).symm.trans ((congrArg b.g e).trans (b.right y hy))

theorem name (v) : b.g v ∈ b.names := mem_image_of_mem _ (mem_univ v)

theorem adj (G : SimpleGraph V) (v w) :
    (b.graph G).Adj (b.g v) (b.g w) ↔ G.Adj v w := by
  change (_ ∧ _ ∧ G.Adj (b.f (b.g v)) (b.f (b.g w))) ↔ _
  simp [b.name,b.left v,b.left w]

theorem sum (S : Finset V) (w : V → ℝ) :
    ∑ x ∈ S.image b.g, (w ∘ b.f) x = ∑ v ∈ S, w v := by
  rw [sum_image b.left.injective.injOn]
  exact sum_congr rfl fun v _ => congrArg w (b.left v)

end Numbering

end
end AHC.State
