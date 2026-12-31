import AsymptoticHadwiger.Basic
namespace AHC
open SimpleGraph
variable {V R : Type} {G : SimpleGraph V} {H : SimpleGraph R} {t : ℕ}

structure MinorModel (G : SimpleGraph V) (H : SimpleGraph R) where
  branch : R → Set V
  connected : ∀ i, (G.induce (branch i)).Connected
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (branch i) (branch j)
  touch : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

namespace MinorModel
variable (b : MinorModel G H)

def lift (A : Set R) := {x | ∃ i ∈ A, x ∈ b.branch i}

theorem link {A : Set R} {i j : A} (path : (H.induce A).Reachable i j) :
    ∀ x y : b.lift A, x.val ∈ b.branch i.val → y.val ∈ b.branch j.val →
      (G.induce (b.lift A)).Reachable x y := by
  have same (u : A) (x y : b.lift A) (a : x.val ∈ b.branch u.val) (c : y.val ∈ b.branch u.val) :
      (G.induce (b.lift A)).Reachable x y := by
    have sub : b.branch u.val ⊆ b.lift A := fun _ m => ⟨u.val,u.property,m⟩
    exact ((b.connected u.val).preconnected ⟨_,a⟩ ⟨_,c⟩).map (G.induceHomOfLE sub).toHom
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact same i
  | @tail j k _ edge ih =>
    intro x y a c
    obtain ⟨u,m,v,n,e⟩ := b.touch (i:=j.val) (j:=k.val) edge
    let l : b.lift A := ⟨u,j.val,j.property,m⟩
    let r : b.lift A := ⟨v,k.val,k.property,n⟩
    have step : (G.induce (b.lift A)).Adj l r := e
    exact (ih x l a m).trans (step.reachable.trans (same k r y n c))

theorem connected_lift {A : Set R} (c : (H.induce A).Connected) :
    (G.induce (b.lift A)).Connected := by
  obtain ⟨i⟩ := c.nonempty
  obtain ⟨x⟩ := (b.connected i.val).nonempty
  rw [connected_iff_exists_forall_reachable]
  let u : b.lift A := ⟨x.val,i.val,i.property,x.property⟩
  refine ⟨u,?_⟩
  intro v
  obtain ⟨k,n,d⟩ := v.property
  exact b.link (c.preconnected i ⟨k,n⟩) u v x.property d

def compose (M : Model H t) : Model G t where
  branch i := b.lift (M.branch i)
  connected i := b.connected_lift (M.connected i)
  disjoint := by
    intro i j ne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨u,a,m⟩ ⟨v,c,n⟩
    have diff : u ≠ v := by rintro rfl; exact Set.disjoint_left.mp (M.disjoint ne) a c
    exact Set.disjoint_left.mp (b.disjoint diff) m n
  touch := by
    intro i j ne
    obtain ⟨u,a,v,c,e⟩ := M.touch ne
    obtain ⟨x,m,y,n,l⟩ := b.touch e
    exact ⟨x,⟨u,a,m⟩,y,⟨v,c,n⟩,l⟩
end MinorModel

theorem HadAtMost.of_model (h : HadAtMost G t) (b : MinorModel G H) : HadAtMost H t :=
  fun n m => h n (b.compose m)
end AHC
