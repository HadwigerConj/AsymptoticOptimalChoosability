import AsymptoticHadwiger.PromotionSets

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {F D L W S Y : Finset V} {T : V → Finset V}
  {d e : ℝ} {a b : V}

def active (F : Finset V) (T : V → Finset V) (U : Finset V) :=
  F.filter fun a => Disjoint (T a) U

theorem active_le (F : Finset V) (T : V → Finset V) (h : U ⊆ W) :
    active F T W ⊆ active F T U :=
  fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.mono_right h⟩

def branches (T : V → Finset V) (U : Finset V) (x : V) : Set V :=
  if x ∈ U then {x} else ↑(T x)

namespace Pack

theorem outside (h : Pack G L F T d) (m : a ∈ active F T U) : a ∉ U :=
  disjoint_left.mp (mem_filter.mp m).2 (h.mark a (mem_filter.mp m).1)

theorem discarded (h : Pack G L F T d) (U : Finset V) :
    F.card ≤ (active F T U).card + U.card := by
  let D := F \ active F T U
  have hit (a : ↥D) : ∃ x ∈ T a, x ∈ U := by
    obtain ⟨m,n⟩ := mem_sdiff.mp a.property
    exact not_disjoint_iff.mp (fun e => n (mem_filter.mpr ⟨m,e⟩))
  choose g mem val using hit
  have inj : Function.Injective g := by
    intro x y eq
    by_contra ne
    exact disjoint_left.mp (h.disjoint _ (mem_sdiff.mp x.property).1 _
      (mem_sdiff.mp y.property).1 (fun e => ne (Subtype.ext e))) (mem x) (eq.symm ▸ mem y)
  have sub : univ.image g ⊆ U := by
    intro v m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact val x
  have num := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at num
  have a : active F T U ⊆ F := filter_subset _ _
  unfold D at num
  rw [card_sdiff_of_subset a] at num
  omega

theorem family (h : Pack G L F T d) (U : Finset V) :
    Family G (active F T U ∪ U) (branches T U) := by
  have eq (x) (m : x ∈ active F T U) : branches T U x = T x := if_neg (h.outside m)
  have single (x) (m : x ∈ U) : branches T U x = {x} := if_pos m
  constructor
  · intro x m
    rcases mem_union.mp m with e|e
    · rw [eq _ e]
      exact h.connected x (mem_filter.mp e).1
    rw [single _ e]
    exact SimpleGraph.Connected.of_subsingleton
  intro x m y n ne
  rcases mem_union.mp m with a|a <;> rcases mem_union.mp n with b|b
  · rw [eq _ a,eq _ b]
    exact disjoint_coe.mpr (h.disjoint _ (mem_filter.mp a).1 _ (mem_filter.mp b).1 ne)
  · rw [eq _ a,single _ b]
    exact Set.disjoint_singleton_right.mpr (fun z => disjoint_left.mp (mem_filter.mp a).2 z b)
  · rw [single _ a,eq _ b]
    exact Set.disjoint_singleton_left.mpr (fun z => disjoint_left.mp (mem_filter.mp b).2 z a)
  rw [single _ a,single _ b]
  exact Set.disjoint_singleton.mpr ne

theorem connects (h : Pack G L F T d) (m : a ∈ active F T U)
    (e : x ∈ front G (T a) U) : Link G (branches T U) a x := by
  obtain ⟨u,y,p,adj⟩ := mem_filter.mp e
  exact ⟨y,by simp [branches,h.outside m,p],x,by simp [branches,u],adj⟩
end Pack
end
end AHC.Levels
