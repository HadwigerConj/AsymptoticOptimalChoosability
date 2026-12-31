import AsymptoticHadwiger.RootContraction
namespace AHC.RootedBound
open Finset Path State
noncomputable section
variable {G H : SimpleGraph ℕ} {U O A S T Y : Names} {w : ℕ → ℝ}
  {t a i x : ℕ} {L : ℝ}

variable {V : Type} {F : SimpleGraph V}

theorem connected_image (f : ℕ → V) (j : Joined (F.comap f) S) :
    (F.induce (f '' (S : Set ℕ))).Connected := by
  let g : (F.comap f).induce (S : Set ℕ) →g F.induce (f '' (S : Set ℕ)) :=
    { toFun := fun v => ⟨f v.val,v.val,v.property,rfl⟩
      map_rel' := fun e => e }
  apply SimpleGraph.Connected.map g _ (joined_iff.mp j)
  rintro ⟨_,i,hi,rfl⟩
  exact ⟨⟨i,hi⟩,rfl⟩

theorem limited_comap (minor : HadAtMost F t) {f : ℕ → V} (inj : Set.InjOn f ↑U) :
    Limited (F.comap f) U t := by
  intro H D b cl
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  have ei : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  apply minor
  refine {
    branch := fun i => f '' (b.b (e i) : Set ℕ)
    connected := fun i => connected_image _ (b.connected _ (e i).property)
    disjoint := ?_
    touch := ?_ }
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have same := inj (b.sub _ (e j).property hy) (b.sub _ (e i).property hx) eq
    exact disjoint_left.mp (b.separate _ (e i).property _ (e j).property (ei.ne ne)) hx
      (same ▸ hy)
  · intro i j ne
    obtain ⟨x,hx,y,hy,edge⟩ := b.edges _ (e i).property _ (e j).property
      (cl (e i).property (e j).property (ei.ne ne))
    exact ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,edge⟩

theorem comap_independent (f : ℕ → V) [DecidableEq V] (h : (F.comap f).IsIndepSet ↑S) :
    F.IsIndepSet ↑(S.image f) := by
  intro x hx y hy ne e
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  exact h hv hu (fun z => ne (congrArg f z)) e

end
end AHC.RootedBound
