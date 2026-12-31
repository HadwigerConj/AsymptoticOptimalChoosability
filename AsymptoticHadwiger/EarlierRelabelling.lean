import AsymptoticHadwiger.EarlierNamed
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X S Y I : Finset V} {E : Multiset (Finset V)}
  {t m : ℕ} {L ξ r : ℝ} {z : V → ℝ} (e : V ↪ ℕ)


theorem connected_preimage {B : Set ℕ} (hit : (e ⁻¹' B).Nonempty)
    (c : ((G.map e).induce B).Connected) : (G.induce (e ⁻¹' B)).Connected := by
  let f : ↥(e ⁻¹' B) → ↥B := fun v => ⟨e v.val,v.property⟩
  have inj : Function.Injective f := fun a b eq => Subtype.ext (e.injective (congrArg Subtype.val eq))
  letI : Nonempty ↥(e ⁻¹' B) := hit.to_subtype
  have left := Function.leftInverse_invFun inj
  let g : (G.map e).induce B →g G.induce (e ⁻¹' B) := {
    toFun := Function.invFun f
    map_rel' := by
      intro x y adj
      obtain ⟨u,v,h,r,s⟩ := (SimpleGraph.map_adj e G x.val y.val).mp adj
      let a : ↥(e ⁻¹' B) := ⟨u,show e u ∈ B from r.symm ▸ x.property⟩
      let b : ↥(e ⁻¹' B) := ⟨v,show e v ∈ B from s.symm ▸ y.property⟩
      have eq : f a = x := Subtype.ext r
      have eq' : f b = y := Subtype.ext s
      change (G.induce (e ⁻¹' B)).Adj (Function.invFun f x) (Function.invFun f y)
      rw [← eq,← eq',left a,left b]
      exact h }
  exact SimpleGraph.Connected.map g left.surjective c

theorem named_minor (ht : 1 ≤ t) (minor : HadAtMost G t) : HadAtMost (G.map e) t := by
  intro n M
  by_cases low : n ≤ 1
  · exact low.trans ht
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply minor
  refine { branch := fun i => e ⁻¹' M.branch i
           connected := ?_
           disjoint := fun _ _ ne => (M.disjoint ne).preimage e
           touch := ?_ }
  · intro i
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨x,hx,y,_,adj⟩ := M.touch ne.symm
    obtain ⟨v,_,_,rfl,_⟩ := (SimpleGraph.map_adj e G x y).mp adj
    exact connected_preimage e ⟨v,hx⟩ (M.connected i)
  intro i j ne
  obtain ⟨x,hx,y,hy,adj⟩ := M.touch ne
  obtain ⟨v,w,b,rfl,rfl⟩ := (SimpleGraph.map_adj e G x y).mp adj
  exact ⟨v,hx,w,hy,b⟩

theorem named_sparse (h : Run.Sparse G Y t r) : Run.Sparse (G.map e) (Y.image e) t r := by
  intro u m
  obtain ⟨x,k,rfl⟩ := mem_image.mp m
  apply le_trans _ (h x k)
  apply Nat.cast_le.mpr
  refine le_trans ?_ (card_image_le (f:=e))
  apply card_le_card
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨b,ne,n⟩ := ha
  obtain ⟨v,l,rfl⟩ := mem_image.mp b
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨l,fun eq => ne (congrArg e eq),
    fun g => n (SimpleGraph.map_adj_apply.mpr g)⟩,rfl⟩
end
end AHC.Earlier
