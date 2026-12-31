import AsymptoticHadwiger.FullExtension
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Proper.heavy (col : Proper G S c) (w : ℕ → ℝ) :
    ∃ X ⊆ S, G.IsIndepSet ↑X ∧ (∑ x ∈ S, w x) ≤ 2 * ∑ x ∈ X, w x := by
  have p := sum_filter_add_sum_filter_not S (fun x => c x = true) w
  by_cases h : (∑ x ∈ S, w x) ≤ 2 * ∑ x ∈ S.filter (fun x => c x = true), w x
  · exact ⟨_,filter_subset _ _,col.side (· = true) (fun _ _ u v => u.trans v.symm),h⟩
  exact ⟨_,filter_subset _ _,col.side (fun x => ¬x = true)
    (by intro i j; cases i <;> cases j <;> simp),by linarith only [h,p]⟩

/-- Keep a path to a vertex of large weight and designate its heavier side. -/
theorem heavy_path (j : Joined G S) (touch : ∃ v ∈ S, G.Adj a v)
    (pos : ∀ v ∈ S, 0 < w v) (big : ∃ v ∈ S, h ≤ w v) :
    ∃ T ⊆ S, Joined G (insert a T) ∧ h ≤ (∑ v ∈ T, w v) ∧
      ∃ X ⊆ T, G.IsIndepSet ↑X ∧ (∑ v ∈ T, w v) ≤ 2 * ∑ v ∈ X, w v := by
  obtain ⟨v,m,e⟩ := touch
  obtain ⟨u,k,b⟩ := big
  obtain ⟨f,n,l,hv,hu⟩ := j.line m k
  obtain ⟨c,col⟩ := l.colours
  have up : u ∈ vertices f n := mem_vertices.mpr ⟨n,le_rfl,hu⟩
  have vp : v ∈ vertices f n := mem_vertices.mpr ⟨0,Nat.zero_le _,hv⟩
  exact ⟨_,l.sub,l.joined.add vp e.symm,b.trans (single_le_sum
    (fun x t => (pos x (l.sub t)).le) up),col.heavy w⟩

theorem combine_paths (pieces : ∀ S ∈ D', S ⊆ U ∧ Joined G S ∧
      (∃ v ∈ S, G.Adj a v) ∧ (∃ v ∈ S, h ≤ w v))
    (apart : ∀ S ∈ D', ∀ T ∈ D', S ≠ T → ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬G.Adj x y)
    (pos : ∀ v ∈ U, 0 < w v) :
    ∃ T ⊆ D'.biUnion id, Joined G (insert a T) ∧ D'.card * h ≤ (∑ v ∈ T, w v) ∧
      ∃ X ⊆ T, G.IsIndepSet ↑X ∧ (∑ v ∈ T, w v) ≤ 2 * ∑ v ∈ X, w v := by
  induction D' using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,.single _,by simp,∅,Subset.rfl,by simp [SimpleGraph.IsIndepSet]⟩
  | insert S D n ih =>
    have s := subset_insert S D
    have m := mem_insert_self S D
    obtain ⟨p,j,u,b⟩ := pieces _ m
    obtain ⟨T,t,jt,v,X,x,i,q⟩ := heavy_path j u (fun _ l => pos _ (p l)) b
    obtain ⟨V,r,jv,d,Y,y,k,f⟩ := ih (fun _ a => pieces _ (s a))
      (fun _ a _ b => apart _ (s a) _ (s b))
    have sep (i) (a : i ∈ T) (l) (b : l ∈ V) : i ≠ l ∧ ¬G.Adj i l := by
      obtain ⟨W,z,g⟩ := mem_biUnion.mp (r b)
      exact apart S m W (s z) (by rintro rfl; contradiction) _ (t a) _ g
    have dis : Disjoint T V := disjoint_left.mpr (fun _ a b => (sep _ a _ b).1 rfl)
    rw [biUnion_insert,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    refine ⟨T ∪ V,union_subset_union t r,?_,?_,X ∪ Y,union_subset_union x y,
      independent_across i k (fun _ l _ a => (sep _ (x l) _ (y a)).2),?_⟩
    · have c := jt.common jv (mem_insert_self _ _) (mem_insert_self _ _)
      rwa [show insert a T ∪ insert a V = insert a (T ∪ V) by ext; simp] at c
    · rw [sum_union dis]
      linarith only [v,d]
    rw [sum_union dis,sum_union (dis.mono x y)]
    linarith only [q,f]
end
end AHC.Path
