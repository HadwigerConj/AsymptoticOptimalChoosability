import AsymptoticHadwiger.EndArm
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}


structure TwoLeaves (G : SimpleGraph ℕ) (D : Finset ℕ) (a b x y : ℕ) : Prop where
  left : LeafAt G D a x
  right : LeafAt G D b y
  diff : a ≠ b
  inner : x ≠ b
  other : y ≠ a
  joined : Joined G D

theorem TwoLeaves.flip (l : TwoLeaves G D a b x y) :
    TwoLeaves G D b a y x :=
  ⟨l.right,l.left,l.diff.symm,l.other,l.inner,l.joined⟩

theorem TwoLeaves.arm (l : TwoLeaves G D a b x y)
    (h : Growth G (insert z D) w hit r) (nz : z ∉ D)
    (ma : Marked hit (insert z D) a) (mz : Marked hit ((insert z D).erase b) z)
    (p : Proper G D c) (touch : ∃ v ∈ D, v ≠ a ∧ v ≠ b ∧ G.Adj v z) :
    ¬G.Adj a z ∧ ∃ S ⊆ D, Joined G (insert z S) ∧ a ∈ S ∧
      ∀ v ∈ S, G.Adj v z → c v ≠ c a := by
  have zb : z ≠ b := by rintro rfl; exact nz l.right.1
  have t : insert z (D.erase b) ⊆ insert z D := insert_subset_insert _ (erase_subset _ _)
  rw [erase_insert_of_ne zb] at mz
  have m := mem_erase.mpr ⟨l.diff,l.left.1⟩
  have h' := h.restrict t
  have n : z ∉ D.erase b := fun k => nz (mem_erase.mp k).2
  obtain ⟨v,mv,_,vb,e⟩ := touch
  obtain ⟨S,s,j,u,q⟩ := h'.end_arm (l.right.delete l.joined) n (ma.mono t) mz m
    (p.mono (erase_subset _ _)) ⟨v,mem_erase.mpr ⟨vb,mv⟩,e⟩
  exact ⟨h'.adj_excluded (mem_insert_of_mem m) (mem_insert_self _ _) (ma.mono t) mz,
    S,s.trans (erase_subset _ _),j,u,q⟩

theorem TwoLeaves.join_arms (l : TwoLeaves G D a b x y)
    (h : Growth G (insert z D) w hit r) (nz : z ∉ D)
    (ma : Marked hit (insert z D) a) (mb : Marked hit (insert z D) b)
    (za : Marked hit ((insert z D).erase a) z) (zb : Marked hit ((insert z D).erase b) z)
    (p : Proper G D c) (touch : ∃ v ∈ D, v ≠ a ∧ v ≠ b ∧ G.Adj v z) :
    ∃ T ⊆ insert z D, Joined G T ∧ a ∈ T ∧ b ∈ T.erase a ∧ z ∈ (T.erase a).erase b ∧
      Joined G ((T.erase a).erase b) ∧
      ∃ k, Proper G T k ∧ k a = k z := by
  obtain ⟨na,S,s,j,u,q⟩ := l.arm h nz ma zb p touch
  obtain ⟨nb,V,v,g,w',r'⟩ := l.flip.arm h nz mb za p (by
    obtain ⟨i,m,x,y,e⟩ := touch
    exact ⟨i,m,y,x,e⟩)
  have eq := (h.restrict (subset_insert z D)).same Subset.rfl l.joined p l.left.1 l.right.1
    (ma.mono (subset_insert z D)) (mb.mono (subset_insert z D))
  let T := insert z (S ∪ V)
  have jt : Joined G T := by
    have f := j.common g (mem_insert_self _ _) (mem_insert_self _ _)
    rwa [show insert z S ∪ insert z V = T by ext; simp [T]] at f
  have sub := union_subset s v
  have t : T ⊆ insert z D := insert_subset_insert _ sub
  have ta : a ∈ T := mem_insert_of_mem (mem_union_left _ u)
  have tb : b ∈ T := mem_insert_of_mem (mem_union_right _ w')
  have tz : z ∈ T := mem_insert_self _ _
  have az : a ≠ z := by rintro rfl; exact nz l.left.1
  have bz : b ≠ z := by rintro rfl; exact nz l.right.1
  have left := (l.left.extend na).shrink t jt ta tb l.diff
  have right := (l.right.extend nb).shrink t jt tb ta l.diff.symm
  refine ⟨T,t,jt,ta,mem_erase.mpr ⟨l.diff.symm,tb⟩,
    mem_erase.mpr ⟨bz.symm,mem_erase.mpr ⟨az.symm,tz⟩⟩,
    (right.remove_other l.diff.symm l.other).delete (left.delete jt),
    withColour c z (c a),?_,by simp [withColour,az]⟩
  apply (p.mono sub).insert (fun m => nz (sub m))
  intro i m e
  rcases mem_union.mp m with k|k
  · exact q i k e
  rw [eq]
  exact r' i k e
end
end AHC.Path
