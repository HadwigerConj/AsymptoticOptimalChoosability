import AsymptoticHadwiger.PathAnchor
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U X Y E O : Finset ℕ} {a x y : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι}

theorem away_join (j : Joined (anchoredGraph G D a) S) (n : a ∉ S) : Joined G S := by
  induction j with
  | single x => exact .single _
  | @add S v x _ m e ih =>
    have h : a ∉ S := fun k => n (mem_insert_of_mem k)
    exact .add (ih h) m ((anchored_off (show x ≠ a by rintro rfl; contradiction)
      (show v ≠ a by rintro rfl; exact n (mem_insert_self _ _))).mp e)

theorem away_ind (ind : (anchoredGraph G D a).IsIndepSet ↑S) : G.IsIndepSet ↑S :=
  fun _ m _ n ne e => ind m n ne ⟨ne,Or.inl e⟩

theorem Growth.anchor (h : Growth G S w hit r) (n : a ∉ S) (D : Finset ℕ) :
    Growth (anchoredGraph G D a) S w hit r := by
  refine ⟨h.factor,h.positive,?_⟩
  intro T t j i seen Y y ind miss
  exact h.grow T t (away_join j (fun m => n (t m))) i seen Y y (away_ind ind) miss

/-- Lemma 11 applied with an entire connected set as anchor. -/
theorem Growth.anchor_pair (h : Growth G S w hit r) (d : Disjoint D S)
    (jd : Joined G D) (j : Joined G (D ∪ S)) (m : Meets hit F S) :
    ∃ T ⊆ S, Joined G (D ∪ T) ∧ Meets hit F T ∧
      ∃ X ⊆ T, ∃ Y ⊆ T, G.IsIndepSet ↑X ∧ G.IsIndepSet ↑Y ∧
        (∀ u ∈ D, ∀ v ∈ X, ¬G.Adj u v) ∧
        (∑ v ∈ T, w v) ≤ (∑ v ∈ X, w v) + ∑ v ∈ Y, w v := by
  classical
  obtain ⟨a⟩ := (joined_iff.mp jd).nonempty
  have p : a.val ∈ D := a.property
  have n := disjoint_left.mp d p
  let A := S.powerset.filter fun K => Joined G (D ∪ K) ∧ Meets hit F K
  have mem (T) : T ∈ A ↔ T ⊆ S ∧ Joined G (D ∪ T) ∧ Meets hit F T := by simp [A]
  obtain ⟨T,u,b⟩ := exists_min_image A Finset.card ⟨S,(mem _).mpr ⟨Subset.rfl,j,m⟩⟩
  obtain ⟨s,c,t⟩ := (mem _).mp u
  have root : Rooted (anchoredGraph G D a.val) T a.val hit := by
    refine rooted_of_minimal n s (jd.compress p (d.mono_right s) c) t ?_
    intro Y lt con hy
    have y := lt.1.trans s
    exact (card_lt_card lt).not_ge (b Y ((mem _).mpr
      ⟨y,jd.expand p (d.mono_right y) con,hy⟩))
  obtain ⟨X,x,Y,y,i,k,off,total⟩ := (root.induction_bound ((h.anchor n D).restrict s)).1
  refine ⟨T,s,c,t,X,x,Y,y,away_ind i,away_ind k,?_,total⟩
  intro u hu v hv e
  exact off v hv ((anchored_at p (disjoint_right.mp d (s (x hv)))).mpr ⟨u,hu,e⟩)
end
end AHC.Path
