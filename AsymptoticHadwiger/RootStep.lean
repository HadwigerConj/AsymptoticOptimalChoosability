import AsymptoticHadwiger.RootCapacity
namespace AHC.RootedBound
open Finset Path State
noncomputable section
variable {G H : SimpleGraph ℕ} {U O A S T Y : Names} {w : ℕ → ℝ}
  {t a i x : ℕ} {L : ℝ}

structure Step (G : SimpleGraph ℕ) (O A : Names) (w : ℕ → ℝ)
    (L : ℝ) (T Y : Names) (a : ℕ) : Prop where
  sub : T ⊆ O
  inside : Y ⊆ T
  ne : Y.Nonempty
  ind : G.IsIndepSet ↑Y
  weight : ∑ v ∈ T, w v ≤ L * ∑ v ∈ Y, w v
  root : a ∈ Y ∨ a ∈ A
  miss : a ∈ A → ∀ v ∈ Y, ¬G.Adj a v
  joined : Joined G (insert a T)
  touch : ∀ i ∈ A, a ≠ i → ∃ x ∈ insert a T, G.Adj x i

theorem heavy_side (j : Joined G T) (bip : ∃ c, Proper G T c)
    (pos : ∀ x ∈ T, 0 < w x) (hl : 2 ≤ L) :
    ∃ Y ⊆ T, Y.Nonempty ∧ G.IsIndepSet ↑Y ∧ ∑ v ∈ T, w v ≤ L * ∑ v ∈ Y, w v := by
  obtain ⟨c,b⟩ := bip
  obtain ⟨x⟩ := (joined_iff.mp j).nonempty
  have total : 0 < ∑ v ∈ T, w v := sum_pos pos ⟨x.val,x.property⟩
  have useSide (Y : Names) (h : (∑ v ∈ T, w v) ≤ 2 * ∑ v ∈ Y, w v) :
      Y.Nonempty ∧ (∑ v ∈ T, w v) ≤ L * ∑ v ∈ Y, w v := by
    have py : 0 < ∑ v ∈ Y, w v := by linarith
    refine ⟨?_,h.trans (mul_le_mul_of_nonneg_right hl py.le)⟩
    by_contra empty
    simp [not_nonempty_iff_eq_empty.mp empty] at py
  let Y := T.filter fun i => c i = true
  let Z := T.filter fun i => ¬ c i = true
  have eq : (∑ v ∈ Y, w v) + (∑ v ∈ Z, w v) = ∑ v ∈ T, w v :=
    sum_filter_add_sum_filter_not T (fun i => c i = true) w
  rcases le_total (∑ v ∈ Z, w v) (∑ v ∈ Y, w v) with b1|b2
  · obtain ⟨n,h⟩ := useSide Y (by linarith)
    exact ⟨Y,filter_subset _ _,n,b.side (· = true) (fun _ _ i k => i.trans k.symm),h⟩
  · obtain ⟨n,h⟩ := useSide Z (by linarith)
    exact ⟨Z,filter_subset _ _,n,b.side (fun i => ¬i = true)
      (by intro u v; cases u <;> cases v <;> simp),h⟩

/-- Either grow one old branch set, or contract a new branch set touching
every old one. Lemma 8 supplies a bipartite choice in the second case. -/
theorem step_exists (j : Joined G O) (dis : Disjoint O A) (cl : G.IsClique ↑A)
    (met : ∀ i ∈ A, ∃ v ∈ O, G.Adj v i) (pos : ∀ v ∈ O, 0 < w v) (hl : 2 < L) :
    ∃ T Y a, Step G O A w L T Y a := by
  classical
  by_contra fail
  let hit (i : ↥A) (v : ℕ) := G.Adj v i.val
  have growth : Growth G O w hit (L-1) := by
    refine ⟨by linarith,pos,?_⟩
    rintro T sub jt i ⟨v,hv,e⟩ Y ins ind misses
    rw [show 1 + (L-1) = L by ring]
    by_contra! bad
    have ne : Y.Nonempty := by
      by_contra em
      have z : 0 < ∑ x ∈ T, w x := sum_pos (fun x hx => pos _ (sub hx)) ⟨v,hv⟩
      rw [not_nonempty_iff_eq_empty.mp em,sum_empty,mul_zero] at bad
      exact z.not_ge bad
    apply fail
    refine ⟨T,Y,i.val,sub,ins,ne,ind,bad,Or.inr i.property,?_,jt.add hv e,?_⟩
    · exact fun _ x hx adj => misses x hx adj.symm
    · exact fun k hk n => ⟨i.val,mem_insert_self _ _,cl i.property hk n⟩
  let C := O.powerset.filter fun T => Joined G T ∧ Meets hit Set.univ T
  have mem (T) : T ∈ C ↔ T ⊆ O ∧ Joined G T ∧ Meets hit Set.univ T := by simp [C]
  have meet : Meets hit Set.univ O := fun i _ => met i.val i.property
  obtain ⟨T,hT,least⟩ := exists_min_image C Finset.card
    ⟨O,(mem _).mpr ⟨Subset.rfl,j,meet⟩⟩
  obtain ⟨sub,jt,full⟩ := (mem _).mp hT
  have minimal (S) (s : S ⊂ T) (js : Joined G S) (me : Meets hit Set.univ S) : False :=
    (card_lt_card s).not_ge (least S ((mem _).mpr ⟨s.1.trans sub,js,me⟩))
  have bip : ∃ c, Proper G T c := by
    rcases growth.minimal_path sub jt full minimal with one|⟨f,n,l,eq,_⟩
    · obtain ⟨x,rfl⟩ := card_eq_one.mp one
      exact ⟨fun _ => false,fun _ h _ k e =>
        (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp k).symm)).elim⟩
    · rw [← eq]
      exact l.colours
  obtain ⟨Y,inside,ne,ind,heavy⟩ := heavy_side jt bip (fun _ h => pos _ (sub h)) hl.le
  obtain ⟨a,ha⟩ := ne
  apply fail
  refine ⟨T,Y,a,sub,inside,⟨a,ha⟩,ind,heavy,Or.inl ha,?_,?_,?_⟩
  · exact fun h => (disjoint_left.mp dis (sub (inside ha)) h).elim
  · rwa [insert_eq_of_mem (inside ha)]
  · intro i hi _
    obtain ⟨v,hv,e⟩ := full ⟨i,hi⟩ trivial
    exact ⟨v,mem_insert_of_mem hv,e⟩

end
end AHC.RootedBound
