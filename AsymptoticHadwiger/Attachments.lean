import AsymptoticHadwiger.Segments

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U : Finset ℕ} {a n : ℕ} {f : ℕ → ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

def PairBound (G : SimpleGraph ℕ) (U : Finset ℕ) (a : ℕ) (w : ℕ → ℝ) :=
  ∃ X ⊆ U, ∃ Y ⊆ U, G.IsIndepSet ↑X ∧ G.IsIndepSet ↑Y ∧
    (∀ v ∈ X, ¬ G.Adj a v) ∧ (∑ v ∈ U, w v) ≤ (∑ v ∈ X, w v) + ∑ v ∈ Y, w v

/-- A witness form of both bounds. Z witnesses the second inequality
with coefficient two in place of 1+r. -/
def AnchorBound (G : SimpleGraph ℕ) (U : Finset ℕ) (a : ℕ) (w : ℕ → ℝ) :=
  PairBound G U a w ∧ ∃ z ∈ U, G.Adj a z ∧ ∃ Z ⊆ U, G.IsIndepSet ↑Z ∧
    (∀ v ∈ Z, ¬ G.Adj a v) ∧ (∑ v ∈ U, w v) ≤ 2*(∑ v ∈ Z, w v) + w z

/-- When there are several attachments, exactly one belongs to the
bipartition class of the ends. -/
theorem Line.bound (l : Line G U f n) (eq : vertices f n = U)
    (h : Growth G U w hit r) (root : Rooted G U a hit)
    (left : Marked hit U (f 0)) (right : Marked hit U (f n))
    {x y} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (ax : G.Adj a x) (ay : G.Adj a y) : AnchorBound G U a w := by
  obtain ⟨c,col⟩ := l.colours
  rw [eq] at col
  have j := l.joined
  rw [eq] at j
  have same := h.same Subset.rfl j col (l.inside 0 (by omega)) (l.inside n le_rfl) left right
  have atIndex (v) (hv : v ∈ U) : ∃ i ≤ n, f i = v := mem_vertices.mp (by rwa [eq])
  have different (u v) (hu : u ∈ U) (hv : v ∈ U) (au : G.Adj a u)
      (av : G.Adj a v) (d : u ≠ v) : c u ≠ c v := by
    obtain ⟨i,hi,rfl⟩ := atIndex _ hu
    obtain ⟨k,hk,rfl⟩ := atIndex _ hv
    exact col hu hv (l.attachments_adjacent eq h root left right hi hk
      (fun e => d (congrArg f e)) au av)
  have even : ∃ z ∈ U, G.Adj a z ∧ c z = c (f 0) := by
    by_cases ex : c x = c (f 0)
    · exact ⟨x,hx,ax,ex⟩
    have d := different _ _ hx hy ax ay ne
    refine ⟨y,hy,ay,?_⟩
    revert d ex
    cases c x <;> cases c y <;> cases c (f 0) <;> decide
  obtain ⟨z,hz,az,ez⟩ := even
  obtain ⟨i,hi,rfl⟩ := atIndex _ hz
  let E := U.filter fun v => c v = c (f 0)
  let q (v : ℕ) := ¬ c v = c (f 0)
  have es : E ⊆ U := filter_subset _ _
  have ind : G.IsIndepSet ↑E := col.side (fun b => b = c (f 0)) (fun _ _ u v => u.trans v.symm)
  have ze : f i ∈ E := mem_filter.mpr ⟨hz,ez⟩
  have avoid (v) (hv : v ∈ E.erase (f i)) : ¬G.Adj a v := by
    obtain ⟨d,m⟩ := mem_erase.mp hv
    exact fun av => different v _ (es m) hz av az d ((mem_filter.mp m).2.trans ez.symm)
  have half (S : Finset ℕ) (sub : S ⊆ U) (v) (mv : Marked hit U v)
      (ev : c v = c (f 0)) (conn : S.Nonempty → Joined G S ∧ v ∈ S) :
      2*(∑ x ∈ S.filter q, w x) ≤ ∑ x ∈ S, w x := by
    by_cases ne : S.Nonempty
    · obtain ⟨js,m⟩ := conn ne
      have odd : G.IsIndepSet ↑(S.filter q) := (col.mono sub).side
        (fun b => b ≠ c (f 0)) (by intro u v; cases u <;> cases v <;> cases c (f 0) <;> simp)
      exact (h.half sub js mv m (filter_subset _ _) odd
        (fun k => (mem_filter.mp k).2 ev)).le
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨split,dis⟩ := l.split_at eq hi
  have sub : beforeAt f i ∪ afterAt f n i ⊆ U := split ▸ erase_subset _ _
  have L := half _ (subset_union_left.trans sub) _ left rfl (by
    rintro ⟨u,hu⟩
    obtain ⟨k,hk,_⟩ := mem_image.mp hu
    have := mem_range.mp hk
    exact ⟨l.before_join hi (by omega),mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩)
  have R := half _ (subset_union_right.trans sub) _ right same.symm (by
    rintro ⟨u,hu⟩
    obtain ⟨k,hk,_⟩ := mem_image.mp hu
    have := mem_Ico.mp hk
    exact ⟨l.after_join (by omega),mem_image.mpr ⟨n,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩⟩)
  have odd : 2*(∑ x ∈ U.filter q, w x) ≤ (∑ x ∈ U, w x) - w (f i) := by
    have t := add_le_add L R
    rw [← mul_add,← sum_union (dis.mono (filter_subset _ _) (filter_subset _ _)),
        ← filter_union,← sum_union dis,split,filter_erase,sum_erase_eq_sub hz,
        erase_eq_of_notMem (show f i ∉ U.filter q from fun m => (mem_filter.mp m).2 ez)] at t
    exact t
  have full : (∑ x ∈ E, w x) + (∑ x ∈ U.filter q, w x) = ∑ x ∈ U, w x :=
    sum_filter_add_sum_filter_not _ _ _
  have rem := sum_erase_eq_sub (f := w) ze
  have sub' := (erase_subset (f i) E).trans es
  have ind' : G.IsIndepSet ↑(E.erase (f i)) :=
    fun _ u _ v => ind (mem_erase.mp u).2 (mem_erase.mp v).2
  exact ⟨⟨_,sub',_,es,ind',ind,avoid,by linarith⟩,
    _,hz,az,_,sub',ind',avoid,by linarith⟩

end AHC.Path
