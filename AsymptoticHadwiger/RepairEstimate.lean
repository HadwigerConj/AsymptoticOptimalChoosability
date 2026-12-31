import AsymptoticHadwiger.Representatives
namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U T : Finset ℕ} {a : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r g e : ℝ} {F : Set ι}

private theorem count_bound {m : ℕ} {W L : ℝ} (hr : 1 < r) (he : 0 ≤ e)
    (gap : 2*e < g) (nn : 0 ≤ W) (large : g + (r-1)*W < L)
    (budget : (m : ℝ)*(L-e) ≤ L+W) : m ≤ ⌈1+1/(r-1)⌉₊ := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  by_contra! big
  have pos : 0 < r-1 := by linarith
  have high : 1 < ((m : ℝ)-1)*(r-1) := (div_lt_iff₀ pos).mp (by linarith)
  have greater : 1 < (m : ℝ) := by linarith [one_div_pos.mpr pos]
  have two : (2 : ℝ) ≤ m := by
    have mt : 1 < m := by exact_mod_cast greater
    exact_mod_cast (show 2 ≤ m from mt)
  have t := mul_lt_mul_of_pos_left (show 2*e+(r-1)*W < L by linarith)
    (show 0 < (m : ℝ)-1 by linarith)
  linarith [mul_le_mul_of_nonneg_right high.le nn,mul_le_mul_of_nonneg_right two he]

/-- For a minimal feasible set, collect a small independent set of
neighbours whose weight exceeds the deficit threshold. -/
theorem repair_estimate (h : Growth G U w hit r) (out : a ∉ U) (sub : T ⊆ U)
    (j : Joined G (insert a T)) (m : Meets hit F T)
    (minimal : ∀ Y ⊂ T, Joined G (insert a Y) → ¬Meets hit F Y)
    (he : 0 ≤ e) (gap : 2*e < g)
    (deficit : g < (∑ i ∈ T, w i) - (1+r)*alpha G w (away G a T))
    (bound : ∀ Y ⊆ T, G.IsIndepSet ↑Y → ¬ Meets hit F Y →
      (1+r)*(∑ i ∈ Y, w i) - (∑ i ∈ T, w i) < e) :
    ∃ Z ⊆ T, G.IsIndepSet ↑Z ∧ (∀ i ∈ Z, G.Adj a i) ∧
      g < ∑ i ∈ Z, w i ∧ Z.card ≤ ⌈1+1/(r-1)⌉₊ := by
  have root := rooted_of_minimal out sub j m minimal
  have gt := h.restrict sub
  obtain ⟨X,xs,Y,ys,ix,iy,av,b⟩ := (root.induction_bound gt).1
  let W := ∑ i ∈ T, w i
  let L := (1+r)*(∑ i ∈ Y, w i) - W
  have hr := h.factor
  have pos : 0 < 1+r := by linarith
  have nn : 0 ≤ W := sum_nonneg fun v hv => (gt.positive v hv).le
  have large : g+(r-1)*W < L := by
    have ax := alpha_ge (w := w) (away_sub xs av) ix
    unfold L W
    linarith [mul_le_mul_of_nonneg_left b pos.le,mul_le_mul_of_nonneg_left ax pos.le]
  let q (v) := if v ∈ Y then (1+r)*w v else 0
  have formula (S : Finset ℕ) :
      ∑ v ∈ S, q v = (1+r)*∑ v ∈ S ∩ Y, w v := by
    unfold q
    rw [← sum_filter,← mul_sum]
    congr 2
  have total : ∑ v ∈ T, q v = L+W := by
    rw [formula,inter_eq_right.mpr ys]
    unfold L
    ring
  have pay (S) (cl : ClosedPart G T S) (ne : S.Nonempty) : L-e ≤ ∑ v ∈ S, q v := by
    have lt : T \ S ⊂ T := by
      obtain ⟨v,hv⟩ := ne
      exact ⟨sdiff_subset,fun k => (mem_sdiff.mp (k (cl.1 hv))).2 hv⟩
    have miss := minimal _ lt (cl.compl.anchored j)
    have ind : G.IsIndepSet ↑((T \ S) ∩ Y) :=
      fun _ u _ v => iy (mem_inter.mp u).2 (mem_inter.mp v).2
    have k := bound _ (inter_subset_left.trans lt.1) ind (by
      intro covers
      apply miss
      intro i hi
      obtain ⟨v,hv,x⟩ := covers i hi
      exact ⟨v,(mem_inter.mp hv).1,x⟩)
    have split := sum_sdiff cl.1 (f := q)
    rw [total,formula (T \ S)] at split
    change (1+r)*(∑ i ∈ (T \ S) ∩ Y, w i) - W < e at k
    linarith
  obtain ⟨A,at',Z,zt,ia,iz,aa,az,cost,num⟩ := root.representatives gt q (L-e) pay
  rw [total] at num
  refine ⟨Z,zt,iz,az,?_,count_bound hr he gap nn large num⟩
  have aa' := alpha_ge (w := w) (away_sub at' aa) ia
  have nonneg := sum_nonneg (s := A) (f := w) fun i hi => (gt.positive i (at' hi)).le
  linarith [mul_le_mul_of_nonneg_left aa' pos.le,mul_le_mul_of_nonneg_right hr.le nonneg]

end AHC.Path
