import AsymptoticHadwiger.Auxiliary

namespace AHC.Path.Network
open Finset
variable {ι : Type} (D : Network ι)

/-- The two remaining growth tests on the path, based at the left end. -/
theorem left_tests :
    D.r*(D.w D.n+D.s) < D.w 0+D.f ∧ D.r*D.f < D.s+D.w 0 := by
  have n := D.len
  obtain ⟨j,hj,pr⟩ := D.left
  have e : (∑ i ∈ ev 1 (D.n+1), D.w i) = D.s+D.w D.n := by
    unfold s ev
    rw [sum_filter, sum_Ico_succ_top D.len, sum_filter]
    simp [even_length D.toHyp]
  have si : ev 1 (D.n+1) ⊆ Ico 0 (D.n+1) :=
    (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
  have i : D.G.IsIndepSet ↑(ev 1 (D.n+1)) := by
    apply D.independent si
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have one := D.growth _ D.contains (D.join_interval 0 D.n le_rfl (by omega)) j
    ⟨0,by simp,hj⟩ _ si i (by
      intro x hx hh
      have t := mem_Ico.mp (mem_filter.mp hx).1
      have := pr x (si hx) hh
      omega)
  have conn : Joined D.G (Ico 0 D.n) := by
    have t := D.join_interval 0 (D.n-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel n] at t
  have two := D.growth _ (D.inU (by omega)) conn j
    ⟨0,mem_Ico.mpr ⟨le_rfl,n⟩,hj⟩ _ (show od 1 D.n ⊆ Ico 0 D.n from
      (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)) D.od_ind
    (by
      intro x hx hh
      have t := mem_Ico.mp (mem_filter.mp hx).1
      have := pr x (mem_Ico.mpr ⟨by omega,by omega⟩) hh
      omega)
  rw [e,D.totals.2.2] at one
  rw [D.totals.1] at two
  change (1+D.r)*D.f < _ at two
  constructor <;> linarith

noncomputable def total := ∑ i ∈ Ico 0 (D.n+1), D.w i

/-- Lemma 8, display path-weights and the bound on the total weight. -/
theorem path_weights :
    let A := D.w 0
    let B := D.w D.n
    let c := D.f-D.r*D.s
    let M := D.f-D.k*D.s
    max (D.r*B-A) (D.r*A-B) < c ∧ c ≤ M ∧ M < D.k*min A B ∧
      D.r^2/(1+D.r)*B + (D.r-1)*D.s < A ∧ (1+D.r)*max A B < D.total := by
  intro A B c M
  obtain ⟨one,two⟩ := D.tests
  obtain ⟨three,four⟩ := D.left_tests
  have hr := D.factor
  have rp : 0 < D.r := by linarith
  have kl : D.k < 1 := (div_lt_one rp).mpr hr
  have kt : D.k*D.r = 1 := by unfold k; field_simp
  have kp : 0 < D.k := by unfold k; positivity
  have sn := D.internal_nn
  have f : D.r*D.f < D.s+min A B := by
    unfold A B; rw [min_def]; split <;> assumption
  have high : M < D.k*min A B := by
    unfold M
    linarith only [mul_lt_mul_of_pos_left f kp,congrArg (fun x : ℝ => x*D.f) kt]
  refine ⟨max_lt (by unfold c A B; linarith) (by unfold c A B; linarith), ?_,high,?_,?_⟩
  · unfold c M; nlinarith
  · rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]
    unfold A B
    linarith only [mul_lt_mul_of_pos_left three rp,four]
  · unfold total A B
    rw [D.totals.2.2, max_def]
    split <;> nlinarith

/-- Omitting one vertex splits the path into two segments. Swap parity on
the second segment so the ends are assigned to opposite classes. -/
theorem vertex_weight (x : ℕ) (hx : x ≤ D.n) :
    (D.r-1)*D.total/(1+D.r) < D.w x := by
  let T := Ico 0 (D.n+1)
  let P (i : ℕ) := if i < x then i%2 = 0 else i%2 ≠ 0
  classical
  let S := T.erase x
  let Y := S.filter P
  let Z := S.filter fun i => ¬P i
  have sub : S ⊆ T := erase_subset _ _
  have same (i : ℕ) (h1 : i ∈ S) (h2 : i+1 ∈ S) : P i ↔ ¬ P (i+1) := by
    have a := (mem_erase.mp h1).1
    have b := (mem_erase.mp h2).1
    unfold P; split_ifs <;> omega
  have ys : Y ⊆ T := (filter_subset _ _).trans sub
  have zs : Z ⊆ T := (filter_subset _ _).trans sub
  have yi : D.G.IsIndepSet ↑Y := by
    apply D.independent ys
    intro i hi hn
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_filter.mp hn
    exact (same i u a).mp v b
  have zi : D.G.IsIndepSet ↑Z := by
    apply D.independent zs
    intro i hi hn
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_filter.mp hn
    exact v ((same i u a).mpr b)
  have conn := D.join_interval 0 D.n le_rfl (Nat.zero_le _)
  obtain ⟨j,hj,pr⟩ := D.right
  obtain ⟨k,hk,pl⟩ := D.left
  have a := D.growth _ D.contains conn j ⟨D.n,by simp,hj⟩ Y ys yi (by
    intro i hi h
    have e := pr i (ys hi) h
    subst i
    have := (mem_filter.mp hi).2
    simp [P,even_length D.toHyp,not_lt.mpr hx] at this)
  have b := D.growth _ D.contains conn k ⟨0,by simp,hk⟩ Z zs zi (by
    intro i hi h
    have e := pl i (zs hi) h
    subst i
    obtain ⟨u,v⟩ := mem_filter.mp hi
    have z := (mem_erase.mp u).1
    exact v (by simp [P,show 0 < x by omega]))
  have c := add_lt_add a b
  have eq : (∑ i ∈ Y, D.w i) + (∑ i ∈ Z, D.w i) = D.total - D.w x := by
    rw [show (∑ i ∈ Y, D.w i) + (∑ i ∈ Z, D.w i) = ∑ i ∈ S, D.w i from
      sum_filter_add_sum_filter_not S P D.w]
    exact sum_erase_eq_sub (show x ∈ T from mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [← mul_add,eq] at c
  rw [div_lt_iff₀ (by linarith [D.factor])]
  unfold total at *
  linarith only [c]

theorem length_bound : (D.n : ℝ)+1 < (1+D.r)/(D.r-1) := by
  have pos : 0 < D.total := by
    apply sum_pos
    · intro i hi; exact D.positive i (D.contains hi)
    · exact ⟨0,by simp⟩
  have t := sum_lt_sum_of_nonempty (s := Ico 0 (D.n+1)) (f := fun _ => (D.r-1)*D.total/(1+D.r))
    (g := D.w) (by simp) (fun i hi => D.vertex_weight i (Nat.lt_succ_iff.mp (mem_Ico.mp hi).2))
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.sub_zero, Nat.cast_add, Nat.cast_one,
    ← mul_div_assoc, div_lt_iff₀ (by linarith [D.factor])] at t
  rw [lt_div_iff₀ (by linarith [D.factor])]
  apply lt_of_mul_lt_mul_right _ pos.le
  unfold total at *
  linarith only [t]

end AHC.Path.Network
