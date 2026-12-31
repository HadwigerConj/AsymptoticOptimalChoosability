import AsymptoticHadwiger.GraphPath

namespace AHC.Path.Network
open Finset
variable {ι : Type} (D : Network ι)

/-- An attachment from Lemma 9. The witnessing label may depend on the attachment. -/
structure Attachment (C O : Finset ℕ) : Prop where
  inside : C ⊆ D.U
  away : Disjoint C (Ico 0 (D.n+1))
  joined : Joined D.G (insert 0 C)
  label : ∃ j, D.hit j 0 ∧ (∀ i ∈ Ico 1 (D.n+1), ¬D.hit j i) ∧ ∀ i ∈ C, ¬D.hit j i
  sub : O ⊆ C
  ind : D.G.IsIndepSet ↑O
  anti : ∀ i ∈ O, ∀ x ∈ Ico 1 (D.n+1), ¬D.G.Adj i x

noncomputable def value (C O : Finset ℕ) := (∑ i ∈ O, D.w i) - D.k * ∑ i ∈ C \ O, D.w i

def Available (M : ℝ) : Prop := ∃ C O, D.Attachment C O ∧ D.value C O = M

theorem attach_prefix {C O : Finset ℕ} (a : D.Attachment C O) (b : ℕ) (h : b ≤ D.n) :
    Joined D.G (C ∪ Ico 0 (b+1)) := by
  induction b with
  | zero => simpa using a.joined
  | succ b ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : 0 ≤ b+1), union_insert]
    exact .add (ih (by omega)) (mem_union_right _ (mem_Ico.mpr ⟨Nat.zero_le b, by omega⟩))
      ((D.path b (by omega) (b+1) h).mpr (Or.inl rfl))

theorem attachment_test {C O : Finset ℕ} (a : D.Attachment C O) :
    D.r * ((∑ i ∈ O, D.w i) + D.f) < (∑ i ∈ C \ O, D.w i) + D.w 0 + D.s := by
  have oi : od 1 D.n ⊆ Ico 1 (D.n+1) :=
    (filter_subset _ _).trans (Ico_subset_Ico le_rfl (by omega))
  have short : Ico 0 D.n ⊆ Ico 0 (D.n+1) := Ico_subset_Ico le_rfl (by omega)
  have sub : od 1 D.n ⊆ Ico 0 D.n :=
    (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
  have indep : D.G.IsIndepSet ↑(O ∪ od 1 D.n) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with xO | xp <;> rcases mem_union.mp hy with yO | yp
    · exact a.ind xO yO ne
    · exact a.anti x xO y (oi yp)
    · exact fun edge => a.anti y yO x (oi xp) edge.symm
    · exact D.od_ind xp yp ne
  obtain ⟨j,hj,miss,mc⟩ := a.label
  have conn : Joined D.G (C ∪ Ico 0 D.n) := by
    have t := D.attach_prefix a (D.n-1) (by omega)
    rwa [Nat.sub_add_cancel D.len] at t
  have z := D.growth _ (union_subset a.inside (short.trans D.contains)) conn j
    ⟨0,mem_union_right _ (mem_Ico.mpr ⟨le_rfl,D.len⟩),hj⟩ _
    (union_subset_union a.sub sub) indep
    (fun i hi => (mem_union.mp hi).elim (fun u => mc i (a.sub u)) fun u => miss i (oi u))
  rw [sum_union (a.away.mono a.sub (sub.trans short)), sum_union (a.away.mono_right short),
    D.totals.1, ← sum_sdiff a.sub (f := D.w)] at z
  unfold f at z ⊢
  linarith

theorem internal_nn : 0 ≤ D.s := by
  apply sum_nonneg
  intro i hi
  exact D.positive i (D.contains (mem_Ico.mpr ⟨Nat.zero_le i, by
    have := mem_Ico.mp (mem_filter.mp hi).1; omega⟩)) |>.le

/-- Lemma 9, equations aux-one and aux-two. -/
theorem auxiliary {M : ℝ} (a : D.Available M) :
    let ω := D.k*(D.w 0+D.s)-M-D.f
    0 < ω ∧ M+ω+D.gamma*(D.w 0+D.s) < D.w D.n ∧ 0 < D.H ∧
      (1+D.r)*(M+ω)+(D.r*D.gamma-D.k)*D.w 0+(1+D.r)*D.gamma*D.s < D.H := by
  obtain ⟨C,O,h,rfl⟩ := a
  intro ω
  have hr : 1 < D.r := D.factor
  have rp : 0 < D.r := by linarith
  have kr : D.r*D.k = 1 := by unfold k; field_simp
  have hw : 0 < ω := by
    apply lt_of_mul_lt_mul_left _ rp.le
    unfold ω value
    linarith only [D.attachment_test h,
      congrArg (fun x : ℝ => x*(D.w 0+D.s)) kr,
      congrArg (fun x : ℝ => x*(∑ i ∈ C \ O, D.w i)) kr]
  obtain ⟨one,two⟩ := D.tests
  have nn := D.internal_nn
  have yn := D.toHyp.positive D.n le_rfl
  have yp : 0 < D.s+D.w D.n := by linarith
  have fp : D.f < D.s+D.w D.n := by
    by_contra! no
    nlinarith
  refine ⟨hw, ?_, ?_, ?_⟩
  · unfold ω gamma; linarith
  · unfold H; nlinarith
  · unfold H gamma ω
    linarith only [mul_lt_mul_of_pos_left one rp]

/-- Lemma 9, incompatibility of the two available values. -/
theorem incompatible (hr : D.r ≤ 1.01) (B : D.w 0 = 1)
    {M c A P : ℝ} (cm : c ≤ M) (ha : D.r-c+D.H < A) (hp : D.r*M < P) :
    ¬ (D.Available M ∧ D.Available (A+P-D.k*c)) := by
  rintro ⟨a,b⟩
  have r := D.factor
  have kp : 0 < D.k := by unfold k; exact one_div_pos.mpr (by linarith)
  have kl : D.k < 1 := (div_lt_one (by linarith : 0 < D.r)).mpr r
  have gl : 0 < D.gamma := by unfold gamma; linarith
  have gu : D.gamma ≤ 1 := by
    have e : D.r * D.k = 1 := by
      have : 0 < D.r := by linarith
      unfold k; field_simp
    unfold gamma; nlinarith
  have bound (X : ℝ) (h : D.Available X) : 2*X < D.H+1 := by
    obtain ⟨hw,_,hh,hx⟩ := D.auxiliary h
    have pos : 0 < 1+D.r := by linarith
    have nn := mul_nonneg (mul_pos pos gl).le D.internal_nn
    have rg := mul_pos (show 0 < D.r by linarith) gl
    rw [B] at hx hw
    by_cases x : 0 ≤ X
    · linarith only [hx,nn,rg,mul_pos pos hw,kl,mul_le_mul_of_nonneg_right r.le x]
    · linarith
  have h1 := mul_le_mul_of_nonneg_left (bound M a).le (sub_nonneg.mpr gu)
  have h2 := bound _ b
  have hh := (D.auxiliary a).2.2.1
  have l : (1-D.gamma)*M + (A+P-D.k*c) > D.r+D.H := by
    unfold gamma
    linarith only [hp,ha,cm,mul_le_mul_of_nonneg_left cm kp.le]
  linarith only [h1,h2,l,r,gl,mul_pos gl hh]

end AHC.Path.Network
