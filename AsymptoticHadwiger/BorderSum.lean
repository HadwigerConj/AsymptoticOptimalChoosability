import AsymptoticHadwiger.InteriorWitness
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}


theorem Paired.border_live (a : b.Paired d) (v : Valid p F U d) : b.border ⊆ d.live :=
  union_subset (a.ordinary.trans subset_union_left) ((a.active.trans v.active).trans subset_union_right)

theorem Paired.label_disjoint (a : b.Paired d) (v : Valid p F U d) :
    Disjoint b.paired b.I :=
  disjoint_left.mpr fun _ u m => v.off (a.ordinary u) (v.active (a.active m))

theorem Paired.mate_inj (a : b.Paired d) : Set.InjOn b.mate ↑b.P := by
  intro i hi j hj eq
  exact (a.reverse i hi).symm.trans ((congrArg b.mate eq).trans (a.reverse j hj))

theorem Paired.sum_border (a : b.Paired d) (v : Valid p F U d) (f : ℕ → ℝ) :
    ∑ x ∈ b.border, f (b.rep x) =
      2 * (∑ i ∈ b.P, f i) + ∑ i ∈ b.I, f i := by
  have u (i) (hi : i ∈ b.P) : b.rep i = i :=
    a.fixed v (mem_union_right _ (mem_union_left _ hi))
  have w (i) (hi : i ∈ b.I) : b.rep i = i :=
    a.fixed v (mem_union_right _ (mem_union_right _ hi))
  have z (i) (hi : i ∈ b.P) : b.rep (b.mate i) = i := by
    rw [rep,if_pos (show b.mate i ∈ b.seconds from mem_image_of_mem _ hi),a.reverse _ hi]
  rw [border,sum_union (a.label_disjoint v),paired,sum_union a.endpoints,seconds,
    sum_image a.mate_inj,two_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun _ i => congrArg f (u _ i))
    (sum_congr rfl fun _ i => congrArg f (z _ i))) (sum_congr rfl fun _ i => congrArg f (w _ i))

theorem Paired.demand_border (a : b.Paired d) (v : Valid p F U d) (f : ℕ → ℝ) :
    ∑ x ∈ b.border, due p d x * f (b.rep x) =
      (2 / p.L) * (∑ i ∈ b.P, f i) + ∑ i ∈ b.I, f i := by
  have m (i) (hi : i ∈ b.paired) : due p d i = 1 / p.L :=
    if_neg (v.off (a.ordinary hi))
  have k (i) (hi : i ∈ b.I) : due p d i = 1 := if_pos (v.active (a.active hi))
  have w (i) (hi : i ∈ b.I) : b.rep i = i :=
    a.fixed v (mem_union_right _ (mem_union_right _ hi))
  have z := a.sum_border v f
  rw [border,sum_union (a.label_disjoint v),
    sum_congr rfl (show ∀ i ∈ b.I, f (b.rep i) = f i from
      fun _ hi => congrArg f (w _ hi))] at z
  rw [border,sum_union (a.label_disjoint v)]
  congr 1
  · rw [sum_congr rfl (show ∀ i ∈ b.paired, due p d i * f (b.rep i) = 1 / p.L * f (b.rep i)
        from fun _ hi => by rw [m _ hi]),← mul_sum,add_right_cancel z]
    ring
  · exact sum_congr rfl fun _ hi => by rw [k _ hi,w _ hi,one_mul]

theorem Paired.border_bound (a : b.Paired d) (h : Extremal p F U d) :
    ∑ x ∈ b.border, due p d x ≤ p.t := by
  have bnd := a.demand_border h.toValid (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at bnd
  have c : (b.P.card:ℝ) + b.I.card ≤ p.t := by
    have u := a.labels_card h
    rw [labels,card_union_of_disjoint ((a.label_disjoint h.toValid).mono_left subset_union_left)] at u
    exact_mod_cast u
  have z : 2/p.L ≤ 1 := (div_le_iff₀ (by linarith [p.hl] : 0 < p.L)).mpr (by linarith [p.hl])
  linarith only [bnd,c,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) b.P.card)]

def pins (b : Boundary) (Q : Names) := b.border.filter fun i => b.rep i ∈ Q

theorem Paired.pins_bound (a : b.Paired d) (v : Valid p F U d)
    (r : Row p (b.interior d) Q) :
    (b.pins Q).card ≤ 2 ∧ (∑ i ∈ b.pins Q, due p d i) ≤ 1 := by
  let f := fun i => if i ∈ Q then (1:ℝ) else 0
  have cnt := a.sum_border v f
  have dem := a.demand_border v f
  have z : ∑ i ∈ b.labels, f i ≤ 1 := by
    have k : (b.labels ∩ Q).card ≤ 1 := card_le_one.mpr fun _ h _ u =>
      a.label_unique r (mem_inter.mp h).2 (mem_inter.mp h).1 (mem_inter.mp u).2 (mem_inter.mp u).1
    simpa [f] using (Nat.cast_le.mpr k : ((b.labels ∩ Q).card:ℝ) ≤ (1:ℕ))
  rw [labels,sum_union ((a.label_disjoint v).mono_left subset_union_left)] at z
  have nn (S : Names) : 0 ≤ ∑ i ∈ S, f i := sum_nonneg fun _ _ => by unfold f; split <;> simp
  have coeff : 2 / p.L ≤ 1 := (div_le_iff₀ (by linarith [p.hl] : 0 < p.L)).mpr
    (by linarith [p.hl])
  have c : ((b.pins Q).card:ℝ) = ∑ i ∈ b.border, f (b.rep i) := by
    unfold pins f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  constructor
  · have u : ((b.pins Q).card:ℝ) ≤ 2 := by linarith only [cnt,z,c,nn b.I]
    exact_mod_cast u
  · have e : ∑ i ∈ b.pins Q, due p d i = ∑ i ∈ b.border, due p d i * f (b.rep i) := by
      simp [pins,sum_filter,f]
    linarith only [dem,z,e,mul_le_mul_of_nonneg_right coeff (nn b.P)]
end Boundary

end
end AHC.State
