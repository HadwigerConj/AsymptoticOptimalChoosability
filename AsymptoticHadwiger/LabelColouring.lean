import AsymptoticHadwiger.PaletteStep

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {C Y : Names} {f : ℕ → ℕ} {x i : ℕ} {k M : ℝ}

structure PaletteRoom (p : Params) (U : Names) (k M : ℝ) : Prop where
  q : 0 < p.q
  choices : 0 < k
  rho : 0 ≤ p.ρ
  room : p.R < p.q * k
  total : p.R * (U.card * p.ρ) ≤ (p.q*k - p.R) * M
  step : p.R * (p.ρ + M) ≤ k * (p.q * p.θ)

theorem Cheap.bill_bound (a : Cheap p d C Y f k) (h : Extremal p F U d)
    (s : Y ⊆ d.live) (room : PaletteRoom p U k M) :
    totalBill p.q C Y f d.E ≤ M := by
  have t := a.saving.trans (h.total_risk s C Y f)
  have c : (Y.card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card (s.trans h.live_sub))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr room.room)
  linarith only [t,room.total,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c room.rho)
    (Nat.cast_nonneg (α := ℝ) p.R)]

theorem Cheap.choice (a : Cheap p d C Y f k) (h : Extremal p F U d)
    (s : Y ⊆ d.live) (room : PaletteRoom p U k M) (hx : x ∈ d.live)
    {A : Names} (sub : A ⊆ C) (big : k ≤ A.card) :
    ∃ i ∈ A, k * risk p.q x (bucket Y f i) d.E ≤ riskSum p.q C Y f d.E x ∧
      risk p.q x (bucket Y f i) d.E ≤ p.q * p.θ := by
  have pos : 0 < A.card := by exact_mod_cast (room.choices.trans_le big)
  let g (i : ℕ) := risk p.q x (bucket Y f i) d.E
  obtain ⟨i,hi,b⟩ := exists_min_image A g (card_pos.mp pos)
  have low : k * g i ≤ riskSum p.q C Y f d.E x := by
    apply (mul_le_mul_of_nonneg_right big (risk_nn p.hq _ _ _)).trans
    have small := sum_le_sum b
    rw [sum_const,nsmul_eq_mul] at small
    exact small.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => risk_nn p.hq _ _ _))
  refine ⟨i,hi,low,le_of_mul_le_mul_left (low.trans ?_) room.choices⟩
  have t := h.total_risk (singleton_subset_iff.mpr hx) C Y f
  rw [sum_singleton,card_singleton,Nat.cast_one,one_mul] at t
  exact t.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (a.bill_bound h s room))
    (Nat.cast_nonneg _)).trans room.step)

theorem Extremal.paint_labels (h : Extremal p F U d) (room : PaletteRoom p U k M)
    (enough : ∀ x ∈ d.L, k + p.t + (incident d x).card ≤ (C.card:ℝ))
    (s : Y ⊆ d.L) : ∃ f, Cheap p d C Y f k := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with e|ne
    · subst Y
      refine ⟨id,by simp,?_,?_⟩
      · intro i _
        have eq : bucket ∅ id i = ∅ := by simp [bucket]
        rw [eq]
        refine ⟨empty_subset _,by simp,by simp,by simp,?_⟩
        intro T sub big
        simp [subset_empty.mp sub] at big
      · have b : bill p.q ∅ d.E = 0 := small_bill _ _ (by simp)
        simp [totalBill,bucket,b]
    obtain ⟨x,hx,W,w,block⟩ := h.sparse Y s ne
    let Z := Y.erase x
    have z : Z ⊆ Y := erase_subset _ _
    obtain ⟨f,a⟩ := ih Z (erase_ssubset hx) (z.trans s)
    let D := (W ∪ partners d x).image f
    have count : D.card ≤ p.t + (incident d x).card :=
      card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add w.le card_image_le))
    have size : k ≤ ((C \ D).card:ℝ) := by
      have b : (C.card:ℝ) ≤ (C \ D).card + (D.card:ℝ) := by
        exact_mod_cast le_trans (card_le_card (show C ⊆ (C \ D) ∪ D by
          intro y hy
          by_cases l : y ∈ D
          · exact mem_union_right _ l
          exact mem_union_left _ (mem_sdiff.mpr ⟨hy,l⟩))) (card_union_le _ _)
      have m : (D.card:ℝ) ≤ p.t + ((incident d x).card:ℝ) := by exact_mod_cast count
      linarith only [m,b,enough x (s hx)]
    have sub := z.trans s
    obtain ⟨i,hi,low,tiny⟩ := a.choice h (sub.trans subset_union_right) room
      (mem_union_right _ (s hx)) sdiff_subset size
    obtain ⟨iC,free⟩ := mem_sdiff.mp hi
    have r := a.rows _ iC
    have b := r.pass.of_risk room.q p.one p.ht tiny
    have row := h.add_label sub (s hx) (fun _ u => block _ (z u)) free r b
    have result := a.extend room.choices.le (notMem_erase _ _) iC row low
    unfold Z at result
    rw [insert_erase hx] at result
    exact ⟨_,result⟩

theorem Cheap.labels_bound (a : Cheap p d C d.L f k) (v : Valid p F U d) :
    ∑ x ∈ d.L, d.w x ≤ (C.card:ℝ) := by
  have b := sum_le_sum (s := C) (fun i hi => v.dual _ (a.rows i hi))
  simp only [bucket,sum_filter,sum_const,nsmul_eq_mul,mul_one] at b
  rw [sum_comm] at b
  apply le_trans _ b
  exact sum_le_sum fun i hi => by simp [a.assigned i hi]

end
end AHC.State
