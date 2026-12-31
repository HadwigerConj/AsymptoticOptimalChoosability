import AsymptoticHadwiger.FoldValid
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {p : Params} {F : SimpleGraph ℕ} {U T Y Q : Names} {d : Data} {a x y : ℕ}
local notation "D" => foldState d T Y a
local notation "P" => insert a Y
local notation "S" => insert a T

theorem Move.labels (m : Move p d T Y a) (h : Valid p F U d) :
    ∑ x ∈ (D).L, (D).w x = (∑ x ∈ d.L, d.w x) + ∑ x ∈ Y, d.w x := by
  have sep : Disjoint d.L Y :=
    disjoint_left.mpr fun _ l y => h.off (m.sub (m.inside y)) l
  have out (v) (hv : v ∈ insert a d.L) (ne : v ≠ a) : v ∉ P :=
    fun hp => disjoint_left.mp sep ((mem_insert.mp hv).resolve_left ne)
      ((mem_insert.mp hp).resolve_left ne)
  have eq : expandRow (insert a d.L) P a = d.L ∪ Y := by
    ext v
    by_cases z : v = a
    · subst v
      have ha := m.root.elim (fun y => mem_union_right d.L y)
        (fun ac => mem_union_left Y (h.active ac))
      simp only [expandRow,if_pos (mem_insert_self _ _)]
      exact iff_of_true (mem_union_right _ (mem_insert_self a Y)) ha
    · simp [expandRow,z]
  exact (sum_fold d.w out).trans (by rw [eq,sum_union sep])

theorem Move.ordinary (m : Move p d T Y a) (h : Valid p F U d) :
    ∑ x ∈ (D).O, (D).w x = (∑ x ∈ d.O, d.w x) - ∑ x ∈ T, d.w x := by
  rw [← sum_sdiff_eq_sub m.sub]
  apply sum_congr rfl
  intro i hi
  have n : i ≠ a := fun e => disjoint_left.mp (m.disjoint h) hi (mem_insert.mpr (Or.inl e))
  exact if_neg n

theorem Move.cost (m : Move p d T Y a) :
    State.cost p.q (D).E ≤ State.cost p.q d.E + p.θ * T.card := by
  have b := m.row.pass.bound p.ht (Subset.rfl) ⟨a,mem_insert_self _ _⟩
  have c : ((P).card : ℝ) ≤ T.card + (1 : ℝ) := by
    exact_mod_cast (card_insert_le a Y).trans (Nat.add_le_add_right (card_le_card m.inside) 1)
  apply (cost_delta p.hq (mem_insert_self a Y) d.E).trans
  exact add_le_add le_rfl (b.trans (mul_le_mul_of_nonneg_left (by linarith) p.ht))

theorem Move.estimate (m : Move p d T Y a) (h : Extremal p F U d) :
    (∑ x ∈ Y, d.w x) + (p.β * (1-p.θ) - p.τ) * T.card ≤
      (∑ x ∈ T, d.w x) / p.L := by
  have score_le := h.maximum D (m.valid h)
  unfold score at score_le
  rw [m.labels h.toValid,m.ordinary h.toValid,sub_div] at score_le
  have live_le : ((D).live.card : ℝ) ≤ d.live.card := Nat.cast_le.mpr (card_le_card m.live)
  have ordinary_eq : ((D).O.card : ℝ) + T.card = d.O.card := by
    exact_mod_cast card_sdiff_add_card_eq_card m.sub
  have marks_le : ((D).marks.card : ℝ) ≤ d.marks.card :=
    Nat.cast_le.mpr (card_image_le.trans (card_filter_le _ _))
  have act_le : ((D).A.card : ℝ) ≤ d.A.card + (1 : ℝ) := by
    exact_mod_cast card_insert_le a d.A
  have nonempty : (1:ℝ) ≤ T.card := by
    exact_mod_cast card_pos.mpr (m.ne.mono m.inside)
  have cert_eq : (D).cert = d.cert := rfl
  rw [cert_eq] at score_le
  linarith only [score_le,mul_le_mul_of_nonneg_left live_le p.hb.le,
    congrArg (fun x : ℝ => p.β*x) ordinary_eq,
    mul_le_mul_of_nonneg_left m.cost p.hb.le,
    mul_le_mul_of_nonneg_left marks_le p.hx,
    mul_le_mul_of_nonneg_left act_le p.ha,
    mul_le_mul_of_nonneg_left nonempty p.ha]

end
end AHC.State
