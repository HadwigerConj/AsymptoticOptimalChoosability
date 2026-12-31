import AsymptoticHadwiger.Score
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {p : Params} {F : SimpleGraph ℕ} {U T Y : Names} {d : Data} {a : ℕ}

def rounded (p : Params) (d : Data) (v : ℕ) : ℝ :=
  if v ∈ d.O then (⌊d.w v * p.u⌋ : ℝ) / p.u else d.w v

theorem round_sum (p : Params) (d : Data) (W : Names) :
    (∑ v ∈ W, rounded p d v) ≤ ∑ v ∈ W, d.w v ∧
    (∑ v ∈ W, d.w v) ≤ (∑ v ∈ W, rounded p d v) + (1 / p.u) * W.card := by
  constructor
  · apply sum_le_sum
    intro v _
    unfold rounded
    split
    · exact (div_le_iff₀ p.hu).mpr (Int.floor_le _)
    · exact le_rfl
  calc
    _ ≤ ∑ v ∈ W, (rounded p d v + 1 / p.u) := by
      apply sum_le_sum
      intro v _
      unfold rounded
      split
      · rw [← add_div]
        exact (le_div_iff₀ p.hu).mpr (Int.lt_floor_add_one _).le
      · exact le_add_of_nonneg_right (div_nonneg zero_le_one p.hu.le)
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (W.card : ℝ)]

def Room (p : Params) : Prop :=
  p.θ ≤ 1/10 ∧ p.τ ≤ p.β/10 ∧ 1/p.u ≤ p.β/10

theorem Room.margin (r : Room p) :
    p.β + 1/p.u < (p.β * (1-p.θ) - p.τ) * p.L := by
  obtain ⟨small,penalty,grid⟩ := r
  have large : 0 < p.β * (1-p.θ) - p.τ := by
    linarith [p.hb,mul_le_mul_of_nonneg_left small p.hb.le]
  linarith [p.hb,mul_le_mul_of_nonneg_left small p.hb.le,
    mul_le_mul_of_nonneg_left p.hl large.le]

theorem Move.strict (m : Move p d T Y a) (h : Extremal p F U d) (r : Room p) :
    p.L * (∑ x ∈ Y, rounded p d x) + p.β * T.card < ∑ x ∈ T, rounded p d x := by
  have positive : 0 < p.L := by linarith [p.hl]
  have ct : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr (m.ne.mono m.inside)
  have raw := (le_div_iff₀ positive).mp (m.estimate h)
  have upper := mul_le_mul_of_nonneg_left (round_sum p d Y).1 positive.le
  linarith only [raw,upper,(round_sum p d T).2,mul_lt_mul_of_pos_right r.margin ct]

/-- Lemma 5, including both choices of the active label. -/
theorem full_growth (h : Extremal p F U d) (r : Room p) (sub : T ⊆ d.O)
    (j : Joined d.G T) (ne : Y.Nonempty) (inside : Y ⊆ T)
    (test : ((∀ i ∈ d.A, ∃ x ∈ T, d.G.Adj x i) ∧ Row p d Y) ∨
      ∃ i ∈ d.A, (∃ x ∈ T, d.G.Adj x i) ∧ Row p d (insert i Y)) :
    p.L * (∑ x ∈ Y, rounded p d x) + p.β * T.card < ∑ x ∈ T, rounded p d x := by
  rcases test with ⟨touch,row⟩|⟨i,hi,⟨x,hx,e⟩,row⟩
  · obtain ⟨a,ha⟩ := ne
    apply Move.strict (a := a) _ h r
    refine ⟨sub,inside,⟨a,ha⟩,Or.inl ha,?_,?_,?_⟩
    · rwa [insert_eq_of_mem ha]
    · rwa [insert_eq_of_mem (inside ha)]
    · intro i hi _
      obtain ⟨x,hx,e⟩ := touch _ hi
      exact ⟨x,mem_insert_of_mem hx,e⟩
  · apply Move.strict (a := i) _ h r
    refine ⟨sub,inside,ne,Or.inr hi,row,j.add hx e,?_⟩
    intro k hk n
    exact ⟨i,mem_insert_self _ _,h.actual _ (h.active hi) _ (h.active hk) (h.clique _ hi _ hk n)⟩

end
end AHC.State
