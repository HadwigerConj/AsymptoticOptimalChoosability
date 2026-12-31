import AsymptoticHadwiger.DualBox
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

def prices (q : ℝ) (U : Names) : ℕ → Set ℝ
  | 0 => {0}
  | n+1 => insert 0 (Set.image2 (· + ·) (price q '' (↑U.powerset : Set Names)) (prices q U n))

theorem finite_prices (q : ℝ) (U : Names) (n : ℕ) : (prices q U n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    exact (Set.Finite.image2 (· + ·) (U.powerset.finite_toSet.image (price q)) ih).insert _

theorem cost_mem (q : ℝ) (E : Images) (sub : ∀ I ∈ E, I ⊆ U) {n : ℕ} (le : E.card ≤ n) :
    cost q E ∈ prices q U n := by
  induction n generalizing E with
  | zero =>
    have e := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    simp [e,cost,prices]
  | succ n ih =>
    cases E using Multiset.induction_on with
    | empty => simp [prices,cost]
    | cons I E =>
      rw [Multiset.card_cons] at le
      apply Set.mem_insert_of_mem
      exact ⟨_,⟨I,mem_powerset.mpr (sub I (by simp)),rfl⟩,_,ih E
        (fun _ z => sub _ (Multiset.mem_cons_of_mem z)) (by omega),
        by simp [cost]⟩

theorem cost_lower (p : Params) (E : Images) (size : ∀ I ∈ E, I.card ≤ p.R) :
    (E.card : ℝ) * p.q ^ p.R ≤ cost p.q E := by
  induction E using Multiset.induction_on with
  | empty => simp [cost]
  | cons I E ih =>
    have small := size I (by simp)
    have a : p.q ^ p.R ≤ price p.q I :=
      pow_le_pow_of_le_one p.hq p.one (by omega)
    have b := ih (fun _ z => size _ (Multiset.mem_cons_of_mem z))
    simp only [cost,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one] at b ⊢
    linarith

theorem Valid.upper (v : Valid p F U d) :
    score p U d + p.β * cost p.q d.E ≤ (3 + 2 * p.β) * U.card := by
  have a : ∑ i ∈ d.L, d.w i ≤ (d.L.card : ℝ) := by
    simpa using sum_le_sum (s := d.L) (fun i hi => v.le_one _ (mem_union_right _ hi))
  have b : (∑ i ∈ d.O, d.w i) / p.L ≤ (d.O.card : ℝ) := by
    apply (div_le_iff₀ (by linarith [p.hl] : 0 < p.L)).mpr
    have r : ∑ i ∈ d.O, d.w i ≤ (d.O.card : ℝ) := by
      simpa using sum_le_sum (s := d.O) (fun i hi => v.le_one _ (mem_union_left _ hi))
    exact r.trans (le_mul_of_one_le_right (by positivity) (by linarith [p.hl]))
  have c : (d.O.card : ℝ) + d.L.card ≤ U.card := by
    exact_mod_cast (show d.O.card + d.L.card ≤ U.card by
      rw [← card_union_of_disjoint v.disj]; exact card_le_card v.live_sub)
  have f : (d.cert.card : ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card (fun i hi => (v.cert i hi).1))
  unfold score
  linarith only [a,b,c,f,mul_nonneg p.hb.le (Nat.cast_nonneg (α := ℝ) d.live.card),
    mul_nonneg p.hb.le (Nat.cast_nonneg (α := ℝ) d.O.card),
    mul_nonneg p.hx (Nat.cast_nonneg (α := ℝ) d.marks.card),
    mul_nonneg p.ha (Nat.cast_nonneg (α := ℝ) d.A.card)]

theorem Valid.cost_mem (v : Valid p F U d) (q : 0 < p.q) {b : ℝ} (lo : b ≤ score p U d) :
    cost p.q d.E ∈ prices p.q U ⌈((3 + 2*p.β)*U.card - b)/(p.β*p.q^p.R)⌉₊ := by
  apply State.cost_mem _ _ (fun I h => (v.images I h).1)
  have pos := p.hb
  have lower := cost_lower p d.E (fun I h => (v.images I h).2.2)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [lo,v.upper,mul_le_mul_of_nonneg_left lower pos.le]

end
end AHC.State
