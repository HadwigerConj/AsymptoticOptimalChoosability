import AsymptoticHadwiger.WindowDraw

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}

def margin := u.ξ*u.φ i/2

theorem margin_pos : 0 < u.margin i := by
  have := u.pos
  have := u.φ_pos i
  unfold margin
  positivity

theorem margin_le : u.margin i ≤ 1 := by
  unfold margin
  linarith only [u.small,mul_le_of_le_one_right u.pos.le (u.φ_le i)]

theorem cap_small : (1+5*u.ε)*u.φ i ≤ 4/3 := by
  have := u.positive
  apply (mul_le_of_le_one_right (by positivity : 0 ≤ 1+5*u.ε) (u.φ_le i)).trans
  unfold ε
  linarith only [u.small]

def excessive (l : V → ℕ) (q t : ℕ) (X : Finset V) (w : V → ℝ)
    (z : V → u.Slot) :=
  (1+5*u.ε)*u.φ i*(∑ x ∈ X, w x) + u.margin i*t <
    ∑ x ∈ X, u.contribution i l q w x (z x)

theorem weight_tail (h : u.Spaced) (level : Levelled (u.scales D) G l t) (tp : 0 < t)
    (A : u.Assign G l t) (q : ℕ) (w : V → ℝ)
    (m : ∀ x ∈ X, 0 ≤ w x ∧ w x ≤ 2) (sum : ∑ x ∈ X, w x ≤ 3*t) :
    prob univ A.law (fun S => u.excessive i l q t X w (fun x => A.pick x S)) ≤
      exp (-((u.margin i)^2/32)*t) := by
  have sep := A.separate (A := X) (f := u.contribution i l q w) (B := 2) (by
    intro x a y _
    unfold contribution
    split
    · exact m x a
    exact ⟨le_rfl,by norm_num⟩)
  have low : (∑ x ∈ X, avg univ A.law (fun S => u.contribution i l q w x (A.pick x S))) ≤
      (1+5*u.ε)*u.φ i*(∑ x ∈ X, w x) := by
    rw [mul_sum]
    exact sum_le_sum fun x a => u.expected_weight i h level tp A q w x (m x a).1
  have bound : (1+5*u.ε)*u.φ i*(∑ x ∈ X, w x) ≤ 4*t := by
    have := u.positive
    have := u.φ_pos i
    apply (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ (1+5*u.ε)*u.φ i)).trans
    linarith only [mul_le_mul_of_nonneg_right (u.cap_small i) (Nat.cast_nonneg (α:=ℝ) t)]
  exact sep.linear A.valid (u.margin_pos i) (u.margin_le i) (low.trans bound)
    (add_le_add low le_rfl)

def cellFails (l : V → ℕ) (q t : ℕ) (X : Finset V) (W : Finset (V → ℝ)) (z : V → u.Slot) :=
  ∃ w ∈ W, u.excessive i l q t X w z

theorem cell_tail (h : u.Spaced) (level : Levelled (u.scales D) G l t) (tp : 0 < t)
    (A : u.Assign G l t) (q : ℕ)
    (m : ∀ w ∈ W, (∀ x ∈ X, 0 ≤ w x ∧ w x ≤ 2) ∧ (∑ x ∈ X, w x) ≤ 3*t) :
    prob univ A.law (fun S => u.cellFails i l q t X W (fun x => A.pick x S)) ≤
      W.card * exp (-((u.margin i)^2/32)*t) := by
  apply (A.valid.union_bound W (fun w S =>
    u.excessive i l q t X w (fun x => A.pick x S))).trans
  apply (sum_le_sum fun w a => u.weight_tail i h level tp A q w (m w a).1 (m w a).2).trans
  rw [sum_const,nsmul_eq_mul]

end
end AHC.Schedule
