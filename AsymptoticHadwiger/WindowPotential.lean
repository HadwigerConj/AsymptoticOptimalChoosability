import AsymptoticHadwiger.WindowWeights

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}

theorem stationary_range : 0 ≤ u.stationary i ∧ u.stationary i ≤ 1 := by
  have := u.scale_pos i
  have := u.mean_pos
  unfold stationary
  exact ⟨by positivity,div_le_one_of_le₀ (by linarith only [u.scale_le i,u.mean_pos])
    (by positivity)⟩

def price (l : V → ℕ) (M : ℕ) (ω : ℝ) (q : ℕ) (x : V) (s : u.Slot) :=
  u.charge i M ω s.1 (l x + s.2.val - q)

omit [Fintype V] [DecidableEq V] in
theorem price_range (o : 0 < ω) (small : ω ≤ 1) (q : ℕ) (x : V) (s : u.Slot) :
    0 ≤ u.price i l M ω q x s ∧ u.price i l M ω q x s ≤ 2 := by
  unfold price charge
  split
  · exact ⟨(u.factor_range i _ _).1,(u.factor_range i _ _).2.trans (by norm_num)⟩
  exact ⟨add_nonneg (u.stationary_range i).1 o.le,
    by linarith only [(u.stationary_range i).2,small]⟩

theorem expected_price (h : u.Spaced) (level : Levelled (u.scales D) G l t) (tp : 0 < t)
    (A : u.Assign G l t) (o : 0 < ω) (mix : u.Mixed M ω) {q : ℕ} {x : V}
    (a : q+2 ≤ l x) :
    avg univ A.law (fun S => u.price i l M ω q x (A.pick x S)) ≤
      (1+5*u.ε)*u.φ i + 2*ω := by
  rw [A.expected x (u.price i l M ω q x)]
  have z := u.usable_size h level tp x
  apply le_trans _ (u.expected_charge i o.le mix (l x - q - 1) _
    (u.slot_nn _) (u.total_slot z) (u.slot_cap z))
  apply le_of_eq
  refine sum_congr rfl fun s _ => ?_
  unfold price
  rw [show l x + s.2.val - q = l x - q - 1 + 1 + s.2.val by omega]

def costly (l : V → ℕ) (M : ℕ) (ω : ℝ) (q t : ℕ) (X : Finset V) (z : V → u.Slot) :=
  (1+5*u.ε)*u.φ i*X.card + 4*ω*t < ∑ x ∈ X, u.price i l M ω q x (z x)

theorem price_tail (h : u.Spaced) (level : Levelled (u.scales D) G l t)
    (tp : 0 < t) (A : u.Assign G l t) (o : 0 < ω) (small : ω ≤ 1)
    (mix : u.Mixed M ω) {q : ℕ} (a : ∀ x ∈ X, q+2 ≤ l x)
    (size : (X.card:ℝ) ≤ (1+u.ξ)*t) :
    prob univ A.law (fun S => u.costly i l M ω q t X (fun x => A.pick x S)) ≤
      exp (-(ω^2/32)*t) := by
  have sep := A.separate (A := X) (f := u.price i l M ω q)
    (fun x _ s _ => u.price_range i o small q x s)
  have count : (X.card:ℝ) ≤ 3/2*t := size.trans
    (mul_le_mul_of_nonneg_right (by linarith only [u.small]) (Nat.cast_nonneg t))
  apply sep.linear A.valid o small
  · apply (sum_le_sum fun x _ => show
      avg univ A.law (fun S => u.price i l M ω q x (A.pick x S)) ≤ 2 from
      (A.valid.mono (g := fun _ => 2) (fun S _ =>
        (u.price_range i o small q x _).2)).trans (avg_const _ _ _).le).trans
    rw [sum_const,nsmul_eq_mul]
    linarith only [count,Nat.cast_nonneg (α:=ℝ) t]
  · have z := sum_le_sum fun x (m : x ∈ X) => u.expected_price i h level tp A o mix (a x m)
    rw [sum_const,nsmul_eq_mul] at z
    linarith only [z,mul_le_mul_of_nonneg_left count o.le]

end
end AHC.Schedule
