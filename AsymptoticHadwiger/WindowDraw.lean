import AsymptoticHadwiger.WindowLaw
import AsymptoticHadwiger.CoinDraw

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}


abbrev Assign (G : SimpleGraph V) (l : V → ℕ) (t : ℕ) :=
  Draw (fun v => u.slotMass (u.usable G l t v)) (fun v => u.allowed (u.usable G l t v))

theorem assign (h : u.Spaced) (level : Levelled (u.scales D) G l t) (tp : 0 < t) :
    Nonempty (u.Assign G l t) :=
  draw (fun _ => u.slot_nn _) (fun v => u.total_slot (u.usable_size h level tp v))
    (fun _ _ => u.slot_ok)

def atTime (l : V → ℕ) (q : ℕ) (x : V) (s : u.Slot) :=
  s.1 = i ∧ l x + s.2.val = q

omit [Fintype V] [DecidableEq V] in
theorem atTime_unique {q : ℕ} {s z : u.Slot} (a : u.atTime i l q v s)
    (b : u.atTime i l q v z) : s = z := by
  obtain ⟨j,r⟩ := s
  obtain ⟨k,p⟩ := z
  obtain ⟨rfl,h⟩ : j = i ∧ l v + r.val = q := a
  obtain ⟨rfl,m⟩ : k = j ∧ l v + p.val = q := b
  rw [show r = p from Fin.ext (by omega)]

theorem φ_le : u.φ i ≤ 1 := by
  have l : (1:ℝ) ≤ u.L := by exact_mod_cast u.length_pos
  have b : (1:ℝ) ≤ u.B i := by exact_mod_cast u.B_pos i
  exact one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le l b)
    |>.trans (by norm_num)

def contribution (l : V → ℕ) (q : ℕ) (w : V → ℝ) (x : V) (s : u.Slot) :=
  if u.atTime i l q x s then w x else 0

theorem expected_weight (h : u.Spaced) (level : Levelled (u.scales D) G l t) (tp : 0 < t)
    (A : u.Assign G l t) (q : ℕ) (w : V → ℝ) (x : V) (nx : 0 ≤ w x) :
    avg univ A.law (fun S => u.contribution i l q w x (A.pick x S)) ≤
      (1+5*u.ε)*u.φ i*w x := by
  rw [A.expected x (u.contribution i l q w x)]
  by_cases a : ∃ s, u.atTime i l q x s
  · obtain ⟨s,a⟩ := a
    rw [sum_eq_single s]
    · have cap := u.slot_cap (u.usable_size h level tp x) s
      rw [a.1] at cap
      unfold contribution
      rw [if_pos a]
      exact mul_le_mul_of_nonneg_right cap nx
    · intro z _ n
      have no : ¬ u.atTime i l q x z := fun m => n (u.atTime_unique i m a)
      simp [contribution,no]
    simp
  push Not at a
  have := u.positive
  have := u.φ_pos i
  simp only [contribution,if_neg (a _),mul_zero,sum_const_zero]
  positivity

end
end AHC.Schedule
