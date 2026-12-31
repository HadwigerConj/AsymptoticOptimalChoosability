import AsymptoticHadwiger.ActivationChoice

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

theorem interval (x : V) :
    P.level x ≤ P.date x ∧ P.date x < P.level x + u.B (P.scale x) :=
  in_slot P.level x (P.slot x)

theorem possible (x : V) : u.possible (P.scale x) G P.level t (P.date x) x :=
  ⟨(P.assigned.1 x).1,Nat.add_le_add_left (mem_filter.mp (P.assigned.1 x).2).2 _,
    (P.interval x).2.le⟩

def fits (x : V) (c : C) := (P.parts c).Padded (P.radius+2) x

theorem common (e : G.Adj x y) (le : P.date x ≤ P.date y)
    (gap : P.date y ≤ P.date x + A.M) (h : P.fits y c) : P.key x c = P.key y c := by
  obtain ⟨a,b⟩ := P.interval x
  obtain ⟨d,f⟩ := P.interval y
  have := A.wide
  have := u.B_max (P.scale x)
  have := u.B_max (P.scale y)
  have k : (nearby G P.level A.width).Adj x y := ⟨e,by omega,by omega⟩
  have m : x ∈ (P.parts c).part y := h (mem_ball.mpr ((Local.edge k.symm).mono (by omega)))
  exact Prod.ext rfl ((P.parts c).same y x m).symm

variable {s : C × Finset V → ℕ} {z : C × Finset V → u.Move}

def lit (s : C × Finset V → ℕ) (z : C × Finset V → u.Move) (x : V) (c : C) :=
  P.fits x c ∧ u.fires (P.scale x) (s (P.key x c)) (z (P.key x c))

theorem same_scale (e : G.Adj x y) (eq : P.date x = P.date y)
    (h : P.lit s z x c) (k : P.lit s z y c) : P.scale x = P.scale y := by
  have a := h.2.2
  rw [P.common e eq.le (by omega) k.1] at a
  exact Option.some.inj (a.symm.trans k.2.2)

theorem reset (h : P.lit s z y c) :
    u.advance (s (P.key y c)) (z (P.key y c)) = u.B (P.scale y) := by
  rw [h.2.1,h.2.2,advance]

theorem value (e : G.Adj x y) (le : P.date x < P.date y)
    (gap : P.date y ≤ P.date x + A.M) (h : P.lit s z y c) :
    u.factor (P.scale x) (P.date y-P.date x-1)
        (u.advance (s (P.key x c)) (z (P.key x c))) =
      u.price (P.scale x) P.level A.M A.ω (P.date x) y (P.slot y) := by
  rw [P.common e le.le gap h.1,P.reset h]
  change _ = u.charge _ A.M A.ω (P.scale y) (P.date y-P.date x)
  rw [charge,if_pos (by omega : P.date y-P.date x ≤ A.M)]
  rfl

end
end AHC.Schedule.Timing.Input
