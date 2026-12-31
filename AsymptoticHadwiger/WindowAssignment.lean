import AsymptoticHadwiger.WindowTotal

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}

/-- A simultaneous assignment of scale and time offset. -/
def Satisfies (C : u.Checks V t) (G : SimpleGraph V) (l : V → ℕ) (M : ℕ)
    (ω : ℝ) (z : V → u.Slot) :=
  (∀ x, u.allowed (u.usable G l t x) (z x)) ∧ ∀ x, ¬C.bad G l M ω x z

theorem assignment {K b : ℝ} (k : 0 < K) (p : 0 < b)
    (h : u.Spaced) (o : 0 < ω) (small : ω ≤ 1) (mix : u.Mixed M ω) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {D r : ℕ}
      (G F : SimpleGraph V) (l : V → ℕ), Levelled (u.scales D) G l t →
        Cells.Bounded F univ ((t:ℝ)^b) → (r:ℝ) ≤ K*log t →
        ∀ C : u.Checks V t, C.Nearby G F l M r →
          ∃ z, u.Satisfies C G l M ω z := by
  obtain ⟨ρ,pos,rate⟩ := u.rates o
  filter_upwards [eventually_gt_atTop (0:ℕ),u.family_overhead pos,
    window_count (Fintype.card u.Slot) pos, Local.log_budget 1 k p
      (show 0 < 4*ρ by positivity)] with t tp loss over bound
  intro V _ _ D r G F l level deg rad C near
  obtain ⟨A⟩ := u.assign h level tp
  apply Local.avoid A _ deg (by positivity) (C.local near)
    (C.total h level tp A o small mix rate loss over)
  have a := bound r (by simpa using rad) t le_rfl
  linarith only [a]

variable {u} {C : u.Checks V t} {z : V → u.Slot}

omit [DecidableEq V] in
theorem Satisfies.price (h : u.Satisfies C G l M ω z) (x : V) (s : u.Slot) :
    let q := l x + s.2.val
    let X := above G l x q
    (∑ y ∈ X, u.price s.1 l M ω q y (z y)) ≤
      (1+5*u.ε)*u.φ s.1*X.card + 4*ω*t :=
  le_of_not_gt fun m => h.2 x ⟨s,.inl m⟩

omit [DecidableEq V] in
theorem Satisfies.weight (h : u.Satisfies C G l M ω z) (x : V) (s : u.Slot) (j : Fin t)
    (w : V → ℝ) (m : w ∈ C.family x s j) :
    let q := l x + s.2.val
    let X := C.cell x s j
    (∑ y ∈ X.filter (fun y => u.atTime s.1 l q y (z y)), w y) ≤
      (1+5*u.ε)*u.φ s.1*(∑ y ∈ X, w y) + u.ξ*u.φ s.1*t/2 := by
  have b : ¬u.excessive s.1 l (l x+s.2.val) t (C.cell x s j) w z :=
    fun n => h.2 x ⟨s,.inr ⟨j,w,m,n⟩⟩
  unfold excessive contribution margin at b
  rw [not_lt] at b
  dsimp only
  rw [sum_filter]
  linarith only [b]

end
end AHC.Schedule
