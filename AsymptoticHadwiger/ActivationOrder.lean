import AsymptoticHadwiger.ActivationHistory

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {s : C × Finset V → ℕ} {z : C × Finset V → u.Move}
  {f g : V → C}

def groupAt (i : Fin u.L) (p : ℕ) := univ.filter fun x => P.date x = p ∧ P.scale x = i

omit [DecidableEq C] in
theorem in_group {i : Fin u.L} : x ∈ P.groupAt i p ↔ P.date x = p ∧ P.scale x = i := by
  simp [groupAt]

def Initial (i : Fin u.L) (p : ℕ) (R : V → Finset C) :=
  ∀ x ∈ P.groupAt i p, R x ⊆ lists x ∧ (∀ c ∈ R x, P.fits x c) ∧
    ((L+600*u.ξ)*t-(P.high x).card)*u.φ i ≤ ((R x).card:ℝ)

def Rounds :=
  ∀ i p R, P.Initial i p R → ∃ g : V → C, (∀ x ∈ P.groupAt i p, g x ∈ R x) ∧
    ∀ x ∈ P.groupAt i p, ∀ y ∈ P.groupAt i p, G.Adj x y → g x ≠ g y

omit [DecidableEq C] in
include P in
theorem first (lo : 1 ≤ L) (hi : L ≤ 11/5) : ∃ f : V → C, ∀ x, f x ∈ lists x := by
  have a (x : V) : (lists x).Nonempty := by
    rw [← card_pos,P.size]
    exact P.big.trans (u.list_bounds lo hi t).1
  choose f h using fun x => (show ∃ c, c ∈ lists x from a x)
  exact ⟨f,h⟩

theorem begin_history (lo : 1 ≤ L) (hi : L ≤ 11/5) :
    ∃ p s f, P.History p s f := by
  obtain ⟨f,_⟩ := P.first lo hi
  let p := univ.sup P.date + A.M + 1
  have a (x : V) : P.date x + A.M < p :=
    Nat.lt_succ_of_le (Nat.add_le_add_right (le_sup (f := P.date) (mem_univ x)) _)
  exact ⟨p,fun _ => 0,f,fun _ => Nat.zero_le _,fun x b => by have := a x; omega,
    fun x b => by have := a x; omega,fun x _ b => by have := a x; omega,
    fun x b => by have := a x; omega,fun x b => by have := a x; omega⟩

variable [Fintype C]

theorem advance_history (lo : 1 ≤ L) (hi : L ≤ 11/5)
    (b : 0 < B) (cheap : Affordable A t B) (big : 1 ≤ u.ε*t)
    (rounds : P.Rounds) (r : P.History (p+1) s f) : ∃ s g, P.History p s g := by
  obtain ⟨z,h⟩ := P.stable_move lo hi b cheap p s f
  let R := P.available p s f z
  have init (i : Fin u.L) : P.Initial i p R := by
    intro x m
    obtain ⟨d,a⟩ := P.in_group.mp m
    subst i
    exact ⟨P.available_sub _ _ _ _ _,fun _ e => (mem_filter.mp e).2.1,
      P.available_size lo hi big d (r.before x d.le (by omega)) h⟩
  choose g use diff using fun i => rounds i p R (init i)
  let k (x : V) := if P.date x = p then g (P.scale x) x else f x
  refine ⟨_,k,r.extend h ?_ ?_ ?_⟩
  · intro x d
    exact if_neg d.ne'
  · intro x d
    unfold k
    rw [if_pos d]
    exact use _ x (P.in_group.mpr ⟨d,rfl⟩)
  intro x y d e a w
  unfold k
  rw [if_pos d,if_pos e,a]
  exact diff _ x (P.in_group.mpr ⟨d,a⟩) y (P.in_group.mpr ⟨e,rfl⟩) w

/-- Activation and extension in decreasing time order. The remaining
colouring problems have a single time and scale. -/
theorem colour (lo : 1 ≤ L) (hi : L ≤ 11/5) (b : 0 < B)
    (cheap : Affordable A t B) (big : 1 ≤ u.ε*t) (rounds : P.Rounds) :
    ∃ f : V → C, (∀ x, f x ∈ lists x) ∧ ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y := by
  obtain ⟨p,s,f,r⟩ := P.begin_history lo hi
  induction p generalizing s f with
  | zero =>
    exact ⟨f,fun x => r.member x (Nat.zero_le _),
      fun x y => r.different x y (Nat.zero_le _) (Nat.zero_le _)⟩
  | succ p ih =>
    obtain ⟨s',g,h⟩ := P.advance_history lo hi b cheap big rounds r
    exact ih s' g h

end
end AHC.Schedule.Timing.Input
