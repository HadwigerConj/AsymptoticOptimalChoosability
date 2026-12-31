import AsymptoticHadwiger.RoundOffers

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local Cells
open Cells.Prepared
set_option synthInstance.maxSize 512
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {R : V → Finset C} {U W : Finset V} {i : Fin u.L}
variable {j : Fin t} {ψ : ℝ} {k : C × Finset V}

abbrev Action (V C : Type) (t : ℕ) := C × Finset V → Ticket (Tiling.Bits V) t

def left (R : V → Finset C) (z : Action V C t) (x : V) :=
  Coin.rest (R x) (P.key x) z

def Solves (G : SimpleGraph V) (U : Finset V) (R : V → Finset C) :=
  ∃ f : V → C, (∀ x ∈ U, f x ∈ R x) ∧ ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y

variable [Fintype C] (Q : P.Offers i q U R) (z : Action V C t)

def chosen (k : C × Finset V) := Prepared.winners Q k (z k)
def live := U \ univ.biUnion (P.chosen Q z)

variable {P} (h : P.Ready i q U R ψ)

namespace Ready

include h

theorem choose (x : V) (m : x ∈ U) (no : x ∉ P.live Q z) :
    ∃ c ∈ R x, x ∈ P.chosen Q z (P.key x c) := by
  have b : x ∈ univ.biUnion (P.chosen Q z) := Classical.byContradiction fun l =>
    no (Finset.mem_sdiff.mpr ⟨m,l⟩)
  obtain ⟨k,_,s⟩ := mem_biUnion.mp b
  obtain ⟨_,a,e⟩ := P.eligible_key ((h.valid Q k (z k)).1 s)
  exact ⟨_,a,by rw [e]; exact s⟩

omit [Fintype C] in
theorem new_diff (m : x ∈ U) (e : G.Adj x y)
    (b : x ∈ P.chosen Q z (P.key x c)) (n : y ∈ U) (a : c ∈ R y) :
    y ∉ P.chosen Q z (P.key y c) ∧ c ∉ P.left R z y := by
  obtain ⟨d,_⟩ := P.in_group.mp (h.live m)
  obtain ⟨f,_⟩ := P.in_group.mp (h.live n)
  have eq := P.common e (d.trans f.symm).le (by omega) (h.fits y (h.live n) c a)
  rw [eq] at b
  refine ⟨fun l => (h.valid Q _ _).2 b l e.ne e,fun l => ?_⟩
  have off := (mem_filter.mp l).2
  unfold chosen winners at b
  rw [off,selected] at b
  exact notMem_empty _ b

/-- Extend a solution on the uncoloured vertices by choosing any
surviving colour at each of the other live vertices. -/
theorem lift (solve : Solves G (P.live Q z) (P.left R z)) : Solves G U R := by
  obtain ⟨f,m,d⟩ := solve
  have a (x : V) : ∃ c : C, (x ∈ U → c ∈ R x) ∧
      (x ∈ P.live Q z → c = f x) ∧
      (x ∈ U → x ∉ P.live Q z → x ∈ P.chosen Q z (P.key x c)) := by
    by_cases n : x ∈ U
    · by_cases l : x ∈ P.live Q z
      · exact ⟨f x,fun _ => (mem_filter.mp (m x l)).1,fun _ => rfl,
          fun _ b => (b l).elim⟩
      obtain ⟨c,u,k⟩ := h.choose Q z x n l
      exact ⟨c,fun _ => u,fun b => (l b).elim,fun _ _ => k⟩
    exact ⟨f x,fun b => (n b).elim,fun _ => rfl,fun b => (n b).elim⟩
  choose g b keep hit using a
  have fresh (x y : V) (n : x ∈ U) (s : y ∈ U) (e : G.Adj x y)
      (l : x ∉ P.live Q z) : g x ≠ g y := by
    intro w
    have r := hit x n l
    rw [w] at r
    obtain ⟨j,k⟩ := h.new_diff Q z n e r s (b y s)
    by_cases u : y ∈ P.live Q z
    · rw [keep y u] at k
      exact k (m y u)
    exact j (hit y s u)
  refine ⟨g,b,?_⟩
  intro x n y s e
  by_cases u : x ∈ P.live Q z
  · by_cases l : y ∈ P.live Q z
    · rw [keep x u,keep y l]
      exact d x u y l e
    exact (fresh y x s n e.symm l).symm
  exact fresh x y n s e u

end Ready
end
end AHC.Schedule.Timing.Input
