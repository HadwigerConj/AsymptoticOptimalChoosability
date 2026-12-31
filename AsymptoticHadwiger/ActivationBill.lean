import AsymptoticHadwiger.ActivationChoice

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C]

omit [Fintype V] in
/-- Deduct the value of a colour at most once, even if several neighbours use it. -/
theorem deduct (W : Finset V) (U : Finset C) (f : V → C) (w : C → ℝ) (g : V → ℝ)
    (nn : ∀ y ∈ W, 0 ≤ g y) (le : ∀ y ∈ W, w (f y) ≤ g y) :
    (∑ c ∈ U, w c) ≤ (∑ c ∈ U \ W.image f, w c) + ∑ y ∈ W, g y := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert y W m ih =>
    have a := ih (fun z e => nn z (mem_insert_of_mem e))
      (fun z e => le z (mem_insert_of_mem e))
    rw [sum_insert m,image_insert]
    have b : U \ insert (f y) (W.image f) = (U \ W.image f).erase (f y) := by
      ext c
      simp only [Finset.mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [b]
    by_cases r : f y ∈ U \ W.image f
    · linarith only [a,add_sum_erase _ w r,le y (mem_insert_self _ _)]
    rw [erase_eq_of_notMem r]
    linarith only [a,nn y (mem_insert_self _ _)]

def high (x : V) := above G P.level x (P.date x)

def served (x : V) (p : ℕ) := (P.high x).filter (fun y => p ≤ P.date y)

def bill (x y : V) :=
  u.price (P.scale x) P.level A.M A.ω (P.date x) y (P.slot y)

omit [DecidableEq C] in
theorem bill_nn (x y : V) : 0 ≤ P.bill x y :=
  (u.price_range (P.scale x) A.pos A.tiny (P.date x) y (P.slot y)).1

def unused (x : V) (p : ℕ) (f : V → C) :=
  lists x \ (P.served x p).image f

theorem unused_sub (x : V) (p : ℕ) (f : V → C) : P.unused x p f ⊆ lists x :=
  sdiff_subset

def marked (x : V) (p : ℕ) := (P.high x).filter (fun y => P.date y = p)

omit [DecidableEq C] in
theorem split_bill (x : V) (p : ℕ) :
    (∑ y ∈ P.served x p, P.bill x y) =
      (∑ y ∈ P.served x (p+1), P.bill x y) + ∑ y ∈ P.marked x p, P.bill x y := by
  have b : P.served x p = P.served x (p+1) ∪ P.marked x p := by
    ext y
    simp only [served,marked,mem_union,mem_filter]
    by_cases h : y ∈ P.high x <;> simp only [h,true_and,false_and,or_self]
    omega
  rw [b,sum_union]
  apply disjoint_left.mpr
  intro z m n
  have a := (mem_filter.mp m).2
  have c := (mem_filter.mp n).2
  omega

theorem update {f g : V → C} (x : V) (e : ∀ y, p < P.date y → g y = f y) :
    P.unused x p g = P.unused x (p+1) f \ (P.marked x p).image g := by
  have b : (P.served x p).image g =
      (P.served x (p+1)).image f ∪ (P.marked x p).image g := by
    ext c
    simp only [served,marked,mem_union,mem_image,mem_filter]
    constructor
    · rintro ⟨y,⟨h,r⟩,rfl⟩
      rcases r.eq_or_lt with s|s
      · exact .inr ⟨_,⟨h,s.symm⟩,rfl⟩
      exact .inl ⟨_,⟨h,s⟩,(e _ s).symm⟩
    rintro (⟨y,⟨h,r⟩,rfl⟩|⟨y,⟨h,r⟩,rfl⟩)
    · exact ⟨_,⟨h,by omega⟩,e _ r⟩
    exact ⟨_,⟨h,r.ge⟩,rfl⟩
  unfold unused
  rw [b]
  ext c
  simp only [Finset.mem_sdiff,mem_union]
  tauto

end
end AHC.Schedule.Timing.Input
