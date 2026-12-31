import AsymptoticHadwiger.ActivationLoss
import AsymptoticHadwiger.ActivationTolerance

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

def key (x : V) (c : C) := (c,(P.parts c).part x)

theorem injective (x : V) : Function.Injective (P.key x) :=
  fun _ _ e => (Prod.mk.inj e).1

def scale (x : V) := (P.slot x).1

def date (x : V) := P.level x + (P.slot x).2.val

variable [DecidableEq C]

def reach (x : V) := (lists x).biUnion (fun c => (P.parts c).part x)

theorem shared (x y : V) (e : y ∉ P.reach x) :
    Disjoint ((lists x).image (P.key x)) ((lists y).image (P.key y)) := by
  apply disjoint_left.mpr
  intro k h w
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,r⟩ := mem_image.mp w
  obtain ⟨rfl,eq⟩ := Prod.mk.inj r
  exact e (mem_biUnion.mpr ⟨b,m,eq ▸ (P.parts b).mem y⟩)

include P in
omit [DecidableEq C] in
theorem length (lo : 1 ≤ L) (hi : L ≤ 11/5) (x : V) : (lists x).card ≤ 3*t :=
  (P.size x).le.trans (u.list_bounds lo hi t).2

omit [DecidableEq C] in
theorem reach_size (lo : 1 ≤ L) (hi : L ≤ 11/5) (x : V) :
    ((P.reach x).card:ℝ) ≤ 3*t*exp (B*(log t)^3) := by
  calc
    _ ≤ ((∑ c ∈ lists x, ((P.parts c).part x).card : ℕ):ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ ∈ lists x, exp (B*(log t)^3) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun c _ => P.bound c x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.length lo hi x) (by positivity)

def Affordable (A : u.Timing) (t : ℕ) (B : ℝ) :=
  3*t*exp (B*(log t)^3) * (2*exp (-(A.tolerance^2/32)*t)) ≤ 1/2

variable [Fintype C]

/-- A choice of fresh transitions for all chains. Only the specified
subset of each vertex's list is counted. -/
theorem choose_moves (lo : 1 ≤ L) (hi : L ≤ 11/5) (b : 0 < B) (cheap : Affordable A t B)
    (U : V → Finset C) (sub : ∀ x, U x ⊆ lists x)
    (s : C × Finset V → ℕ) (p : ℕ) :
    ∃ z : C × Finset V → u.Move, ∀ x,
      (∑ c ∈ U x, u.factor (P.scale x) (p-P.date x) (s (P.key x c))) - A.tolerance*t ≤
        ∑ c ∈ U x, u.after (P.scale x) (p-P.date x) (s (P.key x c)) (z (P.key x c)) := by
  obtain ⟨D⟩ := u.trial (α := C × Finset V)
  let κ := 2*exp (-(A.tolerance^2/32)*t)
  have nn : 0 ≤ κ := by unfold κ; positivity
  have one : 1 ≤ 3*t*exp (B*(log t)^3) := by
    have h : 1 ≤ (t:ℝ) := by exact_mod_cast P.big
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h])
        (one_le_exp_iff.mpr (mul_nonneg b.le (pow_nonneg (log_natCast_nonneg _) _)))
  have small : κ < 1 := by
    change 3*t*exp (B*(log t)^3)*κ ≤ 1/2 at cheap
    linarith only [cheap,mul_le_mul_of_nonneg_right one nn]
  let bad (x : V) (S : Finset ((C × Finset V) × u.Move)) :=
    u.loss (P.scale x) (P.key x) (U x) s (p-P.date x) (A.tolerance*t) (fun y => D.pick y S)
  let J (x : V) := (lists x).image (P.key x) ×ˢ (univ : Finset u.Move)
  have sp : Sparsity univ D.law bad J P.reach κ := by
    refine ⟨D.valid,nn,small,fun _ => subset_univ _,?_,?_,?_,?_⟩
    · intro x S T h w e
      unfold bad loss
      apply congrArg (fun r => r < _)
      apply sum_congr rfl
      intro c m
      dsimp only
      rw [D.reads (P.key x c) S T h w (fun j b => e j
        (Copies.sub (mem_image_of_mem (P.key x) (sub x m)) Subset.rfl b))]
    · intro x y e
      exact disjoint_left.mpr fun _ b d => disjoint_left.mp (P.shared x y e)
        (mem_product.mp b).1 (mem_product.mp d).1
    · exact fun x => (mul_le_mul_of_nonneg_right (P.reach_size lo hi x) nn).trans cheap
    intro x
    exact (u.loss_bound (P.scale x) D (P.injective x)
      ((card_le_card (sub x)).trans (P.length lo hi x)) s (p-P.date x)
      A.tolerance_pos A.tolerance_le).trans (by unfold κ; linarith)
  obtain ⟨S,_,ok⟩ := sp.local_lemma
  exact ⟨fun y => D.pick y S,fun x => le_of_not_gt (ok x)⟩

end
end AHC.Schedule.Timing.Input
