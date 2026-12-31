import AsymptoticHadwiger.RoundOrder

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

def area (x : V) := ball (nearby G P.level A.width) (P.radius+2) x

def keys (x : V) := (P.area x).biUnion (fun y => (lists y).image (P.key y))

def vicinity (x : V) := ((P.area x).biUnion P.reach).biUnion P.area

omit [DecidableEq C] in
theorem area_bound (lo : 1 ≤ L) (hi : L ≤ 11/5) (x : V) :
    ((P.area x).card:ℝ) ≤ exp (B*(log t)^3) := by
  have a : A.ω < 1 := by
    have h := u.omega_small u.first (A.close _).le
    have k := mul_le_of_le_one_right u.positive.le (u.φ_le u.first)
    unfold ε at h k
    linarith only [h,k,u.small]
  have few : Records.count (lists x) (fun j => ¬(P.parts j).Padded (P.radius+2) x) <
      (lists x).card := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply (P.good x).trans_lt
    have h : t ≤ (lists x).card := by rw [P.size]; exact (u.list_bounds lo hi _).1
    exact (mul_lt_of_lt_one_left (by exact_mod_cast P.big : 0 < (t:ℝ)) a).trans_le
      (Nat.cast_le.mpr h)
  unfold Records.count at few
  obtain ⟨j,m,n⟩ := exists_mem_notMem_of_card_lt_card few
  simp only [mem_filter,m,true_and,not_not] at n
  exact (Nat.cast_le.mpr (card_le_card n)).trans (P.bound j x)

omit [DecidableEq C] in
theorem area_symm (m : x ∈ P.area y) : y ∈ P.area x :=
  mem_ball.mpr (mem_ball.mp m).symm

theorem far (x y : V) (h : y ∉ P.vicinity x) : Disjoint (P.keys x) (P.keys y) := by
  apply disjoint_left.mpr
  intro k a b
  obtain ⟨v,l,s⟩ := mem_biUnion.mp a
  obtain ⟨w,r,z⟩ := mem_biUnion.mp b
  have c : w ∉ P.reach v := fun m =>
    h (mem_biUnion.mpr ⟨w,mem_biUnion.mpr ⟨v,l,m⟩,P.area_symm r⟩)
  exact disjoint_left.mp (P.shared v w c) s z

omit [Fintype V] [DecidableEq C] in
theorem union_size {H : Finset V} {F : V → Finset V} {a b : ℝ}
    (s : (H.card:ℝ) ≤ a) (n : 0 ≤ b) (bd : ∀ x, ((F x).card:ℝ) ≤ b) :
    ((H.biUnion F).card:ℝ) ≤ a*b := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s := H) (fun x _ => bd x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right s n

omit [DecidableEq C] in
theorem vicinity_bound (lo : 1 ≤ L) (hi : L ≤ 11/5) (x : V) :
    ((P.vicinity x).card:ℝ) ≤ 3*t*exp (3*B*(log t)^3) := by
  have h := union_size (P.area_bound lo hi x) (by positivity : 0 ≤ 3*(t:ℝ)*exp (B*(log t)^3)) (P.reach_size lo hi)
  apply (union_size h (exp_pos _).le (P.area_bound lo hi)).trans
  rw [show 3*B*(log t)^3 = B*(log t)^3+B*(log t)^3+B*(log t)^3 by ring,
    exp_add,exp_add]
  exact le_of_eq (by ring)

end
end AHC.Schedule.Timing.Input
