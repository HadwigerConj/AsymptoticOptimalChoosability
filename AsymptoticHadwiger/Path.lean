import AsymptoticHadwiger.Basic

/-! Number the vertices of an induced path 0,...,n. On this graph, connected
subsets are intervals and independent subsets contain no consecutive indices. -/
namespace AHC.Path
open Finset
variable {ι : Type} {n : ℕ} {w : ℕ → ℝ} {r : ℝ} {hit : ι → ℕ → Prop}

/-- A label is private at x on the half-open interval [a,b). -/
def Private (hit : ι → ℕ → Prop) (a b x : ℕ) : Prop :=
  ∃ j, hit j x ∧ ∀ i ∈ Ico a b, hit j i → i = x

/-- Growth restricted to subpaths. No hypotheses on positions beyond n. -/
structure Hyp (w : ℕ → ℝ) (r : ℝ) (hit : ι → ℕ → Prop) (n : ℕ) : Prop where
  len : 0 < n
  factor : 1 < r
  positive : ∀ i ≤ n, 0 < w i
  left : Private hit 0 (n+1) 0
  right : Private hit 0 (n+1) n
  grow : ∀ a b, b ≤ n+1 → ∀ j, (∃ x ∈ Ico a b, hit j x) →
    ∀ Y : Finset ℕ, Y ⊆ Ico a b → (∀ i ∈ Y, i+1 ∉ Y) → (∀ i ∈ Y, ¬hit j i) →
    (1+r) * ∑ i ∈ Y, w i < ∑ i ∈ Ico a b, w i

def ev (a b : ℕ) := (Ico a b).filter fun i => i%2 = 0
def od (a b : ℕ) := (Ico a b).filter fun i => i%2 ≠ 0
noncomputable def step (w : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  if i%2 = 0 then -(r*w i) else w i
noncomputable def score (w : ℕ → ℝ) (r : ℝ) (a b : ℕ) := ∑ i ∈ Ico a b, step w r i

theorem splitWeight (w : ℕ → ℝ) (a b : ℕ) :
    (∑ i ∈ ev a b, w i) + (∑ i ∈ od a b, w i) = ∑ i ∈ Ico a b, w i :=
  sum_filter_add_sum_filter_not _ _ _

theorem score_eq (w : ℕ → ℝ) (r : ℝ) (a b : ℕ) :
    score w r a b = (∑ i ∈ od a b, w i) - r * ∑ i ∈ ev a b, w i := by
  unfold score od ev
  rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold step
  split <;> simp_all

variable (h : Hyp w r hit n)
include h

private theorem parityTest {a b x : ℕ} (top : b ≤ n+1) (inside : x ∈ Ico a b)
    (pr : Private hit a b x) (odd : x%2 ≠ 0) :
    (1+r) * ∑ i ∈ ev a b, w i < ∑ i ∈ Ico a b, w i := by
  obtain ⟨j,hj,only⟩ := pr
  apply h.grow a b top j ⟨x,inside,hj⟩ _ (filter_subset _ _)
  · intro i hi hn
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hn).2
    omega
  · intro i hi hi'
    have H := mem_filter.mp hi
    exact odd ((only i H.1 hi') ▸ H.2)

private theorem oddTest {a b x : ℕ} (top : b ≤ n+1) (inside : x ∈ Ico a b)
    (pr : Private hit a b x) (even : x%2 = 0) :
    (1+r) * ∑ i ∈ od a b, w i < ∑ i ∈ Ico a b, w i := by
  obtain ⟨j,hj,only⟩ := pr
  apply h.grow a b top j ⟨x,inside,hj⟩ _ (filter_subset _ _)
  · intro i hi hn
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hn).2
    omega
  · intro i hi hi'
    have H := mem_filter.mp hi
    exact H.2 ((only i H.1 hi').symm ▸ even)

private theorem weights_nn (a b : ℕ) (top : b ≤ n+1) :
    0 ≤ ∑ i ∈ Ico a b, w i :=
  sum_nonneg fun i hi => (h.positive i (by have := (mem_Ico.mp hi).2; omega)).le

theorem private_even {a b x y : ℕ} (top : b ≤ n+1) (ix : x ∈ Ico a b) (iy : y ∈ Ico a b)
    (px : Private hit a b x) (py : Private hit a b y) (ex : x%2 = 0) : y%2 = 0 := by
  by_contra ny
  have c := add_lt_add (parityTest h top iy py ny) (oddTest h top ix px ex)
  rw [← mul_add, splitWeight] at c
  nlinarith only [c,mul_nonneg (sub_nonneg.mpr h.factor.le) (weights_nn h a b top)]

theorem even_length : n%2 = 0 :=
  private_even h le_rfl (by simp) (by simp) h.left h.right rfl

private theorem lower {x : ℕ} (inside : x ∈ ev 0 (n+1)) (pr : Private hit 0 (n+1) x) :
    -(1+r)*w x < score w r 0 (n+1) := by
  obtain ⟨j,hj,only⟩ := pr
  have t := h.grow 0 (n+1) le_rfl j ⟨x,(mem_filter.mp inside).1,hj⟩
    ((ev 0 (n+1)).erase x) ((erase_subset _ _).trans (filter_subset _ _))
    (by
      intro i hi hn
      have := (mem_filter.mp (mem_erase.mp hi).2).2
      have := (mem_filter.mp (mem_erase.mp hn).2).2
      omega)
    (by
      intro i hi hi'
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      exact ne (only i (mem_filter.mp mem).1 hi'))
  rw [sum_erase_eq_sub inside, ← splitWeight] at t
  rw [score_eq]
  linarith

theorem score_pos : 0 < score w r 1 n := by
  have l := lower h (x := 0) (by simp [ev]) h.left
  have u := lower h (x := n) (by simp [ev,even_length h]) h.right
  have eq : score w r 0 (n+1) = -(r*w 0) + (score w r 1 n + -(r*w n)) := by
    unfold score
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_succ_top h.len]
    simp [step,even_length h]
  linarith only [l,u,eq,mul_pos (sub_pos.mpr h.factor) (h.positive 0 (Nat.zero_le _)),
    mul_pos (sub_pos.mpr h.factor) (h.positive n le_rfl)]

theorem score_neg {a b x : ℕ} (top : b ≤ n+1) (inside : x ∈ Ico a b)
    (pr : Private hit a b x) (ex : x%2 = 0) : score w r a b < 0 := by
  have t := oddTest h top inside pr ex
  rw [← splitWeight] at t
  have nn : 0 ≤ ∑ i ∈ od a b, w i :=
    sum_nonneg fun i hi => (h.positive i (by
      have := (mem_Ico.mp (mem_filter.mp hi).1).2; omega)).le
  have f := h.factor
  rw [score_eq]
  have z : (∑ i ∈ od a b, w i) < ∑ i ∈ ev a b, w i := by nlinarith
  nlinarith

end AHC.Path
