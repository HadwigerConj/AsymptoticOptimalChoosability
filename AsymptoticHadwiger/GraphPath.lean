import AsymptoticHadwiger.Interval
import Mathlib.Tactic.Ring

/-! Graph paths with vertices numbered in traversal order. The graph may
contain additional vertices outside the interval. Connectivity is generated
by a singleton and adjoining a vertex along an edge. -/
namespace AHC.Path
open Finset

inductive Joined (G : SimpleGraph ℕ) : Finset ℕ → Prop where
  | single (x : ℕ) : Joined G {x}
  | add {S : Finset ℕ} {v x : ℕ} : Joined G S → x ∈ S → G.Adj x v → Joined G (insert v S)

/-- The graph is labelled so that 0,...,n is the distinguished induced path.
Only the vertices in U are used. -/
structure Network (ι : Type) where
  G : SimpleGraph ℕ
  U : Finset ℕ
  n : ℕ
  w : ℕ → ℝ
  hit : ι → ℕ → Prop
  r : ℝ
  factor : 1 < r
  len : 0 < n
  contains : Ico 0 (n+1) ⊆ U
  positive : ∀ x ∈ U, 0 < w x
  path : ∀ i ≤ n, ∀ j ≤ n, G.Adj i j ↔ i+1 = j ∨ j+1 = i
  left : Private hit 0 (n+1) 0
  right : Private hit 0 (n+1) n
  growth : ∀ T ⊆ U, Joined G T → ∀ j, (∃ x ∈ T, hit j x) →
    ∀ Y ⊆ T, G.IsIndepSet ↑Y → (∀ i ∈ Y, ¬ hit j i) →
    (1+r) * ∑ i ∈ Y, w i < ∑ i ∈ T, w i

namespace Network
variable {ι : Type} (D : Network ι)

theorem inU {a b : ℕ} (hb : b ≤ D.n+1) : Ico a b ⊆ D.U :=
  (Ico_subset_Ico (Nat.zero_le _) hb).trans D.contains

theorem independent {S : Finset ℕ} (hs : S ⊆ Ico 0 (D.n+1))
    (sep : ∀ i ∈ S, i+1 ∉ S) : D.G.IsIndepSet ↑S := by
  intro x hx y hy _ a
  have bx := (mem_Ico.mp (hs hx)).2
  have by' := (mem_Ico.mp (hs hy)).2
  rcases (D.path x (by omega) y (by omega)).mp a with e | e
  · exact sep x hx (e.symm ▸ hy)
  · exact sep y hy (e.symm ▸ hx)

theorem join_interval (a b : ℕ) (hn : b ≤ D.n) (ha : a ≤ b) :
    Joined D.G (Ico a (b+1)) := by
  induction b, ha using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton]; exact .single _
  | succ b ab ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : a ≤ b+1)]
    exact .add (ih (by omega)) (mem_Ico.mpr ⟨ab,by omega⟩)
      ((D.path b (by omega) (b+1) hn).mpr (Or.inl rfl))

theorem toHyp : Hyp D.w D.r D.hit D.n where
  len := D.len
  factor := D.factor
  left := D.left
  right := D.right
  positive i hi := D.positive i (D.contains (mem_Ico.mpr ⟨by omega,by omega⟩))
  grow := by
    intro a b hb j hit Y sub sep miss
    obtain ⟨x,hx,hj⟩ := hit
    have := mem_Ico.mp hx
    cases b with
    | zero => omega
    | succ b =>
      exact D.growth _ (D.inU hb) (D.join_interval a b (by omega) (by omega)) j
        ⟨x,hx,hj⟩ Y sub (D.independent (sub.trans (Ico_subset_Ico (by omega) hb)) sep) miss

theorem interval_in_graph :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ D.n ∧ a%2 = 1 ∧ (b-1)%2 = 1 ∧
      score D.w D.r 1 D.n ≤ score D.w D.r a b ∧
      ∀ i ∈ Ico a b, ¬Private D.hit 0 (i+1) i ∧ ¬Private D.hit i (D.n+1) i :=
  interval D.toHyp

/-- Even and odd internal weights. -/
noncomputable def s := ∑ i ∈ ev 1 D.n, D.w i
noncomputable def f := ∑ i ∈ od 1 D.n, D.w i
noncomputable def H := D.r * (D.s + D.w D.n) - D.f
noncomputable def k := 1 / D.r
noncomputable def gamma := D.r - D.k

theorem totals :
    (∑ i ∈ Ico 0 D.n, D.w i) = D.w 0 + (D.s+D.f) ∧
    (∑ i ∈ Ico 1 (D.n+1), D.w i) = D.s+D.f+D.w D.n ∧
    (∑ i ∈ Ico 0 (D.n+1), D.w i) = D.w 0 + (D.s+D.f+D.w D.n) := by
  have first := sum_eq_sum_Ico_succ_bot D.len D.w
  have last := sum_Ico_succ_top D.len D.w
  unfold s f
  rw [splitWeight, sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ D.n) D.w, last, first]
  exact ⟨rfl,rfl,rfl⟩

theorem ev_ind : D.G.IsIndepSet ↑(ev 0 D.n) := by
  apply D.independent ((filter_subset _ _).trans (Ico_subset_Ico le_rfl (by omega)))
  intro i hi hn
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hn).2
  omega

theorem od_ind : D.G.IsIndepSet ↑(od 1 D.n) := by
  apply D.independent ((filter_subset _ _).trans (Ico_subset_Ico (by omega) (by omega)))
  intro i hi hn
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hn).2
  omega

theorem tests :
    D.r*(D.w 0+D.s) < D.w D.n+D.f ∧ D.r*D.f < D.s+D.w D.n := by
  have n := D.len
  obtain ⟨j,hj,pr⟩ := D.right
  have e : (∑ i ∈ ev 0 D.n, D.w i) = D.w 0+D.s := by
    unfold s ev
    rw [sum_filter, sum_eq_sum_Ico_succ_bot D.len, sum_filter]
    simp
  have one := D.growth _ D.contains (D.join_interval 0 D.n le_rfl (by omega)) j
    ⟨D.n,by simp,hj⟩ _ (show ev 0 D.n ⊆ Ico 0 (D.n+1) from
      (filter_subset _ _).trans (Ico_subset_Ico le_rfl (by omega))) D.ev_ind
    (by
      intro i hi hh
      have t := mem_Ico.mp (mem_filter.mp hi).1
      have := pr i (mem_Ico.mpr ⟨by omega,by omega⟩) hh
      omega)
  have two := D.growth _ (D.inU le_rfl) (D.join_interval 1 D.n le_rfl n) j
    ⟨D.n,mem_Ico.mpr ⟨n,by omega⟩,hj⟩ _ (show od 1 D.n ⊆ Ico 1 (D.n+1) from
      (filter_subset _ _).trans (Ico_subset_Ico le_rfl (by omega))) D.od_ind
    (by
      intro i hi hh
      have t := mem_Ico.mp (mem_filter.mp hi).1
      have := pr i (mem_Ico.mpr ⟨by omega,by omega⟩) hh
      omega)
  rw [e,D.totals.2.2] at one
  rw [D.totals.2.1] at two
  change (1+D.r)*D.f < _ at two
  constructor <;> linarith

end Network
end AHC.Path
