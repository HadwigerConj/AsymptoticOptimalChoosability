import AsymptoticHadwiger.RestoreRoots
import AsymptoticHadwiger.CellRootBudget
import AsymptoticHadwiger.TransferScales

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [dec : DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

theorem H_min : 2 ≤ u.H i := Nat.le_add_right _ _

theorem higher (level : Levelled (u.scales D) G l t) (q : ℕ) :
    ∃ J : SimpleGraph V, Nonempty (Retained G J (upper l (q+1)) (upper l (q+u.H i))) ∧
    ∀ X : Finset V, (∀ x ∈ X, l x ≤ q) → (G.induce (X:Set V)).Connected →
      (X.card:ℝ) ≤ (t:ℝ)^(u.r i/5) →
      let S := front G X (upper l (q+u.H i))
      (S.card:ℝ) ≤ (1+u.ξ)*t ∧ Dense J S t (u.r i/5) ∧
      Earlier.Common J S ∅ u.K₀ u.ξ t := by
  have h := level.sets i q
  unfold EarlierSets at h
  have e : q+1+(u.scales D).h i = q + u.H i := by
    change q+1+(u.H i-1) = _
    have := u.H_min i
    omega
  rw [e] at h
  have inst : dec = Classical.typeDecidableEq V := Subsingleton.elim _ _
  rw [inst]
  exact h

/-- Roots for a ball in the ambient graph of a window. -/
structure Roots (G : SimpleGraph V) (l : V → ℕ) (q t : ℕ) (H : Finset V) where
  graph : SimpleGraph V
  minor : Retained G graph (upper l (q+1)) (upper l (q+u.H i))
  roots : Finset V
  sub : roots ⊆ upper l (q+u.H i)
  size : (roots.card:ℝ) ≤ (1+u.ξ)*t
  dense : Dense graph roots t (u.r i/5)
  common : Earlier.Common graph roots ∅ u.K₀ u.ξ t
  touches : ∀ y ∈ roots, ∃ z ∈ H, G.Adj z y
  far : ∀ y ∈ H, (degreeIn G (upper l (q+u.H i) \ roots) y:ℝ) ≤ (t:ℝ)^(1-u.r i/10)

theorem roots {K : ℝ} (k : 0 < K) : ∀ᶠ t : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} {l : V → ℕ}
      {D q d : ℕ} {x : V}, Levelled (u.scales D) G l t → F ≤ G →
      (d:ℝ) ≤ K*log t → (∀ y ∈ ball F d x, l y ≤ q) →
      Nonempty (u.Roots i G l q t (ball F d x)) := by
  filter_upwards [root_budget k (u.r_pos i) (by linarith only [u.small] : u.ξ ≤ 1) u.pos.le,
    eventually_ge_atTop (1:ℕ)] with t budget ht
  intro V _ _ G F l D q d x level sub rad low
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨J,⟨R⟩,ok⟩ := u.higher i level q
  have one := one_le_rpow tp (div_nonneg (u.r_pos i).le (by norm_num : (0:ℝ) ≤ 5))
  obtain ⟨Z,s,c,b,f⟩ := root_selection (mem_ball.mpr (Local.self (v := x) (r := d) (F := F)))
    (paths_to_ball sub x d) (U := upper l (q+u.H i))
    (fun Z m n a => (ok Z (fun y w => low y (m w)) n a).1)
    (by positivity) one (budget d rad)
  obtain ⟨size,dense,common⟩ := ok Z (fun y w => low y (s w)) c b
  refine ⟨⟨J,R,front G Z (upper l (q+u.H i)),filter_subset _ _,size,dense,common,?_,f⟩⟩
  intro y w
  obtain ⟨_,z,m,e⟩ := mem_filter.mp w
  exact ⟨z,s m,e⟩

end
end AHC.Schedule
