import AsymptoticHadwiger.StarEdges

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}

open Real
namespace Stars
variable (s : Stars U A N t γ)

omit [DecidableEq V] in
theorem charge :
    (A.card:ℝ)*(t:ℝ)^(1-γ) ≤ ∑ x ∈ U, (degreeIn s.graph U x:ℝ) := by
  let f (e : Σ _a : V, V) : Σ _x : V, V := ⟨s.head e.1,e.2⟩
  let H (x : V) := U.filter (s.graph.Adj x)
  have sub : Set.MapsTo f ↑(A.sigma s.tip) ↑(U.sigma H) := by
    intro e m
    obtain ⟨a,b⟩ := mem_sigma.mp m
    exact mem_sigma.mpr ⟨s.inside _ a (s.centre _ a),mem_filter.mpr
      ⟨s.inside _ a (s.leaves _ a b),Or.inl ⟨e.1,a,rfl,b⟩⟩⟩
  have inj : Set.InjOn f ↑(A.sigma s.tip) := by
    rintro ⟨i,x⟩ m ⟨j,y⟩ n eq
    obtain ⟨a,b⟩ := mem_sigma.mp m
    obtain ⟨c,d⟩ := mem_sigma.mp n
    have same : s.head i = s.head j := congrArg Sigma.fst eq
    have xy : x = y := congrArg (fun z : Σ _x : V, V => z.2) eq
    subst y
    by_cases e : i = j
    · rw [e]
    exact (disjoint_left.mp (s.unique i a j c e same) b d).elim
  have z := card_le_card_of_injOn f sub inj
  rw [card_sigma,card_sigma] at z
  have r := Nat.cast_le (α:=ℝ) |>.mpr z
  rw [Nat.cast_sum,Nat.cast_sum] at r
  apply le_trans _ r
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=A) (fun i e => (s.large i e).le)

theorem count [Fintype V] {Q : V → Set V} (model : Represents G s.graph U Q)
    (minor : HadAtMost G t) (ht : 0 < t) (hl : 1 ≤ log (t:ℝ)) :
    (A.card:ℝ) ≤ 336*(t:ℝ)^γ*log t*U.card := by
  have pt : 0 < (t:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos pt (1-γ))
  apply (s.charge.trans (model.total minor ht)).trans
  calc
    _ ≤ 2*(168*t*log t)*U.card := by gcongr; exact limit_estimate ht hl
    _ = 336*(t:ℝ)^γ*(t:ℝ)^(1-γ)*log t*U.card := by
      rw [mul_assoc 336,← rpow_add pt,show γ+(1-γ) = 1 by ring,rpow_one]
      ring
    _ = _ := by ring
end Stars
end
end AHC.Levels
