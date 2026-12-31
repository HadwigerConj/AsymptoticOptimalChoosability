import AsymptoticHadwiger.StarConversion

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}

namespace Diagram
variable (p : Diagram U X N k t γ σ)

def Serves (S : Finset V) :=
  Dense p.stars.graph S t γ ∧ Enough p.stars.graph U p.B N S k (σ*t)

theorem extend (stable : p.Stable) (fresh : a ∉ X) (sub : S ⊆ U) (sz : S.card ≤ 2*t)
    (fail : ¬ p.Serves S) :
    Nonempty (Diagram U (insert a X) (Function.update N a S) k t γ σ) := by
  let N' := Function.update N a S
  have eq : N' a = S := Function.update_self _ _ _
  have old (v) (m : v ∈ X) : N' v = N v :=
    Function.update_of_ne (fun e : v = a => fresh (e ▸ m)) _ _
  let s : Stars U p.A N' t γ :=
    p.stars.restrict Subset.rfl Subset.rfl (fun _ m => old _ (p.left m))
  let h : History U p.B N' k t γ σ :=
    p.history.restrict Subset.rfl (fun _ m => old _ (p.right m)) Subset.rfl
  have free : a ∉ p.A := fun m => fresh (p.left m)
  have free' : a ∉ p.B := fun m => fresh (p.right m)
  have inside : N' a ⊆ U := eq.symm ▸ sub
  by_cases dense : Dense p.stars.graph S t γ
  · have lacks : ¬ Enough p.stars.graph U p.B N' (N' a) k (σ*t) := by
      rw [eq]
      intro ok
      apply fail
      refine ⟨dense,?_⟩
      intro M parts
      have same : reserves p.B N' M = reserves p.B N M := by
        ext v
        by_cases e : v ∈ p.B
        · simp [reserves,e,old _ (p.right e)]
        simp [reserves,e]
      rw [← same]
      exact ok M parts
    have before (x) (m : x ∈ p.B) : Dense p.stars.graph (N' x) t γ := by
      rw [old x (p.right m)]
      exact stable x m
    refine ⟨⟨p.A,insert a p.B,?_,?_,s,
      h.add free' inside (by rw [eq]; exact sz) p.stars.support before
        (by rw [eq]; exact dense) lacks⟩⟩
    · rw [union_insert,p.split]
    exact disjoint_insert_right.mpr ⟨free,p.sep⟩
  unfold Dense at dense
  push Not at dense
  obtain ⟨x,m,big⟩ := dense
  have m' : x ∈ N' a := by rw [eq]; exact m
  have big' : (t:ℝ)^(1-γ) < (missing s.graph (N' a) x).card := by rw [eq]; exact big
  exact ⟨⟨insert a p.A,p.B,by rw [insert_union,p.split],
    disjoint_insert_left.mpr ⟨free',p.sep⟩,s.add free inside m' big',h⟩⟩
end Diagram
end
end AHC.Levels
