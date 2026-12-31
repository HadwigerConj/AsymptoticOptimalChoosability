import AsymptoticHadwiger.StarEdges
import AsymptoticHadwiger.AddReserve

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}

/-- Only surviving records are indexed by X. -/
structure Diagram (U X : Finset V) (N : V → Finset V) (k t : ℕ) (γ σ : ℝ) where
  A : Finset V
  B : Finset V
  split : A ∪ B = X
  sep : Disjoint A B
  stars : Stars U A N t γ
  history : History U B N k t γ σ

namespace Diagram
variable (p : Diagram U X N k t γ σ)

def Stable : Prop := ∀ a ∈ p.B, Dense p.stars.graph (N a) t γ

def empty (U : Finset V) (N : V → Finset V) (k t : ℕ) (γ σ : ℝ) :
    Diagram U ∅ N k t γ σ :=
  ⟨∅,∅,by simp,by simp,Stars.empty _ _ _ _,History.empty _ _ _ _ _ _⟩

theorem left : p.A ⊆ X := subset_union_left.trans_eq p.split
theorem right : p.B ⊆ X := subset_union_right.trans_eq p.split

def trim (sub : Y ⊆ X) (inc : U ⊆ W) : Diagram W Y N k t γ σ where
  A := p.A ∩ Y
  B := p.B ∩ Y
  split := by rw [← union_inter_distrib_right,p.split,inter_eq_right.mpr sub]
  sep := p.sep.mono inter_subset_left inter_subset_left
  stars := p.stars.restrict inter_subset_left inc (fun _ _ => rfl)
  history := p.history.restrict inter_subset_left (fun _ _ => rfl) inc

/-- Convert reserves that have lost too many edges, without
changing the set of records or the stored neighbourhoods. -/
theorem stabilise (p : Diagram U X N k t γ σ) : ∃ q : Diagram U X N k t γ σ, q.Stable := by
  suffices ∀ n : ℕ, ∀ u : Diagram U X N k t γ σ, u.B.card ≤ n →
      ∃ q : Diagram U X N k t γ σ, q.Stable from this p.B.card p le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u num
    by_cases ok : u.Stable
    · exact ⟨u,ok⟩
    unfold Stable Dense at ok
    push Not at ok
    obtain ⟨a,m,x,e,many⟩ := ok
    have free : a ∉ u.A := fun z => disjoint_left.mp u.sep z m
    have small := card_lt_card (erase_ssubset m)
    refine ih _ (small.trans_le num) ⟨insert a u.A,u.B.erase a,?_,?_,
      u.stars.add free (u.history.sub _ m) e many,
      u.history.restrict (erase_subset _ _) (fun _ _ => rfl) Subset.rfl⟩ le_rfl
    · rw [insert_union,← union_insert,insert_erase m,u.split]
    exact disjoint_insert_left.mpr ⟨notMem_erase _ _,u.sep.mono_right (erase_subset _ _)⟩
end Diagram
end
end AHC.Levels
