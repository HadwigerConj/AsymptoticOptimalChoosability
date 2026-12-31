import AsymptoticHadwiger.LargeNeighbourhood
import AsymptoticHadwiger.PromotionSystem

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}

variable {d ξ : ℝ} [Fintype V]

def Sized (G : SimpleGraph V) (d ξ : ℝ) (t : ℕ) (L U : Finset V) :=
  ∀ X : Finset V, Disjoint X L → (G.induce (X:Set V)).Connected →
    (X.card:ℝ) ≤ d → ((front G X U).card:ℝ) ≤ (1+ξ)*t

def largeRate (d ξ : ℝ) (t : ℕ) := (12/ξ*log t+1)*d

def largeSystem (minor : HadAtMost G t) (ht : 0 < t)
    (pos : 0 < ξ) (small : ξ ≤ 1) (hl : 1 ≤ log (t:ℝ)) (hd : 0 ≤ d) : System V where
  rate := largeRate d ξ t
  nonneg := by unfold largeRate; positivity
  valid := Large G d ξ t
  done := Sized G d ξ t
  empty L U := ⟨∅,fun _ => ∅,Pack.empty _ _ _ _,empty_subset _,by simp⟩
  mono l u h := h.mono l u
  bound h := h.bound minor ht pos small hl hd
  step := by
    intro L U S _ valid fail
    unfold Sized at fail
    push Not at fail
    obtain ⟨X,out,con,size,big⟩ := fail
    obtain ⟨⟨x,m⟩⟩ := con.nonempty
    exact ⟨X,⟨x,m⟩,out,valid.add out con size big⟩

theorem single_bound {l : V → ℕ} (ready : ∀ j, 0 < j →
    Sized G 1 ξ t (upper l j) (upper l (j+1))) (x : V) :
    (degreeIn G (upper l (l x + 2)) x:ℝ) ≤ (1+ξ)*t := by
  have off : Disjoint ({x}:Finset V) (upper l (l x+1)) := by simp
  have con : (G.induce (({x}:Finset V) : Set V)).Connected := by
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  have z := ready _ (Nat.succ_pos _) {x} off con (by simp)
  have eq : front G {x} (upper l (l x+2)) =
      (upper l (l x+2)).filter (G.Adj x) := by ext; simp [front]
  unfold degreeIn
  rw [← eq]
  exact z
end
end AHC.Levels
