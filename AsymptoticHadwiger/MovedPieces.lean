import AsymptoticHadwiger.NewFringe
import AsymptoticHadwiger.ReachedCount
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

variable {loss : Names} {pieces : Finset Names}

/-- N contains the fixed vertices C,z,v. The losses include domain and
partition deletions and exceptional vertices outside C. -/
structure MovedPieces (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C S N loss : Names) (a : ℕ) (pieces : Finset Names) : Prop where
  apart : Separated d.G pieces
  inside : ∀ B ∈ pieces, ∀ x ∈ B, Additional p d y C S x ∧ ¬Substitute p d y L C S a x ∧
    ∀ b ∈ S.erase a, ¬d.G.Adj b x
  cover : ∀ x ∈ d.O, x ∉ S → x ∉ loss → Sampled d p.q y (insert x N) →
    Additional p d y C S x ∧ (Substitute p d y L C S a x ∨
      (∃ b ∈ S.erase a, d.G.Adj b x) ∨ ∃ R ∈ pieces, x ∈ R)

theorem MovedPieces.boundary (part : MovedPieces p d y L C S N loss i pieces)
    (m : B ∈ pieces) (h : x ∈ fringe d (B \ failed d p.q y N) (omissions d p.q y N loss i)) :
    Additional p d y C S x ∧ (Substitute p d y L C S i x ∨ ∃ b ∈ S.erase i, d.G.Adj b x) ∧
    Sampled d p.q y (insert x N) ∧ ∃ u ∈ B, d.G.Adj x u ∧ u ∉ failed d p.q y N := by
  obtain ⟨o,out,keep,t,k,e⟩ := mem_filter.mp h
  obtain ⟨tB,safe⟩ := mem_sdiff.mp k
  have ok : x ∉ failed d p.q y N := fun l => keep (mem_insert_of_mem (mem_union_right _ l))
  have sample : Sampled d p.q y (insert x N) := by_contra fun n => ok (mem_filter.mpr ⟨o,n⟩)
  have xs : x ∉ S := fun b => (part.inside B m t tB).2.2 x (mem_erase.mpr
    ⟨fun eq => keep (mem_insert.mpr (.inl eq)),b⟩) e.symm
  obtain ⟨extra,c⟩ := part.cover x o xs
    (fun b => keep (mem_insert_of_mem (mem_union_left _ b))) sample
  refine ⟨extra,?_,sample,t,tB,e.symm,safe⟩
  rcases c with a|a|⟨R,r,j⟩
  · exact .inl a
  · exact .inr a
  by_cases eq : B = R
  · subst R
    exact (out (mem_sdiff.mpr ⟨j,ok⟩)).elim
  exact ((part.apart B m R r eq t tB x j).2 e).elim
end
end AHC.State.Sample
