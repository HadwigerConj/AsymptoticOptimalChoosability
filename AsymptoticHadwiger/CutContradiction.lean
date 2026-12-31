import AsymptoticHadwiger.CutSize

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}

variable {m K err : ℝ}

theorem Cut.drop (g : b.Cut d Y Z) :
    (b.H.card:ℝ) + Y.card ≤ d.O.card := by
  have k := card_le_card (union_subset g.inside g.toOutside.sub)
  rw [card_union_of_disjoint g.toOutside.disj.symm] at k
  exact_mod_cast k

theorem Cut.contradiction (g : b.Cut d Y Z) (h : Extremal p F U d)
    (ht : 0 < p.θ) (iso : isolates p d b B) (adm : Admissible p U B)
    (big : m ≤ b.H.card) (eq : K = value p d - p.β*m/2)
    (sub : P ⊆ b.H) (row : Row p d P) (w : Witnesses p d b W)
    (inside : (∑ i ∈ b.H, due p d i * d.w i) - err*p.t ≤
      (K - ∑ i ∈ b.border, due p d i) * partWeight d P +
        ∑ i ∈ b.border, due p d i * partWeight d (W i))
    (cheap : p.θ * b.H.card + cost p.q B + cost p.q (project P d.E) ≤ m/2)
    (small : Z.card + err*p.t + (blocked d P).card + p.R*cost p.q (project P d.E)/p.θ <
      p.β*m/2) : False := by
  have adj := w.exterior_gain g.toPaired h.toValid g.toOutside
    ((add_le_add big le_rfl).trans g.drop)
  have ext := w.exterior_account g.toPaired h g.toOutside ht sub row iso adm
    (K := K) (by linarith only [adj,mul_le_mul_of_nonneg_left cheap p.hb.le,eq])
  linarith only [eq,ext,small,inside,g.total h.toValid]

theorem Cut.sides {ε D : ℝ} (g : b.Cut d Y Z) (h : Extremal p F U d)
    (ht : 0 < p.θ) (high : (1+ε/2)*p.t < value p d)
    (degree : ∀ x ∈ d.O, ε*p.t/4 ≤ (neighbours d x).card)
    (loss : ∀ x ∈ d.live, lossBound p p.β (project {x} d.E) ≤ 4*D)
    (marks : ∀ x ∈ d.live, ((incident d x).card:ℝ) ≤ D)
    (low : (Z.card:ℝ) ≤ D) (small : 20*D ≤ ε*p.t) :
    ε*p.t/5 ≤ b.H.card ∧ ε*p.t/5 ≤ Y.card := by
  obtain ⟨x,hx⟩ := g.inner
  obtain ⟨y,hy⟩ := g.outer
  have u : x ∈ d.live := mem_union_left _ (g.inside hx)
  have i := g.inner_bound h ht hx
  have j : ((neighbours d y).card:ℝ) ≤ Y.card + (Z.card:ℝ) := by
    exact_mod_cast g.outer_bound h.toValid hy
  constructor
  · linarith only [i,high,loss x u,marks x u,low,small]
  · linarith only [degree y (g.toOutside.sub (mem_sdiff.mp hy).1),j,low,small]

end Boundary

end
end AHC.State
