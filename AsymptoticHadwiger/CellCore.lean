import AsymptoticHadwiger.CellChoices

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

/-- Sizes used in the two families of branch sets. -/
structure Sizes where
  p : ℝ
  D : ℝ
  s : ℕ
  r : ℕ
  L : ℕ
  b : ℕ
  M : ℕ
  q : ℝ

namespace Sizes
def size (d : Sizes) := d.s*(2*d.r+1)
def used (d : Sizes) := 2*d.L*d.size
def marks (d : Sizes) : ℝ := d.L*(d.b:ℝ)
end Sizes

structure Bounds (d : Sizes) (N : ℕ) : Prop where
  expand : 0 < d.p
  bound : 0 < d.D
  big : 2 ≤ N
  sets : 0 < d.L
  mark : 0 < d.b
  slots : 0 < d.M
  target : 0 < d.q
  reach : (N:ℝ) < (1+d.p/4/d.D)^d.r
  small : 3*d.used ≤ 2*N
  light : 12*d.D*d.used ≤ d.p*N
  enough : d.b ≤ d.p/2*d.s
  fresh : d.D*(d.b+d.marks/d.M) < d.p/4*N
  loss : 8*d.M*d.D*d.used ≤ d.p*d.marks
  many : d.q * N ≤ d.marks/4 * d.s
  spare : d.b*d.q < d.marks/4

variable {d : Sizes} {P M : V → Finset V} {q : ℝ}

variable [DecidableEq V]

structure Setting (G : SimpleGraph V) (H : Finset V) (d : Sizes) : Prop where
  bounds : Bounds d H.card
  degree : Bounded G H d.D
  expands : Expands G H d.p

structure Core (G : SimpleGraph V) (H E : Finset V) (d : Sizes) (C : Finset V) : Prop where
  sub : C ⊆ H
  off : Disjoint C E
  large : H.card ≤ 2*C.card
  lost : d.M * (((H.card:ℝ) - C.card)) ≤ d.marks/2
  diam : Diameter G C (2*d.r)

theorem Setting.find_core (g : Setting G H d) (s : E ⊆ H) (l : E.card ≤ d.used) :
    ∃ C, Core G H E d C := by
  have h := g.bounds
  have u : (E.card:ℝ) ≤ d.used := by exact_mod_cast l
  have e := core g.expands h.expand g.degree s
    ((Nat.mul_le_mul_left 3 l).trans h.small)
    ((mul_le_mul_of_nonneg_left u (mul_nonneg (by norm_num) h.bound.le)).trans h.light)
  obtain ⟨X,b,a,c,t,p⟩ := e
  have eq := compl_card b
  refine ⟨H \ X,sdiff_subset,?_,by omega,?_,?_⟩
  · exact disjoint_left.mpr fun _ m z => (mem_sdiff.mp m).2 (a z)
  · have j := c.trans (mul_le_mul_of_nonneg_left u (mul_nonneg (by norm_num) h.bound.le))
    rw [show (H.card:ℝ) - (H \ X).card = X.card by linarith only [complement b]]
    apply le_of_mul_le_mul_left _ h.expand
    linarith only [h.loss,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α := ℝ) d.M)]
  · exact p.diameter (div_nonneg h.expand.le (by norm_num)) (g.degree.sub sdiff_subset) h.bound
      ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans_lt h.reach)

end
end AHC.Cells
