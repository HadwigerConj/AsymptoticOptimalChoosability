import AsymptoticHadwiger.NamedMinor

namespace AHC.State
open Finset AHC.Path
noncomputable section

/-- Quantitative form of the parameters of Section 2. -/
structure Params where
  t : ℕ
  R : ℕ
  u : ℝ
  q : ℝ
  θ : ℝ
  ρ : ℝ
  β : ℝ
  ξ : ℝ
  τ : ℝ
  L : ℝ
  hq : 0 ≤ q
  one : q ≤ 1
  ht : 0 ≤ θ
  small : θ * R < 1
  hb : 0 < β
  hx : 0 ≤ ξ
  ha : 0 ≤ τ
  hu : 0 < u
  hl : 2 ≤ L

structure Data where
  O : Names
  L : Names
  A : Names
  G : SimpleGraph ℕ
  J : ℕ → ℕ → Prop
  marks : Finset (ℕ × ℕ)
  cert : Names
  E : Images
  w : ℕ → ℝ

def Data.live (d : Data) := d.O ∪ d.L

/-- Last-vertex formulation of the ordering condition on the labels. -/
def Sparse (t : ℕ) (L : Names) (J : ℕ → ℕ → Prop) : Prop :=
  ∀ S ⊆ L, S.Nonempty → ∃ v ∈ S, ∃ B : Names, B.card < t ∧
    ∀ y ∈ S, J v y → y ∈ B

structure Row (p : Params) (d : Data) (Q : Names) : Prop where
  sub : Q ⊆ d.live
  edge : ∀ x ∈ Q, x ∈ d.O → ∀ y ∈ Q, y ∈ d.O ∪ d.A → ¬d.G.Adj x y
  label : ∀ x ∈ Q, x ∈ d.L → ∀ y ∈ Q, y ∈ d.L → ¬d.J x y
  mark : ∀ e ∈ d.marks, e.1 ∈ Q → e.2 ∉ Q
  pass : Pass p.q p.θ d.E Q

/-- Each marked pair is stored with a label first. The dual weights are
part of the data, so comparison permits every feasible dual. -/
structure Valid (p : Params) (F : SimpleGraph ℕ) (U : Names) (d : Data) : Prop where
  model : Nonempty (Named F U d.G d.live)
  disj : Disjoint d.O d.L
  active : d.A ⊆ d.L
  symm : ∀ x ∈ d.L, ∀ y ∈ d.L, d.J x y → d.J y x
  actual : ∀ x ∈ d.L, ∀ y ∈ d.L, d.J x y → d.G.Adj x y
  clique : ∀ x ∈ d.A, ∀ y ∈ d.A, x ≠ y → d.J x y
  sparse : Sparse p.t d.L d.J
  marks : ∀ e ∈ d.marks, e.1 ∈ d.L ∧ e.2 ∈ d.live ∧ e.1 ≠ e.2 ∧
    (e.2 ∈ d.L ∨ e.1 ∉ d.A)
  cert : ∀ v ∈ d.cert, v ∈ U ∧ v ∉ d.live ∧ p.ρ < incidence p.q v d.E
  images : ∀ I ∈ d.E, I ⊆ U ∧ 2 ≤ I.card ∧ I.card ≤ p.R
  nn : ∀ v ∈ d.live, 0 ≤ d.w v
  dual : ∀ Q, Row p d Q → ∑ x ∈ Q, d.w x ≤ 1

def score (p : Params) (U : Names) (d : Data) : ℝ :=
  (∑ x ∈ d.L, d.w x) + (∑ x ∈ d.O, d.w x) / p.L +
  p.β * (2 * (U.card : ℝ) - d.live.card - d.O.card - cost p.q d.E) +
  2 * d.cert.card - p.ξ * d.marks.card - p.τ * d.A.card

structure Extremal (p : Params) (F : SimpleGraph ℕ) (U : Names) (d : Data) : Prop
    extends Valid p F U d where
  minor : HadAtMost F p.t
  maximum : ∀ d', Valid p F U d' → score p U d' ≤ score p U d

/-- Both tests contract insert a T to a and identify insert a Y in each image. -/
structure Move (p : Params) (d : Data) (T Y : Names) (a : ℕ) : Prop where
  sub : T ⊆ d.O
  inside : Y ⊆ T
  ne : Y.Nonempty
  root : a ∈ Y ∨ a ∈ d.A
  row : Row p d (insert a Y)
  joined : Joined d.G (insert a T)
  touch : ∀ i ∈ d.A, a ≠ i → ∃ x ∈ insert a T, d.G.Adj x i

def foldMarks (M : Finset (ℕ × ℕ)) (T P : Names) (a : ℕ) :=
  (M.filter fun e => e.2 ∉ T ∨ e.2 ∈ P).image fun e => (e.1,identify P a e.2)

def foldWeight (w : ℕ → ℝ) (P : Names) (a v : ℕ) :=
  if v = a then ∑ x ∈ P, w x else w v

def foldState (d : Data) (T Y : Names) (a : ℕ) : Data where
  O := d.O \ T
  L := insert a d.L
  A := insert a d.A
  G := shrink d.G a (insert a T)
  J x y := (x ∈ d.L ∧ y ∈ d.L ∧ d.J x y) ∨
    (x ∈ insert a d.A ∧ y ∈ insert a d.A ∧ x ≠ y)
  marks := foldMarks d.marks T (insert a Y) a
  cert := d.cert
  E := contract (insert a Y) a d.E
  w := foldWeight d.w (insert a Y) a

end
end AHC.State
