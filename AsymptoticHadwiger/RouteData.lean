import AsymptoticHadwiger.RouteOdd
import AsymptoticHadwiger.RouteTests
import AsymptoticHadwiger.LightPiece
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

variable {X Y' : Names} {h₀ : ℕ}

/-- Section 7, with x the partial vertex, v the neighbour at the
opposite end, i the chosen label and j the representative at f 0. -/
structure RouteData (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C P W : Names) (J : Set ℕ) (f : ℕ → ℕ) (n x v i j : ℕ) : Prop where
  sub : insert x P ∪ insert v W ⊆ C
  sample : Sampled d p.q y (insert x P ∪ insert v W)
  out : x ∉ P
  dis : Disjoint (insert x P) (insert v W)
  attach : ∀ u ∈ P.erase (f n), d.G.Adj u x ↔ u = f (n-1)
  bx : d.G.Adj (f n) x
  inc : ∀ u, L u x → L u (f n)
  partialEnd : ∃ u, PrivateAt L P (f n) u ∧ ¬L u x
  priv : PrivateAt L P (f n) i
  safe : ∀ u ∈ insert x P ∪ insert v W, u ∉ exceptional d p.q y i
  con : Joined d.G W
  bw : ∃ u ∈ W, d.G.Adj u (f n)
  vw : ∃ u ∈ W, d.G.Adj u v
  av : d.G.Adj (f 0) v
  off : ∀ u ∈ insert x (P.erase (f n)), ∀ t ∈ W, ¬d.G.Adj u t
  miss : ∀ u ∈ W, ¬L i u
  rep : j ∈ J
  start : PrivateAt L P (f 0) j
  seen : L j v
  avoid : ∀ u ∈ W, ¬L j u
  good : ∀ u ∈ insert x (insert v W), u ∉ exceptions d p.q y P

namespace RouteData
variable (s : RouteData p d y L C P W J' f n x v i j)
include s

theorem smaller : insert x (insert v P) ⊆ C := by
  apply Subset.trans _ s.sub
  intro t a
  simp only [mem_insert,mem_union] at *
  tauto

theorem sides (path : FirstPath d p.q y L P f n (rounded p d) r)
    (g : Growth d.G (insert x P ∪ insert v W) (rounded p d) (restricted L (insert i J')) r)
    (one : ∃ a ∈ insert i J', PrivateAt L P (f n) a ∧ ∀ u ∈ insert v W, ¬L a u) :
    ∃ X Y, X ∪ Y ⊆ insert v W ∧ Disjoint X Y ∧ v ∈ X ∧
      d.G.IsIndepSet ↑(insert (f n) X) ∧ d.G.IsIndepSet ↑Y ∧
      Joined d.G (insert (f n) (X ∪ Y)) ∧ Joined d.G (insert (f n) ((X ∪ Y).erase v)) := by
  let J := insert i J'
  have b := path.line.inside n le_rfl
  have m : f n ∈ insert x P := mem_insert_of_mem b
  have sub := insert_subset (mem_union_left (insert v W) m)
    (show insert v W ⊆ insert x P ∪ insert v W from subset_union_right)
  obtain ⟨t,w,e⟩ := s.vw
  obtain ⟨u,a,h⟩ := s.bw
  obtain ⟨l,k,priv,no⟩ := one
  have ne : f n ≠ f 0 := fun eq => (Nat.ne_of_gt path.len)
    (path.line.inj _ le_rfl 0 (Nat.zero_le _) eq)
  refine (g.restrict sub).route_sides ((s.con.add w e).add (mem_insert_of_mem a) h)
    (mem_insert_self _ _) (disjoint_left.mp s.dis m)
    ⟨⟨l,k⟩,priv.1,fun t r z => (mem_insert.mp r).resolve_right fun q => no _ q z⟩
    ⟨⟨j,Set.mem_insert_of_mem i s.rep⟩,s.seen,?_⟩
  intro t r z
  have a := (mem_insert.mp r).resolve_left fun eq => ne (s.start.2 _ b (eq ▸ (show L j t from z)))
  exact (mem_insert.mp a).resolve_right fun q => s.avoid _ q z

end RouteData
end
end AHC.State.Sample
