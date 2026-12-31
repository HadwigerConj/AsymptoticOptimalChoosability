import AsymptoticHadwiger.RouteData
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

namespace RouteData
variable (s : RouteData p d y L C P W J' f n x v i j)
include s

theorem full_bound (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (prof : ProfileRules p d y C L)
    (mn : MinimumFor d.G L (↑d.A) P v) (inc : ∀ a, L a (f 0) → L a v)
    (cover : ∀ a, PrivateAt L P (f n) a → L a x ∨ L a v)
    (sub : X ∪ Y ⊆ insert v W) (xy : Disjoint X Y) (vx : v ∈ X)
    (xi : d.G.IsIndepSet ↑(insert (f n) X)) (con : Joined d.G (insert (f n) (X ∪ Y))) :
    (p.L-1)*rounded p d (f n) + (1+(p.L-1))*(∑ u ∈ X, rounded p d u) <
      rounded p d (f 0) + (rounded p d x +
        ((∑ u ∈ X, rounded p d u) + ∑ u ∈ Y, rounded p d u)) := by
  have m := mem_insert_self x P
  have out := disjoint_left.mp s.dis m
  have dis := s.dis.mono (subset_insert _ _) sub
  have t : insert x (X ∪ Y) ⊆ insert x P ∪ insert v W :=
    insert_subset (mem_union_left _ m) (sub.trans subset_union_right)
  have d' : Disjoint P (insert x (X ∪ Y)) := by
    exact disjoint_left.mpr fun _ a b => disjoint_left.mp dis a
      ((mem_insert.mp b).resolve_left (fun e => s.out (e ▸ a)))
  have j' := con.add (mem_insert_self _ _) s.bx
  rw [insert_comm] at j'
  have vt : v ∈ insert x (X ∪ Y) := mem_insert_of_mem (mem_union_left Y vx)
  have hit (u) (a : u ∈ ({f 0,f n} : Names)) (l) (h : PrivateAt L P u l) :
      ∃ t ∈ insert x (X ∪ Y), L l t := by
    rcases mem_insert.mp a with rfl|b
    · exact ⟨v,vt,inc _ h.1⟩
    obtain rfl := mem_singleton.mp b
    exact (cover l h).elim (fun a => ⟨x,mem_insert_self _ _,a⟩) (fun a => ⟨v,vt,a⟩)
  have cross (u) (a : u ∈ (parity f n 0).erase (f 0)) (t) (b : t ∈ X)
      (e : d.G.Adj u t) : False := by
    by_cases eq : u = f n
    · exact xi (mem_insert_self _ _) (mem_insert_of_mem b) (eq ▸ e.ne) (eq ▸ e)
    obtain ⟨k,h,_,rfl⟩ := in_parity.mp (mem_erase.mp a).2
    have w := (mem_insert.mp (sub (mem_union_left _ b))).resolve_left
      (fun z => path.no_even_contact mn inc _ a (z ▸ e))
    exact s.off _ (mem_insert_of_mem (mem_erase.mpr ⟨eq,path.line.inside k h⟩)) _ w e
  have small : P ∪ insert x (X ∪ Y) ⊆ insert x P ∪ insert v W :=
    union_subset ((subset_insert x P).trans subset_union_left) t
  have b := path.reconnect_bound test vld room prof (t.trans s.sub) (s.sample.mono small)
    d' j' vt s.av (fun u m => s.good _ (insert_subset_insert _ sub m)) hit
    (subset_union_left.trans (subset_insert _ _)) (xi.mono
      (show (↑X : Set ℕ) ⊆ ↑(insert (f n) X) from subset_insert _ _)) cross
  rwa [sum_insert (fun h => out (sub h)), sum_union xy] at b
end RouteData
end
end AHC.State.Sample
