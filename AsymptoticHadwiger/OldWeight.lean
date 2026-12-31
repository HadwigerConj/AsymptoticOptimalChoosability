import AsymptoticHadwiger.MovedPath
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

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


theorem old_upper (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (member : Substitute p d y L C S (f 0) v)
    (info : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g)
    (small : rounded p d v ≤ rounded p d (f 0))
    (extra : Additional p d y C S x) (edge : d.G.Adj v x)
    (off : ∀ t ∈ S, ¬d.G.Adj t x)
    (sample : Sampled d p.q y (insert x (insert v S))) :
    2 * rounded p d x < rounded p d v := by
  obtain ⟨ev,av,_⟩ := member
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have bd (Z I : Names) (sub : Z ⊆ S) (conn : Joined d.G Z)
      (az : f 0 ∈ Z) (full : FullAfter d Z v) (ins : I ⊆ Z)
      (ind : d.G.IsIndepSet ↑I) :
      (p.L-1)*rounded p d x + excess p d Z I < rounded p d v := by
    have con := (conn.add az av).add (mem_insert_self _ _) edge
    have all (k) (l : k ∈ d.A) : ∃ t ∈ insert x (insert v Z), d.G.Adj t k := by
      obtain ⟨t,m,e⟩ := full k l
      exact ⟨_,mem_insert_of_mem m,e⟩
    have ix : d.G.IsIndepSet ↑(insert x I) := by
      rw [← singleton_union]
      refine independent_across (by simp [SimpleGraph.IsIndepSet]) ind ?_
      intro t m u b e
      obtain rfl := mem_singleton.mp m
      exact off _ (sub (ins b)) e.symm
    have h := test.full_factor vld room
      (sample.mono (insert_subset_insert x (insert_subset_insert v sub))) con all
      (insert_subset_insert x (ins.trans (subset_insert _ _))) ix
    have nx : x ∉ insert v Z := fun m => extra.out (sub ((mem_insert.mp m).resolve_left edge.ne.symm))
    rw [sum_insert (fun m => extra.out (sub (ins m))),sum_insert nx,
      sum_insert (fun m => ev.out (sub m))] at h
    unfold excess
    linarith only [h]
  have b := bd S I₀ Subset.rfl s.conn (s.ps a) info.full
    (s.first.trans (erase_subset _ _)) s.ind0
  have c := bd _ _ (erase_subset _ _) s.drop (s.pu a) info.drop s.second s.ind1
  have low : (p.L-1)*rounded p d x + g < rounded p d v := by
    rw [s.maximum,add_max]
    exact max_lt b c
  have pos := (s.extra_growth test vld room extra).positive _ (mem_insert_self _ _)
  linarith only [low,small,s.gains.half,s.gains.slack,lt_mul_of_one_lt_left pos s.gains.factor]
end Designations
end
end AHC.State.Sample
