import AsymptoticHadwiger.OldWeight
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


theorem moved_miss (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (mv : MovedPath p d y δ L C P S N (f 0) v j J')
    (member : Substitute p d y L C S (f 0) v)
    (info : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g)
    (small : rounded p d v ≤ rounded p d (f 0))
    (sample : Sampled d p.q y ((S ∪ N) ∪ T)) (dis : Disjoint (S ∪ N) T)
    (clean : ∀ t ∈ T, t ∉ exceptions d p.q y {v})
    (pieces : ∀ t ∈ T, Additional p d y C S t ∧ ¬Substitute p d y L C S (f 0) t ∧
      ∀ b ∈ S.erase (f 0), ¬d.G.Adj b t)
    (join : Joined d.G (insert v T)) :
    ∃ l ∈ misses d N, ∀ t ∈ T, ¬L l t := by
  by_contra! cover
  obtain ⟨x,hx,edge,all⟩ := mv.first.repaired test vld room
    (sample.mono (union_subset_union subset_union_right Subset.rfl))
    (dis.mono_left subset_union_right) (fun _ m => (pieces _ m).1.inside) clean
    (fun _ h _ m => (pieces _ m).2.2 _ (mv.fixed h)) join cover
  obtain ⟨extra,out,off⟩ := pieces _ hx
  have nx : x ∉ N := fun h => disjoint_left.mp dis (mem_union_right _ h) hx
  have sub : insert x N ⊆ (S ∪ N) ∪ T :=
    insert_subset (mem_union_right _ hx) (subset_union_right.trans subset_union_left)
  have low := mv.second_gain test vld room (sample.mono sub) nx extra.inside
    (clean _ hx) edge off all
  have priv := mv.all_private test vld room (sample.mono sub) nx extra.inside
    (clean _ hx) edge off all
  have far (b) (hb : b ∈ S) : ¬d.G.Adj b x := by
    by_cases e : b = f 0
    · subst b
      exact fun h => out (s.in_family extra h priv)
    exact off b (mem_erase.mpr ⟨e,hb⟩)
  have base : insert x (insert v S) ⊆ (S ∪ N) ∪ T :=
    insert_subset (mem_union_right _ hx) (insert_subset
      (mem_union_left _ (mem_union_right _ mv.first.at_end)) (subset_union_left.trans subset_union_left))
  exact (s.old_upper test vld room member info small extra edge far (sample.mono base)).not_ge low.le
end Designations
end
end AHC.State.Sample
