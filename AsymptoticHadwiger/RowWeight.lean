import AsymptoticHadwiger.PrivateTests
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

variable {A' : Set ℕ}
namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

variable (row : Surviving p d y L C S T (f 0) v A')
include row

/-- Apply fullness to a configuration extended by v and part of its row. -/
theorem full_row
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (ev : Additional p d y C S v) (av : d.G.Adj (f 0) v)
    (zs : Z ⊆ S) (con : Joined d.G Z) (az : f 0 ∈ Z)
    (full : FullAfter d Z v)
    (isub : I ⊆ Z) (ind : d.G.IsIndepSet ↑I)
    (sub : K ⊆ T) (off : ∀ u ∈ I, ∀ x ∈ K, ¬d.G.Adj u x) :
    (p.L-1) * (∑ t ∈ K, rounded p d t) < rounded p d v - excess p d Z I := by
  have sam := s.sampled.mono (isub.trans zs)
  have fixed := test.row sam ind (by linarith only [test.card vld sam ind,test.limit]) vld.toValid
  have pass := row.plain I ((isub.trans zs).trans (subset_insert _ _)) fixed K sub
  have con' := (con.add az av).attach_many (mem_insert_self _ _)
    (fun t m => row.adjacent _ (sub m))
  have ins := (insert_subset ev.inside (zs.trans s.inside)).trans s.setup.rules.sub
  have ord : K ⊆ d.O := fun _ h => s.setup.rules.sub (row.extra _ (sub h)).inside
  have all : Supports p d y (insert v Z ∪ K) (I ∪ K) ∅ := by
    refine Or.inl ⟨rfl,fun i m => ?_⟩
    obtain ⟨t,a,b⟩ := full i m
    exact ⟨_,mem_union_left _ a,b⟩
  have b := all.bound test vld room (union_subset ins ord) con'
    (union_subset_union (isub.trans (subset_insert _ _)) Subset.rfl)
    (independent_across ind (row.indep.mono sub) off) (Or.inr (by rwa [empty_union]))
  have dis : Disjoint (insert v Z) K := by
    refine disjoint_right.mpr fun x m t => ?_
    exact (row.extra x (sub m)).out (zs ((mem_insert.mp t).resolve_left
      (row.adjacent _ (sub m)).ne.symm))
  rw [sum_union dis,sum_union (dis.mono_left (isub.trans (subset_insert _ _))),
    sum_insert (fun m => ev.out (zs m))] at b
  unfold excess
  linarith only [b]

theorem row_difference
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (member : Substitute p d y L C S (f 0) v)
    (info : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g)
    (avoid : ∀ x ∈ T, ∀ t ∈ (parity f n 0).erase (f 0), ¬d.G.Adj t x)
    (none : ∀ x ∈ T, ¬d.G.Adj x j ∧ ∀ t ∈ W, ¬d.G.Adj t x) :
    (p.L-1) * (∑ t ∈ T \ adjacentSet d T (f 0), rounded p d t) < rounded p d v - g := by
  let K := T \ adjacentSet d T (f 0)
  have sub : K ⊆ T := sdiff_subset
  have off (t) (m : t ∈ insert j (parity f n 0 ∪ W)) (x) (h : x ∈ K) : ¬d.G.Adj t x := by
    intro e
    obtain ⟨b,a⟩ := mem_sdiff.mp h
    rcases mem_insert.mp m with rfl|u
    · exact (none x b).1 e.symm
    rcases mem_union.mp u with z|z
    · have ne : t ≠ f 0 := fun q => a (mem_filter.mpr ⟨b,q ▸ e⟩)
      exact avoid x b _ (mem_erase.mpr ⟨ne,z⟩) e
    exact (none x b).2 _ z e
  obtain ⟨ev,av,_⟩ := member
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have h := s.full_row row test vld room ev av Subset.rfl s.conn (s.ps a)
    info.full (s.first.trans (erase_subset _ _)) s.ind0 sub
    (fun _ m => off _ (mem_insert_of_mem (s.even0 m)))
  have k := s.full_row row test vld room ev av (erase_subset _ _) s.drop (s.pu a)
    info.drop s.second s.ind1 sub (fun _ m => off _ (s.even1 m))
  rw [s.maximum]
  rcases le_total (excess p d S I₀) (excess p d (S.erase u) I₁) with e|e
  · rwa [max_eq_right e]
  rwa [max_eq_left e]
end Designations
end
end AHC.State.Sample
