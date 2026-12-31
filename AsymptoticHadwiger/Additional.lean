import AsymptoticHadwiger.Route
import AsymptoticHadwiger.PairGain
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


/-- A vertex outside all exceptional sets meeting the configuration. -/
structure Additional (p : Params) (d : Data) (y : ℝ) (C S : Names) (x : ℕ) : Prop where
  inside : x ∈ C
  out : x ∉ S
  sample : Sampled d p.q y (insert x S)
  safe : x ∉ exceptions d p.q y S

namespace Additional
variable (extra : Additional p d y C S x)
include extra

theorem actual (prof : ProfileRules p d y C L) (path : FirstPath d p.q y L P f n w r)
    (ps : P ⊆ S) (m : i ∈ misses d P) (seen : L i x) : d.G.Adj x i := by
  obtain ⟨u,b,e⟩ := path.full i m.1
  have z : u ∈ exceptional d p.q y i := by_contra fun k =>
    m.2 u b (path.actual i m.1 u b e k)
  exact prof.actual x extra.inside i seen (avoids extra.safe m.1 ⟨u,ps b,z⟩)

theorem full (prof : ProfileRules p d y C L) (path : FirstPath d p.q y L P f n w r)
    (pt : P ⊆ T) (ts : T ⊆ S) (seen : ∀ i ∈ misses d T, L i x) :
    ∀ i ∈ d.A, ∃ u ∈ insert x T, d.G.Adj u i := by
  intro i lab
  by_cases m : ∃ u ∈ T, d.G.Adj u i
  · obtain ⟨u,a,e⟩ := m
    exact ⟨u,mem_insert_of_mem a,e⟩
  push Not at m
  exact ⟨x,mem_insert_self _ _,extra.actual prof path (pt.trans ts)
    ⟨lab,fun _ b => m _ (pt b)⟩ (seen _ ⟨lab,m⟩)⟩

theorem delete_full (prof : ProfileRules p d y C L) (path : FirstPath d p.q y L P f n w r)
    (sub : S ⊆ C) (pt : P ⊆ S.erase j) (seen : ∀ i ∈ misses d S, L i x)
    (replace : ∀ i, L i j → L i x) :
    ∀ i ∈ d.A, ∃ u ∈ insert x (S.erase j), d.G.Adj u i := by
  apply extra.full prof path pt (erase_subset _ _)
  intro i m
  by_cases e : ∃ u ∈ S, d.G.Adj u i
  · obtain ⟨u,b,a⟩ := e
    have eq : u = j := by_contra fun k => m.2 u (mem_erase.mpr ⟨k,b⟩) a
    exact replace i (eq ▸ prof.sees u (sub b) i m.1 a)
  push Not at e
  exact seen i ⟨m.1,e⟩

theorem single_bound (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (ts : T ⊆ S) (j : Joined d.G T) (touch : ∃ a ∈ T, d.G.Adj a x)
    (full : ∀ i ∈ d.A, ∃ u ∈ insert x T, d.G.Adj u i)
    (sub : I ⊆ T) (ind : d.G.IsIndepSet ↑I) :
    excess p d T I < rounded p d x := by
  obtain ⟨a,m,e⟩ := touch
  have k := test.full_factor vld room (extra.sample.mono (insert_subset_insert _ ts))
    (j.add m e) full (sub.trans (subset_insert _ _)) ind
  rw [sum_insert (fun b => extra.out (ts b)),show 1+(p.L-1)=p.L by ring] at k
  exact sub_lt_iff_lt_add.mpr k

end Additional
end
end AHC.State.Sample
