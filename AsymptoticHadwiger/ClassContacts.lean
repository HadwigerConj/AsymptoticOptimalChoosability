import AsymptoticHadwiger.ProfilePatterns
import AsymptoticHadwiger.SmallSample
import AsymptoticHadwiger.OptimalRows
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


theorem sampled_single (q y : ℝ) (m : x ∈ d.O) : Sampled d q y {x} := by
  refine ⟨singleton_subset_iff.mpr m,?_,?_⟩
  · intro J s
    have c := card_le_card s
    rw [card_singleton] at c
    rw [term,if_neg (fun h => by omega)]
    exact zero_lt_one
  intro J s _ i _
  exact (card_le_card (inter_subset_left.trans s)).trans (card_singleton x).le

theorem equal_edge_no_row (vld : Extremal p F U d) (room : Room p)
    (mx : x ∈ d.O) (mv : v ∈ d.O) (e : d.G.Adj x v)
    (same : rounded p d x = rounded p d v) (lab : i ∈ d.A) (adj : d.G.Adj x i)
    (row : Row p d T) (m : v ∈ T) (n : i ∈ T) : False := by
  have j : Joined d.G {x,v} := .add (.single v) (mem_singleton_self _) e.symm
  have r := row.down (insert_subset n (singleton_subset_iff.mpr m))
  have k := full_growth vld room (insert_subset mx (singleton_subset_iff.mpr mv))
    j (singleton_nonempty v) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    (Or.inr ⟨i,lab,⟨x,mem_insert_self _ _,adj⟩,r⟩)
  rw [sum_insert (by simpa using e.ne),sum_singleton,same] at k
  have pos := p.hb.trans (vld.rounded_lower room mv)
  have pc := card_pos.mpr (show ({x,v} : Names).Nonempty from ⟨x,mem_insert_self _ _⟩)
  linarith only [k,mul_le_mul_of_nonneg_right p.hl pos.le,
    mul_pos p.hb (Nat.cast_pos.mpr pc : 0 < (({x,v} : Names).card : ℝ))]

theorem TestBounds.propagate (h : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (mx : x ∈ d.O) (mv : v ∈ d.O) (e : d.G.Adj x v)
    (same : rounded p d x = rounded p d v) (lab : i ∈ d.A) (adj : d.G.Adj x i)
    (safe : v ∉ exceptional d p.q y i) : d.G.Adj v i := by
  by_contra no
  have row := h.label_row vld (sampled_single _ _ mv) (by simp [SimpleGraph.IsIndepSet])
    lab (by simpa using no) (by simpa using safe)
  exact equal_edge_no_row vld room mx mv e same lab adj row (by simp) (by simp)

/-- Contact with a class forces adjacency off the exceptional set.
Even an exceptional member cannot share a row with the label. -/
theorem Region.contact (reg : Region d W a)
    (h : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (budget : y * (p.R * p.ρ) < a)
    (same : ∀ u ∈ W, ∀ v ∈ W, rounded p d u = rounded p d v)
    (lab : i ∈ d.A) (touch : ∃ u ∈ W, d.G.Adj u i) :
    ∀ v ∈ W, (v ∉ exceptional d p.q y i → d.G.Adj v i) ∧
      ∀ T, Row p d T → v ∈ T → i ∉ T := by
  obtain ⟨u,m,e⟩ := touch
  let Z := exceptional d p.q y i
  obtain ⟨j,n⟩ := reg.robust budget Z
    (exceptional_card vld (zero_le_one.trans h.py) lab)
  have inside : u ∈ W \ Z := mem_sdiff.mpr ⟨m,fun l => (mem_filter.mp l).2.1 e⟩
  have act (x) (b : x ∈ W \ Z) : d.G.Adj x i := by
    refine j.spread (P:=fun v => d.G.Adj v i) inside e ?_ b
    intro x t v l edge p
    obtain ⟨vW,a⟩ := mem_sdiff.mp l
    have xW := (mem_sdiff.mp t).1
    exact h.propagate vld room (reg.sub xW) (reg.sub vW) edge (same _ xW _ vW) lab p a
  intro x b
  refine ⟨fun l => act x (mem_sdiff.mpr ⟨b,l⟩),?_⟩
  intro T row t l
  obtain ⟨v,m,a⟩ := n x b
  have vW := (mem_sdiff.mp m).1
  exact equal_edge_no_row vld room (reg.sub vW) (reg.sub b) a.symm (same _ vW _ b)
    lab (act _ m) row t l
end
end AHC.State.Sample
