import AsymptoticHadwiger.Supports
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

/-- The same fixed test can be applied to a jointly sampled pair,
or to a pair in a row after projection at B ∪ I. -/
theorem Supports.pair_bound (h : Supports p d y (insert x (insert v S)) (insert x (insert v I)) B)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sub : S ⊆ d.O) (con : Joined d.G S) (xs : x ∈ d.O) (vs : v ∈ d.O)
    (out : x ∉ S) (away : v ∉ S) (ne : x ≠ v) (no : ¬d.G.Adj x v)
    (touch : ∃ a ∈ S, d.G.Adj a x) (touch' : ∃ a ∈ S, d.G.Adj a v)
    (isub : I ⊆ S) (ind : d.G.IsIndepSet ↑I)
    (off : ∀ u ∈ I, ¬d.G.Adj u x ∧ ¬d.G.Adj u v)
    (budget : Sampled d p.q y (insert x (insert v S)) ∨ Pass p.q p.θ d.E ((B ∪ I) ∪ {x,v})) :
    (p.L-1)*(rounded p d x+rounded p d v) + p.L*(∑ u ∈ I, rounded p d u) <
      ∑ u ∈ S, rounded p d u := by
  obtain ⟨a,l,e⟩ := touch
  obtain ⟨b,m,g⟩ := touch'
  have j := (con.add m g).add (mem_insert_of_mem l) e
  have t := insert_subset_insert x (insert_subset_insert v isub)
  have ii : d.G.IsIndepSet ↑(insert x (insert v I)) := by
    rw [← singleton_union,← singleton_union (x:=v)]
    have vi : d.G.IsIndepSet ↑({v} ∪ I : Names) := independent_across
      (by simp [SimpleGraph.IsIndepSet]) ind (by
        intro u h w r edge
        obtain rfl := mem_singleton.mp h
        exact (off _ r).2 edge.symm)
    apply independent_across (by simp [SimpleGraph.IsIndepSet]) vi
    intro u h w r edge
    obtain rfl := mem_singleton.mp h
    rcases mem_union.mp r with k|k
    · obtain rfl := mem_singleton.mp k
      exact no edge
    exact (off _ k).1 edge.symm
  have bd : Sampled d p.q y (insert x (insert v I)) ∨ Pass p.q p.θ d.E (B ∪ insert x (insert v I)) :=
    budget.imp (fun s => s.mono t) (by
      intro b
      rwa [show B ∪ insert x (insert v I) = B ∪ I ∪ {x,v} by ext; simp])
  have row := h.bound test vld room (insert_subset xs (insert_subset vs sub)) j t ii bd
  have out' : x ∉ I := fun a => out (isub a)
  rw [sum_insert (by simp [ne,out']),sum_insert (fun m => away (isub m)),
    sum_insert (by simp [ne,out]),sum_insert away] at row
  linarith only [row]
end
end AHC.State.Sample
