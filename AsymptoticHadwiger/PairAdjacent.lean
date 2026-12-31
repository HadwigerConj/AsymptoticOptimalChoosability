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

variable {H₀ l₀ m₀ ω : ℝ} {S₀ S₁ S₂ I₀ I₁ I₂ : Names}

/-- Both versions of the adjacency argument use the same three fixed rows.
The first two omit u, and the third contains the chosen representative. -/
theorem NeighbourPair.adjacent (pair : NeighbourPair d C u x v)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sub : C ⊆ d.O)
    (budget : PairBudget p d y C x v {I₀.erase u,I₁.erase u,insert i I₂})
    (gains : SubstituteBounds (p.L-1) (rounded p d u) (excess p d S₀ I₀)
      H₀ l₀ g m₀ ω (rounded p d j))
    (eq : g = max (excess p d S₀ I₀) (excess p d S₁ I₁))
    (xg : g < rounded p d x) (vg : g < rounded p d v)
    (uj : j ∈ S₀) (u₀ : u ∈ I₀) (u₁ : u ∈ I₁)
    (first : PairDesignation p d y C u x v S₀ (I₀.erase u) ∅)
    (touch : d.G.Adj x j ∨ d.G.Adj v j →
      PairDesignation p d y C u x v (S₀.erase j) (I₀.erase u) ∅)
    (next : ¬d.G.Adj x j → ¬d.G.Adj v j →
      PairDesignation p d y C u x v S₁ (I₁.erase u) ∅)
    (last : rounded p d x < (p.L-1)*m₀ → rounded p d v < (p.L-1)*m₀ →
      rounded p d x < (p.L-1)*rounded p d u → rounded p d v < (p.L-1)*rounded p d u →
      PairDesignation p d y C u x v S₂ I₂ {i})
    (odd : excess p d S₂ I₂ = -(rounded p d u+(p.L-1)*ω)) :
    d.G.Adj x v := by
  by_contra no
  by_cases hit : d.G.Adj x j ∨ d.G.Adj v j
  · have h := (touch hit).swap pair no test vld room sub budget (by simp) u₀
    apply gains.touching xg vg
    unfold excess at *
    linarith only [h,add_sum_erase S₀ (rounded p d) uj]
  push Not at hit
  have left := first.swap pair no test vld room sub budget (by simp) u₀
  have right := (next hit.1 hit.2).swap pair no test vld room sub budget (by simp) u₁
  have b : (p.L-1)*(rounded p d x+rounded p d v)+g < (1+(p.L-1))*rounded p d u := by
    rw [eq,add_max,show 1+(p.L-1)=p.L by ring]
    exact max_lt left right
  obtain ⟨xm,xa⟩ := gains.pair vg b
  rw [add_comm (rounded p d x)] at b
  obtain ⟨vm,va⟩ := gains.pair xg b
  have h := (last xm vm xa va).bound pair no test vld room sub budget (by simp)
  rw [odd] at h
  exact gains.odd_test xg vg (by linarith only [h])
end
end AHC.State.Sample
