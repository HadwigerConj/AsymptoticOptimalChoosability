import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.RowOverlap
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


/-- The configuration and the surviving row at the start of Lemma 20.
The actual misses of the first copy are retained in the projection
for both copies. The effective profiles agree across the two copies. -/
structure RowCopy (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C T : Names) (J : Set ℕ) (v : ℕ) (g l : ℝ) where
  S : Names
  P : Names
  W : Names
  f : ℕ → ℕ
  n : ℕ
  i : ℕ
  j : ℕ
  u : ℕ
  I₀ : Names
  I₁ : Names
  I₂ : Names
  H : ℝ
  M : ℝ
  ω : ℝ
  labels : Set ℕ
  config : Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H l M ω g
  pos : 0 < H
  gain : excess p d (S.erase j) (I₀.erase (f 0)) = -l
  minimum : ∀ B ⊆ C, Sampled d p.q y B → Joined d.G B → Path.Meets L ↑d.A B → P.card ≤ B.card
  size : S.card + 3 ≤ ⌈6/δ⌉₊
  col : ∃ c, Proper d.G (insert (f n) W) c
  mates : ∀ x ∈ T, ∃ u₁ u₂, EndMates p d y L C P (f 0) (f n) x u₁ u₂
  member : Substitute p d y L C S (f 0) v
  small : rounded p d v ≤ rounded p d (f 0)
  row : Surviving p d y L C S T (f 0) v labels

namespace RowCopy
variable (c : RowCopy p d y δ L C T J' v g l₀)

def atStart := adjacentSet d T (c.f 0)

def contact := ∃ x ∈ T, ∃ u ∈ (parity c.f c.n 0).erase (c.f 0), d.G.Adj u x

def conclusions :=
  (misses d c.S ∪ J' ⊆ c.labels → ∃ i ∈ misses d c.S, ∀ t ∈ c.atStart, ¬L i t) ∧
  g < rounded p d v ∧
  (¬c.contact →
    (p.L-1) * (∑ t ∈ T \ c.atStart, rounded p d t) < rounded p d v - g ∧
    (∀ x ∈ T, ∀ u ∈ c.I₀.erase (c.f 0), ¬d.G.Adj u x))

open Filter

theorem estimates_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C T : Names} {J : Set ℕ} {v : ℕ} {g l : ℝ}
      (c : RowCopy p d y δ L C T J v g l), c.conclusions := by
  filter_upwards [rates₀.big,rates₀.room hd hs,route_of_rates hd hs rates₀,substitutes_lemma_of_rates hd hs rates₀,
    connections_of_rates hd hs rates₀] with t big room rt subs conn
  intro ht p y F U d vld small L C T J v g l c
  have sz := (scale_budget hd hs ht big small).2.2.2.2.2
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have s := c.config
  have rm : Room p := room ht
  have app (k : ℕ) (h : RouteData p d y L C c.P c.W J c.f c.n c.j v c.i k) :=
    (rt ht vld small s.setup h).2.2
  have info := s.info test vld rm app c.member
  refine ⟨fun keep => s.row_miss c.row test vld rm c.gain c.pos keep c.size
    (subs ht vld small s),info.heavy,?_⟩
  intro no
  have avoid (x) (h : x ∈ T) (u) (m : u ∈ (parity c.f c.n 0).erase (c.f 0)) (e : d.G.Adj u x) :
      False := no ⟨x,h,u,m,e⟩
  obtain ⟨k,_,priv,miss⟩ := s.missed test vld rm
  have ne : c.f c.n ≠ c.f 0 := fun e => (Nat.ne_of_gt s.path.len)
    (s.path.line.inj c.n le_rfl 0 (Nat.zero_le _) e)
  have even : c.f c.n ∈ parity c.f c.n 0 := in_parity.mpr ⟨_,le_rfl,
    even_length (s.path.line.number s.path.growth s.path.len s.path.left s.path.right).toHyp,rfl⟩
  have none (x) (h : x ∈ T) : ¬d.G.Adj x c.j ∧ ∀ t ∈ c.W, ¬d.G.Adj t x := by
    have prev := conn ht vld small s c.minimum (by have := c.size; omega) c.col
      c.member c.small (c.row.extra x h) (c.row.pair x h) (c.mates x h)
    by_cases a : L k x
    · have off := prev.1 (c.row.omitted x h) ⟨k,priv,miss,a⟩ (Or.inl (c.row.adjacent x h))
      have no : c.j ≠ c.f 0 := fun b => s.out (b ▸ s.path.line.inside 0 (Nat.zero_le _))
      exact ⟨fun e => off _ (mem_erase.mpr ⟨no,s.js⟩) e.symm,
        fun t m => off _ (mem_erase.mpr ⟨fun eq => disjoint_right.mp s.dis m
          (mem_insert_of_mem (eq ▸ s.path.line.inside 0 (Nat.zero_le _))),s.ws m⟩)⟩
    have b := prev.2 (c.row.adjacent x h).symm ⟨k,priv,miss,a⟩
    exact ⟨fun e => avoid x h _ (mem_erase.mpr ⟨ne,even⟩) (b.2.2 e).symm,b.1⟩
  refine ⟨s.row_difference c.row test vld rm c.member info avoid none,?_⟩
  intro x h u b
  obtain ⟨n,k⟩ := mem_erase.mp b
  exact (mem_union.mp (s.even0 k)).elim
    (fun t => avoid x h _ (mem_erase.mpr ⟨n,t⟩)) ((none x h).2 u)

theorem estimates (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C T : Names} {J : Set ℕ} {v : ℕ} {g l : ℝ}
      (c : RowCopy p d y δ L C T J v g l), c.conclusions :=
  estimates_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end RowCopy
end
end AHC.State.Sample
