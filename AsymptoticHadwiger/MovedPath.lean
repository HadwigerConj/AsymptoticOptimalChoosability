import AsymptoticHadwiger.NewEnd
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

variable {l : ℕ}

/-- The two designations, after the first two vertices are replaced.
The positional assumptions concern only vertices already in the old
configuration. In particular z need not be adjacent to the partial vertex. -/
structure MovedPath (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P S N : Names) (a v j : ℕ) (J : Set ℕ) where
  Q : Names
  f : ℕ → ℕ
  n : ℕ
  I : Names
  Y : Names
  B : Names
  cost : ℝ
  H : ℝ
  first : NewEnd p d y L C N I v j cost J ⌈6/δ⌉₊
  rate : p.L-1 = 1+δ
  path : FirstPath d p.q y L Q f n (rounded p d) (p.L-1)
  start : f 0 = v
  sub : Q ⊆ N
  fixed : I.erase v ⊆ S.erase a
  evens : (parity f n 0).erase v ⊆ S.erase a
  second : B ⊆ N
  joined : Joined d.G B
  atV : v ∈ B
  inside : Y ⊆ B
  ind : d.G.IsIndepSet ↑Y
  families : ∀ l, PrivateAt L Q v l ↔ PrivateAt L P a l
  missesSecond : ∀ l ∈ misses d B, PrivateAt L Q v l
  upper : -excess p d Q ((parity f n 0).erase v) = H+cost
  low : H+2*cost < excess p d N I
  high : rounded p d v < 2 * max (excess p d N I) (excess p d B Y)

namespace MovedPath
variable {a : ℕ} (mv : MovedPath p d y δ L C P S N a v j J')
include mv
variable (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sample : Sampled d p.q y (insert x N)) (out : x ∉ N) (xc : x ∈ C)
    (clean : x ∉ exceptions d p.q y {v}) (edge : d.G.Adj v x)
    (off : ∀ t ∈ S.erase a, ¬d.G.Adj t x)
    (cover : ∀ l ∈ misses d N, L l x)
include test vld room sample out xc clean edge cover

theorem first_gain : excess p d N mv.I < rounded p d x := by
  have s := mv.first
  have full (i) (b : i ∈ d.A) : ∃ t ∈ insert x N, d.G.Adj t i := by
    by_cases e : ∃ t ∈ N, d.G.Adj t i
    · obtain ⟨t,u,l⟩ := e
      exact ⟨t,mem_insert_of_mem u,l⟩
    push Not at e
    have h : i ∈ misses d N := ⟨b,e⟩
    exact ⟨x,mem_insert_self _ _,s.rules.actual x xc i (cover i h) (s.clean_label h x clean)⟩
  have is := s.first.trans (erase_subset _ _)
  have b := test.full_factor vld room sample (s.connected.add s.at_end edge) full
    (is.trans (subset_insert _ _)) s.ind
  rw [sum_insert out,show 1+(p.L-1)=p.L by ring] at b
  exact sub_lt_iff_lt_add.mpr b

include off in
theorem all_private : ∀ l, PrivateAt L P a l → L l x := by
  intro l priv
  by_contra miss
  have large := mv.first_gain test vld room sample out xc clean edge cover
  have s := mv.first
  have pos := (s.pos.trans_le (by linarith only [s.gain,s.pos] : mv.cost ≤ excess p d N mv.I)).trans large
  have sub := insert_subset_insert x mv.sub
  have size : (insert x mv.Q).card ≤ ⌈6/δ⌉₊ := by
    have n := s.small
    have k := Nat.ceil_le_ceil (show (1:ℝ) ≤ 1+1/((p.L-1)-1) by
      have h : 0 < (p.L-1)-1 := by linarith only [s.rate]
      exact le_add_of_nonneg_right (by positivity))
    rw [Nat.ceil_one] at k
    exact (card_insert_le x mv.Q).trans ((Nat.add_le_add (card_le_card mv.sub) k).trans n)
  have gr := s.rules.effective_growth test vld room s.rate (sample.mono sub)
    (insert_subset xc (mv.sub.trans s.sub)) s.patterns s.avoid size
  have e : d.G.Adj (mv.f 0) x := mv.start.symm ▸ edge
  have o : ∀ t ∈ (parity mv.f mv.n 0).erase (mv.f 0), ¬d.G.Adj t x := by
    rw [mv.start]
    exact fun _ b => off _ (mv.evens b)
  have pr : PrivateAt L mv.Q (mv.f 0) l := by rw [mv.start]; exact (mv.families l).mpr priv
  have b := mv.path.missed_at_start gr e (fun k => out (mv.sub k)) o pr miss
  rw [mv.start,mv.upper] at b
  linarith only [b,mv.low,s.pos,large,lt_mul_of_one_lt_left pos gr.factor]

include off in
theorem second_gain : rounded p d v < 2*rounded p d x := by
  have first := mv.first_gain test vld room sample out xc clean edge cover
  have all := mv.all_private test vld room sample out xc clean edge off cover
  have full (i) (b : i ∈ d.A) : ∃ t ∈ insert x mv.B, d.G.Adj t i := by
    by_cases e : ∃ t ∈ mv.B, d.G.Adj t i
    · obtain ⟨t,u,l⟩ := e
      exact ⟨t,mem_insert_of_mem u,l⟩
    push Not at e
    have priv := mv.missesSecond i ⟨b,e⟩
    have bad : v ∈ exceptional d p.q y i := by_contra fun h => e v mv.atV
      (mv.first.rules.actual v (mv.first.sub (mv.second mv.atV)) i priv.1 h)
    exact ⟨x,mem_insert_self _ _,mv.first.rules.actual x xc i (all i ((mv.families i).mp priv))
      (avoids clean b ⟨_,mem_singleton_self _,bad⟩)⟩
  have b := test.full_factor vld room (sample.mono (insert_subset_insert x mv.second))
    (mv.joined.add mv.atV edge) full (mv.inside.trans (subset_insert _ _)) mv.ind
  rw [sum_insert (fun t => out (mv.second t)),show 1+(p.L-1)=p.L by ring] at b
  have low : excess p d mv.B mv.Y < rounded p d x := sub_lt_iff_lt_add.mpr b
  linarith only [mv.high,max_lt first low]
end MovedPath
end
end AHC.State.Sample
