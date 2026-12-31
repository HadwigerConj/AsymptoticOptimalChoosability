import AsymptoticHadwiger.ProfileCut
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


def EndCandidate (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (P : Names)
    (u v x : ℕ) :=
  x ∉ P ∧ Sampled d q y (insert x P) ∧ SharesAt L P u x ∧
    ∀ t ∈ P.erase u, d.G.Adj t x ↔ t = v

structure PieceSample (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop)
    (P W S : Names) (u x : ℕ) : Prop where
  sub : S ⊆ W
  sampled : Sampled d q y (insert x (P ∪ S))
  joined : Joined d.G S
  reach : ∃ t ∈ S, d.G.Adj t u
  link : ∃ t ∈ S, d.G.Adj t x
  all : ∀ i ∈ d.A, (∃ t ∈ W, L i t) → ∃ t ∈ S, L i t

structure LightSetup (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P : Names) (J : Set ℕ) (k : ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop where
  rate : p.L - 1 = 1 + δ
  pos : 0 < δ
  rules : ProfileRules p d y C L
  pat : Patterns d L C J k
  safe : ∀ i ∈ J, ∀ x ∈ C, x ∉ exceptional d p.q y i
  small : P.card + 1 ≤ k
  sub : P ⊆ C
  first : FirstPath d p.q y L P f n (rounded p d) (1+δ)
  minimum : ∀ x ∈ C, Sampled d p.q y (insert x P) → MinimumFor d.G L (↑d.A) P x

theorem LightSetup.candidate (l : LightSetup p d y δ L C P J' k f n)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (inside : W ⊆ C) (xc : x ∈ C) (s : PieceSample d p.q y L P W S (f n) x)
    (priv : PrivateAt L P (f n) i) (seen : ∃ u ∈ W, L i u)
    (light : ∀ t ∈ W, rounded p d t < δ*rounded p d (f n)/3)
    (touch : x ∈ parity f n 1 ∨ ∃ v ∈ parity f n 1, d.G.Adj v x) (ne : f n ≠ x) :
    EndCandidate d p.q y L P (f n) (f (n-1)) x ∧
      ∀ j, (∃ u ∈ W, L j u) → L j x := by
  have sub := s.sub.trans inside
  have sc := s.sampled.mono (insert_subset_insert x (show P ⊆ P ∪ S from subset_union_left))
  have g := l.rules.rep_growth test vld room (by linarith only [l.pos,l.rate]) s.sampled
    (insert_subset xc (union_subset l.sub sub)) l.pat.active l.safe
  rw [l.rate] at g
  have sample : LightSample d.G (rounded p d) (restricted L J') δ P S (f n) x :=
    ⟨g,s.joined,s.reach,s.link,fun t m => light t (s.sub m)⟩
  have hit (j) (h : ∃ u ∈ W, L j u) : ∃ u ∈ S, L j u := by
    obtain ⟨u,m,e⟩ := h
    exact s.all j (l.rules.active u (inside m) j e) ⟨u,m,e⟩
  obtain ⟨o,a,c,e⟩ := l.first.light_profiles l.pat l.small (l.minimum x xc sc)
    l.sub sub xc sample priv (hit i seen) touch ne
  exact ⟨⟨o,sc,a,e⟩,fun j s => c j (hit j s)⟩

theorem LightSetup.heavy (l : LightSetup p d y δ L C P J' k f n)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (cut : Boundary.NoCut p U d) (pt : 0 < p.θ)
    (fees : CutCosts p y b cost Z D) (pairs : PairTests p d Y D b)
    (inside : W ⊆ C) (priv : PrivateAt L P (f n) i) (seen : ∃ u ∈ W, L i u)
    (sub : H ⊆ W) (ne : H.Nonempty) (keep : f (n-1) ∉ H) (ext : f (n-1) ∉ Z)
    (outside : ∀ x ∈ fringe d H Z, x ∈ C ∧ f n ≠ x ∧
      (x ∈ parity f n 1 ∨ ∃ v ∈ parity f n 1, d.G.Adj v x) ∧
      (∃ S, PieceSample d p.q y L P W S (f n) x) ∧
      (EndCandidate d p.q y L P (f n) (f (n-1)) x → x ∈ Y)) :
    ∃ u ∈ W, δ*rounded p d (f n)/3 ≤ rounded p d u := by
  by_contra! light
  have c (x) (m : x ∈ fringe d H Z) := (outside x m).1
  have a (x) (m : x ∈ fringe d H Z) :
      EndCandidate d p.q y L P (f n) (f (n-1)) x ∧
      ∀ j, (∃ u ∈ W, L j u) → L j x := by
    obtain ⟨u,v,t,⟨S,s⟩,_⟩ := outside x m
    exact l.candidate test vld room inside u s priv seen light t v
  have xP := l.first.line.inside (n-1) (Nat.sub_le _ _)
  apply l.rules.no_cut vld cut test pt fees pairs (sub.trans inside) ne (fun x => c x)
    (fun x m => (outside x m).2.2.2.2 (a x m).1) _
    ⟨_,l.first.sample.sub xP,keep,fun m => (a _ m).1.1 xP,ext⟩
  rintro x m j ⟨u,t,e⟩
  exact (a x m).2 j ⟨u,sub t,e⟩
end
end AHC.State.Sample
