import AsymptoticHadwiger.BothCovered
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


theorem FirstPath.both_ends (s : FirstPath d p.q y L P f n (rounded p d) r)
    (h : TestBounds p y z) (v : Extremal p F U d) (room : Room p)
    (out : x ∉ P) (samp : Sampled d p.q y (insert x P))
    (eff : ∀ i ∈ d.A, L i x → x ∉ exceptional d p.q y i → d.G.Adj x i)
    (mn : MinimumFor d.G L (↑d.A) P x)
    (g : Growth d.G (insert x P) (rounded p d) L r)
    (touch : ∃ u ∈ parity f n 1, d.G.Adj u x) :
    (SharesAt L P (f 0) x → SharesAt L P (f n) x →
      FullAt d.G L P (f 0) (f 1) x ∨ FullAt d.G L P (f n) (f (n-1)) x) ∧
    (FullAt d.G L P (f 0) (f 1) x → ¬CoversAt L P (f n) x) ∧
    (FullAt d.G L P (f n) (f (n-1)) x → ¬CoversAt L P (f 0) x) := by
  obtain ⟨l,a,b⟩ := s.line.ends s.eq s.len s.growth s.left s.right
  obtain ⟨u,m,e⟩ := touch
  obtain ⟨j,t,o,rfl⟩ := in_parity.mp m
  have even : n%2 = 0 := even_length (s.line.number s.growth s.len s.left s.right).toHyp
  have ja : f j ≠ f 0 := fun eq => by have := s.line.inj j t _ (Nat.zero_le _) eq; omega
  have jb : f j ≠ f n := fun eq => by have := s.line.inj j t _ le_rfl eq; omega
  have w := s.line.inside j t
  have inner : ∃ u ∈ P, u ≠ f 0 ∧ u ≠ f n ∧ d.G.Adj u x := ⟨f j,w,ja,jb,e⟩
  have no := s.not_both h v room out samp eff mn g inner
  refine ⟨?_,fun p => no p.1,fun p k => no k p.1⟩
  intro left right
  obtain ⟨c,col⟩ := s.line.colours
  rw [s.eq] at col
  rcases l.cover_one g out col inner left right with ca|cb
  · exact Or.inl (mn.replace a.leaf a.conn (fun i _ => a.skip i)
      ⟨_,mem_erase.mpr ⟨ja,w⟩,e⟩ ca)
  exact Or.inr (mn.replace b.leaf b.conn (fun i _ => b.skip i)
    ⟨_,mem_erase.mpr ⟨jb,w⟩,e⟩ cb)

open Filter

/-- Lemma 15 with the paper's parameters. -/
theorem two_ends {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {P : Names} {f : ℕ → ℕ} {n x : ℕ},
    FirstPath d p.q y L P f n (rounded p d) (1+δ) →
    x ∉ P → Sampled d p.q y (insert x P) →
    (∀ i ∈ d.A, L i x → x ∉ exceptional d p.q y i → d.G.Adj x i) →
    MinimumFor d.G L (↑d.A) P x →
    Growth d.G (insert x P) (rounded p d) L (1+δ) →
    (∃ u ∈ parity f n 1, d.G.Adj u x) →
    (SharesAt L P (f 0) x → SharesAt L P (f n) x →
      FullAt d.G L P (f 0) (f 1) x ∨ FullAt d.G L P (f n) (f (n-1)) x) ∧
    (FullAt d.G L P (f 0) (f 1) x → ¬CoversAt L P (f n) x) ∧
    (FullAt d.G L P (f n) (f (n-1)) x → ¬CoversAt L P (f 0) x) := by
  filter_upwards [scale_large 3000,eventual_room δ hd hs] with t big room
  intro ht p y F U d v small L P f n x s
  obtain ⟨_,_,_,_,_,sz⟩ := scale_budget hd hs ht big small
  have test := test_bounds hd ht big sz
  have eq : scale t^120 = y := by unfold y; rw [scale_pow ht]; norm_num
  rw [eq] at test
  exact s.both_ends test v (room ht)
end
end AHC.State.Sample
