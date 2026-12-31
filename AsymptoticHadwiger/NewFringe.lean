import AsymptoticHadwiger.BoundaryWeight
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


theorem light_fringe (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (hs : δ ≤ 0.01)
    (member : Substitute p d y L C S (f 0) v)
    (large : rounded p d (f n)/2 < rounded p d v)
    (high : ∀ t ∈ S.erase (f 0), δ*rounded p d (f n) ≤ rounded p d t)
    (heavy : ∀ t, Substitute p d y L C S (f 0) t → g < rounded p d t)
    (connect : ∀ x, Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) →
      ¬Substitute p d y L C S (f 0) x →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ L l x) →
      LightPath p d y δ L C S v x (f n) → ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x)
    (inside : ∀ t ∈ B, Additional p d y C S t ∧ ¬Substitute p d y L C S (f 0) t ∧
      ∀ b ∈ S.erase (f 0), ¬d.G.Adj b t)
    (light : ∀ t ∈ B, rounded p d t < δ*rounded p d (f n)/3)
    (seen : ∃ l, PrivateAt L S (f 0) l ∧ ∃ u ∈ B, L l u)
    (extra : Additional p d y C S x)
    (cases : Substitute p d y L C S (f 0) x ∨ ∃ b ∈ S.erase (f 0), d.G.Adj b x)
    (sample : PieceSample d p.q y L (insert v S) B T v x) :
    Substitute p d y L C S (f 0) x ∧ ∀ l, (∃ t ∈ B, L l t) → L l x := by
  have subs (t) (m : t ∈ T) := inside t (sample.sub m)
  have tc : T ⊆ C := fun _ m => (subs _ m).1.inside
  have dis : Disjoint S T := disjoint_right.mpr (fun _ m => (subs _ m).1.out)
  have off (t) (m : t ∈ T) := (subs _ m).2.2
  have low (t) (m : t ∈ T) := light t (sample.sub m)
  have sampled := sample.sampled
  rw [insert_union] at sampled
  have sx := sampled.mono (insert_subset_insert x (subset_insert v (S ∪ T)))
  have sv := sampled.mono (subset_insert x _)
  have hit (l) (a : ∃ t ∈ B, L l t) : ∃ t ∈ T, L l t := by
    obtain ⟨t,m,e⟩ := a
    exact sample.all l (s.setup.rules.active _ (inside t m).1.inside l e) ⟨_,m,e⟩
  obtain ⟨l,priv,meet⟩ := seen
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have b := s.path.line.inside n le_rfl
  have hb := s.path.growth.positive _ b
  have size : δ * rounded p d (f n) ≤ rounded p d x := by
    rcases cases with fam|touch
    · have ne : f n ≠ f 0 := fun h =>
        (Nat.ne_of_gt s.path.len) (s.path.line.inj _ le_rfl 0 (Nat.zero_le _) h)
      have ratio := (s.path.growth.private_route (parity_sides s.path.line s.path.eq).joined
        b a s.path.right s.path.left ne).1
      linarith only [hb,ratio,s.gains.half,s.gains.slack,heavy x fam,mul_le_mul_of_nonneg_right hs hb.le]
    exact s.boundary_large test vld room extra tc sx sample.joined sample.link low dis off touch high
      ⟨l,priv,hit _ meet⟩
  have atX := s.covers_piece test vld room extra tc sx sample.joined sample.link low size
  refine ⟨?_,fun l m => atX l (hit l m)⟩
  by_contra out
  obtain ⟨t,m,e⟩ := cases.resolve_left out
  have atV := s.covers_piece test vld room member.1 tc sv sample.joined sample.reach low
    (by linarith only [large,hb,mul_le_mul_of_nonneg_right hs hb.le])
  have sep : Disjoint T (insert v (insert x S)) := by
    refine disjoint_left.mpr ?_
    intro u h uS
    rcases mem_insert.mp uS with rfl|k
    · exact (subs _ h).2.1 member
    rcases mem_insert.mp k with rfl|k
    · exact off _ h t m e
    exact (subs _ h).1.out k
  rw [insert_comm,← insert_union,← insert_union] at sampled
  have pair := sampled.mono subset_union_left
  have path : LightPath p d y δ L C S v x (f n) :=
    .inr ⟨large,T,tc,sep,sampled,sample.joined,sample.reach,sample.link,low,
      fun u h k e => ⟨atV k ⟨u,h,e⟩,atX k ⟨u,h,e⟩⟩⟩
  have right (u) (r : u ∈ W) (k : L l u) :=
    disjoint_right.mp s.dis r (mem_insert_of_mem ((priv.2 u (s.ws r) k).symm ▸ a))
  exact connect x extra pair out
    ⟨l,⟨priv.1,fun _ m => priv.2 _ (s.ps m)⟩,right,atX l (hit l meet)⟩ path t m e
end Designations
end
end AHC.State.Sample
