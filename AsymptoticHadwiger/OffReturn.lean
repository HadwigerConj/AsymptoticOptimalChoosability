import AsymptoticHadwiger.DesignatedPath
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

theorem off_path {a : ℕ}
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (extra : Additional p d y C S v) (edge : d.G.Adj (f 0) v)
    (priv : PrivateAt L P (f 0) a) (seen : L a v) :
    (∀ t ∈ (P.erase (f 0)).erase (f 1), ¬d.G.Adj t v) ∧
      (∀ t ∈ (parity f n 0).erase (f 0), ¬d.G.Adj t v) := by
  have sub := insert_subset_insert v s.ps
  exact s.path.only_first (s.setup.minimum v extra.inside (extra.sample.mono sub))
    ((s.extra_growth test vld room extra).restrict sub) edge priv seen

theorem off_return {a : ℕ}
    (applyRoute : ∀ l, RouteData p d y L C P W J' f n j v i l →
      ∃ b, PrivateAt L P (f n) b ∧ ¬L b j ∧ ∀ t ∈ W, ¬L b t)
    (extra : Additional p d y C S v) (edge : d.G.Adj (f 0) v)
    (priv : PrivateAt L P (f 0) a) (seen : L a v) (miss : ∀ t ∈ W, ¬L a t) :
    ∀ t ∈ W, ¬d.G.Adj t v := by
  intro t m e
  have inside := insert_subset extra.inside s.inside
  have eq : insert v S = insert j P ∪ insert v W := by rw [s.eq,union_insert]
  have samp := extra.sample
  rw [eq] at inside samp
  have ad := s.path.line.inside 0 (Nat.zero_le _)
  have size := (card_insert_le v S).trans s.small
  rw [eq] at size
  obtain ⟨k,agree⟩ := s.setup.pat.copy _ inside size a
    (s.setup.rules.active _ (s.setup.sub ad) _ priv.1)
  have kp : PrivateAt L P (f 0) k.val := by
    have sub : P ⊆ insert j P ∪ insert v W := (subset_insert _ _).trans subset_union_left
    exact ⟨(agree _ (sub ad)).mpr priv.1,fun _ m l => priv.2 _ m ((agree _ (sub m)).mp l)⟩
  have safe (t) (m : t ∈ insert j (insert v W)) : t ∉ exceptions d p.q y P := by
    rw [insert_comm] at m
    rcases mem_insert.mp m with rfl|b
    · intro bad
      apply extra.safe
      obtain ⟨u,a,b⟩ := mem_biUnion.mp bad
      exact mem_biUnion.mpr ⟨u,s.ps a,b⟩
    exact s.safe _ b
  have dis : Disjoint (insert j P) (insert v W) :=
    disjoint_insert_right.mpr ⟨fun m => extra.out (by rw [s.eq]; exact mem_union_left _ m),s.dis⟩
  have data : RouteData p d y L C P W J' f n j v i k.val :=
    ⟨inside,samp,s.out,dis,s.attach,s.edge,s.inc,s.part,s.priv,
      fun _ m => s.setup.safe i s.chosen _ (inside m),s.con,s.link,⟨t,m,e⟩,edge,s.off,s.miss,
      k.property,kp,(agree _ (mem_union_right _ (mem_insert_self _ _))).mpr seen,
      fun t m h => miss t m ((agree _ (mem_union_right _ (mem_insert_of_mem m))).mp h),safe⟩
  obtain ⟨b,pr,no,avoid⟩ := applyRoute k.val data
  obtain ⟨t,h,l⟩ := (s.cover b pr).resolve_left no
  exact avoid t (mem_erase.mp h).2 l
end Designations
end
end AHC.State.Sample
