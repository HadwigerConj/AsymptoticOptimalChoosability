import AsymptoticHadwiger.LightFringe
import AsymptoticHadwiger.Connections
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


theorem covers_piece (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (extra : Additional p d y C S x)
    (tc : T ⊆ C) (sample : Sampled d p.q y (insert x (S ∪ T)))
    (joined : Joined d.G T) (link : ∃ t ∈ T, d.G.Adj t x)
    (light : ∀ t ∈ T, rounded p d t < δ*rounded p d (f n)/3)
    (bound : δ*rounded p d (f n) ≤ rounded p d x) :
    ∀ l, (∃ t ∈ T, L l t) → L l x := by
  have hr : 2 < p.L := by linarith only [s.setup.rate,s.setup.pos]
  have gr := s.setup.rules.rep_growth test vld room hr sample
    (insert_subset extra.inside (union_subset s.inside tc)) s.setup.pat.active s.setup.safe
  have a := s.ps (s.path.line.inside 0 (Nat.zero_le _))
  have num := Nat.add_le_add_right (card_pos.mpr (show S.Nonempty from ⟨_,a⟩)) 1
  intro l h
  refine s.setup.pat.cover tc extra.inside (num.trans s.small) ?_ h
  intro k seen
  by_contra miss
  have r := gr.light_contact (subset_union_right.trans (subset_insert _ _)) joined
    (mem_insert_self _ _) link seen light miss
  have pos := gr.positive x (mem_insert_self _ _)
  linarith only [pos,bound,r,lt_mul_of_one_lt_left pos gr.factor]

theorem boundary_large (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (extra : Additional p d y C S x)
    (tc : T ⊆ C) (sample : Sampled d p.q y (insert x (S ∪ T)))
    (joined : Joined d.G T) (link : ∃ t ∈ T, d.G.Adj t x)
    (light : ∀ t ∈ T, rounded p d t < δ*rounded p d (f n)/3)
    (dis : Disjoint S T) (off : ∀ t ∈ T, ∀ b ∈ S.erase (f 0), ¬d.G.Adj b t)
    (touch : ∃ b ∈ S.erase (f 0), d.G.Adj b x)
    (high : ∀ b ∈ S.erase (f 0), δ*rounded p d (f n) ≤ rounded p d b)
    (seen : ∃ l, PrivateAt L S (f 0) l ∧ ∃ u ∈ T, L l u) :
    δ*rounded p d (f n) ≤ rounded p d x := by
  have hr : 2 < p.L := by linarith only [s.setup.rate,s.setup.pos]
  have gr := s.setup.rules.rep_growth test vld room hr sample
    (insert_subset extra.inside (union_subset s.inside tc)) s.setup.pat.active s.setup.safe
  obtain ⟨b,m,e⟩ := touch
  obtain ⟨l,priv,u,t,h⟩ := seen
  obtain ⟨k,r⟩ := s.setup.pat.copy (insert u S) (insert_subset (tc t) s.inside)
    ((card_insert_le u S).trans s.small) l (s.setup.rules.active _ (tc t) _ h)
  have bm := (mem_erase.mp m).2
  have no : ¬restricted L J' k b := fun a =>
    (mem_erase.mp m).1 (priv.2 b bm ((r b (mem_insert_of_mem bm)).mp a))
  have hit : ∃ u ∈ T, restricted L J' k u := ⟨u,t,(r u (mem_insert_self _ _)).mpr h⟩
  have inB : b ∈ insert x (S ∪ T) := mem_insert_of_mem (mem_union_left T bm)
  have see := gr.sees_through (subset_union_right.trans (subset_insert _ _)) joined
    (mem_insert_self _ _) inB e (disjoint_left.mp dis bm) (fun t a => off t a b m)
    link hit light (by linarith only [high b m]) no
  exact ((high b m).trans (lt_mul_of_one_lt_left (gr.positive b inB) gr.factor).le).trans
    (gr.heavier inB (mem_insert_self _ _) e no see).le
end Designations
end
end AHC.State.Sample
