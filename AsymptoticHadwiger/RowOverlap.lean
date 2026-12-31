import AsymptoticHadwiger.RowWeight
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

theorem two_bounds {w : ℕ → ℝ} (pos : ∀ t ∈ T, 0 ≤ w t) (hr : 0 ≤ r)
    (one : r * (∑ t ∈ T \ A, w t) < a-g)
    (two : r * (∑ t ∈ T \ B, w t) < a-g)
    (both : r * (∑ t ∈ A ∩ B, w t) < l₀)
    (sub : A ⊆ T) (limit : a+l₀ < 2*g) :
    r * (∑ t ∈ T, w t) < a := by
  have less := sum_le_sum_of_subset_of_nonneg (f:=w)
    (show A \ B ⊆ T \ B from sdiff_subset_sdiff sub Subset.rfl)
    (fun _ m _ => pos _ (mem_sdiff.mp m).1)
  have eq := sum_sdiff (show A ∩ B ⊆ A from inter_subset_left) (f:=w)
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at eq
  have e : r * (∑ t ∈ T, w t) =
      r * (∑ t ∈ T \ A, w t) + r * (∑ t ∈ A \ B, w t) + r * (∑ t ∈ A ∩ B, w t) := by
    rw [add_assoc,← mul_add,eq,← mul_add,sum_sdiff sub]
  linarith only [e,one,two,both,limit,mul_le_mul_of_nonneg_left less hr]

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

theorem private_on_copy (m : l ∈ misses d S) :
    PrivateAt L S (f 0) l := by
  obtain ⟨priv,_,miss,_⟩ := s.miss_data m
  have b := s.path.line.inside n le_rfl
  have ne : f n ≠ f 0 := fun e =>
    (Nat.ne_of_gt s.path.len) (s.path.line.inj n le_rfl 0 (Nat.zero_le _) e)
  have only (t) (h : t ∈ S) (e : L l t) : t = f 0 := by
    rw [s.eq] at h
    rcases mem_union.mp h with k|k
    · rcases mem_insert.mp k with rfl|p
      · exact (ne (priv.2 _ b (s.inc l e))).elim
      exact priv.2 _ p e
    exact (miss t k e).elim
  exact ⟨priv.1,only⟩

variable {A' : Set ℕ}
variable (row : Surviving p d y L C S T (f 0) v A')
include row

theorem overlap
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (gain : excess p d (S.erase j) (I₀.erase (f 0)) = -l₀)
    (off : ∀ x ∈ T, ∀ u ∈ I₀.erase (f 0), ¬d.G.Adj u x)
    (priv : PrivateAt L S (f 0) l) (safe : ∀ t ∈ S, t ∉ exceptional d p.q y l)
    (active : l ∈ d.A) (keep : l ∈ A') (sub : K ⊆ T)
    (touch : ∀ t ∈ K, d.G.Adj (f 0) t) (no : ∀ t ∈ K, ¬L l t)
    (clean : ∀ t ∈ K, t ∉ exceptional d p.q y l) :
    (p.L-1) * (∑ t ∈ K, rounded p d t) < l₀ := by
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have actual := s.setup.rules.actual _ (s.setup.sub a) _ priv.1 (safe _ (s.ps a))
  have inside := ((erase_subset (f 0) _).trans s.first).trans (erase_subset _ _)
  have miss (t) (m : t ∈ I₀.erase (f 0) ∪ K) (e : d.G.Adj t l) : False := by
    rcases mem_union.mp m with h|h
    · have k := inside h
      exact (mem_erase.mp h).1 (priv.2 _ k (s.setup.rules.sees _ (s.inside k) _ active e))
    exact no _ h (s.setup.rules.sees _ (row.extra t (sub h)).inside _ active e)
  have bound := s.project_growth row test vld room gain sub touch
    (fun _ m => off _ (sub m)) Subset.rfl active keep
    ⟨_,mem_union_left _ (s.pj a),actual⟩ miss
    (fun t m => (mem_union.mp m).elim (fun k => safe _ (inside k)) (clean _))
  linarith only [bound]
end Designations
end
end AHC.State.Sample
