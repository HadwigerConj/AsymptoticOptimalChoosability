import AsymptoticHadwiger.Designations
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


theorem ps : P ⊆ S := by rw [s.eq]; exact (subset_insert _ _).trans subset_union_left
theorem ws : W ⊆ S := by rw [s.eq]; exact subset_union_right
theorem js : j ∈ S := by rw [s.eq]; exact mem_union_left _ (mem_insert_self _ _)
theorem pj : P ⊆ S.erase j := fun _ m =>
  mem_erase.mpr ⟨fun eq => s.out (eq ▸ m),s.ps m⟩
theorem pu : P ⊆ S.erase u := fun _ m =>
  mem_erase.mpr ⟨fun eq => disjoint_right.mp s.dis s.last (mem_insert_of_mem (eq ▸ m)),s.ps m⟩
theorem path : FirstPath d p.q y L P f n (rounded p d) (p.L-1) := by
  rw [s.setup.rate]; exact s.setup.first

theorem label {i' : ℕ} (m : i' ∈ misses d (S.erase u)) : PrivateAt L P (f 0) i' := by
  obtain ⟨v,h,e,a⟩ := s.path.private_miss (i:=i') ⟨m.1,fun _ b => m.2 _ (s.pu b)⟩
  rcases mem_insert.mp h with rfl|b
  · exact ⟨e,a⟩
  obtain rfl := mem_singleton.mp b
  have bad : f n ∈ exceptional d p.q y i' := by
    have t := s.path.line.inside n le_rfl
    exact by_contra fun k => m.2 _ (s.pu t) (s.path.actual _ m.1 _ t e k)
  have z : ∃ t ∈ insert j W, t ∈ S.erase u ∧ L i' t := by
    rcases s.cover _ ⟨e,a⟩ with l|⟨v,h,l⟩
    · have ne : j ≠ u := fun eq => disjoint_right.mp s.dis s.last
        (eq ▸ mem_insert_self j P)
      exact ⟨j,mem_insert_self _ _,mem_erase.mpr ⟨ne,s.js⟩,l⟩
    obtain ⟨ne,t⟩ := mem_erase.mp h
    exact ⟨v,mem_insert_of_mem t,mem_erase.mpr ⟨ne,s.ws t⟩,l⟩
  obtain ⟨t,h,k,l⟩ := z
  exact (m.2 _ k (s.setup.rules.actual _ (s.inside (mem_erase.mp k).2) _ l
    (avoids (s.safe _ h) m.1 ⟨_,s.path.line.inside _ le_rfl,bad⟩))).elim

theorem missed (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p) :
    ∃ l ∈ misses d S, PrivateAt L P (f 0) l ∧ ∀ t ∈ W, ¬L l t := by
  have non : ∃ l, l ∈ misses d S := by
    by_contra none
    have full (l) (m : l ∈ d.A) : ∃ v ∈ S, d.G.Adj v l := by
      by_contra! no
      exact none ⟨l,m,no⟩
    have b := test.full_factor vld room s.sampled s.conn full
      (s.first.trans (erase_subset _ _)) s.ind0
    have g := s.gains.gain
    unfold excess at g
    linarith only [g,b]
  obtain ⟨l,m⟩ := non
  have k := s.label (i':=l) ⟨m.1,fun _ h => m.2 _ (mem_erase.mp h).2⟩
  refine ⟨l,m,k,?_⟩
  intro t a b
  have ad := s.path.line.inside 0 (Nat.zero_le _)
  have bad : f 0 ∈ exceptional d p.q y l :=
    by_contra fun no => m.2 _ (s.ps ad) (s.path.actual _ m.1 _ ad k.1 no)
  exact m.2 _ (s.ws a) (s.setup.rules.actual _ (s.inside (s.ws a)) _ b
    (avoids (s.safe _ (mem_insert_of_mem a)) m.1 ⟨_,ad,bad⟩))

theorem extra_growth (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (extra : Additional p d y C S v) :
    Growth d.G (insert v S) (rounded p d) L (p.L-1) :=
  s.setup.rules.effective_growth test vld room (by linarith only [s.gains.factor])
    extra.sample (insert_subset extra.inside s.inside) s.setup.pat s.setup.safe
    ((card_insert_le _ _).trans s.small)
end Designations
end
end AHC.State.Sample
