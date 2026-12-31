import AsymptoticHadwiger.LightAttachment
import AsymptoticHadwiger.ProfilePatterns
import AsymptoticHadwiger.EndpointProfile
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


theorem FirstPath.odd_inside (l : FirstPath d q y L P f n w r) :
    parity f n 1 ⊆ P.erase (f n) ∧ f 0 ∉ parity f n 1 := by
  have even : n%2 = 0 := even_length (l.line.number l.growth l.len l.left l.right).toHyp
  constructor
  · intro u m
    obtain ⟨j,t,e,rfl⟩ := in_parity.mp m
    refine mem_erase.mpr ⟨?_,l.line.inside j t⟩
    intro eq
    have := l.line.inj j t _ le_rfl eq
    omega
  intro m
  obtain ⟨j,t,e,eq⟩ := in_parity.mp m
  have := l.line.inj j t _ (Nat.zero_le _) eq
  omega

/-- A light sample meeting a private label at the last end forces
the attachment and profile conditions for a boundary vertex. -/
theorem FirstPath.light_profiles (l : FirstPath d q y L P f n w (1+δ))
    (h : Patterns d L C J' k) (size : P.card + 1 ≤ k)
    (mn : MinimumFor d.G L (↑d.A) P x)
    (pC : P ⊆ C) (sC : S ⊆ C) (xC : x ∈ C)
    (s : LightSample d.G w (restricted L J') δ P S (f n) x)
    (priv : PrivateAt L P (f n) i) (seen : ∃ u ∈ S, L i u)
    (touch : x ∈ parity f n 1 ∨ ∃ v ∈ parity f n 1, d.G.Adj v x) (ne : f n ≠ x) :
    x ∉ P ∧ SharesAt L P (f n) x ∧
      (∀ j, (∃ u ∈ S, L j u) → L j x) ∧
      ∀ v ∈ P.erase (f n), d.G.Adj v x ↔ v = f (n-1) := by
  have a := l.line.inside 0 (Nat.zero_le _)
  have b := l.line.inside n le_rfl
  have pos := card_pos.mpr (show P.Nonempty from ⟨_,a⟩)
  have small : P.card ≤ k := by omega
  obtain ⟨u,m,e⟩ := seen
  obtain ⟨j,t⟩ := h.copy (insert u P) (insert_subset (sC m) pC)
    ((card_insert_le _ _).trans size) i (h.labels i _ (sC m) e)
  have right : PrivateAt (restricted L J') P (f n) j :=
    ⟨(t _ (mem_insert_of_mem b)).mpr priv.1,fun v p y =>
      priv.2 v p ((t _ (mem_insert_of_mem p)).mp y)⟩
  have mb : Marked (restricted L J') P (f n) := ⟨j,right⟩
  have ma := h.private_copy pC a small l.left
  have g := s.growth.restrict (show P ⊆ insert x (P ∪ S) from
    subset_union_left.trans (subset_insert _ _))
  obtain ⟨leaves,_,last⟩ := l.line.ends l.eq l.len g ma mb
  have high := l.line.all_above l.eq l.len g ma mb
  obtain ⟨i',ha⟩ := ma
  obtain ⟨o,no⟩ := l.odd_inside
  obtain ⟨out,_,cov,adj⟩ := s.attach (h.minimum mn (insert_subset xC pC) size)
    leaves.diff.symm leaves.other.symm a last leaves.joined (i:=i') ha right high o no
    touch ⟨u,m,(t _ (mem_insert_self _ _)).mpr e⟩ ne
  have all (j) := h.cover (i:=j) sC xC (by omega) cov
  exact ⟨out,⟨i,priv,all _ ⟨u,m,e⟩⟩,all,adj⟩
end
end AHC.State.Sample
