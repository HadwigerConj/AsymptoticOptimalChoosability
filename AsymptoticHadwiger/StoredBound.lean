import AsymptoticHadwiger.RecordClusters
import AsymptoticHadwiger.StarCount
import AsymptoticHadwiger.ReserveLimit

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}
variable {d : ℝ} {T : V → Finset V} {Q : V → Set V}

open Real Filter

def Stored (G : SimpleGraph V) (k t : ℕ) (γ σ : ℝ) (L U S : Finset V) :=
  ∃ (F : Finset V) (T N : V → Finset V),
    Pack G L F T ((t:ℝ)^γ) ∧ S ⊆ F.biUnion T ∧
    (∀ a ∈ active F T U, N a ⊆ front G (T a) U) ∧
    Nonempty (Diagram U (active F T U) N k t γ σ)

theorem Stored.empty (G : SimpleGraph V) (k t : ℕ) (γ σ : ℝ) (L U : Finset V) :
    Stored G k t γ σ L U ∅ := by
  refine ⟨∅,fun _ => ∅,fun _ => ∅,Pack.empty _ _ _ _,empty_subset _,?_,?_⟩
  · simp [active]
  simp only [active,filter_empty]
  exact ⟨Diagram.empty _ _ _ _ _ _⟩

theorem Stored.mono (h : Stored G k t γ σ L U S) (l : L ⊆ W) (u : U ⊆ Y) :
    Stored G k t γ σ W Y S := by
  obtain ⟨F,T,N,pack,cov,sub,⟨p⟩⟩ := h
  have inc := active_le F T u
  exact ⟨F,T,N,pack.mono l,cov,fun a e => (sub a (inc e)).trans (front_mono u _ _),
    ⟨p.trim inc u⟩⟩

def recordRate (γ : ℝ) (t : ℕ) :=
  (336*(t:ℝ)^γ*log t+(t:ℝ)^γ+1)*(t:ℝ)^γ

def RecordBound (k t : ℕ) (γ σ : ℝ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L U S : Finset V},
    HadAtMost G t → Stored G k t γ σ L U S → (S.card:ℝ) ≤ recordRate γ t*U.card

theorem record_bound (hs : 0 < σ) (low : 0 < γ) (high : γ < 1) (hk : 2 ≤ k) :
    ∀ᶠ t : ℕ in atTop, RecordBound k t γ σ := by
  filter_upwards [eventually_gt_atTop (0:ℕ),log_times.eventually_ge_atTop 1,
    reserve_bound hs low high hk low] with t ht hl count
  intro V _ _ G L U S minor stored
  obtain ⟨F,T,N,pack,cov,sub,⟨p⟩⟩ := stored
  obtain ⟨q,stable⟩ := p.stabilise
  have off : Disjoint (active F T U) U := disjoint_left.mpr fun _ m => pack.outside m
  have model := q.realise (pack.family U) off
    (fun _ m _ e => pack.connects m (sub _ m e))
  have stars := q.stars.count model minor ht hl
  have reserves := count minor model q.history stable
  have num := pack.discarded U
  rw [← q.split,card_union_of_disjoint q.sep] at num
  have le := Nat.cast_le (α:=ℝ) |>.mpr num
  push_cast at le
  apply (pack.count cov).trans
  have total : (F.card:ℝ) ≤ (336*(t:ℝ)^γ*log t+(t:ℝ)^γ+1)*U.card := by
    linarith only [stars,reserves,le]
  unfold recordRate
  rw [mul_right_comm _ _ (U.card:ℝ)]
  exact mul_le_mul_of_nonneg_right total (by positivity)
end
end AHC.Levels
