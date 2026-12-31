import AsymptoticHadwiger.AdjustEndpoint
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame
variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem both (loss : (Z.card:ℝ) ≤ z^800) :
    ∃ T g, Frame p d z δ L C D B T κ g n ∧
      parity g n 1 = parity f n 1 ∧
      (∀ i, PrivateAt L P (f 0) i ↔ PrivateAt L T (g 0) i) ∧
      (∀ i, PrivateAt L P (f n) i ↔ PrivateAt L T (g n) i) ∧
      adjusted d z C κ (parity f n 1) Z (f 0) (g 0) ∧
      adjusted d z C κ (parity f n 1) Z (f n) (g n) ∧
      (∀ u ∈ T, u = g 0 ∨ u = g n ∨ u ∈ (P.erase (f 0)).erase (f n)) := by
  obtain ⟨R,l,s,e,o,pr,qr,a,u⟩ := r.start loss
  obtain ⟨T,w,t,j,k,pt,qt,b,v⟩ := s.reverse.start loss
  rw [s.odds,o] at k b
  simp only [reversePath,Nat.sub_zero,Nat.sub_self,e] at j pt qt b v
  rw [e] at qr
  have eq : reversePath w n 0 = w n := by simp [reversePath]
  have last : reversePath w n n = w 0 := by simp [reversePath]
  refine ⟨T,reversePath w n,t.reverse,t.odds.trans k,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact fun i => (pr i).trans (qt i)
  · rw [last]
    exact fun i => (qr i).trans (pt i)
  · rw [eq,j]
    exact a
  · rw [last]
    exact b
  rw [eq,last,j]
  intro x m
  rcases v _ m with h|h
  · exact .inr (.inl h)
  obtain ⟨n,b⟩ := mem_erase.mp h
  exact (u x b).imp_right fun h => .inr (mem_erase.mpr ⟨n,h⟩)

end Frame
end
end AHC.State.Sample
