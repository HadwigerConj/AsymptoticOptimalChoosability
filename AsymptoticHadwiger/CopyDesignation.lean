import AsymptoticHadwiger.ReturnCopy
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

theorem designated :
    Designations p d (z^120) δ L C c.P c.W c.S J c.f c.n c.i c.x (c.g c.m)
      (evenBoth c.f c.g c.n c.m) (evenOdd c.f c.g c.n c.m c.x) (oddBoth c.f c.g c.n c.m)
      (extra p d c.g c.m) cost (mid p d c.f c.n) (omegaVal p d c.f c.g c.n c.m) G := by
  have h := c.config
  unfold Configuration at h
  rw [← c.loss,← c.gain] at h
  exact h

def row (hv : c.candidate v) (surv : Surviving p d (z^120) L C c.S T (c.f 0) v K) :
    RowCopy p d (z^120) δ L C T J v G cost :=
  ⟨c.S,c.P,c.W,c.f,c.n,c.i,c.x,c.g c.m,evenBoth c.f c.g c.n c.m,
    evenOdd c.f c.g c.n c.m c.x,oddBoth c.f c.g c.n c.m,extra p d c.g c.m,
    mid p d c.f c.n,omegaVal p d c.f c.g c.n c.m,K,c.designated,
    (c.pair.tests c.low).lower.1,c.pair.leftGain.trans (congrArg Neg.neg c.loss.symm),
    c.minimum,c.width,c.col,fun _ h => c.mates (surv.extra _ h),hv.1,hv.2,surv⟩

theorem hit (hv : c.candidate v) (surv : Surviving p d (z^120) L C c.S T (c.f 0) v K)
    (h : (c.row hv surv).contact) : ∃ w ∈ T, c.usable v w := by
  obtain ⟨w,b,t,m,e⟩ := h
  exact ⟨w,b,surv.extra w b,surv.omitted w b,surv.adjacent w b,surv.pair w b,t,m,e⟩

end ReturnCopy
end
end AHC.State.Sample
