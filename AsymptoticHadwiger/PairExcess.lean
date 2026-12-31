import AsymptoticHadwiger.PairMass
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

omit a in
theorem value (U I : Names) : excess p d U I = p.L*wt p d I - wt p d U := rfl

omit a in
theorem remove {U : Names} (m : u ∈ U) :
    wt p d (U.erase u) = wt p d U - rounded p d u :=
  sum_erase_eq_sub m

theorem swt : wt p d S = rounded p d x + wt p d P + wt p d W := by
  rw [a.all,wt,sum_union a.dis,sum_insert a.out]
  rfl

theorem firstGain :
    excess p d S (evenBoth f g n m) =
      (p.L-1)*(rounded p d (f 0) + rounded p d (f n)) + extra p d g m -
      diff p d f n - rounded p d x := by
  rw [value,a.m0,a.swt,a.pwt,a.wwt,extra,diff,internal,internal,a.start]
  ring

theorem secondGain :
    excess p d (S.erase (g m)) (evenOdd f g n m x) =
      (p.L-1)*(rounded p d (f 0) + rounded p d x + wt p d (parity g m 1)) -
      internal p d g m - rounded p d (f n) - diff p d f n := by
  rw [value,a.m1,remove (a.ws a.uw),a.swt,a.pwt,a.wwt,diff,internal,internal,a.start]
  ring

theorem evenGain :
    -excess p d P ((parity f n 0).erase (f 0)) = extra p d g m + slack p d f g n m := by
  rw [value,remove a.ea,a.pwt,slack,diff,internal]
  ring

theorem oddGain :
    excess p d ((P.erase (f 0)).erase (f n)) (parity f n 1) = (p.L-1)*mid p d f n := by
  rw [value,remove (mem_erase.mpr ⟨a.ab.symm,a.bp⟩),remove a.ap,a.pwt,a.eqMid,internal]
  ring

theorem bothGain :
    excess p d ((S.erase (g m)).erase x) (oddBoth f g n m) =
      -(rounded p d (f 0) + (p.L-1)*omegaVal p d f g n m) := by
  have h := a.eqOmega
  rw [mul_add,mul_add,a.eqMid,internal,internal,a.start] at h
  have b : x ≠ g m := fun e => a.xt (e.symm ▸ a.ut)
  rw [value,a.m2,remove (mem_erase.mpr ⟨b,a.xs⟩),remove (a.ws a.uw),a.swt,a.pwt,a.wwt]
  linarith only [h]

theorem leftGain :
    excess p d (S.erase x) ((evenBoth f g n m).erase (f 0)) = -slack p d f g n m := by
  rw [value,remove a.at0,a.m0,remove a.xs,a.swt,a.pwt,a.wwt,slack,extra,diff,internal,
    internal,a.start]
  ring

end PathPair
end
end AHC.State.Sample
