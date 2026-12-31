import AsymptoticHadwiger.PairGrowth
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

def wt (p : Params) (d : Data) (U : Names) := ∑ v ∈ U, rounded p d v
def internal (p : Params) (d : Data) (f : ℕ → ℕ) (n : ℕ) :=
  wt p d (parity f n 0) - rounded p d (f 0) - rounded p d (f n)
def diff (p : Params) (d : Data) (f : ℕ → ℕ) (n : ℕ) :=
  wt p d (parity f n 1) - (p.L-1) * internal p d f n
def mid (p : Params) (d : Data) (f : ℕ → ℕ) (n : ℕ) :=
  wt p d (parity f n 1) - internal p d f n / (p.L-1)
def extra (p : Params) (d : Data) (g : ℕ → ℕ) (m : ℕ) :=
  (p.L-1)*(internal p d g m + rounded p d (g m)) - wt p d (parity g m 1)
def slack (p : Params) (d : Data) (f g : ℕ → ℕ) (n m : ℕ) :=
  rounded p d (f 0) + diff p d f n - (p.L-1)*rounded p d (f n) - extra p d g m
def omegaVal (p : Params) (d : Data) (f g : ℕ → ℕ) (n m : ℕ) :=
  (rounded p d (f n) + internal p d g m) / (p.L-1) - mid p d f n - wt p d (parity g m 1)

theorem factor : 0 < p.L-1 := zero_lt_one.trans a.growth.factor

theorem eqMid : (p.L-1)*mid p d f n =
    (p.L-1)*wt p d (parity f n 1) - internal p d f n := by
  rw [mid,mul_sub,mul_div_cancel₀ _ a.factor.ne']

theorem eqOmega : (p.L-1)*(mid p d f n + wt p d (parity g m 1) + omegaVal p d f g n m) =
    rounded p d (f n) + internal p d g m := by
  rw [omegaVal,← sub_add_eq_sub_sub,add_sub_cancel,mul_div_cancel₀ _ a.factor.ne']

theorem pwt : wt p d P = wt p d (parity f n 0) + wt p d (parity f n 1) := by
  unfold wt
  rw [← sum_union a.side.disjoint,a.side.cover]

theorem wwt : wt p d W = wt p d (parity g m 0) - rounded p d (f n) + wt p d (parity g m 1) := by
  have h := sum_union (f:=rounded p d) a.ret.disjoint
  rw [a.ret.cover] at h
  unfold wt
  rw [a.beyond,sum_erase_eq_sub a.bt,h]
  ring

theorem m0 : wt p d (evenBoth f g n m) =
    wt p d (parity f n 0) + (wt p d (parity g m 0) - rounded p d (f n)) := by
  rw [evenBoth,wt,sum_union (a.pw.mono a.ep a.ew),sum_erase_eq_sub a.qb]
  rfl

theorem m1 : wt p d (evenOdd f g n m x) =
    rounded p d x + ((wt p d (parity f n 0) - rounded p d (f n)) + wt p d (parity g m 1)) := by
  have b := (erase_subset (f n) _).trans a.ep
  have e := a.ow.trans (erase_subset _ _)
  rw [evenOdd,wt,sum_insert (notMem_union.mpr ⟨fun t => a.out (b t),fun t => a.xw (e t)⟩),
    sum_union (a.pw.mono b e),sum_erase_eq_sub a.eb]
  rfl

theorem m2 : wt p d (oddBoth f g n m) = wt p d (parity f n 1) + wt p d (parity g m 1) := by
  rw [oddBoth,wt,sum_union (a.pw.mono (a.op.trans (erase_subset _ _))
    (a.ow.trans (erase_subset _ _)))]
  rfl

end PathPair
end
end AHC.State.Sample
