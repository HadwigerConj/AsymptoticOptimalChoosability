import AsymptoticHadwiger.CompareSubstitutes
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

variable {κ : ℕ → Names}

def group (C : Names) (κ : ℕ → Names) (v : ℕ) := C.filter fun w => κ w = κ v

def Thick (d : Data) (C : Names) (κ : ℕ → Names) (z : ℝ) :=
  ∀ v ∈ C, Robust d.G (group C κ v) (z^940) ∧ z^975 ≤ ((group C κ v).card:ℝ)

theorem group_sub (a : c.Control U) (ix : Classes.Index p d z L C κ)
    (th : Thick d C κ z) (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) :
    group C κ (c.f 0) \ c.excluded (c.f 0) ⊆ c.family := by
  have ac := c.config.inside c.at_start
  obtain ⟨_,_,space,_⟩ := c.space.space
  have size := (c.start_excluded few).trans
    (pow_le_pow_right₀ (by linarith only [space.large] : 1 ≤ z) (by decide : 401 ≤ 940))
  obtain ⟨conn,nb⟩ := (th _ ac).1 _ size
  obtain ⟨x,hx,e⟩ := nb (c.f 0) (mem_filter.mpr ⟨ac,rfl⟩)
  let A := group C κ (c.f 0) \ c.excluded (c.f 0)
  have data (w) (m : w ∈ A) : Additional p d (z^120) C c.S w ∧
      rounded p d w = rounded p d (c.f 0) ∧
      ∀ i, PrivateAt L c.P (c.f 0) i → L i w := by
    obtain ⟨b,g⟩ := mem_sdiff.mp m
    obtain ⟨wc,eq⟩ := mem_filter.mp b
    have j := ix.same w wc _ ac eq
    exact ⟨(c.outside wc g).1,j.1,fun i h => (j.2 i).mpr h.1⟩
  have step (v) (m : v ∈ A) (w) (b : w ∈ A) (vw : d.G.Adj v w) (av : d.G.Adj (c.f 0) v) :
      d.G.Adj (c.f 0) w := by
    obtain ⟨ad,r,cv⟩ := data _ m
    obtain ⟨aw,s,cw⟩ := data _ b
    exact a.force v ⟨c.mem_family.mp (c.make_member ad av cv),r.le⟩ w aw cw
      (s.symm ▸ c.designated.gains.max_lt) vw
  intro w b
  exact c.make_member (data w b).1 (conn.spread (P := d.G.Adj (c.f 0)) hx e step b) (data w b).2.2

end ReturnCopy
end
end AHC.State.Sample
