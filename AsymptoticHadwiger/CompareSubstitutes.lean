import AsymptoticHadwiger.SubstituteControl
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

theorem mem_family : w ∈ c.family ↔ Substitute p d (z^120) L C c.S (c.f 0) w :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1.inside,h⟩⟩

theorem make_member (ad : Additional p d (z^120) C c.S w) (e : d.G.Adj (c.f 0) w)
    (cover : ∀ i, PrivateAt L c.P (c.f 0) i → L i w) : w ∈ c.family :=
  c.mem_family.mpr ⟨ad,e,fun _ m => cover _ (c.config.miss_data m).1⟩

theorem at_start : c.f 0 ∈ c.S := c.pair.ps c.pair.ap

theorem start_excluded (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) :
    ((c.excluded (c.f 0)).card:ℝ) ≤ z^401 :=
  c.few_excluded few (by rw [insert_eq_of_mem c.at_start]; exact c.config.sampled)

variable (c' : ReturnCopy p d z δ L C J G cost)

structure Comparable : Prop where
  same : c.Matches c'
  priv : ∀ i, PrivateAt L c.P (c.f 0) i ↔ PrivateAt L c'.P (c'.f 0) i
  weight : rounded p d (c'.f 0) = rounded p d (c.f 0)
  start : c'.f 0 ∈ c.family

theorem back (a : c.Control U) (b : c'.Control U) (h : c.Comparable c') :
    c'.family \ c.family ⊆ c.excluded (c.f 0) := by
  intro w m
  obtain ⟨m',no⟩ := mem_sdiff.mp m
  have w' := c'.mem_family.mp m'
  have j := b.family.2.1 w m'
  by_contra out
  have ad := (c.outside w'.1.inside out).1
  have cover (i) (hi : PrivateAt L c.P (c.f 0) i) := j.1 i ((h.priv i).mp hi)
  have e := a.force _ ⟨c.mem_family.mp h.start,h.weight.le⟩ w ad cover j.2 w'.2.1
  exact no (c.make_member ad e cover)

theorem across (a : c.Control U) (h : c.Comparable c') :
    c.family \ c'.family ⊆ c'.excluded (c'.f 0) ∪ nonadj d.G c.family (c'.f 0) := by
  intro w m
  obtain ⟨m',no⟩ := mem_sdiff.mp m
  apply mem_union.mpr
  refine or_iff_not_imp_left.mpr fun out => mem_filter.mpr ⟨m',fun e => no ?_⟩
  have ad := (c'.outside (c.mem_family.mp m').1.inside out).1
  exact c'.make_member ad e (fun i hi => (a.family.2.1 _ m').1 i ((h.priv i).mpr hi))

end ReturnCopy
end
end AHC.State.Sample
