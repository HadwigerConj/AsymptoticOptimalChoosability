import AsymptoticHadwiger.CopySurviving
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
variable {Q A : Names} {D : Images} {r : ℝ}

theorem supply_rows (c' : ReturnCopy p d z δ L C J G cost)
    (ext : Extremal p F U d) (hd : 0 < δ) (ht : 0 < p.θ)
    (err : 1/p.u ≤ p.β^3) (little : p.β ≤ δ/16) (hv : c.candidate v)
    (ad : Admissible p U D)
    (one : c.prescribed v (misses d c.S ∪ J) D)
    (two : c'.prescribed v (misses d c.S ∪ J) D)
    (bad : Names) (avoid : conflicts d v (profile d L v) ⊆ bad)
    (allow : ∀ w ∈ neighbours d v, w ∉ bad → c.eligible v w ∧ c'.eligible v w)
    (mass : lossBound p (p.β^2) D + (∑ i ∈ bad, due p d i) + z^990 < value p d) :
    c.ManyRows c' v := by
  apply c.available c' ext (sq_pos_of_pos p.hb) ht ad bad mass
  intro Q ret dis
  have ok (w) (m : w ∈ Q ∩ neighbours d v) :=
    allow w (mem_inter.mp m).2 (disjoint_left.mp dis (mem_inter.mp m).1)
  refine ⟨_,inter_subset_inter Subset.rfl ?_,c.survives ret one (fun w m => (ok w m).1),
    c'.survives ret two (fun w m => (ok w m).2),?_⟩
  · exact fun _ m => (mem_neighbours.mp m).1
  have s := c.config
  have prof := s.setup.rules
  have vc := hv.1.1.inside
  have vo := prof.sub vc
  have bo := prof.sub (s.setup.sub c.pair.bp)
  have pr := one.1 {v} (singleton_subset_iff.mpr (mem_insert_self _ _))
    (ext.singleton (mem_union_left _ vo))
  exact surviving_weight ext c.space.room hd vo bo
    (fun i m h => mem_filter.mpr ⟨m,prof.sees v vc i m h⟩) ret pr
    (dis.mono_right avoid) err little

end ReturnCopy
end
end AHC.State.Sample
