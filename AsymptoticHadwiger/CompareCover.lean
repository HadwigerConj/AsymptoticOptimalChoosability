import AsymptoticHadwiger.SpreadAverage
import AsymptoticHadwiger.AugmentedRows

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {e : Data} {B : Images} {K L s z : ℝ}

def adjustment (p : Params) (U : Names) (e : Data) :=
  p.β * (2 * (U.card : ℝ) - e.live.card - e.O.card - cost p.q e.E) +
  2 * e.cert.card - p.ξ * e.marks.card - p.τ * e.A.card

theorem score_eq (p : Params) (U : Names) (d : Data) :
    score p U d = value p d + adjustment p U d := by
  unfold score adjustment value
  ring

theorem Extremal.compare_cover (h : Extremal p F U d) (v : Valid p F U e)
    (bound : score p U d - adjustment p U e ≤ K) :
    ∃ μ, FixedMass e.live (Row p e) (due p e) K μ := by
  have best := h.maximum _ v.optimise
  rw [score_eq p U (optimise p e)] at best
  have adj : adjustment p U (optimise p e) = adjustment p U e := rfl
  rw [adj] at best
  have low : value p (optimise p e) ≤ K := (le_sub_iff_add_le.mpr best).trans bound
  obtain ⟨μ,r⟩ := v.optimise.exact_rows v.optimised
  obtain ⟨ν,a⟩ := r.pad low
  exact ⟨ν,a.mono (fun _ w => ⟨w.sub,w.edge,w.label,w.mark,w.pass⟩)⟩

theorem Extremal.with_images (h : Extremal p F U d) (v : Valid p F U e)
    (a : Admissible p U B) (bound : score p U d - adjustment p U e + p.β * cost p.q B ≤ K) :
    ∃ μ, FixedMass e.live (Row p e) (due p e) K μ ∧
      ∀ I ∈ B, 2 ≤ I.card → throughSet e.live μ I = 0 := by
  have adj : adjustment p U (augment e B) = adjustment p U e - p.β * cost p.q (keep B) := by
    simp only [adjustment,augment,Data.live,cost_add]
    ring
  obtain ⟨μ,m⟩ := h.compare_cover (v.augment a) (K := K) (by
    rw [adj]
    linarith only [bound,mul_le_mul_of_nonneg_left (cost_keep p.hq B) p.hb.le])
  refine ⟨μ,m.mono (fun _ r => (row_augment r).1),?_⟩
  intro I hi big
  have c : (I.card:ℝ) ≤ p.R := Nat.cast_le.mpr (a _ hi).2
  have tiny := (mul_le_mul_of_nonneg_left c p.ht).trans_lt p.small
  apply through_zero
  intro Q hQ nz
  have r := (row_augment (m.support Q hQ nz)).2
  exact r.avoids p.hq p.ht (Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨hi,big⟩)))
    big tiny

def tests (p : Params) (e : Data) := e.live.powerset.filter (fun J => 2 ≤ J.card ∧ J.card ≤ p.R)

theorem Extremal.spread_cover (h : Extremal p F U d) (v : Valid p F U e)
    (pos : 0 ≤ K) (len : ∀ Q, Row p e Q → (Q.card:ℝ) ≤ L)
    (hs : 0 < s) (one : s ≤ 1) (hz : 0 ≤ z) (small : L*z ≤ 1)
    (eq : p.q = s*z)
    (bound : score p U d - adjustment p U e + p.β * (2*K*(L^2*z)) ≤ K) :
    ∃ μ, FixedMass e.live (Row p e) (due p e) K μ ∧
      ∀ I ∈ tests p e, throughSet e.live μ I ≤ price s I := by
  have size (I) (hi : I ∈ tests p e) := (mem_filter.mp hi).2
  refine Robust.spread ?_ size len hs one hz small pos
  intro A sub le
  have a : Admissible p U A.val := by
    intro I hi
    obtain ⟨t,_,c⟩ := mem_filter.mp (sub (show I ∈ A from hi))
    exact ⟨(mem_powerset.mp t).trans v.live_sub,c⟩
  have c : cost p.q A.val ≤ 2*K*(L^2*z) := by
    rw [eq]
    exact le
  obtain ⟨μ,m,b⟩ := h.with_images v a
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left c p.hb.le)).trans bound)
  exact ⟨μ,m,fun I i => b _ i (size I (sub i)).1⟩

end
end AHC.State
