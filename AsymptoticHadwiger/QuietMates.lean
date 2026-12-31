import AsymptoticHadwiger.FrameWeights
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

def quiet (d : Data) (C : Names) (κ : ℕ → Names) (O : Names) (a : ℕ) :=
  (hood d.G (ReturnCopy.group C κ a) a).filter fun v => ∀ u ∈ O, ¬d.G.Adj u v

def fixed (d : Data) (z : ℝ) (C : Names) (κ : ℕ → Names) (O : Names) (a : ℕ) :=
  z^900 ≤ ((quiet d C κ O a).card:ℝ)

variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem fixed_many (m : u ∈ P) (a : fixed d z C κ (parity f n 1) u) :
    z^400 < ((replacements d p.q (z^120) L (parity f n 1) u).card:ℝ) := by
  obtain ⟨_,_,sp,_⟩ := r.space.space
  have ix := r.dom.ix.restrict r.dom.sub
  have rules := r.space.setup.rules
  apply lt_of_lt_of_le (pow_lt_pow_right₀ (by linarith only [sp.large] : 1 < z)
    (by decide : 400 < 900))
  apply a.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v b
  obtain ⟨q,off⟩ := mem_filter.mp b
  obtain ⟨g,e⟩ := mem_filter.mp q
  obtain ⟨c,k⟩ := mem_filter.mp g
  have h := ix.same v c u (r.space.setup.sub m) k
  exact mem_filter.mpr ⟨ix.inside c,e,off,fun i _ => (h.2 i).mpr,fun i _ => rules.actual v c i⟩

theorem pick_mate (free : ¬fixed d z C κ (parity f n 1) (f 0)) (loss : (Z.card:ℝ) ≤ z^800) :
    ∃ v, Additional p d (z^120) C P v ∧ v ∉ Z ∧ κ v = κ (f 0) ∧ d.G.Adj (f 0) v ∧
      ∃ u ∈ parity f n 1, d.G.Adj u v := by
  obtain ⟨_,_,sp,ext⟩ := r.space.space
  have ac := r.space.setup.sub (r.path.line.inside 0 (Nat.zero_le _))
  let A := ReturnCopy.group C κ (f 0)
  let Q := quiet d C κ (parity f n 1) (f 0)
  let W := hood d.G A (f 0)
  have many : z^940 < (W.card:ℝ) := by
    by_contra! h
    obtain ⟨v,m,e⟩ := ((r.dom.small _ ac).1 W h).2 _ (mem_filter.mpr ⟨ac,rfl⟩)
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,e⟩)
  have low : (Q.card:ℝ) < z^900 := lt_of_not_ge free
  have bound : z^900 ≤ ((W \ Q).card:ℝ) := by
    linarith only [after_delete W Q,low,many,
      power_gap sp.large (by decide : 900 < 940) (by norm_num : (2:ℝ) ≤ 3000)]
  have sub : W \ Q ⊆ C := sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ _)).trans r.space.few
  obtain ⟨v,m,b,ad⟩ := sp.additional ext r.path.sample few sub r.space.setup.rules.sub bound loss
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  obtain ⟨c,e⟩ := mem_filter.mp a
  refine ⟨v,ad,b,(mem_filter.mp c).2,e,?_⟩
  by_contra! no
  exact n (mem_filter.mpr ⟨a,no⟩)

end Frame
end
end AHC.State.Sample
