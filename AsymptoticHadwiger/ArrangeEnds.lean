import AsymptoticHadwiger.FixedPositions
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

theorem arrange {X Y : Names}
    (eq : N = held d z C κ P f n)
    (a : LabelTable d p.q (z^120) L C P N X (f 0) pieces k)
    (b : LabelTable d p.q (z^120) L C P N Y (f n) pieces k)
    (sx : (X.card:ℝ) ≤ z^404) (sy : (Y.card:ℝ) ≤ z^404) :
    ∃ T g, ∃ free : Names, Frame p d z δ L C D B T κ g n ∧ parity g n 1 = parity f n 1 ∧
      (∀ u ∈ ({g 0,g n} : Names), u ∉ free →
        z^400 < ((replacements d p.q (z^120) L (parity g n 1) u).card:ℝ)) ∧
      ∀ u ∈ ({g 0,g n} : Names), u ∈ free →
        PreparedEnd d p.q (z^120) L C T N u pieces k := by
  subst N
  let N := held d z C κ P f n
  let Z := X ∪ Y ∪ exceptions d p.q (z^120) N
  obtain ⟨_,_,sp,ext⟩ := r.space.space
  have sub : N ⊆ d.O := (filter_subset _ _).trans r.path.sample.sub
  have le : (Z.card:ℝ) ≤ z^410 := joint_exceptions sp ext sub r.size_held sx sy
  obtain ⟨T,g,q,o,l,j,s,t,h⟩ := r.both (le.trans
    (pow_le_pow_right₀ (by linarith only [sp.large] : 1 ≤ z) (by decide : 410 ≤ 800)))
  obtain ⟨dis,fixed⟩ := r.safe_held o s t h
  refine ⟨T,g,T \ Z,q,o,?_,?_⟩
  · intro u m no
    have ut : u ∈ T := by
      rcases mem_insert.mp m with rfl|h
      · exact q.path.line.inside _ (Nat.zero_le _)
      rw [mem_singleton.mp h]
      exact q.path.line.inside _ le_rfl
    exact q.fixed_many ut (fixed _ m (by_contra fun b => no (mem_sdiff.mpr ⟨ut,b⟩)))
  intro u m e
  have good : u ∉ exceptions d p.q (z^120) N :=
    fun h => (mem_sdiff.mp e).2 (mem_union_right _ h)
  rcases mem_insert.mp m with rfl|m
  · exact a.prepare good l (dis.mono_right (subset_union_left.trans subset_union_left))
  obtain rfl := mem_singleton.mp m
  exact b.prepare good j (dis.mono_right (subset_union_right.trans subset_union_left))

end Frame
end
end AHC.State.Sample
