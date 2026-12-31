import AsymptoticHadwiger.ChosenLabels

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

/-- The classes of the first end, restricted to those large enough
to sample. The clique property only concerns pairs that can be sampled
together with the path. -/
structure LeftFamily (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (P A : Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  full : ∀ v ∈ A, FullAt d.G L P (f 0) (f 1) v
  outside : Disjoint P A
  left : ∀ v ∈ A, d.G.Adj (f 0) v
  together : ∀ v ∈ A, ∀ w ∈ A, Sampled d p.q y (insert v (insert w P)) →
    v = w ∨ d.G.Adj v w
  chain : ∀ v ∈ A, ∀ w ∈ A, profileLe L v w ∨ profileLe L w v

/-- Choices made before choosing the boundary edges. The clause for
the largest member is vacuous if the first family is empty. -/
structure ProfileChoice (L : ℕ → ℕ → Prop) (P A B : Names) (f : ℕ → ℕ)
    (n x h u b : ℕ) : Prop where
  largest : A.Nonempty → b ∈ A ∩ B ∧ ∀ v ∈ A, profileLe L v b
  mem : u ∈ B
  missed : ¬L h u
  dominates : ∀ j, PrivateAt L P (f n) j → L j x → L j u
  useLargest : ∀ v ∈ A, pairCovers L P (f n) u v → x = u

theorem ProfileChoice.absent
    (m : ProfileChoice L P A B f n x h u b)
    (r : j ∈ chosenLabels L P A J (f n) u) : ¬L j x :=
  fun k => r.2.2.1 (m.dominates j r.2.1 k)

theorem ProfileChoice.to_endChoices
    (m : ProfileChoice L P A B f n x h u b)
    (a : LeftFamily p d y L P A f n)
    (c : Comparison p d y δ L C P B J k f n x i h)
    (edge : reaches d.G u (parity f n 1))
    (good : ∀ v ∈ A ∩ B, v ∉ exceptions d p.q y P)
    (reserve : Reserved p d y P Z i x)
    (R : Names) (sub : B ⊆ R) (over : R ⊆ B ∪ (C \ Z)) (s : Sampled d p.q y R) :
    EndChoices p d y L P R (A ∩ R) J (chosenLabels L P A J (f n) u) f n x h u b := by
  have path := c.setup.first
  obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have pr := ((subset_insert x P).trans c.fixed).trans sub
  have high (v) (r : v ∈ A) := (m.largest ⟨v,r⟩).2 _ r
  refine ⟨inter_subset_right,fun v r => a.full v (mem_inter.mp r).1,
    fun v r => a.left v (mem_inter.mp r).1,?_,?_,?_,?_,
    fun v r => high v (mem_inter.mp r).1,sub m.mem,edge,m.missed,fun _ k => k.2.2.1,
    fun _ k => k.1,?_,?_⟩
  · intro v r t
    have va := (mem_inter.mp r).1
    rcases mem_insert.mp t with rfl|t
    · exact l.diff (c.start.2 _ l.right.1 (c.inc _ ((a.full _ va).1 _ c.start))).symm
    exact disjoint_left.mp a.outside t va
  · intro v r e
    obtain ⟨va,vr⟩ := mem_inter.mp r
    rcases mem_union.mp (over vr) with vb|o
    · exact good _ (mem_inter.mpr ⟨va,vb⟩) e
    exact (mem_sdiff.mp o).2 (reserve.pathLabels e)
  · intro v r w t
    exact a.together _ (mem_inter.mp r).1 _ (mem_inter.mp t).1
      (s.mono (insert_subset (mem_inter.mp r).2 (insert_subset (mem_inter.mp t).2 pr)))
  · rintro ⟨v,r⟩
    exact inter_subset_inter (Subset.refl A) sub (m.largest ⟨v,(mem_inter.mp r).1⟩).1
  · intro v r q hq seen j lab
    have va := (mem_inter.mp r).1
    have pair := hq.2.2.2 _ va seen
    rw [m.useLargest _ va pair]
    exact ⟨pair j lab,pair j lab⟩
  exact fun j r lab miss no => ⟨r,lab,miss,fun v va seen => (no (high v va j seen)).elim⟩

end
end AHC.State.Sample
