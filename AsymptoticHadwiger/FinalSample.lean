import AsymptoticHadwiger.ComparisonWeights

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}

structure FinalSample (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (P B S : Names) (J : Set ℕ) (b x i h q : ℕ) : Prop where
  sub : S ⊆ B
  con : Joined d.G S
  dis : Disjoint (insert x P) S
  edge : reaches d.G b S
  miss : ¬AHC.Path.contact L S i
  avoid : ¬AHC.Path.contact L S h
  rep : q ∈ J
  priv : PrivateAt L P b q
  sees : AHC.Path.contact L S q
  absent : ¬L q x
  safe : ∀ t ∈ S, t ∉ exceptions d p.q y P

def middle (P : Names) (f : ℕ → ℕ) (n : ℕ) := (P.erase (f 0)).erase (f n)

namespace Comparison
variable (c : Comparison p d y δ L C P B J k f n x i h)
include c

theorem odd (m : reaches d.G v (parity f n 1)) :
    reaches d.G v (middle P f n) := by
  obtain ⟨t,u,e⟩ := m
  have a := c.setup.first.odd_inside
  obtain ⟨ne,l⟩ := mem_erase.mp (a.1 u)
  exact ⟨t,mem_erase.mpr ⟨ne,mem_erase.mpr ⟨fun eq => a.2 (eq ▸ u),l⟩⟩,e⟩

theorem entrance (s : FinalSample p d y L P B S J (f n) x i h q) :
    Entrance d.G B (middle P f n) S (restricted L (insert i J)) (f 0) x
      ⟨h,Set.mem_insert_of_mem _ c.rep⟩ ⟨i,Set.mem_insert _ _⟩
      ⟨q,Set.mem_insert_of_mem _ s.rep⟩ := by
  have path := c.setup.first
  obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have sub : P ⊆ B := (subset_insert x P).trans c.fixed
  have core : middle P f n ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have ym := mem_erase.mpr ⟨l.right.2.2.1.ne.symm,l.right.2.1⟩
  have ya := mem_erase.mpr ⟨l.other,l.right.2.1⟩
  have del := (l.right.remove_other l.diff.symm l.other).delete (l.left.delete l.joined)
  have m (t) (pr : PrivateAt L P (f n) t) : ¬AHC.Path.contact L (middle P f n) t := by
    rintro ⟨a,u,b⟩
    exact (mem_erase.mp u).1 (pr.2 _ (core u) b)
  refine ⟨s.sub,core.trans sub,s.con,del,sub l.left.1,c.fixed (mem_insert_self _ _),
    ⟨_,mem_erase.mpr ⟨l.inner,mem_erase.mpr ⟨l.left.2.2.1.ne.symm,l.left.2.1⟩⟩,l.left.2.2.1⟩,
    ⟨_,mem_erase.mpr ⟨l.right.2.2.1.ne.symm,ya⟩,((c.attach _ ym).mpr rfl).symm⟩,
    c.start.1,c.sees,fun e => l.diff (c.start.2 _ l.right.1 (c.inc _ e)).symm,
    fun e => l.diff (c.priv.2 _ l.left.1 e),?_,m i c.priv,s.avoid,s.miss,
    s.sees,m q s.priv,fun e => l.diff (s.priv.2 _ l.left.1 e),s.absent⟩
  rintro ⟨a,u,b⟩
  exact (mem_erase.mp (mem_erase.mp u).2).1 (c.start.2 _ (core u) b)

end Comparison
end
end AHC.State.Sample
