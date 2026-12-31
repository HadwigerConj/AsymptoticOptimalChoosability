import AsymptoticHadwiger.ContactSizes
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ContactData
variable (a : ContactData p d z δ L C P W J k f n x i h q u l)
  (r : ReturnLine p d L J W T (f n) u i g m)
include a r

theorem smaller : insert x P ∪ T.erase (f n) ⊆ insert x P ∪ insert u W :=
  by
    have c := a.comp
    exact union_subset c.fixed (r.beyond.trans subset_union_right)

theorem clean : ∀ v ∈ insert x (T.erase (f n)), v ∉ exceptions d p.q (z^120) P := by
  intro v h
  exact (mem_insert.mp h).elim (fun t => t.symm ▸ a.comp.good) fun m => a.good _ (r.beyond m)

theorem pair (s : EndSpace p d z δ L C P J k f n) (hs : δ ≤ 1/100)
    (size : k = ⌈6/δ⌉₊) (supply : MateSupply p d L C z) (few : (2:ℝ)^(k+k) ≤ z) :
    PathPair p d (z^120) L P T (T.erase (f n)) (insert x P ∪ T.erase (f n)) f g n m x := by
  have c := a.comp
  have e := c.setup
  have path := e.first
  have first : FirstPath d p.q (z^120) L P f n (rounded p d) (p.L-1) := e.rate.symm ▸ path
  have cover := a.not_covers r s hs size supply few
  unfold CoversAt at cover
  push Not at cover
  obtain ⟨j,priv,no⟩ := cover
  obtain ⟨F,U,_,ext⟩ := s.space
  obtain ⟨t,mk,only⟩ := r.right
  refine ⟨first,r.path,r.eq,r.len,r.first,rfl,rfl,a.dis.symm.mono_right r.beyond,
    c.out,c.bx,?_,fun v m w b => a.off s _ m _ (r.beyond b),
    ⟨i,c.priv,fun v m k => a.miss ⟨v,r.beyond m,k⟩⟩,c.partialEnd,⟨j,priv,?_⟩,
    ⟨t.val,mk,only⟩,?_⟩
  · intro v m h
    have side := parity_sides path.line path.eq
    have sub : parity f n 0 ⊆ P := side.cover ▸ subset_union_left
    have eq := (c.attach v (erase_subset_erase _ sub m)).mp h
    have edge := (path.line.ends path.eq path.len path.growth path.left path.right).1.right.2.2.1
    have b : f n ∈ parity f n 0 := in_parity.mpr ⟨n,le_rfl,
      even_length (path.line.number path.growth path.len path.left path.right).toHyp,rfl⟩
    exact side.even b (eq ▸ (mem_erase.mp m).2) edge.ne edge
  · intro v m h
    exact (mem_insert.mp (r.beyond m)).elim (fun t => no (t ▸ h)) fun b => a.previous priv _ b h
  apply e.rules.effective_growth s.tests ext s.room (by linarith only [e.rate,e.pos])
    (c.sample.mono (a.smaller r)) ((a.smaller r).trans c.sub) e.pat e.safe
  rw [size]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (a.capacity r hs))

end ContactData
end
end AHC.State.Sample
