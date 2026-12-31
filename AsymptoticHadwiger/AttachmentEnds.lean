import AsymptoticHadwiger.PairedAttachment
import AsymptoticHadwiger.Attachment

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

def reversePath (f : ℕ → ℕ) (n i : ℕ) := f (n-i)

theorem FirstPath.reverse {w : ℕ → ℝ} {r : ℝ}
    (path : FirstPath d p.q y L P f n w r) :
    FirstPath d p.q y L P (reversePath f n) n w r := by
  have l := path.line
  refine ⟨⟨fun i _ => l.inside _ (Nat.sub_le n i),?_,?_⟩,?_,path.len,?_,?_,
    path.growth,path.sample,path.full,path.actual⟩
  · intro i a j b e
    have := l.inj (n-i) (Nat.sub_le _ _) (n-j) (Nat.sub_le _ _) e
    omega
  · intro i a j b
    rw [reversePath,reversePath,l.adj _ (Nat.sub_le _ _) _ (Nat.sub_le _ _)]
    omega
  · ext x
    rw [mem_vertices]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact l.inside _ (Nat.sub_le _ _)
    intro t
    rw [← path.eq] at t
    obtain ⟨i,a,rfl⟩ := mem_vertices.mp t
    exact ⟨n-i,Nat.sub_le _ _,by simp [reversePath,Nat.sub_sub_self a]⟩
  · simpa [reversePath] using path.right
  simpa [reversePath] using path.left

theorem FirstPath.adjacent_left
    (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (rules : ProfileRules p d y C L)
    (gr : Growth d.G (insert x P) (rounded p d) L (p.L-1)) (out : x ∉ P)
    (mates : EndMates p d y L C P (f 0) (f n) x v u)
    (share : SharesAt L P (f 0) x)
    (attach : ∀ t ∈ P.erase (f 0), d.G.Adj t x ↔ t = f 1) :
    d.G.Adj (f 0) x := by
  obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  obtain ⟨j,lab,hit⟩ := share
  have m := mem_erase.mpr ⟨l.left.2.2.1.ne.symm,l.left.2.1⟩
  have e := (attach _ m).mpr rfl
  have low := path.attachment_lower gr out lab hit (.inl rfl)
    ⟨_,mem_erase.mpr ⟨l.inner,m⟩,e⟩
  have sides := parity_sides path.line path.eq
  have ep : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have first : f 1 ∈ parity f n 1 := in_parity.mpr ⟨1,path.len,rfl,rfl⟩
  by_contra no
  apply low.not_gt
  apply path.mate_upper test vld room rules out e mates
  intro t k h
  have ne : t ≠ f 0 := fun a => no (a ▸ h)
  have eq := (attach _ (mem_erase.mpr ⟨ne,ep k⟩)).mp h
  exact disjoint_left.mp sides.disjoint (eq ▸ k) first

theorem FirstPath.adjacent_right
    (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (rules : ProfileRules p d y C L)
    (gr : Growth d.G (insert x P) (rounded p d) L (p.L-1)) (out : x ∉ P)
    (mates : EndMates p d y L C P (f n) (f 0) x v u)
    (share : SharesAt L P (f n) x)
    (attach : ∀ t ∈ P.erase (f n), d.G.Adj t x ↔ t = f (n-1)) :
    d.G.Adj (f n) x := by
  have rev := path.reverse
  have a := rev.adjacent_left test vld room rules gr out (v:=v) (u:=u)
  simpa only [reversePath,Nat.sub_zero,Nat.sub_self] using
    a (by simpa [reversePath] using mates) (by simpa [reversePath] using share)
      (by simpa [reversePath] using attach)

end
end AHC.State.Sample
