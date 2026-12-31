import AsymptoticHadwiger.SearchOutcome
import AsymptoticHadwiger.ContractGroups
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}

namespace Run
variable {z : Run p} {i : Roots p.S p.t} {reward : ℝ}


def roots (z : Run p) (a : ↥z.stage.A) := (z.groups a.val).roots
def block (z : Run p) (a : ↥z.stage.A) := (z.groups a.val).block

theorem Live.connect (h : p.Sound) (live : Live F z) {Y : Names}
    (common : Common p.G Y p.X ⌈1/p.ξ⌉₊ p.ξ p.t) (dis : Disjoint Y p.X)
    (sub : p.S ⊆ Y) (card : p.S.card = min p.t (Y.card - ⌈p.ξ^2*p.t⌉₊))
    (degree : Sparse p.G Y p.t p.r)
    (room : p.ξ^3*p.t + ⌈1/p.ξ⌉₊*(p.t:ℝ)^(1-p.r/5) ≤ p.ξ^2*p.t) :
    ∃ c, Groups p.G z.stage.W z.roots z.block c := by
  have f := live.2.family
  have ok := live.1
  have valid (a : ↥z.stage.A) := f.valid _ a.property
  have same : (fun x y : ℕ => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  refine common.contract_groups (P:=z.roots) (B:=z.block) (w:=p.w) h.positive dis sub card degree room
    (fun i => (valid i).real) (fun i => ⟨_,f.own _ i.property⟩)
    (fun i => (valid i).sub.trans (ok.inside.trans (filter_subset _ _))) ok.ordinary
    ?_ ?_ (fun i => (valid i).attach) ?_ (fun i => (valid i).paid)
    (fun i => f.bound ok i.property)
  · intro i j ne
    rw [same]
    exact f.apart _ i.property _ j.property (fun e => ne (Subtype.ext e))
  · intro i
    rw [same]
    exact (valid i).away h ok
  intro i j ne
  rw [same]
  exact f.touch _ i.property _ j.property (fun e => ne (Subtype.ext e))

theorem Live.restoration (h : p.Sound) (live : Live F z) {c : ↥z.stage.A → ℕ}
    (groups : Groups p.G z.stage.W z.roots z.block c) :
    Restoration (contract p.G z.stage.W z.roots z.block c)
      (groupRoots ↥z.stage.A z.stage.W) (translated z.stage.A z.stage.W z.stage.E)
      (score z.stage.W z.block p.w) (z.stage.stamp ∘ nameOf) (p.cap z.stage.l) := by
  obtain ⟨ok,r⟩ := live
  obtain ⟨lo,hi⟩ := h.levels ok.level
  have b (a : ↥z.stage.A) := r.family.valid _ a.property
  exact ok.record.restore lo hi (fun _ m => (ok.range _ m).1) (ok.apart h) ok.avail ok.fixed
    (fun x e => (h.weights x (ok.inside (ok.avail e))).1)
    (fun i => (b i).sub) (fun i => (b i).ind) (fun i => (b i).assigned) groups

theorem Live.clock (h : p.Sound) (live : Live F z) :
    ∃ stamp : Nodes z.stage.A z.stage.W → Roots p.S p.t,
      Set.InjOn stamp ↑(groupRoots ↥z.stage.A z.stage.W) ∧
      ∀ v ∈ groupRoots ↥z.stage.A z.stage.W, (z.stage.stamp ∘ nameOf) v = z.level (stamp v) := by
  have pos : 0 < Fintype.card (Roots p.S p.t) := by rw [roots_card h.rootSize]; exact h.time
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  let e (a : ↥z.stage.A) : ↥p.S := ⟨a.val,live.1.labels a.property⟩
  refine ⟨Sum.elim (fun a => Sum.inl (e a)) (fun _ => v),?_,?_⟩
  · intro x hx y hy eq
    obtain ⟨a,rfl⟩ := in_groupRoots.mp hx
    obtain ⟨b,rfl⟩ := in_groupRoots.mp hy
    exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : ↥p.S => x.val) (Sum.inl.inj eq : e a = e b)))
  intro x hx
  obtain ⟨a,rfl⟩ := in_groupRoots.mp hx
  exact live.2.created (e a) a.property
end Run
end
end AHC.Earlier
