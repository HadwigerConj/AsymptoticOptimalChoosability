import AsymptoticHadwiger.LightestPath
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}

theorem Lightest.lower (best : Lightest p d y L C P)
    (pc : P ⊆ C) (con : Joined d.G P) (all : Path.Meets L ↑d.A P)
    (leaf : LeafAt d.G P u x) (vc : v ∈ C) (out : v ∉ P)
    (sample : Sampled d p.q y (insert v P)) (full : FullAt d.G L P u x v) :
    rounded p d u ≤ rounded p d v := by
  have xh := mem_erase.mpr ⟨leaf.2.2.1.ne.symm,leaf.2.1⟩
  have j := (leaf.delete con).add xh ((full.2 _ xh).mpr rfl)
  have o : v ∉ P.erase u := fun m => out (mem_erase.mp m).2
  have b : (insert v (P.erase u)).card = P.card := by
    rw [card_insert_of_notMem o,card_erase_add_one leaf.1]
  have h : Path.Meets L ↑d.A (insert v (P.erase u)) := by
    intro i m
    by_cases a : ∃ t ∈ P.erase u, L i t
    · obtain ⟨t,e,l⟩ := a
      exact ⟨t,mem_insert_of_mem e,l⟩
    have one (t) (n : t ∈ P) (l : L i t) : t = u :=
      by_contra fun k => a ⟨_,mem_erase.mpr ⟨k,n⟩,l⟩
    obtain ⟨t,n,l⟩ := all _ m
    exact ⟨v,mem_insert_self _ _,full.1 i ⟨one t n l ▸ l,one⟩⟩
  have le := best _ (insert_subset vc ((erase_subset _ _).trans pc)) b
    (sample.mono (insert_subset_insert v (erase_subset _ _))) j h
  rw [sum_insert o] at le
  linarith only [le,add_sum_erase P (rounded p d) leaf.1]

theorem Lightest.transport (best : Lightest p d y L C P) (r : Replica p d L P σ) :
    Lightest p d y L C (P.image σ) := by
  intro T sub eq s j a
  rw [r.wt_eq Subset.rfl]
  exact best T sub (eq.trans (r.card Subset.rfl)) s j a

end
end AHC.State.Sample
