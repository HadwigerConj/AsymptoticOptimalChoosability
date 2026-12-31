import AsymptoticHadwiger.CommonEndLabel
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

theorem partial_pair (a : Near p d z L C P f n x) (b : Near p d z L C P f n v)
    (ne : x ≠ v) (rep : j ∈ B) (pr : PrivateAt L P (f n) j)
    (mx : ¬L j x) (mv : ¬L j v)
    (cost : PairBudget p d (z^120) P x v {base f n,insert j (base f n)}) : d.G.Adj x v := by
  have s := r.space.setup
  have bn := r.path.line.inside n le_rfl
  have h := r.path.odd_inside.1 r.path.penultimate.1
  let S := insert x (insert v P)
  let I := insert x (insert v (base f n))
  have sub : S ⊆ C := insert_subset a.1 (insert_subset b.1 s.sub)
  have inc : I ⊆ S := insert_subset_insert _ (insert_subset_insert _
    (r.base_sub.trans (erase_subset _ _)))
  have con : Joined d.G S :=
    (((parity_sides r.path.line r.path.eq).joined).add (mem_erase.mp h).2 (r.edge b)).add
      (mem_insert_of_mem (mem_erase.mp h).2) (r.edge a)
  have lab := s.pat.active rep
  have sup : Supports p d (z^120) S I {j} := by
    refine .inr ⟨j,lab,rfl,⟨_,mem_insert_of_mem (mem_insert_of_mem bn),
      s.rules.actual _ (s.sub bn) j pr.1 (s.safe _ rep _ (s.sub bn))⟩,?_,
      fun _ m => s.safe _ rep _ (sub (inc m))⟩
    intro t m e
    have see := s.rules.sees _ (sub (inc m)) j lab e
    rcases mem_insert.mp m with eq|k
    · exact mx (eq ▸ see)
    rcases mem_insert.mp k with eq|l
    · exact mv (eq ▸ see)
    obtain ⟨q,c⟩ := mem_erase.mp (r.base_sub l)
    exact q (pr.2 _ c see)
  by_contra no
  have high := r.half_pair a b ne no cost sup (by simp) sub con inc
  unfold S at high
  rw [sum_insert (by simp [ne,a.2.1]),sum_insert b.2.1] at high
  unfold base at high
  linarith only [r.short_even,r.lower a,r.lower b,high,
    add_sum_erase _ (rounded p d) r.last_even]

end Frame
end
end AHC.State.Sample
