import AsymptoticHadwiger.EndNeighbours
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

variable {E : Finset Names}

theorem half_pair (a : Near p d z L C P f n x) (b : Near p d z L C P f n v)
    (ne : x ≠ v) (no : ¬d.G.Adj x v) (cost : PairBudget p d (z^120) P x v E)
    (sup : Supports p d (z^120) S (insert x (insert v (base f n))) T)
    (check : T ∪ base f n ∈ E) (sc : S ⊆ C) (con : Joined d.G S)
    (inc : insert x (insert v (base f n)) ⊆ S) :
    2*(rounded p d x + (rounded p d v + ∑ u ∈ base f n, rounded p d u)) <
      ∑ u ∈ S, rounded p d u := by
  let I := base f n
  let Q := insert x (insert v I)
  have ip : I ⊆ P := r.base_sub.trans (erase_subset _ _)
  have ox : x ∉ I := fun m => a.2.1 (ip m)
  have ov : v ∉ I := fun m => b.2.1 (ip m)
  have ind : d.G.IsIndepSet ↑Q := by
    unfold Q
    rw [← singleton_union,← singleton_union (x:=v)]
    have ev : d.G.IsIndepSet ↑I :=
      (parity_ind r.path.line 0).mono (show (↑I : Set ℕ) ⊆ ↑(parity f n 0) from erase_subset _ _)
    have vi : d.G.IsIndepSet ↑({v} ∪ I : Names) := independent_across
      (by simp [SimpleGraph.IsIndepSet]) ev (by
        intro t h w m e
        obtain rfl := mem_singleton.mp h
        exact r.off b m e.symm)
    apply independent_across (by simp [SimpleGraph.IsIndepSet]) vi
    intro t h w m e
    obtain rfl := mem_singleton.mp h
    rcases mem_union.mp m with k|k
    · obtain rfl := mem_singleton.mp k
      exact no e
    exact r.off a k e.symm
  obtain ⟨_,_,_,ext⟩ := r.space.space
  have budget : Sampled d p.q (z^120) Q ∨ Pass p.q p.θ d.E (T ∪ Q) := by
    rcases cost with h|h
    · exact .inl (h.mono (insert_subset_insert _ (insert_subset_insert _ ip)))
    right
    rw [show T ∪ Q = T ∪ base f n ∪ {x,v} by ext; simp [Q,I]]
    exact h _ check
  have bound := sup.bound r.space.tests ext r.space.room
    (sc.trans r.space.setup.rules.sub) con inc ind budget
  have pos : 0 ≤ ∑ t ∈ Q, rounded p d t := by
    apply sum_nonneg
    intro t h
    rcases mem_insert.mp h with e|k
    · exact (r.space.growth a.1 a.2.2.1).positive _ (e.symm ▸ mem_insert_self x P) |>.le
    rcases mem_insert.mp k with e|m
    · exact (r.space.growth b.1 b.2.2.1).positive _ (e.symm ▸ mem_insert_self v P) |>.le
    exact (r.path.growth.positive _ (ip m)).le
  have le : 2 ≤ p.L := by linarith only [r.space.setup.rate,r.space.setup.pos]
  have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right le pos) bound
  unfold Q at lt
  rw [sum_insert (by simp [ne,ox]),sum_insert ov] at lt
  exact lt

end Frame
end
end AHC.State.Sample
