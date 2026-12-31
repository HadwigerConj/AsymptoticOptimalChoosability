import AsymptoticHadwiger.FullEndPair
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

theorem row_base (rep : j ∈ B) (pr : PrivateAt L P (f n) j) :
    ∀ K ∈ ({base f n,insert j (base f n)} : Finset Names),
      K ⊆ d.live ∧ Pass p.q p.θ d.E K ∧ K.card ≤ P.card+1 := by
  obtain ⟨_,_,_,ext⟩ := r.space.space
  have s := r.space.setup
  have sub := r.base_sub.trans (erase_subset _ _)
  have ind : d.G.IsIndepSet ↑(base f n) :=
    (parity_ind r.path.line 0).mono (show (↑(base f n) : Set ℕ) ⊆ ↑(parity f n 0)
      from erase_subset _ _)
  have lab := s.pat.active rep
  have miss (t) (h : t ∈ base f n) (e : d.G.Adj t j) : False :=
    (mem_erase.mp h).1 (pr.2 _ (sub h) (s.rules.sees _ (s.sub (sub h)) _ lab e))
  have row := r.space.tests.label_row ext (r.path.sample.mono sub) ind lab miss
    (fun _ m => s.safe _ rep _ (s.sub (sub m)))
  intro K k
  simp only [mem_insert,mem_singleton] at k
  rcases k with rfl|rfl
  · exact ⟨(subset_insert _ _).trans row.sub,row.pass.mono (subset_insert _ _),
      (card_le_card sub).trans (Nat.le_succ _)⟩
  exact ⟨row.sub,row.pass,(card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card sub) 1)⟩

theorem pairs (w : PartialProfiles d z L C P W f n)
    (near : ∀ v ∈ T, Near p d z L C P f n v)
    (part : ∀ v ∈ T, ¬CoversAt L P (f n) v → v ∈ W) :
    ∃ E, PairTests p d T E (z^300) ∧ E.card ≤ 2 ∧ ∀ S ∈ E, S.card ≤ P.card+1 := by
  obtain ⟨j,rep,pr,miss⟩ := r.common w
  let E : Finset Names := {base f n,insert j (base f n)}
  have check := r.row_base rep pr
  have adj (x) (h : x ∈ T) (v) (m : v ∈ T) (ne : x ≠ v)
      (cost : PairBudget p d (z^120) P x v E) : d.G.Adj x v := by
    by_cases a : CoversAt L P (f n) x
    · exact r.full_pair (near _ h) (near _ m) ne a cost
    by_cases b : CoversAt L P (f n) v
    · apply (r.full_pair (j:=j) (near _ m) (near _ h) ne.symm b _).symm
      unfold PairBudget at cost ⊢
      rwa [insert_comm,pair_comm v x]
    exact r.partial_pair (near _ h) (near _ m) ne rep pr
      (miss x (part x h a)) (miss v (part v m b)) cost
  have mass := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show P.card+1 ≤ P.card+3 by omega)).trans r.space.few
  obtain ⟨_,_,sp,ext⟩ := r.space.space
  have sub : T ⊆ d.O := fun _ h => r.space.setup.rules.sub (near _ h).1
  refine ⟨E,pair_tests_scale sp.large ext sp.nonneg sp.rho sp.rank sub
    (fun _ h => (near _ h).2.2.1) mass (fun K m => ⟨(check K m).1,(check K m).2.1⟩) adj,
    (card_insert_le _ _).trans (by simp),fun S m => (check S m).2.2⟩

end Frame
end
end AHC.State.Sample
