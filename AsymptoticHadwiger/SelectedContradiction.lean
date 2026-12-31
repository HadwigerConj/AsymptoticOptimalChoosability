import AsymptoticHadwiger.InsertionSupply
import AsymptoticHadwiger.RemainingLabels
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {loss : Names}

/-- Section 10, after Lemmas 21 and 22. A surviving common neighbour
must be in one of the pieces, contradicting the selected prescription. -/
theorem SelectedAt.finish {a : ℕ}
    (sel : SelectedAt d L (remainingLabels L P W a) pieces k v)
    (mv : MovedPath p d (z^120) δ L C P S N a v j J) (sub : W ⊆ N) (out : v ∉ W)
    (missing : ∃ l ∈ misses d N, ∀ B ∈ pieces, z^945 ≤ (hood d.G B v).card →
      ∀ x ∈ B, ¬L l x)
    (count : (reachedNew d.G L P W a v pieces (z^945)).card < k)
    (base : insert v S ⊆ M)
    (part : MovedPieces p d (z^120) L C S M loss a pieces)
    (ins : CanInsert p d z v (substitutes p d (z^120) L C S a) M loss pieces)
    (connect : ∀ x, Additional p d (z^120) C S x →
      Sampled d p.q (z^120) (insert v (insert x S)) →
      ¬Substitute p d (z^120) L C S a x →
      (∃ l, PrivateAt L P a l ∧ (∀ t ∈ W, ¬L l t) ∧ L l x) →
      LightPath p d (z^120) δ L C S v x b → ∀ t ∈ S.erase a, ¬d.G.Adj t x) :
    False := by
  obtain ⟨l,h,adj,no⟩ := sel.actual mv sub out missing count
  have prof := mv.first.rules
  have active := prof.active v (mv.first.sub mv.first.at_end) l ((mv.families l).mpr h.1).1
  obtain ⟨x,o,edge,r,n,u,w,sample,rec⟩ := ins l active adj
  obtain ⟨extra,cases⟩ := part.cover x o (fun m => u (base (mem_insert_of_mem m))) w sample
  have notsub : ¬Substitute p d (z^120) L C S a x :=
    fun m => n (mem_filter.mpr ⟨extra.inside,m⟩)
  have seen := prof.sees x extra.inside l active r
  have both : Sampled d p.q (z^120) (insert v (insert x S)) := by
    rw [insert_comm]
    exact sample.mono (insert_subset_insert x base)
  have off := connect x extra both notsub ⟨l,h.1,h.2,seen⟩ (.inl edge)
  rcases cases.resolve_left notsub with ⟨t,m,g⟩|⟨R,m,g⟩
  · exact off _ m g
  exact no R m (rec R m g) x g seen

end
end AHC.State.Sample
