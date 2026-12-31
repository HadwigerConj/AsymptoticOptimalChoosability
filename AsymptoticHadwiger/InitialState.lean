import AsymptoticHadwiger.MaximumState
import AsymptoticHadwiger.Weighted
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {A : Names} {E : Images} {w : ℕ → ℝ}

def start (F : SimpleGraph ℕ) (U A : Names) (E : Images) (w : ℕ → ℝ) : Data where
  O := U \ A
  L := A
  A := A
  G := F
  J := F.Adj
  marks := ∅
  cert := ∅
  E := E
  w := w

local notation "D" => start F U A E w

theorem start_live (sub : A ⊆ U) : (D).live = U := sdiff_union_of_subset sub

theorem start_score (p : Params) (F : SimpleGraph ℕ) (U A : Names) (E : Images)
    (w : ℕ → ℝ) (sub : A ⊆ U) :
    score p U (start F U A E w) = (∑ v ∈ A, w v) + (∑ v ∈ U \ A, w v) / p.L +
      p.β * (A.card - cost p.q E) - p.τ * A.card := by
  have e : ((U \ A).card : ℝ) + A.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  unfold score
  rw [start_live sub]
  simp only [start,card_empty,Nat.cast_zero,mul_zero,add_zero,sub_zero]
  rw [show 2 * (U.card : ℝ) - U.card - (U \ A).card = A.card by linarith]

theorem start_legal (cl : F.IsClique ↑A) (sizes : ∀ I ∈ E, 2 ≤ I.card ∧ I.card ≤ p.R)
    {Q : Names} (r : Row p D Q) : Legal F E Q := by
  have edge (i) (hi : i ∈ Q) (o : i ∈ (D).O) (j) (hj : j ∈ Q) : ¬F.Adj i j :=
    r.edge i hi o j hj (r.sub hj)
  constructor
  · intro x hx y hy ne e
    rcases mem_union.mp (r.sub hx) with o|l
    · exact edge _ hx o _ hy e
    rcases mem_union.mp (r.sub hy) with z|m
    · exact edge _ hy z _ hx e.symm
    exact r.label x hx l y hy m (cl l m ne)
  · intro I hi
    exact r.pass.avoids p.hq p.ht hi (sizes I hi).1
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sizes I hi).2) p.ht).trans_lt p.small)

theorem start_valid (minor : HadAtMost F p.t) (sub : A ⊆ U) (cl : F.IsClique ↑A)
    (images : ∀ I ∈ E, I ⊆ U ∧ 2 ≤ I.card ∧ I.card ≤ p.R)
    (nn : ∀ x ∈ U, 0 ≤ w x)
    (dual : ∀ Q ⊆ U, Legal F E Q → ∑ x ∈ Q, w x ≤ 1) :
    Valid p F U D := by
  have live : (D).live = U := start_live sub
  refine ⟨?_,sdiff_disjoint,Subset.rfl,fun _ _ _ _ h => SimpleGraph.Adj.symm h,
    fun _ _ _ _ e => e,fun _ i _ j n => cl i j n,?_,?_,?_,images,?_,?_⟩
  · exact ⟨{
      b := fun i => {i}
      sub := fun i hi => singleton_subset_iff.mpr (live ▸ hi)
      name := fun _ _ => mem_singleton_self _
      connected := fun i _ => .single i
      separate := fun _ _ _ _ ne => by simpa using ne
      edges := fun _ _ _ _ e => ⟨_,mem_singleton_self _,_,mem_singleton_self _,e⟩ }⟩
  · intro S s ne
    obtain ⟨x,hx⟩ := ne
    refine ⟨x,hx,S.erase x,(card_erase_lt_of_mem hx).trans_le
      ((card_le_card s).trans (minor.clique_card cl)),?_⟩
    exact fun y hy e => mem_erase.mpr ⟨(show F.Adj x y from e).ne.symm,hy⟩
  · simp [start]
  · simp [start]
  · intro x hx
    exact nn _ (live ▸ hx)
  · intro Q r
    exact dual Q (r.sub.trans live.subset) (start_legal cl (fun I hi => (images I hi).2) r)

end
end AHC.State
