import AsymptoticHadwiger.EndpointProfile
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}


def replacements (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (O : Names) (u : ℕ) :=
  d.O.filter fun x => d.G.Adj u x ∧ (∀ v ∈ O, ¬d.G.Adj v x) ∧
    (∀ i ∈ d.A, L i u → L i x) ∧
    ∀ i ∈ d.A, L i x → x ∉ exceptional d q y i → d.G.Adj x i

theorem BasePath.add_mate (base : BasePath d q y L P E' O' M)
    (nq : 0 ≤ q) (ny : 0 ≤ y) (u : v ∈ P) (m : x ∈ replacements d q y L O' v)
    (fresh' : x ∉ avoid d q y 1 (P ∪ M)) : BasePath d q y L P E' O' (insert x M) := by
  obtain ⟨s,e,c,_,a⟩ := mem_filter.mp m
  have j := base.linked.add (mem_union_left _ u) e
  have r := ((base.sampled.start le_rfl zero_le_one).add nq ny le_rfl s fresh').toSampled
  rw [← union_insert] at j r
  refine ⟨base.path,?_,j,r,?_,?_,base.full,?_⟩
  · exact disjoint_insert_right.mpr ⟨fun h => fresh fresh' (mem_union_left _ h),base.dis⟩
  · intro b mb t mt
    rcases mem_insert.mp mt with rfl|k
    · exact c _ mb
    exact base.off _ mb _ k
  · intro i mi v mv
    rcases mem_insert.mp mv with rfl|k
    · apply avoids _ mi.1 (base.exception mi)
      intro f
      obtain ⟨l,lm,w⟩ := mem_biUnion.mp f
      exact fresh' (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨l,mem_union_left _ lm,w⟩)))
    exact base.safe _ mi _ k
  rw [union_insert]
  intro i mi v mv
  rcases mem_insert.mp mv with rfl|k
  · exact a _ mi
  exact base.actual _ mi _ k

theorem BasePath.mates (base : BasePath d q y L P E' O' ∅)
    (avail : Availability d q y a b k) (size : (2:ℝ)^(P.card + T.card) ≤ a)
    (cap : P.card + T.card ≤ k) (sub : T ⊆ P)
    (many : ∀ v ∈ T, b < (replacements d q y L O' v).card) :
    ∃ M, BasePath d q y L P E' O' M ∧ M.card ≤ T.card ∧
      ∀ v ∈ T, ∃ x ∈ M, ∀ i ∈ d.A, L i v → L i x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,base,le_rfl,by simp⟩
  | insert v T nv ih =>
    have t := subset_insert v T
    have m := mem_insert_self v T
    rw [card_insert_of_notMem nv] at size cap
    obtain ⟨M,r,bound,get⟩ := ih ((pow_le_pow_right₀ (by norm_num)
      (by omega : P.card + T.card ≤ P.card + (T.card+1))).trans size)
      (by omega) (t.trans sub) (fun u k => many _ (t k))
    have s := card_union_le P M
    have ready := r.sampled.start ((pow_le_pow_right₀ (by norm_num)
      (by omega : (P ∪ M).card ≤ P.card + (T.card+1))).trans size) zero_le_one
    obtain ⟨x,h,n⟩ := exists_mem_notMem_of_card_lt_card
      (Nat.cast_lt.mp ((avail.bound _ ready (by omega)).trans_lt (many v m)))
    refine ⟨insert x M,r.add_mate avail.nq avail.ny (sub m) h n,?_,?_⟩
    · rw [card_insert_of_notMem nv]
      exact (card_insert_le _ _).trans (by omega)
    intro u k
    rcases mem_insert.mp k with rfl|l
    · exact ⟨x,mem_insert_self _ _,(mem_filter.mp h).2.2.2.1⟩
    obtain ⟨w,p,g⟩ := get u l
    exact ⟨w,mem_insert_of_mem p,g⟩
end
end AHC.State.Sample
