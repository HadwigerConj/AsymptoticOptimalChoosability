import AsymptoticHadwiger.SampleRows
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}

open scoped Classical

def Thin (G : SimpleGraph ℕ) (W : Names) (h : ℝ) :=
  ∀ S ⊆ W, S.Nonempty → ∃ v ∈ S, ((hood G S v).card:ℝ) < h

def Dense (G : SimpleGraph ℕ) (W : Names) (h : ℝ) :=
  ∀ v ∈ W, h ≤ ((hood G W v).card:ℝ)

theorem peel (G : SimpleGraph ℕ) (W : Names) (h : ℝ) :
    ∃ S ⊆ W, Dense G S h ∧ Thin G (W \ S) h := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases high : Dense G W h
    · refine ⟨W,Subset.rfl,high,?_⟩
      rintro S s ⟨x,m⟩
      have := s m
      simp at this
    unfold Dense at high
    push Not at high
    obtain ⟨v,m,low⟩ := high
    obtain ⟨S,s,b,t⟩ := ih _ (erase_ssubset m)
    refine ⟨S,s.trans (erase_subset _ _),b,?_⟩
    intro J k ne
    by_cases u : v ∈ J
    · refine ⟨v,u,lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) low⟩
      exact filter_subset_filter _ (k.trans sdiff_subset)
    apply t J _ ne
    intro i mi
    obtain ⟨a,f⟩ := mem_sdiff.mp (k mi)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,a⟩,f⟩

theorem empty_ready (d : Data) (q y : ℝ) (na : 0 ≤ a) : Ready d q y a 1 ∅ := by
  refine ⟨⟨empty_subset _,?_,?_⟩,?_⟩
  · simp [term]
  · simp
  simpa [mass,term] using na

theorem Availability.pick_thin (f : Availability d q y a b k) (nb : 0 ≤ b) (nh : 0 < h)
    (sub : W ⊆ d.O) (thin : Thin d.G W h) (init : Ready d q y a 1 B)
    (ind : d.G.IsIndepSet ↑B) (off : ∀ x ∈ B, ∀ v ∈ W, ¬d.G.Adj x v)
    (space : B.card + n ≤ k) (size : n * (b+h) ≤ W.card) :
    ∃ S, Ready d q y a 1 S ∧ d.G.IsIndepSet ↑S ∧ B.card + n ≤ S.card := by
  induction n generalizing B W with
  | zero => exact ⟨B,init,ind,by simp⟩
  | succ n ih =>
    let A := avoid d q y 1 B
    let T := W \ A
    have small : (A.card:ℝ) ≤ b := f.bound _ init (by omega)
    have cw : (W.card:ℝ) ≤ T.card + (A.card:ℝ) := by
      have s : W ⊆ T ∪ A := by simp [T]
      exact_mod_cast (card_le_card s).trans (card_union_le _ _)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at size
    have qt : 0 < (T.card:ℝ) := by
      linarith only [size,small,cw,nh,
        mul_nonneg (Nat.cast_nonneg n) (add_nonneg nb nh.le)]
    obtain ⟨v,m,r⟩ := thin T sdiff_subset (card_pos.mp (Nat.cast_pos.mp qt))
    obtain ⟨mv,nv⟩ := mem_sdiff.mp m
    have t : Ready d q y a 1 (insert v B) := init.add f.nq f.ny le_rfl (sub mv) nv
    have u : d.G.IsIndepSet ↑(insert v B) := by
      intro i hi j hj e z
      rcases mem_insert.mp hi with rfl|p <;> rcases mem_insert.mp hj with rfl|q'
      · exact e rfl
      · exact off _ q' _ mv z.symm
      · exact off _ p _ mv z
      exact ind p q' e z
    let P := T \ hood d.G T v
    have pw : P ⊆ W := sdiff_subset.trans sdiff_subset
    have co : ∀ i ∈ insert v B, ∀ j ∈ P, ¬d.G.Adj i j := by
      intro i hi j hj e
      rcases mem_insert.mp hi with rfl|p
      · exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,e⟩)
      exact off i p _ (pw hj) e
    have cp : (P.card:ℝ) + (hood d.G T v).card = T.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show hood d.G T v ⊆ T from filter_subset _ _)
    have eq := card_insert_of_notMem (fresh nv)
    obtain ⟨S,rs,is,c⟩ := ih (pw.trans sub) (fun J s => thin J (s.trans pw)) t u co
      (by omega) (by linarith only [size,small,cw,cp,r])
    exact ⟨S,rs,is,by omega⟩
end
end AHC.State.Sample
