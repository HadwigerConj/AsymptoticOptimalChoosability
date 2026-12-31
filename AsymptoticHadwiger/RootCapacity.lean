import AsymptoticHadwiger.Components
import AsymptoticHadwiger.NamedMinor

/-! The rooted form of the fractional colouring bound of Reed and Seymour.
For each root, replace the maximum independent-set weight by the maximum
among vertices that are nonadjacent to that root. -/
namespace AHC.RootedBound
open Finset Path State
noncomputable section
variable {G H : SimpleGraph ℕ} {U O A S T Y : Names} {w : ℕ → ℝ}
  {t a i x : ℕ} {L : ℝ}

def cap (G : SimpleGraph ℕ) (O A : Names) (w : ℕ → ℝ) (t : ℕ) :=
  ((t : ℝ) - A.card) * alpha G w O + ∑ i ∈ A, alpha G w (away G i O)

theorem opt (G : SimpleGraph ℕ) (w : ℕ → ℝ) (S : Names) :
    ∃ I ⊆ S, G.IsIndepSet ↑I ∧ ∑ x ∈ I, w x = alpha G w S := by
  have h := (maximum_exists G w S).choose_spec
  exact ⟨_,h.1,h.2.1,rfl⟩

theorem mem_away : x ∈ away G i O ↔ x ∈ O ∧ ¬G.Adj i x := by
  classical
  simp [away]

theorem alpha_mono (sub : S ⊆ O) (edges : ∀ x y, G.Adj x y → H.Adj x y) :
    alpha H w S ≤ alpha G w O := by
  obtain ⟨I,ins,ind,eq⟩ := opt H w S
  rw [← eq]
  exact alpha_ge (ins.trans sub) (fun _ hx _ hy ne e => ind hx hy ne (edges _ _ e))

theorem cap_mono (small : A.card ≤ t) (sub : S ⊆ O)
    (edges : ∀ x y, G.Adj x y → H.Adj x y) : cap H S A w t ≤ cap G O A w t := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (alpha_mono sub edges) (sub_nonneg.mpr (Nat.cast_le.mpr small))
  apply sum_le_sum
  intro i _
  apply alpha_mono _ edges
  intro v hv
  obtain ⟨u,n⟩ := mem_away.mp hv
  exact mem_away.mpr ⟨sub u,fun e => n (edges _ _ e)⟩

theorem cap_insert (n : a ∉ A) :
    cap G O (insert a A) w t = cap G O A w t + alpha G w (away G a O) - alpha G w O := by
  unfold cap
  rw [card_insert_of_notMem n,sum_insert n,Nat.cast_add,Nat.cast_one]
  ring

theorem cap_unused (sub : S ⊆ A)
    (hits : ∀ i ∈ A, (∃ x ∈ O, G.Adj x i) → i ∈ S) : cap G O S w t = cap G O A w t := by
  have eq (i) (hi : i ∈ A \ S) : away G i O = O := by
    ext v
    rw [mem_away]
    exact ⟨And.left,fun hv => ⟨hv,fun e => (mem_sdiff.mp hi).2
      (hits _ (mem_sdiff.mp hi).1 ⟨v,hv,e.symm⟩)⟩⟩
  have sy : ∑ i ∈ A \ S, alpha G w (away G i O) =
      ((A \ S).card : ℝ) * alpha G w O := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by rw [eq i hi]
  have c : ((A \ S).card : ℝ) + S.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  unfold cap
  rw [← sum_sdiff sub (f := fun i => alpha G w (away G i O)),sy]
  linarith only [congrArg (fun u : ℝ => u * alpha G w O) c]

theorem separate_max (cl : ClosedPart G O S)
    (l : T ⊆ S) (r : Y ⊆ O \ S) (tu : T ⊆ U) (yu : Y ⊆ U) :
    alpha G w T + alpha G w Y ≤ alpha G w U := by
  obtain ⟨I,si,ii,ei⟩ := opt G w T
  obtain ⟨J,sj,ij,ej⟩ := opt G w Y
  have dis : Disjoint I J :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (r (sj hj))).2 (l (si hi))
  rw [← ei,← ej,← sum_union dis]
  exact alpha_ge (union_subset (si.trans tu) (sj.trans yu))
    (cl.ind_union (si.trans l) (sj.trans r) ii ij)

theorem cap_split (small : A.card ≤ t) (cl : ClosedPart G O S) :
    cap G S A w t + cap G (O \ S) A w t ≤ cap G O A w t := by
  unfold cap
  rw [add_add_add_comm,← mul_add,← sum_add_distrib]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Nat.cast_le.mpr small))
    exact separate_max cl Subset.rfl Subset.rfl cl.1 sdiff_subset
  apply sum_le_sum
  intro i _
  exact separate_max cl
    (fun _ h => (mem_away.mp h).1) (fun _ h => (mem_away.mp h).1)
    (fun _ h => mem_away.mpr ⟨cl.1 (mem_away.mp h).1,(mem_away.mp h).2⟩)
    (fun _ h => mem_away.mpr ⟨(mem_sdiff.mp (mem_away.mp h).1).1,(mem_away.mp h).2⟩)

end
end AHC.RootedBound
