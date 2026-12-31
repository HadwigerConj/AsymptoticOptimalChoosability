import AsymptoticHadwiger.CellDisks

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local
variable [DecidableEq V]

theorem Expands.growth (h : Expands G H p) (d : Bounded G H D) (dp : 0 < D)
    (cap : 2*(disk G H x r).card ≤ H.card) :
    (1+p/D)*(disk G H x r).card ≤ (disk G H x (r+1)).card := by
  have e := (h _ (disk_sub _ _ _ _) cap).trans (disk_boundary d x r)
  rw [add_mul,one_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ dp]
  linarith only [e]

theorem Expands.large_ball (h : Expands G H p) (pos : 0 ≤ p)
    (d : Bounded G H D) (dp : 0 < D) (m : x ∈ H)
    (size : (H.card:ℝ) < (1+p/D)^r) : H.card < 2*(disk G H x r).card := by
  by_contra! bad
  have low (i : ℕ) (le : i ≤ r) : (1+p/D)^i ≤ (disk G H x i).card := by
    induction i with
    | zero => simp [disk_zero G m]
    | succ i ih =>
      have b := (Nat.mul_le_mul_left 2
        (card_le_card (disk_mono G H x (Nat.le_of_succ_le le)))).trans bad
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans (h.growth d dp b)
  exact size.not_ge ((low r le_rfl).trans (Nat.cast_le.mpr (card_le_card (disk_sub _ _ _ _))))

theorem overlap (a : X ⊆ H) (b : Y ⊆ H) (u : H.card < 2*X.card)
    (w : H.card < 2*Y.card) : ∃ v ∈ X, v ∈ Y := by
  by_contra! e
  have dis := disjoint_left.mpr e
  have z := card_le_card (union_subset a b)
  rw [card_union_of_disjoint dis] at z
  omega

def Diameter (G : SimpleGraph V) (H : Finset V) (k : ℕ) :=
  ∀ x ∈ H, ∀ y ∈ H, ∃ m ≤ k, Steps G (↑H : Set V) m x y

theorem Expands.diameter (h : Expands G H p) (pos : 0 ≤ p)
    (d : Bounded G H D) (dp : 0 < D) (size : (H.card:ℝ) < (1+p/D)^r) :
    Diameter G H (2*r) := by
  intro x a y b
  have l := h.large_ball pos d dp a size
  have u := h.large_ball pos d dp b size
  obtain ⟨v,f,g⟩ := overlap (disk_sub _ _ _ _) (disk_sub _ _ _ _) l u
  obtain ⟨m,i,hi,p⟩ := mem_disk.mp f
  obtain ⟨_,j,hj,q⟩ := mem_disk.mp g
  exact ⟨i+j,by omega,p.append (q.reverse m)⟩

theorem Expands.degree (h : Expands G H p) (big : 2 ≤ H.card) (m : v ∈ H) :
    p ≤ (degreeIn G H v:ℝ) := by
  have z := (h {v} (singleton_subset_iff.mpr m) (by simpa using big)).trans
    (cross_mono G {v} sdiff_subset)
  simpa [cross] using z

end
end AHC.Cells
