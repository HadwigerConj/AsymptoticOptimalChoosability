import AsymptoticHadwiger.PaletteRisk
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {C Y W : Names} {f : ℕ → ℕ} {x i : ℕ} {k : ℝ}

structure Cheap (p : Params) (d : Data) (C Y : Names) (f : ℕ → ℕ) (k : ℝ) : Prop where
  assigned : ∀ v ∈ Y, f v ∈ C
  rows : ∀ j ∈ C, Row p d (bucket Y f j)
  saving : p.q * k * totalBill p.q C Y f d.E ≤ ∑ v ∈ Y, riskSum p.q C Y f d.E v

def paint (f : ℕ → ℕ) (x i v : ℕ) := if v = x then i else f v

theorem new_bucket (n : x ∉ Y) (f : ℕ → ℕ) (i j : ℕ) :
    bucket (insert x Y) (paint f x i) j =
      if j = i then insert x (bucket Y f j) else bucket Y f j := by
  ext y
  by_cases h : y = x
  · subst y
    by_cases m : j = i
    · simp [bucket,paint,m]
    simp [bucket,paint,n,m,Ne.symm m]
  simp [bucket,paint,h]
  split <;> simp [h]

theorem Cheap.extend (c : Cheap p d C Y f k) (hk : 0 ≤ k) (n : x ∉ Y) (hi : i ∈ C)
    (row : Row p d (insert x (bucket Y f i)))
    (low : k * risk p.q x (bucket Y f i) d.E ≤ riskSum p.q C Y f d.E x) :
    Cheap p d C (insert x Y) (paint f x i) k := by
  let g := paint f x i
  let Z := insert x Y
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|h
    · simpa [paint] using hi
    simpa [paint,show y ≠ x from fun e => n (e ▸ h)] using c.assigned y h
  · intro j hj
    rw [new_bucket n]
    split
    · subst j
      exact row
    exact c.rows _ hj
  have inc (v : ℕ) : riskSum p.q C Y f d.E v ≤ riskSum p.q C Z g d.E v := by
    apply sum_le_sum
    intro j _
    apply risk_mono p.hq p.one
    unfold Z g
    rw [new_bucket n]
    split
    · exact subset_insert _ _
    exact Subset.rfl
  have delta : totalBill p.q C Z g d.E - totalBill p.q C Y f d.E =
      bill p.q (insert x (bucket Y f i)) d.E - bill p.q (bucket Y f i) d.E := by
    unfold totalBill Z g
    rw [← sum_sub_distrib,sum_eq_single_of_mem i hi]
    · rw [new_bucket n,if_pos rfl]
    intro j _ u
    rw [new_bucket n,if_neg u,sub_self]
  have b := mul_le_mul_of_nonneg_left (insert_bill p.hq x (bucket Y f i) d.E) hk
  rw [sum_insert n]
  apply le_trans _ (add_le_add (inc x) (sum_le_sum (s := Y) (fun y _ => inc y)))
  rw [← delta] at b
  linarith only [b,low,c.saving]

def partners (d : Data) (x : ℕ) :=
  (incident d x).image (fun e => if e.1 = x then e.2 else e.1)

theorem Valid.add_label (v : Valid p F U d) (s : Y ⊆ d.L) (hx : x ∈ d.L)
    (block : ∀ y ∈ Y, d.J x y → y ∈ W)
    (free : i ∉ (W ∪ partners d x).image f)
    (r : Row p d (bucket Y f i)) (b : Pass p.q p.θ d.E (insert x (bucket Y f i))) :
    Row p d (insert x (bucket Y f i)) := by
  have avoids (y) (u : y ∈ bucket Y f i) (a : y ∈ W ∪ partners d x) : False :=
    free (mem_image.mpr ⟨y,a,(mem_filter.mp u).2⟩)
  have old (y) (u : y ∈ bucket Y f i) (e : d.J x y) : False :=
    avoids y u (mem_union_left _ (block y (mem_filter.mp u).1 e))
  have sub : insert x (bucket Y f i) ⊆ d.L := insert_subset hx ((filter_subset _ _).trans s)
  refine ⟨sub.trans subset_union_right,fun _ h o => (v.off o (sub h)).elim,?_,?_,b⟩
  · intro y hy l z hz m e
    rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|w
    · exact (v.actual _ l _ m e).ne rfl
    · exact old _ w e
    · exact old _ u (v.symm _ l _ m e)
    exact r.label _ u l _ w m e
  · intro e he u w
    have ne := (v.marks _ he).2.2.1
    by_cases a : e.1 = x
    · have z : e.2 ≠ x := fun t => ne (a.trans t.symm)
      apply avoids _ ((mem_insert.mp w).resolve_left z) (mem_union_right _ ?_)
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,Or.inl a⟩,if_pos a⟩
    have hu := (mem_insert.mp u).resolve_left a
    by_cases l : e.2 = x
    · apply avoids _ hu (mem_union_right _ ?_)
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,Or.inr l⟩,if_neg a⟩
    exact r.mark _ he hu ((mem_insert.mp w).resolve_left l)

end
end AHC.State
