import AsymptoticHadwiger.CellOutgoing

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {f : V → ℤ} {c l : V → V} {w : V → ℝ} {q : ℝ} {J : ℕ}

variable {ε δ : ℝ}

/-- The rank f orders the blocks. Counting both directions within
each block leaves freedom to break ties when orienting edges. -/
def Eligible (G : SimpleGraph V) (H : Finset V) (a b : ℝ) (T : Finset V) :=
  T ⊆ H ∧ ∃ (c : V → V) (f : V → ℤ), ∀ x ∈ T,
    ((T.filter fun y => c x = c y).card:ℝ) ≤ a ∧ ((outward G T c f x).card:ℝ) ≤ b

theorem outward_mono (G : SimpleGraph V) (c : V → V) (f : V → ℤ) (x : V)
    (s : T ⊆ S) : outward G T c f x ⊆ outward G S c f x :=
  filter_subset_filter _ (filter_subset_filter _ s)

theorem Eligible.sub (h : Eligible G H a b S) (s : T ⊆ S) : Eligible G H a b T := by
  obtain ⟨u,c,f,r⟩ := h
  refine ⟨s.trans u,c,f,?_⟩
  intro x m
  obtain ⟨l,k⟩ := r x (s m)
  exact ⟨(Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s))).trans l,
    (Nat.cast_le.mpr (card_le_card (outward_mono _ _ _ _ s))).trans k⟩

theorem eligible_empty (G : SimpleGraph V) (H : Finset V) (a b : ℝ) :
    Eligible G H a b ∅ := ⟨empty_subset _,id,fun _ => 0,by simp⟩

omit [DecidableEq V] in
theorem weight_mono (s : T ⊆ S) (nn : ∀ v ∈ S, 0 ≤ w v) : weight T w ≤ weight S w :=
  sum_le_sum_of_subset_of_nonneg s fun v m _ => nn v m

theorem discard (s : S ⊆ H) (nn : ∀ x ∈ S, 0 ≤ w x)
    (small : Small S c a) (p : 0 < b)
    (low : ∑ x ∈ S, w x * ((outward G S c f x).card:ℝ) ≤ δ*b*weight S w) :
    ∃ T, Eligible G H a b T ∧ weight S w - weight T w ≤ δ*weight S w := by
  let D (x : V) := ((outward G S c f x).card:ℝ)
  let T := S.filter fun x => D x ≤ b
  have u : T ⊆ S := filter_subset _ _
  refine ⟨T,⟨u.trans s,c,f,?_⟩,?_⟩
  · intro x m
    have l := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ u))).trans
      (small.size x (u m))
    exact ⟨l,(Nat.cast_le.mpr (card_le_card (outward_mono _ _ _ _ u))).trans (mem_filter.mp m).2⟩
  have charged : weight (S \ T) w*b ≤ ∑ x ∈ S, w x*D x := by
    rw [weight,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S \ T ⊆ S from sdiff_subset)
      (fun x m _ => mul_nonneg (nn x m) (Nat.cast_nonneg _)))
    apply sum_le_sum
    intro x m
    obtain ⟨a,n⟩ := mem_sdiff.mp m
    exact mul_le_mul_of_nonneg_left (le_of_not_ge fun z => n (mem_filter.mpr ⟨a,z⟩)) (nn _ a)
  have eq : weight (S \ T) w + weight T w = weight S w := sum_sdiff u
  rw [show weight S w - weight T w = weight (S \ T) w by linarith only [eq]]
  exact le_of_mul_le_mul_right ((charged.trans low).trans (by ring_nf; exact le_rfl)) p

theorem weighted_choice (d : Bounded G H D) (cuts : Divides G H a p)
    (h : 1 < q) (j : 0 < J) (p0 : 0 ≤ p) (b0 : 0 < b) (e : 0 ≤ δ)
    (cost : q^J*p + D/q ≤ δ*b) (w : V → ℝ) (nn : ∀ x ∈ H, 0 ≤ w x) :
    ∃ T, Eligible G H a b T ∧ (1-(1/J+δ))*weight H w ≤ weight T w := by
  let A := H.filter fun v => 0 < w v
  have s : A ⊆ H := filter_subset _ _
  have eq : weight A w = weight H w := by
    apply sum_subset s
    intro x m no
    exact le_antisymm (le_of_not_gt fun l => no (mem_filter.mpr ⟨m,l⟩)) (nn _ m)
  obtain ⟨S,u,l,f,g⟩ := group_weights j h w (H := A) (fun _ m => (mem_filter.mp m).2)
  rw [eq] at l
  have sub := u.trans s
  obtain ⟨c,m,k⟩ := cuts.by_group sub f
  have z := g.outgoing (zero_lt_one.trans h) p0 (d.sub sub) k
  have x : 0 ≤ weight S w := sum_nonneg fun _ t => nn _ (sub t)
  obtain ⟨T,r,y⟩ := discard sub (fun _ t => nn _ (sub t)) m b0
    (z.trans (mul_le_mul_of_nonneg_right cost x))
  refine ⟨T,r,?_⟩
  have t := mul_le_mul_of_nonneg_left (weight_mono sub nn) e
  rw [div_eq_mul_inv] at l
  rw [one_div]
  linarith only [l,y,t]

end
end AHC.Cells
