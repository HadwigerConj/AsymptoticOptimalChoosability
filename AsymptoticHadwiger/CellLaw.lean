import AsymptoticHadwiger.CellDiscard
import AsymptoticHadwiger.Separation

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {f : V → ℤ} {c l : V → V} {w : V → ℝ} {q : ℝ} {J : ℕ}

variable [Fintype V] {δ ε : ℝ}

theorem law (d : Bounded G H D) (cuts : Divides G H a p)
    (h : 1 < q) (j : 0 < J) (p0 : 0 ≤ p) (b0 : 0 < b) (e : 0 ≤ δ)
    (cost : q^J*p + D/q ≤ δ*b) (budget : 1/(J:ℝ)+δ ≤ ε) (cap : ε ≤ 1) :
    pointMass (1-ε) H ∈ attainable (Eligible G H a b) 1 := by
  refine exact_mass zero_lt_one (fun v => ?_) (eligible_empty _ _ _ _)
    (fun _ m _ s => m.sub s) ?_
  · unfold pointMass
    exact ite_nonneg (sub_nonneg.mpr cap) le_rfl
  intro w nn upper
  obtain ⟨T,m,bound⟩ := weighted_choice d cuts h j p0 b0 e cost w (fun v _ => nn v)
  have nw : 0 ≤ weight H w := sum_nonneg fun v _ => nn v
  have lim := (mul_le_mul_of_nonneg_right (sub_le_sub_left budget 1) nw).trans
    (bound.trans (upper _ m))
  simpa only [pointMass,weight,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum] using lim

/-- Orient crossing edges by group index and break ties by an
arbitrary ordering. The relation is false off T. -/
structure Direction (G : SimpleGraph V) (T : Finset V) (c : V → V)
    (b : ℝ) (e : V → V → Prop) : Prop where
  edges : ∀ x y, e x y → x ∈ T ∧ y ∈ T ∧ G.Adj x y ∧ c x ≠ c y
  covers : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y → e x y ∨ e y x
  unique : ∀ x y, e x y → ¬ e y x
  limit : ∀ x ∈ T, (Records.count T (e x):ℝ) ≤ b

theorem Eligible.orient (h : Eligible G H a b T) :
    ∃ (c : V → V) (e : V → V → Prop), Direction G T c b e ∧
      ∀ x ∈ T, ((T.filter fun y => c x = c y).card:ℝ) ≤ a := by
  obtain ⟨_,c,f,k⟩ := h
  let i := Fintype.equivFin V
  let e (x y : V) := x ∈ T ∧ y ∈ T ∧ G.Adj x y ∧ c x ≠ c y ∧
    (f x < f y ∨ f x = f y ∧ i x < i y)
  refine ⟨c,e,⟨?_,?_,?_,?_⟩,fun x m => (k x m).1⟩
  · exact fun _ _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩
  · intro x m y n g u
    rcases lt_trichotomy (f x) (f y) with l|l|l
    · exact .inl ⟨m,n,g,u,.inl l⟩
    · rcases lt_or_gt_of_ne (i.injective.ne g.ne) with t|t
      · exact .inl ⟨m,n,g,u,.inr ⟨l,t⟩⟩
      exact .inr ⟨n,m,g.symm,u.symm,.inr ⟨l.symm,t⟩⟩
    exact .inr ⟨n,m,g.symm,u.symm,.inl l⟩
  · intro x y a z
    have l := a.2.2.2.2
    have r := z.2.2.2.2
    omega
  intro x m
  apply le_trans _ (k x m).2
  apply Nat.cast_le.mpr
  rw [count_eq (e x)]
  apply card_le_card
  intro y n
  obtain ⟨b,_,_,g,u,l⟩ := mem_filter.mp n
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,g,u⟩,l.elim le_of_lt (fun t => t.1.le)⟩

end
end AHC.Cells
