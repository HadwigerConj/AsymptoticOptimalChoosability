import AsymptoticHadwiger.DisjointWitness
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}


def target (b : Boundary) (W : ℕ → Names) (x : ℕ) : ℕ :=
  if u : ∃ i ∈ b.border, x ∈ W i then u.choose else x

theorem Witnesses.fixed (w : Witnesses p d b W) (u : x ∉ b.H) :
    b.target W x = x :=
  dif_neg (by rintro ⟨i,m,h⟩; exact u (w.inside i m h))

theorem Witnesses.hit (w : Witnesses p d b W) (m : i ∈ b.border) (l : x ∈ W i) :
    b.target W x = i := by
  have u : ∃ j ∈ b.border, x ∈ W j := ⟨i,m,l⟩
  rw [target,dif_pos u]
  by_contra n
  exact disjoint_left.mp (w.disj _ u.choose_spec.1 _ m n) u.choose_spec.2 l

theorem target_cases (b : Boundary) (W : ℕ → Names) (x) :
    b.target W x = x ∨ b.target W x ∈ b.border ∧ x ∈ W (b.target W x) := by
  unfold target
  split
  · rename_i u
    exact Or.inr u.choose_spec
  exact Or.inl rfl

theorem Witnesses.idem (w : Witnesses p d b W) (a : b.Paired d) (v : Valid p F U d)
    (x) : b.target W (b.target W x) = b.target W x := by
  rcases target_cases b W x with m|m
  · rw [m,m]
  exact w.fixed (a.border_out v m.1)

theorem Witnesses.fibre (w : Witnesses p d b W) (a : b.Paired d) (v : Valid p F U d)
    (m : i ∈ b.border) : b.target W x = i ↔ x ∈ insert i (W i) := by
  constructor
  · intro eq
    rcases target_cases b W x with u|u
    · exact mem_insert.mpr (Or.inl (u.symm.trans eq))
    exact mem_insert_of_mem (eq ▸ u.2)
  · intro s
    rcases mem_insert.mp s with rfl|u
    · exact w.fixed (a.border_out v m)
    exact w.hit m u

theorem Witnesses.single_charge (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (m : i ∈ b.border) (out : Disjoint T b.H)
    (small : ¬ 2 ≤ (J ∩ insert i (W i)).card) :
    charge p.q T (J.image (identify (insert i (W i)) i)) ≤
      charge p.q T (J.image (redirect (b.target W) J)) := by
  let S := insert i (W i)
  have unique : (J ∩ S).card ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge small)
  have single (y) (u : y ∈ J) (l : y ∈ S) : redirect (b.target W) J y = i := by
    have z := (w.fibre a v m).mpr l
    rw [redirect,if_neg,z]
    rintro ⟨x,hx,n,e⟩
    have k := (w.fibre a v m).mp (e.trans z)
    exact n (card_le_one.mp unique _ (mem_inter.mpr ⟨hx,k⟩) _ (mem_inter.mpr ⟨u,l⟩))
  have inj : Set.InjOn (identify S i) ↑J := by
    intro x hx y hy eq
    by_cases u : x ∈ S
    · have l := (show identify S i x = i from if_pos u).symm.trans eq
      have k : y ∈ S := by
        by_contra n
        rw [fixed_outside n] at l
        exact n (l ▸ mem_insert_self _ _)
      exact card_le_one.mp unique _ (mem_inter.mpr ⟨hx,u⟩) _ (mem_inter.mpr ⟨hy,k⟩)
    by_cases k : y ∈ S
    · rw [fixed_outside u,show identify S i y = i from if_pos k] at eq
      exact (u (eq.symm ▸ mem_insert_self _ _)).elim
    rwa [fixed_outside u,fixed_outside k] at eq
  apply charge_compare p.hq p.one
  · rw [card_image_of_injOn inj,card_image_of_injOn (redirect_inj (w.idem a v) J)]
  apply card_le_card
  intro x hx
  obtain ⟨u,t⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨?_,t⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp u
  refine mem_image.mpr ⟨y,hy,?_⟩
  by_cases l : y ∈ S
  · exact (single y hy l).trans (if_pos l).symm
  rw [fixed_outside l] at t ⊢
  exact redirect_fixed (w.fixed (disjoint_left.mp out t)) _
end Boundary

end
end AHC.State
