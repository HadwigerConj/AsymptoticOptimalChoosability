import AsymptoticHadwiger.ProjectionSplit

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {q θ : ℝ} {J I T Q : Names} {E : Images} {x y : ℕ} {r : ℕ → ℕ}

/-- Redirect a lone member of a fibre to its representative, leaving
multiple hits in place. -/
def redirect (r : ℕ → ℕ) (J : Names) (x : ℕ) :=
  if ∃ y ∈ J, y ≠ x ∧ r y = r x then x else r x

def reattach (r : ℕ → ℕ) (E : Images) := E.map fun J => J.image (redirect r J)

theorem redirect_cases (r : ℕ → ℕ) (J : Names) (x : ℕ) :
    redirect r J x = x ∨ redirect r J x = r x := by
  unfold redirect
  split <;> simp

theorem redirect_fixed (fx : r x = x) (J : Names) : redirect r J x = x := by
  rcases redirect_cases r J x with h|h
  · exact h
  exact h.trans fx

theorem redirect_inj (idem : ∀ i, r (r i) = r i) (J : Names) :
    Set.InjOn (redirect r J) ↑J := by
  have rep (i) : r (redirect r J i) = r i := by
    rcases redirect_cases r J i with e|e
    · rw [e]
    rw [e,idem i]
  intro i a j b eq
  have u := (rep i).symm.trans ((congrArg r eq).trans (rep j))
  by_contra n
  unfold redirect at eq
  rw [if_pos ⟨j,b,Ne.symm n,u.symm⟩,if_pos ⟨i,a,n,u⟩] at eq
  exact n eq

theorem reattach_cost (idem : ∀ i, r (r i) = r i) (q : ℝ) (E : Images) :
    cost q (reattach r E) = cost q E := by
  induction E using Multiset.induction_on with
  | empty => simp [cost,reattach]
  | cons J E ih =>
    simp only [reattach,cost,Multiset.map_cons,Multiset.sum_cons,price,
      card_image_of_injOn (redirect_inj idem J)] at ih ⊢
    rw [ih]

theorem reattach_incidence (idem : ∀ i, r (r i) = r i) (hq : 0 ≤ q)
    (fx : r x = x) (E : Images) : incidence q x E ≤ incidence q x (reattach r E) := by
  induction E using Multiset.induction_on with
  | empty => simp [incidence,reattach]
  | cons J E ih =>
    simp only [incidence,reattach,Multiset.map_cons,Multiset.sum_cons,price,
      card_image_of_injOn (redirect_inj idem J)] at ih ⊢
    apply add_le_add _ ih
    by_cases m : x ∈ J
    · have n : x ∈ J.image (redirect r J) := mem_image.mpr ⟨x,m,redirect_fixed fx J⟩
      rw [if_pos m,if_pos n]
    rw [if_neg m]
    split
    · exact pow_nonneg hq _
    exact le_rfl

theorem redirect_inside (closed : ∀ i ∈ U, r i ∈ U) (sub : J ⊆ U) :
    J.image (redirect r J) ⊆ U := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rcases redirect_cases r J j with a|a
  · rw [a]
    exact sub hj
  rw [a]
  exact closed _ (sub hj)

theorem charge_compare (hq : 0 ≤ q) (one : q ≤ 1)
    (eq : J.card = I.card) (hit : (J ∩ T).card ≤ (I ∩ Q).card) :
    charge q T J ≤ charge q Q I := by
  by_cases b : 2 ≤ (J ∩ T).card
  · rw [charge,if_pos b,charge,if_pos (b.trans hit)]
    have c (S Z : Names) : (S ∩ Z).card + (S \ Z).card = S.card := by
      rw [add_comm,show S \ Z = S \ (S ∩ Z) by ext; simp]
      exact card_sdiff_add_card_eq_card inter_subset_left
    have u := c J T
    have v := c I Q
    exact pow_le_pow_of_le_one hq one (by omega)
  rw [charge,if_neg b]
  exact charge_nn hq _ _

theorem Pass.lift_hits (h : Pass q θ (reattach r E) Q) (hq : 0 ≤ q) (one : q ≤ 1)
    (idem : ∀ i, r (r i) = r i) (sub : T.image r ⊆ Q)
    (inj : Set.InjOn r ↑T)
    (mapped : ∀ x ∈ T, ∀ J ∈ E, x ∈ J → r x ∈ J.image (redirect r J)) :
    Pass q θ E T := by
  intro W s c
  have eq := card_image_of_injOn (inj.mono (show (W : Set ℕ) ⊆ ↑T from s))
  have b := h _ ((image_subset_image s).trans sub) (eq.symm ▸ c)
  rw [eq] at b
  apply le_trans _ b
  clear h b
  induction E using Multiset.induction_on with
  | empty => simp [bill,reattach]
  | cons J E ih =>
    simp only [bill,reattach,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    refine add_le_add (charge_compare hq one (card_image_of_injOn (redirect_inj idem J)).symm ?_)
      (ih (fun i hi A ha => mapped _ hi A (Multiset.mem_cons_of_mem ha)))
    have a : (J ∩ W).image r ⊆ J.image (redirect r J) ∩ W.image r := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨u,v⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨mapped j (s v) J (by simp) u,mem_image_of_mem _ v⟩
    have z := card_le_card a
    rwa [card_image_of_injOn (inj.mono (show (↑(J ∩ W) : Set ℕ) ⊆ ↑T from
      inter_subset_right.trans s))] at z

end
end AHC.State
