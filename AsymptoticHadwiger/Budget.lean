import AsymptoticHadwiger.Basic

/-! The tests in Section 2. Each occurrence of an exclusion is charged
separately. We count its untested vertices by a set difference. -/
namespace AHC.State
open Finset
noncomputable section

abbrev Names := Finset ℕ
abbrev Images := Multiset Names

def charge (q : ℝ) (T E : Names) : ℝ :=
  if 2 ≤ (E ∩ T).card then q ^ (E \ T).card else 0

def bill (q : ℝ) (T : Names) (E : Images) : ℝ :=
  (E.map (charge q T)).sum

def Pass (q θ : ℝ) (E : Images) (S : Names) : Prop :=
  ∀ T ⊆ S, 2 ≤ T.card → bill q T E ≤ θ * (T.card - (1:ℝ))

def price (q : ℝ) (E : Names) := q ^ (E.card - 1)
def cost (q : ℝ) (E : Images) := (E.map (price q)).sum

def incidence (q : ℝ) (v : ℕ) (E : Images) :=
  (E.map fun J => if v ∈ J then price q J else 0).sum

def identify (P : Names) (a x : ℕ) := if x ∈ P then a else x
def contract (P : Names) (a : ℕ) (E : Images) := E.map (fun J => J.image (identify P a))

variable {q θ : ℝ} {E : Images} {P S T J : Names} {a x : ℕ}

theorem Pass.mono (p : Pass q θ E S) (sub : T ⊆ S) : Pass q θ E T :=
  fun _ t => p _ (t.trans sub)

theorem charge_nn (hq : 0 ≤ q) (S J : Names) : 0 ≤ charge q S J := by
  unfold charge
  split <;> positivity

theorem small_bill (q : ℝ) (E : Images) (small : T.card < 2) : bill q T E = 0 := by
  induction E using Multiset.induction_on with
  | empty => simp [bill]
  | cons J E ih =>
    have lt := (card_le_card (show J ∩ T ⊆ T from inter_subset_right)).trans_lt small
    simp only [bill,Multiset.map_cons,Multiset.sum_cons] at *
    rw [ih,charge,if_neg lt.not_ge,add_zero]

theorem Pass.bound (p : Pass q θ E S) (ht : 0 ≤ θ) (sub : T ⊆ S) (ne : T.Nonempty) :
    bill q T E ≤ θ * (T.card - (1:ℝ)) := by
  rcases lt_or_ge T.card 2 with lt|ge
  · have c : (1:ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr ne
    rw [small_bill q E lt]
    exact mul_nonneg ht (sub_nonneg.mpr c)
  · exact p T sub ge

theorem charge_le_bill (hq : 0 ≤ q) (T : Names) (m : J ∈ E) :
    charge q T J ≤ bill q T E := by
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem m
  have nn (A : Images) : 0 ≤ bill q T A := by
    induction A using Multiset.induction_on with
    | empty => simp [bill]
    | cons K A ih =>
      simp only [bill,Multiset.map_cons,Multiset.sum_cons] at *
      exact add_nonneg (charge_nn hq T K) ih
  simpa [bill] using le_add_of_nonneg_right (a := charge q T J) (nn U)

theorem Pass.avoids (p : Pass q θ E S) (hq : 0 ≤ q) (ht : 0 ≤ θ)
    (m : J ∈ E) (size : 2 ≤ J.card) (small : θ * J.card < 1) : ¬ J ⊆ S := by
  intro sub
  have b := (charge_le_bill hq J m).trans (p J sub size)
  simp [charge,size] at b; linarith

theorem fixed_outside (h : x ∉ P) (a : ℕ) : identify P a x = x := if_neg h

theorem fibre_outside (ha : a ∈ P) (hx : x ∉ P) {y : ℕ}
    (e : identify P a y = x) : y = x := by
  unfold identify at e
  split at e
  · exact (hx (e ▸ ha)).elim
  · exact e

theorem card_outside (f : ℕ → ℕ) (J T : Names) :
    (J.image f \ T.image f).card ≤ (J \ T).card := by
  apply le_trans _ (card_image_le (s := J \ T) (f := f))
  apply card_le_card
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hv,fun ht => n (mem_image_of_mem _ ht)⟩)

/-- Each old charge is paid by either the internal test or the image test. -/
theorem charge_split (hq : 0 ≤ q) (one : q ≤ 1) (ha : a ∈ P) (T J : Names) :
    charge q T J ≤ charge q (T ∩ P) J +
      charge q (T.image (identify P a)) (J.image (identify P a)) := by
  have nn := charge_nn hq (T ∩ P) J
  have nn' := charge_nn hq (T.image (identify P a)) (J.image (identify P a))
  by_cases big : 2 ≤ (J ∩ T).card
  · by_cases sub : J ∩ T ⊆ P
    · have same : J ∩ (T ∩ P) = J ∩ T := by rw [← inter_assoc,inter_eq_left.mpr sub]
      have same' : J \ (T ∩ P) = J \ T := by
        ext i
        simp only [mem_sdiff,mem_inter]
        have b : i ∈ J → i ∈ T → i ∈ P := fun u v => sub (mem_inter.mpr ⟨u,v⟩)
        tauto
      exact le_add_of_le_of_nonneg (by simp [charge,same,same']) nn'
    obtain ⟨u,hu,hp⟩ := not_subset.mp sub
    have lt : ({u} : Names).card < (J ∩ T).card := by simp; omega
    obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card lt
    let f := identify P a
    have pair : ({u,f v} : Names) ⊆ J.image f ∩ T.image f := by
      obtain ⟨uj,ut⟩ := mem_inter.mp hu
      obtain ⟨vj,vt⟩ := mem_inter.mp hv
      have e : f u = u := fixed_outside hp _
      exact insert_subset (mem_inter.mpr ⟨mem_image.mpr ⟨_,uj,e⟩,mem_image.mpr ⟨_,ut,e⟩⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_image_of_mem _ vj,mem_image_of_mem _ vt⟩))
    have diff : u ≠ f v := fun e => ne (mem_singleton.mpr (fibre_outside ha hp e.symm))
    have size : 2 ≤ (J.image f ∩ T.image f).card := by simpa [diff] using card_le_card pair
    apply le_add_of_nonneg_of_le nn
    rw [charge,if_pos big,charge,if_pos size]
    exact pow_le_pow_of_le_one hq one (card_outside _ _ _)
  · rw [charge,if_neg big]
    exact add_nonneg nn nn'

end
end AHC.State
