import AsymptoticHadwiger.WitnessMap
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}


def copies (E : Images) (W : ℕ → Names) (i : ℕ) : Images :=
  contract (insert i (W i)) i (E.filter fun J => 2 ≤ (J ∩ insert i (W i)).card)

def allCopies (E : Images) (W : ℕ → Names) (S : Names) :=
  S.val.bind (copies E W)

theorem copies_cost (q : ℝ) (E : Images) (W : ℕ → Names) (i : ℕ) :
    cost q (copies E W i) = bill q (insert i (W i)) E := by
  let A := insert i (W i)
  induction E using Multiset.induction_on with
  | empty => simp [copies,cost,contract,bill]
  | cons J E ih =>
    by_cases u : 2 ≤ (J ∩ A).card
    · have ne : (J ∩ A).Nonempty := card_pos.mp (by omega)
      have k : i ∈ A := mem_insert_self _ _
      have z : price q (J.image (identify A i)) = charge q A J := by
        rw [price,image_meet k ne,card_insert_of_notMem (by simp [k]),Nat.add_sub_cancel,
          charge,if_pos u]
      unfold A at u z
      simp only [cost,copies,contract,bill,Multiset.filter_cons_of_pos (p := fun J : Names => 2 ≤ (J ∩ insert i (W i)).card) E u,
        Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      rw [ih,z]
    · unfold A at u
      simp only [cost,copies,contract,bill,Multiset.filter_cons_of_neg (p := fun J : Names => 2 ≤ (J ∩ insert i (W i)).card) E u,
        Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      rw [ih,charge,if_neg u,zero_add]

theorem allCopies_cost (q : ℝ) (E : Images) (W : ℕ → Names) (S : Names) :
    cost q (allCopies E W S) = ∑ i ∈ S, bill q (insert i (W i)) E := by
  induction S using Finset.induction_on with
  | empty => simp [allCopies,cost]
  | @insert i S n ih =>
    rw [sum_insert n,allCopies,insert_val_of_notMem n,Multiset.cons_bind,cost_add,copies_cost]
    rw [allCopies] at ih
    rw [ih]

theorem copies_le (E : Images) (W : ℕ → Names) (m : i ∈ S) :
    copies E W i ≤ allCopies E W S := by
  unfold allCopies
  obtain ⟨A,e⟩ := Multiset.exists_cons_of_mem (show i ∈ S.val from m)
  rw [e,Multiset.cons_bind]
  exact le_add_of_nonneg_right (Multiset.zero_le _)

theorem Witnesses.copies_cost_le (w : Witnesses p d b W) :
    cost p.q (allCopies d.E W b.border) ≤ p.θ * b.H.card := by
  rw [allCopies_cost]
  have c : (∑ i ∈ b.border, (W i).card) ≤ b.H.card := by
    have dis : Set.PairwiseDisjoint (↑b.border : Set ℕ) W :=
      fun _ u _ l n => w.disj _ u _ l n
    rw [← card_biUnion dis]
    apply card_le_card
    exact biUnion_subset.mpr w.inside
  have z : (∑ i ∈ b.border, ((W i).card:ℝ)) ≤ b.H.card := by exact_mod_cast c
  apply le_trans _ (mul_le_mul_of_nonneg_left z p.ht)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have k : ((insert i (W i)).card:ℝ) ≤ (W i).card + (1:ℝ) := by
    exact_mod_cast card_insert_le _ _
  apply ((w.row i hi).pass.bound p.ht Subset.rfl (insert_nonempty _ _)).trans
  exact mul_le_mul_of_nonneg_left (by linarith) p.ht

theorem Witnesses.copies_valid (w : Witnesses p d b W) (a : b.Paired d) (v : Valid p F U d)
    (m : J ∈ allCopies d.E W b.border) : J ⊆ U ∧ 2 ≤ J.card ∧ J.card ≤ p.R := by
  obtain ⟨i,hi,k⟩ := Multiset.mem_bind.mp m
  obtain ⟨I,hI,rfl⟩ := Multiset.mem_map.mp k
  have u := (Multiset.mem_filter.mp hI).1
  obtain ⟨sub,l,r⟩ := v.images I u
  have pass := (w.row _ hi).pass
  have bnd := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) p.ht).trans_lt p.small
  refine ⟨?_,pass.image_size p.hq p.ht (mem_insert_self _ _) u l bnd,card_image_le.trans r⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  unfold identify
  split
  · exact v.live_sub (a.border_live v hi)
  exact sub hy

theorem Witnesses.bill_compare (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (m : i ∈ b.border) (out : Disjoint T b.H) (E : Images) :
    bill p.q T (contract (insert i (W i)) i E) ≤
      bill p.q T (reattach (b.target W) E) + bill p.q T (copies E W i) := by
  induction E using Multiset.induction_on with
  | empty => simp [contract,reattach,copies,bill]
  | cons J E ih =>
    by_cases u : 2 ≤ (J ∩ insert i (W i)).card
    · simp only [copies,contract,reattach,bill,Multiset.filter_cons_of_pos (p := fun J : Names => 2 ≤ (J ∩ insert i (W i)).card) E u,
        Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      linarith only [ih,charge_nn p.hq T (J.image (redirect (b.target W) J))]
    · simp only [copies,contract,reattach,bill,Multiset.filter_cons_of_neg (p := fun J : Names => 2 ≤ (J ∩ insert i (W i)).card) E u,
        Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      linarith only [ih,w.single_charge a v m out u]
end Boundary

end
end AHC.State
