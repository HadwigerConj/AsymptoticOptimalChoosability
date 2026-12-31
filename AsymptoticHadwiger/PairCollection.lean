import AsymptoticHadwiger.Partner
namespace AHC.State
open Finset
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {H W S T I J P Y Z : Names} {x y i j : ℕ} {q a b z : ℝ}
  {G : SimpleGraph ℕ} {f : ℕ → ℕ}


structure PairCollection (G : SimpleGraph ℕ) (W I S P : Names) (f : ℕ → ℕ) : Prop where
  sub : P ∪ P.image f ⊆ S
  disjoint : Disjoint P (P.image f)
  back : ∀ i ∈ P, f (f i) = i
  good : ∀ i ∈ P, GoodPair G W I i (f i)

def addPair (f : ℕ → ℕ) (x y i : ℕ) :=
  if i = x then y else if i = y then x else f i

theorem PairCollection.extend (c : PairCollection G W I ((S.erase x).erase y) P f)
    (m : x ∈ S) (n : y ∈ S) (e : GoodPair G W I x y) :
    PairCollection G W I S (insert x P) (addPair f x y) ∧
    S \ (insert x P ∪ (insert x P).image (addPair f x y)) =
      ((S.erase x).erase y) \ (P ∪ P.image f) := by
  have away (i) (h : i ∈ P ∪ P.image f) : i ≠ x ∧ i ≠ y ∧ i ∈ S := by
    have t := c.sub h
    simp at t
    tauto
  have same (i) (h : i ∈ P ∪ P.image f) : addPair f x y i = f i := by
    obtain ⟨s,t,_⟩ := away _ h
    simp [addPair,s,t]
  have img : (insert x P).image (addPair f x y) = insert y (P.image f) := by
    rw [image_insert,show addPair f x y x = y by simp [addPair]]
    exact congrArg (insert y) (image_congr (fun i k => same i (mem_union_left _ k)))
  have ax : x ∉ P.image f := fun h => (away _ (mem_union_right _ h)).1 rfl
  have by' : y ∉ P := fun h => (away _ (mem_union_left _ h)).2.1 rfl
  have ne := e.1.ne
  constructor
  · constructor
    · rw [img]
      intro u k
      rcases mem_union.mp k with h|h
      · exact (mem_insert.mp h).elim (fun a => a.symm ▸ m)
          (fun p => (away _ (mem_union_left _ p)).2.2)
      exact (mem_insert.mp h).elim (fun a => a.symm ▸ n)
        (fun p => (away _ (mem_union_right _ p)).2.2)
    · rw [img,disjoint_insert_left,disjoint_insert_right]
      exact ⟨by simp [ne,ax],by',c.disjoint⟩
    · intro i k
      rcases mem_insert.mp k with rfl|p
      · simp [addPair,ne.symm]
      rw [same i (mem_union_left _ p),same (f i) (mem_union_right _ (mem_image_of_mem f p))]
      exact c.back i p
    intro i k
    rcases mem_insert.mp k with rfl|p
    · simpa [addPair] using e
    rw [same _ (mem_union_left _ p)]
    exact c.good i p
  rw [img]
  ext i
  simp
  tauto

theorem Family.pairing (fam : Family d p.q a b W I) (v : Extremal p F U d)
    (na : 0 ≤ a) (nb : 0 ≤ b) (s : S ⊆ W) :
    ∃ P f, PairCollection d.G W I S P f ∧
      ((S \ (P ∪ P.image f)).card:ℝ) ≤ b^2 + (a * (p.R * p.ρ))^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases k : (S.card:ℝ) ≤ b^2 + (a * (p.R * p.ρ))^2
    · exact ⟨∅,id,⟨by simp,by simp,by simp,by simp⟩,by simpa using k⟩
    have p := lt_of_not_ge k
    obtain ⟨x,m⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) p))
    obtain ⟨y,n,e⟩ := fam.next v na nb s m p
    have small : (S.erase x).erase y ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset m)
    obtain ⟨P,f,c,t⟩ := ih _ small (small.1.trans s)
    obtain ⟨r,eq⟩ := c.extend m n e
    exact ⟨_,_,r,by rw [eq]; exact t⟩
end
end AHC.State
