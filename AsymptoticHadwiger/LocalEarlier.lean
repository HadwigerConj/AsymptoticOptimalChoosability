import AsymptoticHadwiger.LocalBag
import AsymptoticHadwiger.LocalFan

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

def before (F : SimpleGraph V) (o : V → ℕ) (v : V) (k : ℕ) :=
  (bag F o v k).erase k

theorem mem_before : j ∈ before F o v k ↔
    j < k ∧ ∃ w n, o w = j ∧ Steps F (rest o k) n v w := by
  rw [before,mem_erase,mem_bag,← and_assoc]
  exact and_congr (by omega) Iff.rfl

def Touch (F : SimpleGraph V) (o : V → ℕ) (i j : ℕ) :=
  ∃ v, o v = i ∧ ∃ w, o w = j ∧ F.Adj v w

theorem Touch.symm (h : Touch F o i j) : Touch F o j i := by
  obtain ⟨v,a,w,b,e⟩ := h
  exact ⟨w,b,v,a,e.symm⟩

variable [Fintype V]

structure Good (F : SimpleGraph V) (o : V → ℕ) (i t : ℕ) : Prop where
  connected : ∀ x, o x = i → (F.induce {v | o v = i}).Connected
  touch : ∀ x, o x = i → ∀ j ∈ before F o x i, Touch F o i j
  size : ∀ v r, (points F o v i r).card ≤ (t+1)*(2*r+1)

theorem earlier_touch (old : ∀ l < k, Good F o l t)
    (a : i ∈ before F o v k) (b : j ∈ before F o v k) (lt : j < i) :
    Touch F o i j := by
  obtain ⟨l,x,n,eq,p⟩ := mem_before.mp a
  obtain ⟨_,y,m,h,q⟩ := mem_before.mp b
  have s : i ≤ o x := eq.ge
  have u : Steps F (rest o i) n x v := (p.mono (rest_sub l.le)).reverse s
  exact (old i l).touch x eq j
    (mem_before.mpr ⟨lt,y,n+m,h,u.append (q.mono (rest_sub l.le))⟩)

/-- Earlier parts seen by one remaining component are pairwise adjacent. -/
theorem before_bound (minor : HadAtMost F t) (old : ∀ l < k, Good F o l t)
    : (before F o v k).card ≤ t := by
  let A := before F o v k
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have inj : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
  apply minor
  refine ⟨fun i => {x | o x = (f i).val},?_,?_,?_⟩
  · intro i
    obtain ⟨le,x,n,eq,_⟩ := mem_before.mp (f i).property
    exact (old _ le).connected x eq
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ a b =>
      inj.ne ne ((show o _ = (f i).val from a).symm.trans b)
  · intro i j ne
    have e : (f i).val ≠ (f j).val := inj.ne ne
    rcases e.lt_or_gt with lt|lt
    · exact (earlier_touch old (f j).property (f i).property lt).symm
    exact earlier_touch old (f i).property (f j).property lt

theorem bag_bound (minor : HadAtMost F t) (old : ∀ l < k, Good F o l t)
    : (bag F o v k).card ≤ t+1 := by
  have l := before_bound (v := v) minor old
  unfold before at l
  have s : bag F o v k ⊆ insert k ((bag F o v k).erase k) := by
    intro j m
    by_cases eq : j = k
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨eq,m⟩))
  exact (card_le_card s).trans ((card_insert_le _ _).trans (Nat.add_le_add_right l _))

end
end AHC.Local
