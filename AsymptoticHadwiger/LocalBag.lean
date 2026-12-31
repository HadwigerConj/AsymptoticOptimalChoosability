import AsymptoticHadwiger.LocalSteps

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

def rest (o : V → ℕ) (k : ℕ) := {v | k ≤ o v}

theorem rest_sub (h : j ≤ k) : rest o k ⊆ rest o j := fun _ a => h.trans a

/-- Stop the walk on reaching the first vertex of rank at most k. -/
theorem Steps.stop (p : Steps F (rest o j) m v w) (lo : j ≤ o w) (hi : o w ≤ k) :
    ∃ u n, n ≤ m ∧ j ≤ o u ∧ o u ≤ k ∧ Steps F (rest o k) n v u ∧ (n = m → u = w) := by
  induction p with
  | nil => exact ⟨_,0,le_rfl,lo,hi,.nil,fun _ => rfl⟩
  | @cons v x w m a e _ ih =>
    by_cases b : o v ≤ k
    · exact ⟨v,0,Nat.zero_le _,a,b,.nil,fun h => by omega⟩
    obtain ⟨u,n,l,t,s,q,g⟩ := ih lo hi
    exact ⟨u,n+1,Nat.succ_le_succ l,t,s,.cons (le_of_not_ge b) e q,fun eq =>
      g (Nat.succ.inj eq)⟩

open scoped Classical in
def bag (F : SimpleGraph V) (o : V → ℕ) (v : V) (k : ℕ) : Finset ℕ :=
  (range (k+1)).filter (fun j => ∃ w n, o w = j ∧ Steps F (rest o k) n v w)

theorem mem_bag : j ∈ bag F o v k ↔
    j ≤ k ∧ ∃ w n, o w = j ∧ Steps F (rest o k) n v w := by
  classical
  simp [bag]

theorem Steps.entry (p : Steps F (rest o k) m v w) (hi : o w ≤ k) :
    o w ∈ bag F o v k := mem_bag.mpr ⟨hi,_,_,rfl,p⟩

theorem Steps.bag_sub (p : Steps F (rest o k) m v w) (le : j ≤ k) :
    bag F o w j ⊆ bag F o v j := by
  intro i h
  obtain ⟨b,y,n,eq,q⟩ := mem_bag.mp h
  exact mem_bag.mpr ⟨b,y,m+n,eq,(p.mono (rest_sub le)).append q⟩

theorem Steps.bags (p : Steps F (rest o k) m v w) (h : k ≤ o w) (j : ℕ) (le : j ≤ k) :
    bag F o v j = bag F o w j :=
  Subset.antisymm ((p.reverse h).bag_sub le) (p.bag_sub le)

open scoped Classical in
def points [Fintype V] (F : SimpleGraph V) (o : V → ℕ) (v : V) (j r : ℕ) : Finset V :=
  univ.filter fun w => o w = j ∧ ∃ n ≤ r, Steps F (rest o j) n v w

theorem mem_points [Fintype V] : w ∈ points F o v j r ↔
    o w = j ∧ ∃ n ≤ r, Steps F (rest o j) n v w := by
  classical
  simp [points]

end
end AHC.Local
