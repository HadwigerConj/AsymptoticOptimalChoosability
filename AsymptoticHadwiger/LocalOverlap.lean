import AsymptoticHadwiger.LocalClusters

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

open Layers
variable [Fintype V]

def Hit (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (v : V) (k m : ℕ) :=
  ∃ w, Active (bag F o v) (anchor F o r v) k (o w) ∧ Steps F (rest o (o w)) m v w

/-- Among separators active at a vertex in the same layer, the
distance to the nearest eligible bag entry strictly decreases. -/
theorem Hit.shorter (h : Hit F o r v k m) (g : Hit F o r v l n)
    (lt : k < l) (eq : layer (bag F o v) k = layer (bag F o v) l) :
    ∃ i < m, Hit F o r v l i := by
  obtain ⟨w,a,p⟩ := h
  obtain ⟨x,b,_⟩ := g
  have le := (mem_bag.mp a.mem).1
  obtain ⟨y,i,hi,lo,up,q,diff⟩ := p.stop le_rfl (le.trans lt.le)
  have e : Active (bag F o v) (anchor F o r v) l (o y) :=
    ⟨q.entry up,b.same,(a.lower b eq).trans lo⟩
  have bigger : k < o y := Layers.skip lt eq rfl e.mem e.low
  have ne : i ≠ m := fun same => bigger.not_ge ((congrArg o (diff same)).le.trans le)
  exact ⟨i,lt_of_le_of_ne hi ne,y,e,q.mono (rest_sub up)⟩

open scoped Classical in
def ranks (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (v : V) :=
  (range (o v + 1)).filter fun k => ∃ m ≤ 4*r, Hit F o r v k m

theorem mem_ranks : k ∈ ranks F o r v ↔ k ≤ o v ∧ ∃ m ≤ 4*r, Hit F o r v k m := by
  classical
  simp [ranks]

theorem Fits.rank (h : Fits F o r k w v) : k ∈ ranks F o r v := by
  obtain ⟨m,a,p⟩ := h.reach
  exact mem_ranks.mpr ⟨h.above,m,a,w,h.active,p⟩

theorem closest (h : k ∈ ranks F o r v) : ∃ m ≤ 4*r,
    Hit F o r v k m ∧ ∀ n, Hit F o r v k n → m ≤ n := by
  classical
  obtain ⟨n,b,p⟩ := (mem_ranks.mp h).2
  have e : ∃ i, Hit F o r v k i := ⟨n,p⟩
  exact ⟨Nat.find e,(Nat.find_min' e p).trans b,Nat.find_spec e,fun _ z => Nat.find_min' e z⟩

theorem rank_bound (width : ∀ k ≤ o v, (bag F o v k).card ≤ t) (r : ℕ) :
    (ranks F o r v).card ≤ (t+1)*(4*r+1) := by
  classical
  choose! cost size hit low using fun k (m : k ∈ ranks F o r v) => closest m
  let L := layer (bag F o v)
  have dec (k) (h : k ∈ ranks F o r v) (l) (g : l ∈ ranks F o r v)
      (e : L k = L l) (lt : k < l) : cost l < cost k := by
    obtain ⟨i,b,p⟩ := (hit k h).shorter (hit l g) lt e
    exact (low l g i p).trans_lt b
  have card : (range (t+1) ×ˢ range (4*r+1)).card = (t+1)*(4*r+1) := by simp
  rw [← card]
  apply card_le_card_of_injOn (fun k => (L k,cost k))
  · intro k h
    have u := (level_le (bag F o v) k).trans (width k (mem_ranks.mp h).1)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u),
      mem_range.mpr (Nat.lt_succ_of_le (size k h))⟩
  · intro k h l g eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    rcases lt_trichotomy k l with a|a|a
    · exact ((dec k h l g e a).ne f.symm).elim
    · exact a
    exact ((dec l g k h e.symm a).ne f).elim

end
end AHC.Local
