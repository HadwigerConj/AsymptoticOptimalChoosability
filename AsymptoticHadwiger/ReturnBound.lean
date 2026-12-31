import AsymptoticHadwiger.ReturnGain
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {N : Finset ℕ}

theorem Joined.attach_many (s : Joined G S) (m : b ∈ S)
    (touch : ∀ u ∈ N, G.Adj b u) : Joined G (S ∪ N) := by
  induction N using Finset.induction_on with
  | empty => simpa
  | insert u N _ ih =>
    rw [union_insert]
    exact (ih fun v h => touch v (mem_insert_of_mem h)).add (mem_union_left _ m)
      (touch _ (mem_insert_self _ _))

/-- The designation on the union gives the opposite bound, even if
all neighbours of b in X have to be left out. Here E is the even set
of the original path with a removed. -/
theorem Growth.return_bound (g : Growth G (D ∪ T) w hit r)
    (jd : Joined G D) (ja : Joined G (D.erase a)) (ad : a ∈ D)
    (ma : Marked hit D a) (split : E ∪ O = D.erase a) (eo : Disjoint E O)
    (ei : G.IsIndepSet ↑E) (oi : G.IsIndepSet ↑O)
    (dis : Disjoint D T) (xt : X ⊆ T) (xi : G.IsIndepSet ↑X)
    (nx : N ⊆ X) (be : b ∈ E) (nb : ∀ u ∈ N, G.Adj b u)
    (mb : Marked hit (D.erase a ∪ N) b)
    (off : ∀ u ∈ O, ∀ v ∈ N, ¬G.Adj u v)
    (away : ∀ u ∈ E, ∀ v ∈ X \ N, ¬G.Adj u v)
    (full : ∀ I ⊆ D ∪ T, G.IsIndepSet ↑I → 2*(∑ u ∈ I, w u) < ∑ u ∈ D ∪ T, w u) :
    2*(∑ u ∈ X, w u) - (∑ u ∈ T, w u) < w a + (∑ u ∈ N, w u) ∧
      (∑ u ∈ N, w u) < w a := by
  have e : E ⊆ D.erase a := split ▸ subset_union_left
  have o : O ⊆ D.erase a := split ▸ subset_union_right
  have ed := e.trans (erase_subset _ _)
  have nt := nx.trans xt
  have an : a ∉ E := fun h => notMem_erase _ _ (e h)
  have one := (g.restrict (show D ⊆ D ∪ T from subset_union_left)).half
    Subset.rfl jd ma ad ed ei an
  have bD := e be
  have m : b ∉ O ∪ N := fun u => (mem_union.mp u).elim
    (disjoint_left.mp eo be) fun v => (nb _ v).ne rfl
  have two := (g.restrict (union_subset_union (erase_subset a D) nt)).half
    Subset.rfl (ja.attach_many bD nb) mb (mem_union_left _ bD)
    (union_subset_union o Subset.rfl) (independent_across oi
      (xi.mono (show (↑N : Set ℕ) ⊆ ↑X from nx)) off) m
  have three := full _ (union_subset_union ed (sdiff_subset.trans xt))
    (independent_across ei (xi.mono (show (↑(X \ N) : Set ℕ) ⊆ ↑X from sdiff_subset)) away)
  rw [sum_union (dis.mono (o.trans (erase_subset _ _)) nt),
      sum_union (dis.mono (erase_subset _ _) nt)] at two
  rw [sum_union (dis.mono ed (sdiff_subset.trans xt)),sum_union dis] at three
  have eq := add_sum_erase D w ad
  rw [← split,sum_union eo] at eq
  have eq' := sum_sdiff nx (f:=w)
  constructor <;> linarith only [eq,eq',one,two,three,add_sum_erase D w ad]
end
end AHC.Path
