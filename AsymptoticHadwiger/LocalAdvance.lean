import AsymptoticHadwiger.LocalEarlier

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable {P : Finset V} {o' : V → ℕ}

theorem collect (a : k ≤ o x) (F : SimpleGraph V) (B : Finset ℕ)
    (sub : B ⊆ before F o x k) :
    ∃ P, Fan F (rest o k) x P (B.card+1) ∧
      ∀ j ∈ B, ∃ v ∈ P, ∃ w, o w = j ∧ F.Adj v w := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨_,Fan.single F a,by simp⟩
  | @insert i B no ih =>
    obtain ⟨Q,g,s⟩ := ih ((subset_insert i B).trans sub)
    obtain ⟨l,y,n,e,p⟩ := mem_before.mp (sub (mem_insert_self i B))
    have out : y ∉ rest o k := (e.le.trans_lt l).not_ge
    obtain ⟨P,h,w,m,b⟩ := spoke (U := rest o k) a out ⟨n,p⟩
    rw [card_insert_of_notMem no]
    refine ⟨Q ∪ P,g.union h,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|u
    · exact ⟨w,mem_union_right Q m,y,e,b⟩
    obtain ⟨v,c,z,d,adj⟩ := s j u
    exact ⟨v,mem_union_left P c,z,d,adj⟩

/-- Previously assigned ranks do not change. -/
def Preserves (o o' : V → ℕ) (k : ℕ) := ∀ j < k, ∀ v, o' v = j ↔ o v = j

theorem Preserves.rest_eq (h : Preserves o o' k) (l : i ≤ k) : rest o' i = rest o i := by
  ext v
  change i ≤ o' v ↔ i ≤ o v
  by_cases a : o v < i
  · rw [(h (o v) (a.trans_le l) v).mpr rfl]
  by_cases b : o' v < i
  · rw [(h (o' v) (b.trans_le l) v).mp rfl]
  exact iff_of_true (le_of_not_gt b) (le_of_not_gt a)

theorem Preserves.before_eq (h : Preserves o o' k) (l : i ≤ k) :
    before F o' v i = before F o v i := by
  ext j
  rw [mem_before,mem_before,h.rest_eq l]
  by_cases a : j < i
  · simp only [h j (a.trans_le l)]
  simp [a]

theorem Good.preserve [Fintype V] (g : Good F o i t) (h : Preserves o o' k) (l : i < k) :
    Good F o' i t := by
  constructor
  · intro x m
    rw [show {v | o' v = i} = {v | o v = i} from Set.ext (h i l)]
    exact g.connected x ((h i l x).mp m)
  · intro x m j b
    rw [h.before_eq l.le] at b
    obtain ⟨v,a,w,c,e⟩ := g.touch x ((h i l x).mp m) j b
    exact ⟨v,(h i l v).mpr a,w,(h j ((mem_before.mp b).1.trans l) w).mpr c,e⟩
  · intro v r
    have eq : points F o' v i r = points F o v i r := by
      ext w
      rw [mem_points,mem_points,h.rest_eq l.le,h i l w]
    rw [eq]
    exact g.size v r

def advance (o : V → ℕ) (k : ℕ) (P : Finset V) (v : V) : ℕ := by
  classical
  exact if o v < k then o v else if v ∈ P then k else k+1

theorem preserves (o : V → ℕ) (k : ℕ) (P : Finset V) : Preserves o (advance o k P) k := by
  intro j l v
  unfold advance
  split_ifs <;> omega

theorem current (sub : ∀ v ∈ P, v ∈ rest o k) (v : V) : advance o k P v = k ↔ v ∈ P := by
  unfold advance
  by_cases a : v ∈ P
  · simp [a,not_lt.mpr (show k ≤ o v from sub v a)]
  by_cases l : o v < k
  · simp [l,a,l.ne]
  simp [l,a]

end
end AHC.Local
