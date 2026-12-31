import AsymptoticHadwiger.CoinProject
import AsymptoticHadwiger.CellRules

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

namespace Mix
variable {ι : Type} [DecidableEq ι] {I : Finset ι}

abbrev Index (ι V : Type) := ι ⊕ (Finset V × Finset V)

def left (V : Type) : ι ↪ Index ι V := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
def extra (ι : Type) (H : Finset V) : Finset V ↪ Index ι V :=
  ⟨fun S => Sum.inr (H,S),by intro x y h; simpa using h⟩

def fresh (ι V : Type) [Fintype V] [DecidableEq V] : Finset (Index ι V) :=
  (univ.filter fun H : Finset V => H.Nonempty).biUnion fun H => univ.map (extra ι H)

omit [DecidableEq ι] in
theorem mem_fresh {j : Index ι V} :
    j ∈ fresh ι V ↔ ∃ H : Finset V, H.Nonempty ∧ ∃ X, extra ι H X = j := by
  simp [fresh]

omit [DecidableEq ι] in
theorem apart (I : Finset ι) : Disjoint (I.map (left V)) (fresh ι V) := by
  apply disjoint_left.mpr
  intro j h w
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  obtain ⟨H,_,X,e⟩ := mem_fresh.mp w
  cases e

theorem included (ι : Type) (h : H.Nonempty) :
    univ.map (extra ι H) ⊆ fresh ι V := by
  intro j m
  obtain ⟨X,_,eq⟩ := mem_map.mp m
  exact mem_fresh.mpr ⟨H,h,X,eq⟩

theorem pull_left {S : Finset ι} {U : Finset (Index ι V)}
    (s : S ⊆ I) (t : U ⊆ fresh ι V) :
    pull I (left V) (S.map (left V) ∪ U) = S := by
  ext i
  have h : left V i ∉ U := by
    intro m
    obtain ⟨H,_,X,e⟩ := mem_fresh.mp (t m)
    cases e
  simp only [pull,mem_filter,mem_union,h,or_false,mem_map',and_iff_right_iff_imp]
  exact fun m => s m

theorem pull_extra (S : Finset ι) (H : Finset V) (U : Finset (Index ι V)) :
    pull univ (extra ι H) (S.map (left V) ∪ U) = pull univ (extra ι H) U := by
  ext X
  simp [pull,extra,left]

def chance (p : ι → ℝ) (w : Rules G d a b δ) : Index ι V → ℝ :=
  Sum.elim p (fun z => w.p z.1 z.2)

omit [DecidableEq ι] in
theorem fresh_valid (p : ι → ℝ) (w : Rules G d a b δ) :
    Valid (fresh ι V) (chance p w) := by
  intro j m
  obtain ⟨H,_,X,rfl⟩ := mem_fresh.mp m
  exact w.good H X (mem_univ X)

theorem valid {p : ι → ℝ} (h : Valid I p) (w : Rules G d a b δ) :
    Valid (I.map (left V) ∪ fresh ι V) (chance p w) := by
  intro j m
  rcases mem_union.mp m with l|r
  · obtain ⟨i,n,rfl⟩ := mem_map.mp l
    exact h i n
  exact fresh_valid p w j r

end Mix

end
end AHC.Cells
