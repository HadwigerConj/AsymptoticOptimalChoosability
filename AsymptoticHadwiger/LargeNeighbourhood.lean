import AsymptoticHadwiger.ActiveSets

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {F D L W S Y : Finset V} {T : V → Finset V}
  {d e : ℝ} {a b : V}

variable {ξ : ℝ}

def Large (G : SimpleGraph V) (d ξ : ℝ) (t : ℕ) (L U S : Finset V) :=
  ∃ (F : Finset V) (T : V → Finset V), Pack G L F T d ∧ S ⊆ F.biUnion T ∧
    ∀ a ∈ F, (1+ξ)*t < (front G (T a) U).card

theorem Large.mono (h : Large G d ξ t L U S) (l : L ⊆ W) (u : U ⊆ Y) :
    Large G d ξ t W Y S := by
  obtain ⟨F,T,pack,cov,big⟩ := h
  exact ⟨F,T,pack.mono l,cov,fun a m =>
    (big a m).trans_le (Nat.cast_le.mpr (card_le_card (front_mono u _ _)))⟩

theorem Large.bound [Fintype V] (h : Large G d ξ t L U S) (minor : HadAtMost G t)
    (ht : 0 < t) (pos : 0 < ξ) (small : ξ ≤ 1) (hl : 1 ≤ log (t:ℝ)) (hd : 0 ≤ d) :
    (S.card:ℝ) ≤ ((12/ξ*log t+1)*d)*U.card := by
  obtain ⟨F,T,pack,cov,big⟩ := h
  have many (a) (m : a ∈ active F T U) :
      (1+ξ)*t < (links G (branches T U) U a).card := by
    apply (big a (mem_filter.mp m).1).trans_le
    apply Nat.cast_le.mpr
    apply card_le_card
    exact fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,pack.connects m e⟩
  have off : Disjoint (active F T U) U := disjoint_left.mpr fun _ m => pack.outside m
  have cost := (pack.family U).heavy off minor ht pos small hl many
  have num := Nat.cast_le (α:=ℝ) |>.mpr (pack.discarded U)
  rw [Nat.cast_add] at num
  apply (pack.count cov).trans
  calc
    _ ≤ (12/ξ*log t*U.card + U.card)*d :=
      mul_le_mul_of_nonneg_right (num.trans (add_le_add_left cost _)) hd
    _ = _ := by ring

theorem Large.add (h : Large G d ξ t L U S) (out : Disjoint X L)
    (connected : (G.induce (X:Set V)).Connected) (size : (X.card:ℝ) ≤ d)
    (big : (1+ξ)*t < (front G X U).card) :
    Large G d ξ t (L ∪ X) U (S ∪ X) := by
  obtain ⟨F,T,pack,cov,large⟩ := h
  obtain ⟨⟨a,m⟩⟩ := connected.nonempty
  have ne := pack.fresh out m
  have old (x : V) (e : x ∈ F) : Function.update T a X x = T x :=
    Function.update_of_ne (fun z : x = a => ne (z ▸ e)) _ _
  refine ⟨_,_,pack.add out m connected size,?_,?_⟩
  · intro y u
    rcases mem_union.mp u with v|v
    · obtain ⟨x,f,yx⟩ := mem_biUnion.mp (cov v)
      exact mem_biUnion.mpr ⟨x,mem_insert_of_mem f,by rw [old x f]; exact yx⟩
    exact mem_biUnion.mpr ⟨a,mem_insert_self _ _,by rw [Function.update_self]; exact v⟩
  intro y u
  rcases mem_insert.mp u with eq|e
  · rw [eq,Function.update_self]
    exact big
  rw [old y e]
  exact large y e
end
end AHC.Levels
