import AsymptoticHadwiger.CoinSimultaneous
import AsymptoticHadwiger.CellDisks
import AsymptoticHadwiger.LocalClusters
import AsymptoticHadwiger.LocalSupport

namespace AHC.Local
open Finset Coin Cells Real
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] [DecidableEq ι] {F : SimpleGraph V}
  {r n : ℕ} {D ε : ℝ} {I : Finset ι} {p : ι → ℝ} {f : ι → Finset V}
  {E : Finset ι → V → Prop} {L : V → Finset β} {A : Finset β}

theorem ball_size (deg : Bounded F univ D) (d : 0 ≤ D) (r : ℕ) (v : V) :
    ((ball F r v).card:ℝ) ≤ (1+D)^r := by
  apply le_trans _ (disk_upper deg d r (mem_univ v))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w m
  exact mem_disk.mpr ⟨mem_univ _,(mem_ball.mp m).steps (fun _ _ => mem_univ _)⟩

def scope (F : SimpleGraph V) (r : ℕ) (I : Finset ι) (f : ι → Finset V) (x : V) :=
  I.filter fun i => ∀ w ∈ f i, Close F r x w

omit [DecidableEq ι] in
theorem Determined.reads (h : Determined F r I f E) (x : V) :
    Reads I (scope F r I f x) (fun S => ¬E S x) := by
  intro S T s t e
  dsimp only
  rw [h x S T s t (fun i m a => e i (mem_filter.mpr ⟨m,a⟩))]

omit [DecidableEq ι] in
theorem scope_apart (ne : ∀ i ∈ I, (f i).Nonempty) (x y : V)
    (n : y ∉ ball F (r+r) x) : Disjoint (scope F r I f x) (scope F r I f y) := by
  apply disjoint_left.mpr
  intro i m b
  obtain ⟨a,c⟩ := mem_filter.mp m
  obtain ⟨w,h⟩ := ne i a
  exact n (mem_ball.mpr ((c w h).add (((mem_filter.mp b).2 w h).symm)))

omit [DecidableEq V] [Fintype V] in
theorem failed_prob (v : Valid I p) {D : Finset ι → Prop}
    (h : 1-ε ≤ prob I p D) : prob I p (fun S => ¬D S) ≤ ε := by
  have a : prob I p (fun S => ¬D S) + prob I p D ≤ 1 := by
    unfold prob
    rw [← avg_add]
    apply le_trans _ (avg_const I p 1).le
    apply v.mono
    intro S _
    by_cases m : D S <;> simp [flag,m]
  linarith only [a,h]

theorem count_flags (A : Finset β) (P : β → Prop) :
    (∑ j ∈ A, flag (P j)) = (Records.count A P:ℝ) := by
  unfold flag Records.count
  rw [← sum_filter]
  simp

end
end AHC.Local
