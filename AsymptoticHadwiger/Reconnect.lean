import AsymptoticHadwiger.RetainedWeight
import AsymptoticHadwiger.RetainedHits
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}


theorem FirstPath.reconnect (path : FirstPath d q y L P f n w r)
    {l t : ℕ} (lo : 1 ≤ l) (lt : l < t) (hi : t ≤ n)
    (joined : Joined d.G (insert (f n) T)) (vt : v ∈ T) (az : d.G.Adj (f 0) v) :
    Joined d.G ((retained n l t).image f ∪ T) := by
  let D := path.line.number path.growth path.len path.left path.right
  have p : Joined d.G ((Ico 0 l).image f) := by
    have a := (D.join_interval 0 (l-1) (show l-1 ≤ n by omega) (Nat.zero_le _)).image
    rwa [Nat.sub_add_cancel lo] at a
  have s : Joined d.G ((Ico t (n+1)).image f) := (D.join_interval t n le_rfl hi).image
  have b : f n ∈ (Ico t (n+1)).image f := mem_image_of_mem f (mem_Ico.mpr ⟨hi,lt_add_one _⟩)
  have j := s.common joined b (mem_insert_self _ _)
  rw [union_insert,insert_eq_of_mem (mem_union_left _ b)] at j
  have a : f 0 ∈ (Ico 0 l).image f := mem_image_of_mem f (mem_Ico.mpr ⟨le_rfl,lo⟩)
  have eq : retained n l t = Ico 0 l ∪ Ico t (n+1) := by
    ext i
    simp only [in_retained,mem_union,mem_Ico]
    omega
  rw [eq,image_union,union_assoc]
  exact p.union_edge j a (mem_union_right _ vt) az

theorem TestBounds.full_factor (h : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (s : Sampled d p.q y S) (j : Joined d.G S) (all : ∀ i ∈ d.A, ∃ x ∈ S, d.G.Adj x i)
    (sub : I ⊆ S) (ind : d.G.IsIndepSet ↑I) :
    (1+(p.L-1)) * (∑ x ∈ I, rounded p d x) < ∑ x ∈ S, rounded p d x := by
  rw [show 1+(p.L-1) = p.L by ring]
  by_cases e : I.Nonempty
  · have l : (I.card:ℝ) ≤ z^2 := by
      linarith only [h.card vld (s.mono sub) ind,h.limit]
    have row := h.row (s.mono sub) ind l vld.toValid
    have b := full_growth vld room s.sub j e sub (Or.inl ⟨all,row⟩)
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg p.hb.le (Nat.cast_nonneg _))) b
  obtain ⟨x⟩ := (joined_iff.mp j).nonempty
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty,mul_zero]
  exact weight_pos vld room s.sub ⟨_,x.property⟩
end
end AHC.State.Sample
