import AsymptoticHadwiger.PairGain
import AsymptoticHadwiger.Reconnect
import AsymptoticHadwiger.HeavySelection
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

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}


/-- The heavier sides of the paths from v add at least δh/2 per
piece to the excess of a designation anticomplete to the pieces. -/
theorem TestBounds.charge_pieces (test : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) (rate : p.L-1 = 1+δ) (pos : 0 < δ)
    (sample : Sampled d p.q y (B ∪ T)) (dis : Disjoint B T)
    (conn : Joined d.G B) (atV : v ∈ B)
    (full : ∀ l ∈ d.A, ∃ t ∈ B, d.G.Adj t l)
    (sub : I ⊆ B) (ind : d.G.IsIndepSet ↑I)
    (pieces : ∀ R ∈ D, R ⊆ T ∧ Joined d.G R ∧
      (∃ x ∈ R, d.G.Adj v x) ∧ ∃ x ∈ R, h ≤ rounded p d x)
    (apart : Separated d.G D) (off : ∀ R ∈ D, ∀ x ∈ R, ∀ t ∈ I, ¬d.G.Adj t x) :
    excess p d B I + D.card * δ * h / 2 < 0 := by
  have positive (x) (m : x ∈ T) :=
    p.hb.trans (vld.rounded_lower room (sample.sub (mem_union_right _ m)))
  obtain ⟨R,r,c,b,X,x,k,q⟩ := combine_paths pieces apart positive
  have src (t) (m : t ∈ R) : ∃ Q ∈ D, t ∈ Q := mem_biUnion.mp (r m)
  have rt : R ⊆ T := by
    intro t m
    obtain ⟨Q,a,u⟩ := src t m
    exact (pieces Q a).1 u
  have linked : Joined d.G (B ∪ R) := by
    have e := conn.common c atV (mem_insert_self _ _)
    rwa [show B ∪ insert v R = B ∪ R by ext; simp; grind] at e
  have both := independent_across ind k (by
    intro t m u a
    obtain ⟨Q,i,e⟩ := src u (x a)
    exact off Q i u e t m)
  have bound := test.full_factor vld room
    (sample.mono (union_subset_union Subset.rfl rt)) linked
    (fun l m => by obtain ⟨t,a,e⟩ := full l m; exact ⟨_,mem_union_left _ a,e⟩)
    (union_subset_union sub x) both
  rw [sum_union (dis.mono sub (x.trans rt)),sum_union (dis.mono_right rt),
    show 1+(p.L-1)=p.L by ring] at bound
  unfold excess
  have l : 0 < p.L := by linarith only [rate,pos]
  have dlt : p.L - 2 = δ := by linarith only [rate]
  have e := mul_le_mul_of_nonneg_left b pos.le
  rw [← dlt] at e ⊢
  linarith only [bound,e,mul_le_mul_of_nonneg_left q l.le]

end
end AHC.State.Sample
