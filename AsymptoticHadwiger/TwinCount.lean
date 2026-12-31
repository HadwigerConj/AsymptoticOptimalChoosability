import AsymptoticHadwiger.TwinRows
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

variable (c' : ReturnCopy p d z δ L C J G cost)

/-- A surviving row can avoid any prescribed small set of ordinary
vertices. This lets us count contacts without counting the rows. -/
def ManyRows (v : ℕ) :=
  ∀ X ⊆ d.O, (X.card:ℝ) ≤ z^990 → ∃ B ⊆ d.O \ X, c.commonRow c' v B

def hits (v : ℕ) := d.O.filter (c.usable v)

theorem hit_count (tr : c.Transfer c') (same : c.Matches c') (hv : c.candidate v)
    (hv' : c'.candidate v) (many : c.ManyRows c' v) :
    z^990 < ((c.hits v).card:ℝ) + (c'.hits v).card := by
  by_contra! h
  have sub : c.hits v ∪ c'.hits v ⊆ d.O := union_subset (filter_subset _ _) (filter_subset _ _)
  have ct := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (c.hits v) (c'.hits v))
  rw [Nat.cast_add] at ct
  obtain ⟨B,s,b⟩ := many _ sub (ct.trans h)
  obtain ⟨w,t,u⟩ := tr same v hv hv' B b
  obtain ⟨o,n⟩ := mem_sdiff.mp (s t)
  exact n (mem_union.mpr (u.imp (fun e => mem_filter.mpr ⟨o,e⟩) (fun e => mem_filter.mpr ⟨o,e⟩)))

def candidatesAt (A : Names) (w : ℕ) := A.filter fun v => c.usable v w

theorem switch (A : Names) :
    ∑ v ∈ A, ((c.hits v).card:ℝ) = ∑ w ∈ d.O, ((c.candidatesAt A w).card:ℝ) := by
  simp only [hits,candidatesAt,← sum_boole]
  rw [sum_comm]

end ReturnCopy
end
end AHC.State.Sample
