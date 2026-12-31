import AsymptoticHadwiger.SearchHistory
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}

namespace Run
variable {z : Run p} {i : Roots p.S p.t} {reward : ℝ}


def advance (z : Run p) (i : Roots p.S p.t) (d : Stage) (Q : ℕ → Bundle) : Run p :=
  ⟨d,Q,Function.update z.level i (p.cap z.stage.l)⟩

def target (z : Run p) := p.L*(p.cap z.stage.l-1)

theorem History.gain_after (r : History F z) (m : i ∈ F)
    (eq : mass p d.A Q = mass p z.stage.A z.groups + reward) :
    gain (advance z i d Q) = gain z + reward - target z := by
  have value : ∑ v, ((advance z i d Q).level v - 1) =
      (∑ v, (z.level v - 1)) + (p.cap z.stage.l - 1) := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun x => z.level x - 1) (mem_univ i)]
    have same : ∑ v ∈ univ.erase i, ((advance z i d Q).level v - 1) =
        ∑ v ∈ univ.erase i, (z.level v - 1) := by
      exact sum_congr rfl fun v e => by simp only [advance,Function.update_of_ne (mem_erase.mp e).1]
    rw [same,r.pending i m]
    simp [advance,add_comm]
  unfold gain target
  rw [value]
  simp only [advance,eq]
  ring

theorem History.next (r : History F z) (m : i ∈ F)
    (fam : Family p d (F.erase i) Q)
    (same : d.l = z.stage.l)
    (stamps : ∀ v : ↥p.S, v.val ∈ d.A →
      d.stamp v.val = (advance z i d Q).level (.inl v))
    (count : d.count ≤ z.stage.count + 1)
    (balance : (∑ v ∈ z.stage.W, p.w v) + mass p z.stage.A z.groups + z.stage.loss ≤
      (∑ v ∈ d.W, p.w v) + mass p d.A Q + d.loss) :
    History (F.erase i) (advance z i d Q) := by
  refine ⟨fam,?_,?_,stamps,?_,r.balance.trans balance⟩
  · intro v k
    obtain ⟨n,e⟩ := mem_erase.mp k
    exact (Function.update_of_ne n _ _).trans (r.pending _ e)
  · intro v off
    simp only [advance,same]
    by_cases e : v = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact r.past _ fun b => off (mem_erase.mpr ⟨e,b⟩)
  change d.count + (F.erase i).card ≤ p.t
  rw [card_erase_of_mem m]
  have pos : 0 < F.card := card_pos.mpr ⟨i,m⟩
  have bound := r.count
  omega

theorem Live.skip (live : Live F z) (m : i ∈ F) :
    ∃ y, Live (F.erase i) y ∧ gain y = gain z + 0 - target z := by
  have r := live.2
  refine ⟨advance z i z.stage z.groups,⟨live.1,r.next m ?_ rfl ?_ (Nat.le_succ _) le_rfl⟩,
    r.gain_after m (add_zero _).symm⟩
  · exact r.family.restrict rfl (erase_subset _ _) Subset.rfl
      (fun a k => (r.family.valid a k).sub) (fun a k => (r.family.valid a k).assigned)
  intro v k
  have ne : Sum.inl v ≠ i := fun e => r.family.exposed v k (e.symm ▸ m)
  exact (r.created v k).trans (Function.update_of_ne ne _ _).symm
end Run
end
end AHC.Earlier
