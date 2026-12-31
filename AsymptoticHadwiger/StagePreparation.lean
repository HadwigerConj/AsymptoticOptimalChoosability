import AsymptoticHadwiger.StageDeletion
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical

namespace Stage
variable {p : Plan} {d e : Stage} {I J : Names} {v a : ℕ}


def Candidate (p : Plan) (d : Stage) (I : Names) :=
  I ⊆ d.W ∧ Permitted p.G (p.base d.l) p.s d.E I ∧ p.cap d.l - p.ξ ≤ ∑ x ∈ I, p.w x

def decrease (p : Plan) (d : Stage) : Stage :=
  {d with l := d.l+1, E := d.E + (failures d.W p.m (p.base d.l) p.s d.E).val}

theorem next_cap (p : Plan) (l : ℕ) : p.cap (l+1) = p.cap l - p.ξ := by
  simp only [Plan.cap,Nat.cast_add,Nat.cast_one]
  ring

theorem Valid.lower (ok : d.Valid p) (h : p.Sound) (more : d.l < p.K)
    (failed : ¬∃ I, Candidate p d I) : (decrease p d).Valid p := by
  have next := h.allowed (l:=d.l+1) more
  rw [Nat.cast_add,Nat.cast_one] at next
  refine ⟨ok.inside,ok.avail,ok.labels,ok.fixed,ok.free,?_,more,?_,?_,?_,?_⟩
  · intro a m
    exact ⟨(next_cap p d.l).trans_le ((sub_le_self _ h.positive.le).trans
      (ok.range a m).1),(ok.range a m).2⟩
  · refine ok.record.lower ok.free ?_
    intro I sub permit
    change ∑ x ∈ I, p.w x < p.cap (d.l+1)
    rw [next_cap]
    exact lt_of_not_ge fun high => failed ⟨I,sub,permit,high⟩
  · simp only [decrease,h.step]
    exact h.bounds.decrease ok.ledger next (fun _ m => (mem_failures.mp m).2.1)
      (fun _ m => (ok.size _ m).2.1) (fun _ m => (mem_failures.mp m).2.2.2)
  · intro J m
    rcases Multiset.mem_add.mp m with e|k
    · exact ok.whereAt _ e
    exact (mem_failures.mp k).1.trans subset_union_right
  intro J m
  rcases Multiset.mem_add.mp m with e|k
  · exact ok.size _ e
  obtain ⟨sub,lo,hi,_⟩ := mem_failures.mp k
  have eq : J ∩ d.A = ∅ := disjoint_iff_inter_eq_empty.mp ((ok.apart h).symm.mono_left sub)
  exact ⟨lo,hi,by simp [decrease,eq]⟩

def Ready (p : Plan) (d : Stage) :=
  d.l = p.K ∨ (∀ v ∈ d.W, degree (p.base d.l) d.E {v} ≤ p.u) ∧ ∃ I, Candidate p d I

/-- Between successive roots the search can delete vertices or
lower the level. Neither operation changes a group. -/
theorem prepare {C : Stage → Prop} (h : p.Sound) (ok : d.Valid p) (prop : C d)
    (drop : ∀ d, d.Valid p → C d → ∀ v ∈ d.W, C (dropVertex p d v))
    (lower : ∀ d, d.Valid p → C d → d.l < p.K → C (decrease p d)) :
    ∃ e, e.Valid p ∧ C e ∧ Ready p e := by
  suffices ∀ n : ℕ, ∀ d : Stage, d.W.card + (p.K - d.l) < n → d.Valid p → C d →
      ∃ e, e.Valid p ∧ C e ∧ Ready p e from this _ d (Nat.lt_succ_self _) ok prop
  intro n
  induction n with
  | zero => intro d lt; omega
  | succ n ih =>
    intro d lt valid c
    rcases (valid.level).eq_or_lt with done|more
    · exact ⟨d,valid,c,.inl done⟩
    by_cases cut : ∀ v ∈ d.W, degree (p.base d.l) d.E {v} ≤ p.u
    · by_cases yes : ∃ I, Candidate p d I
      · exact ⟨d,valid,c,.inr ⟨cut,yes⟩⟩
      exact ih _ (by simp only [decrease]; omega) (valid.lower h more yes) (lower _ valid c more)
    push Not at cut
    obtain ⟨v,m,b⟩ := cut
    refine ih _ ?_ (valid.drop h m b) (drop d valid c v m)
    have pos : 0 < d.W.card := card_pos.mpr ⟨v,m⟩
    simp only [dropVertex,card_erase_of_mem m]
    omega
end Stage
end
end AHC.Earlier
