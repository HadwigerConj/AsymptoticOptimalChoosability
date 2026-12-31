import AsymptoticHadwiger.SelectRoot
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}

namespace Run
variable {z : Run p} {i : Roots p.S p.t} {reward : ℝ}


def Rule (F : Finset (Roots p.S p.t)) (target : ℝ) (pay : Roots p.S p.t → ℝ) :=
  target = 0 ∨ ∃ (I J : Names) (b : ℝ),
    I ⊆ p.support ∧ Legal p.G p.initial I ∧ b - p.ξ ≤ ∑ v ∈ I, p.w v ∧
    target = p.L*(b-1) ∧ J ⊆ p.S ∧ (J.card:ℝ) ≤ (p.t:ℝ)^(p.r/10) ∧
    (∀ v : ↥p.S, v.val ∈ J → Sum.inl v ∉ F) ∧
    ∀ v : ↥p.S, Sum.inl v ∈ F → (∀ x ∈ J, p.G.Adj x v.val) →
      2*p.ξ ≤ rootWeight p.G p.S p.t p.w I (Sum.inl v) →
      rootWeight p.G p.S p.t p.w I (Sum.inl v) ≤ pay (Sum.inl v)

def Action (F : Finset (Roots p.S p.t)) (z : Run p) (target : ℝ)
    (pay : Roots p.S p.t → ℝ) (after : Roots p.S p.t → Run p) :=
  target ≤ 3 ∧ Rule (p:=p) F target pay ∧
    ∀ i ∈ F, 0 ≤ pay i ∧ pay i ≤ 2 ∧ Live (F.erase i) (after i) ∧
      gain z + pay i - target ≤ gain (after i)

theorem Live.response (h : p.Sound) (live : Live F z) (good : Stage.Candidate p z.stage I)
    (i : Roots p.S p.t) :
    ∃ (w : ℝ) (y : Run p), i ∈ F →
      0 ≤ w ∧ w ≤ 2 ∧ Live (F.erase i) y ∧ gain z + w - target z ≤ gain y ∧
      ∀ v : ↥p.S, i = Sum.inl v → (∀ x ∈ Stage.marked p z.stage I, p.G.Adj x v.val) →
        2*p.ξ ≤ rootWeight p.G p.S p.t p.w I (Sum.inl v) →
        rootWeight p.G p.S p.t p.w I (Sum.inl v) ≤ w := by
  by_cases m : i ∈ F
  · by_cases yes : ∃ v : ↥p.S, i = Sum.inl v ∧
        (∀ x ∈ Stage.marked p z.stage I, p.G.Adj x v.val) ∧
        2*p.ξ ≤ rootWeight p.G p.S p.t p.w I (Sum.inl v)
    · obtain ⟨v,rfl,pass,high⟩ := yes
      obtain ⟨y,r,g⟩ := live.take h good m pass high
      refine ⟨_,y,fun _ => ⟨le_trans ?_ high,live.payment h good v,r,g.ge,?_⟩⟩
      · linarith only [h.positive]
      intro u e _ _
      rw [Sum.inl.inj e]
    obtain ⟨y,r,g⟩ := live.skip m
    exact ⟨0,y,fun _ => ⟨le_rfl,by norm_num,r,g.ge,
      fun v e k l => (yes ⟨v,e,k,l⟩).elim⟩⟩
  exact ⟨0,z,fun e => (m e).elim⟩

theorem Live.action (h : p.Sound) (live : Live F z) :
    ∃ b pay after, Action F z b pay after := by
  obtain ⟨y,r,g,ready⟩ := live.prepare h
  have ht : target y ≤ 3 := by
    unfold target
    linarith only [h.high,mul_le_mul_of_nonneg_left (h.levels r.1.level).2
      (by linarith only [h.low] : 0 ≤ p.L)]
  rcases ready with done|⟨cut,I,good⟩
  · have stop : target y = 0 := by simp [target,done,h.finish]
    have skip (i : Roots p.S p.t) : ∃ u, i ∈ F →
        Live (F.erase i) u ∧ gain u = gain y + 0 - target y := by
      by_cases k : i ∈ F
      · obtain ⟨u,l,e⟩ := r.skip k
        exact ⟨u,fun _ => ⟨l,e⟩⟩
      exact ⟨y,fun b => (k b).elim⟩
    choose after ok using skip
    exact ⟨target y,fun _ => 0,after,ht,.inl stop,fun i m =>
      ⟨le_rfl,by norm_num,(ok i m).1,by rw [(ok i m).2,g]⟩⟩
  choose pay after ok using r.response h good
  have sub := marked_subset p y.stage I
  refine ⟨target y,pay,after,ht,.inr ⟨I,Stage.marked p y.stage I,p.cap y.stage.l,
    good.1.trans (r.1.avail.trans r.1.inside),(r.1.local_bound h good.1 good.2.1.1).1,good.2.2,rfl,
    sub.trans r.1.labels,r.1.marked_size h cut good,fun v k => r.2.family.exposed v (sub k),
    fun v m => (ok _ m).2.2.2.2 v rfl⟩,?_⟩
  intro i m
  obtain ⟨lo,hi,valid,inc,_⟩ := ok i m
  exact ⟨lo,hi,valid,by rwa [g] at inc⟩
end Run
end
end AHC.Earlier
