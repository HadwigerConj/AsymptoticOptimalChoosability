import AsymptoticHadwiger.CandidateEnd
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable {w : ℕ}
  (a : PathPair p d y L P T W S f g n m x)
  (s : Configuration p d y δ L C P W S J f g n m x i)
  (test : TestBounds p y z) (ext : Extremal p F U d) (room : Room p)
  (app : ∀ l, RouteData p d y L C P W J f n x v i l →
    ∃ b, PrivateAt L P (f n) b ∧ ¬L b x ∧ ∀ t ∈ W, ¬L b t)
  (member : Substitute p d y L C S (f 0) v)
  (small : rounded p d v ≤ rounded p d (f 0))
include s test ext room app member small

variable (width : S.card + 2 ≤ ⌈6/δ⌉₊)
  (ad : Additional p d y C S w)
  (edge : d.G.Adj v w)
  (samp : Sampled d p.q y (insert v (insert w S)))
  (one : (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ L l w) →
    ∀ t ∈ S.erase (f 0), ¬d.G.Adj t w)
  (two : (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ ¬L l w) →
    (∀ t ∈ W, ¬d.G.Adj t w) ∧ (∀ k, k ≤ n → d.G.Adj (f k) w → k ≤ 2) ∧
    (d.G.Adj w x → d.G.Adj w (f n)))
  (touch : ∃ t ∈ (parity f n 0).erase (f 0), d.G.Adj t w)
include a width ad edge samp one two touch

theorem relocate : Relocation p d y L C P W S f n x v w := by
  obtain ⟨cover,inc,off,far,ret⟩ := candidate s test ext room app member small
  obtain ⟨l,_,priv,no⟩ := s.missed test ext room
  obtain ⟨t,h,tw⟩ := touch
  have miss : ¬L l w := fun b =>
    one ⟨l,priv,no,b⟩ t (erase_subset_erase _ (a.ep.trans a.ps) h) tw
  obtain ⟨away,stop,_⟩ := two ⟨l,priv,no,miss⟩
  have e := s.setup
  have ins := insert_subset member.1.inside (insert_subset ad.inside s.inside)
  have size := (card_insert_le v (insert w S)).trans
    ((Nat.add_le_add_right (card_insert_le _ _) 1).trans width)
  have gr := e.rules.effective_growth test ext room (by linarith only [e.rate,e.pos]) samp
    ins e.pat e.safe size
  have less : profileLe L w v := fun k b => by_contra fun r =>
    gr.different_profiles (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (cover _ priv) miss b r edge
  have en : n%2 = 0 := even_length
    (a.path.line.number a.path.growth a.path.len a.path.left a.path.right).toHyp
  have n2 : 2 ≤ n := by have := a.path.len; omega
  refine ⟨⟨a.path.line,a.path.eq,n2,fun h => member.1.out (a.ps h),
    fun h => ad.out (a.ps h),edge,?_,?_⟩,member.1,ad,s.inside,samp,cover,inc,less,
    ⟨l,priv,miss⟩,off,ret,fun t h k => away _ h k.symm,s.safe⟩
  · intro j k r
    exact far _ (mem_erase.mpr ⟨fun q => (by omega : j ≠ 1) (a.path.line.inj _ r _ (by omega) q),
      mem_erase.mpr ⟨fun q => (by omega : j ≠ 0) (a.path.line.inj _ r _ (by omega) q),
        a.path.line.inside _ r⟩⟩)
  obtain ⟨ne,h⟩ := mem_erase.mp h
  obtain ⟨i,r,j,rfl⟩ := in_parity.mp h
  have i0 : i ≠ 0 := fun z => ne (congrArg f z)
  have le := stop i r tw
  have eq : i = 2 := by omega
  intro k h u
  exact ⟨fun a => le_antisymm (stop _ u a.symm) h,fun b => (b.trans eq.symm).symm ▸ tw.symm⟩

end PathPair
end
end AHC.State.Sample
