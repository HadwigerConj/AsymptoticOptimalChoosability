import AsymptoticHadwiger.ContactPrefix
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}

/-- In Section 8, x is the partial vertex, W is the connected prefix,
u is the first vertex beyond it, and l is a representative seen there
but missed by the last end. -/
structure ContactData (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P W : Names) (J : Set ℕ) (k : ℕ) (f : ℕ → ℕ) (n x i h q u l : ℕ) : Prop where
  comp : Comparison p d (z^120) δ L C P (insert x P ∪ insert u W) J k f n x i h
  con : Joined d.G W
  dis : Disjoint (insert u W) (insert x P)
  out : u ∉ W
  reach : reaches d.G u W
  edge : reaches d.G (f n) W
  prefixLe : ∀ t ∈ W, profileLe L t (f n)
  odd : ∀ t ∈ parity f n 1, ∀ a ∈ insert u W, ¬d.G.Adj t a
  miss : ¬AHC.Path.contact L (insert u W) i
  good : ∀ t ∈ insert u W, t ∉ exceptions d p.q (z^120) P
  rep : q ∈ J
  priv : PrivateAt L P (f n) q
  sees : AHC.Path.contact L W q
  absent : ¬L q x
  newRep : l ∈ J
  newHit : L l u
  newMiss : ¬L l (f n)

theorem BeyondEnd.contact (a : BeyondEnd p d z δ L C P A W J k f n pieces)
    (s : EndSpace p d z δ L C P J k f n)
    (m : EndPartition p d z L C P A Y W H M pieces f n) :
    ∃ T x i h q u l, ContactData p d z δ L C P T J k f n x i h q u l := by
  obtain ⟨i,B,x,j,b,h,e,R,r,no,q,ch,v,start,inc,bad⟩ := a
  have c := e.comp
  have rc := m.part.sub R r
  obtain ⟨T,u,sub,con,t,le,out,reach,fresh,dis,samp,clean⟩ :=
    start.prefix s c.priv rc (m.regions R r) (m.freq R r) inc bad
  have bc := s.setup.sub (s.setup.first.line.inside n le_rfl)
  have uc := rc (sub (mem_insert_self _ _))
  unfold profileLe at fresh
  push Not at fresh
  obtain ⟨i',hit,miss⟩ := fresh
  have size : ({u,f n} : Names).card ≤ k :=
    card_le_two.trans ((Nat.le_add_left _ _).trans s.size)
  obtain ⟨l,a⟩ := s.setup.pat.copy _ (insert_subset uc (singleton_subset_iff.mpr bc)) size
    i' (s.setup.rules.active _ uc _ hit)
  have comp : Comparison p d (z^120) δ L C P (insert x P ∪ insert u T) J k f n x i h := by
    refine ⟨c.setup,c.capacity,union_subset (c.fixed.trans c.sub) (sub.trans rc),
      subset_union_left,samp,c.out,c.attach,c.bx,c.inc,c.partialEnd,c.priv,c.sees,
      ?_,c.rep,c.start,c.good⟩
    intro y h z
    exact (mem_union.mp h).elim (fun g => c.safe _ (c.fixed g) z)
      (fun g => clean _ g (mem_union_left _ z))
  refine ⟨T,x,i,h,q,u,l.val,comp,con,dis,out,reach,⟨v,t,start.edge⟩,le,?_,?_,?_,
    ch.1,ch.2.1,⟨v,t,start.hit⟩,e.choice.absent ch,l.property,
    (a u (by simp)).mpr hit,fun b => miss ((a _ (by simp)).mp b)⟩
  · exact fun y t v h edge => m.part.off R r v (sub h) (.inr ⟨y,t,edge⟩)
  · rintro ⟨w,k,f⟩
    exact no ⟨w,sub k,f⟩
  exact fun y t b => clean _ t (mem_union_right _ b)

end
end AHC.State.Sample
