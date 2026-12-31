import AsymptoticHadwiger.AddPartial

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

variable {r : ℕ}

/-- The only new vertices in B are the partial vertex and the largest
choices at the two ends. Some of these choices can coincide. -/
structure EndSelection (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P B A W : Names) (J : Set ℕ) (k : ℕ) (f : ℕ → ℕ)
    (n x i h u b : ℕ) : Prop where
  comp : Comparison p d (z^120) δ L C P B J k f n x i h
  choice : ProfileChoice L P A B f n x h u b
  largest : LargestAt L P W (f n) u
  good : ∀ v ∈ A ∩ B, v ∉ exceptions d p.q (z^120) P
  bound : B.card ≤ P.card + 3

theorem EndSpace.select (s : EndSpace p d z δ L C P J k f n)
    (mn : MinimumOrder d p.q (z^120) L C P)
    (supply : MateSupply p d L C z)
    (a : LeftFamily p d (z^120) L P A f n) (ac : A ⊆ C)
    (many : ManyCopies L A (z^900))
    (w : PartialProfiles d z L C P W f n) (top : LargestAt L P W (f n) r)
    (fml : PartialFamily d z L P W H f n)
    (rep : h ∈ J) (start : PrivateAt L P (f 0) h)
    (priv : PrivateAt L P (f n) i) (safe : ∀ v ∈ P, v ∉ exceptional d p.q (z^120) i)
    (seen : L i r) (alt : ¬completesEnd L P A (f n) r → AHC.Path.contact L H i)
    (loss : (Z.card:ℝ) ≤ z^800) (cover : exceptional d p.q (z^120) i ⊆ Z)
    (avoid : exceptions d p.q (z^120) P ⊆ Z) :
    ∃ B x u b, EndSelection p d z δ L C P B A W J k f n x i h u b := by
  obtain ⟨F,U,space,vld⟩ := s.space
  have path := s.setup.first
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_add_right P.card 3)).trans s.few
  obtain ⟨u,m,eq,no,init⟩ := w.many.pick top.1 space vld path.sample few loss
    w.sub s.setup.rules.sub
  have first := (ExtensionBy.refl path.sample).add init no
  obtain ⟨b,R,e,l,big⟩ := s.largest_left a ac many loss first
  have ur := l (mem_insert_self _ _)
  have high := top.copy m eq
  obtain ⟨x,B,o,rb,xb,xw,xp,xz,ix,useTop,attach⟩ :=
    s.add_partial mn a ac w m fml loss e ur init.out big ((eq i).mp seen)
      (fun h => alt (mt (completes_iff eq).mp h))
  have sub : B ⊆ C := o.extra.trans (union_subset s.setup.sub sdiff_subset)
  have fixed := insert_subset xb o.sub
  have ok (v) (vb : v ∈ B) (t : v ∈ exceptional d p.q (z^120) i) : False :=
    (mem_union.mp (o.extra vb)).elim (fun q => safe v q t)
      (fun q => (mem_sdiff.mp q).2 (cover t))
  have c := s.compare supply sub fixed o.sample xp attach (w.partialEnd _ xw)
    priv ix ok rep start (fun e => xz (avoid e))
  refine ⟨B,x,u,b,c,⟨?_,rb ur,fun h => w.misses u m ⟨_,start,h⟩,?_,useTop⟩,
    high,?_,o.card⟩
  · intro ne
    exact ⟨inter_subset_inter (Subset.refl A) rb (big ne).1,(big ne).2⟩
  · exact fun j r t => (high.2 x xw (show j ∈ endProfile L P (f n) x from ⟨r,t⟩)).2
  intro v r f
  obtain ⟨va,vb⟩ := mem_inter.mp r
  exact (mem_sdiff.mp ((mem_union.mp (o.extra vb)).resolve_left
    (disjoint_right.mp a.outside va))).2 (avoid f)

end
end AHC.State.Sample
