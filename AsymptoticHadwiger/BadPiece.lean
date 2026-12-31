import AsymptoticHadwiger.EndPartition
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

variable {r : ℕ}

/-- Section 11 applied to the actual family constructed in Section 6.
The conclusion supplies the piece, the private label and the initial
vertex needed at the start of Section 8. -/
theorem EndPartition.bad_piece {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (eq : p = paperParams δ hd t ht) (ez : z = scale t)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (test : OrderTests p d (z^120) δ z k)
    (m : EndPartition p d z L C P A Y W H M pieces f n)
    (s : EndSpace p d z δ L C P J k f n)
    (mn : MinimumOrder d p.q (z^120) L C P) (mates : MateSupply p d L C z)
    (supply : InsertionSupply d (f n) Y (z^996))
    (pre : PreparedEnd d p.q (z^120) L C P N (f n) pieces r)
    (miss : i ∈ misses d P) (pr : PrivateAt L P (f n) i)
    (small : (reached d.G L P (f n) pieces (z^945)).card ≤ r)
    (no : ∀ R ∈ reached d.G L P (f n) pieces (z^945), ¬AHC.Path.contact L R i)
    (few : (2:ℝ)^(P.card+3+2*r) ≤ z) :
    ∃ j B x u b h, EndSelection p d z δ L C P B A W J k f n x j h u b ∧
      ∃ R ∈ pieces, ¬AHC.Path.contact L R j ∧
      ∃ q ∈ chosenLabels L P A J (f n) u, ∃ v,
        Entry p d z L P R (f n) x j q v ∧ profileLe L v (f n) ∧
        ∃ y ∈ R, ¬profileLe L y (f n) := by
  obtain ⟨j,B,x,u,b,h,e,avoid,ne⟩ := m.choose s mn mates supply pre miss pr small no
  let K := chosenLabels L P A J (f n) u
  let D := usablePieces p d z L P (f n) x j K pieces
  have sub : D ⊆ reached d.G L P (f n) pieces (z^945) := filter_subset _ _
  have part : D ⊆ pieces := sub.trans (filter_subset _ _)
  have keep (v) (c : v ∈ C) (out : v ∉ M)
      (a : EndCandidate d p.q (z^120) L P (f n) (f (n-1)) v) :=
    (m.keep v c out a).imp_right (fun l => m.attach.sub l)
  have cov := e.covers s m.part keep supply m.losses m.number le_rfl (K:=K) rfl
  have useful (T) (a : T ∈ D) : ∃ l ∈ K, AHC.Path.contact L T l := by
    obtain ⟨l,c,v,g⟩ := (mem_filter.mp a).2
    exact ⟨l,c,v,g.mem,g.hit⟩
  have acc (T) (a : T ∈ D) := m.part.access s.setup.rules (part a) (m.regions T (part a))
    (mem_filter.mp (sub a)).2.1 (m.freq T (part a))
  obtain ⟨E,pairs,count,rows⟩ := m.pairs
  have bound := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ((card_le_card sub).trans small))
      (P.card+3))).trans few
  obtain ⟨T,hT,w,tw,l,hit,bad⟩ := e.new_contact hd ht eq ez space vld cut test s
    m.profiles m.left m.families m.part part acc (K:=K) rfl ne cov useful
    (fun T a => avoid T (sub a)) m.right (pairs.mono subset_union_left) count rows bound m.losses
  obtain ⟨q,kq,v,g⟩ := (mem_filter.mp hT).2
  have out := avoid _ (sub hT)
  exact ⟨j,B,x,u,b,h,e,T,part hT,out,q,kq,v,g,
    g.included s (m.part.sub T (part hT)) e.comp.priv out,w,tw,fun inc => bad (inc l hit)⟩

end
end AHC.State.Sample
