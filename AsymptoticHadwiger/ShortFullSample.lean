import AsymptoticHadwiger.SingleFull
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



/-- A connected sample meeting each representative contains a small
connected sample meeting every active label. -/
theorem Patterns.shorten (pat : Patterns d L C J ⌈6/δ⌉₊) (hd : 0 < δ) (hs : δ ≤ 1/100)
    (sub : S ⊆ C) (s : Sampled d p.q y S) (conn : Joined d.G S)
    (gr : Growth d.G S (rounded p d) (restricted L J) (1+δ))
    (full : Path.Meets (restricted L J) Set.univ S) :
    ∃ T ⊆ C, Sampled d p.q y T ∧ Joined d.G T ∧ Path.Meets L ↑d.A T ∧ T.card ≤ ⌈6/δ⌉₊ := by
  let A := S.powerset.filter fun T => Joined d.G T ∧ Path.Meets (restricted L J) Set.univ T
  have test (T) : T ∈ A ↔ T ⊆ S ∧ Joined d.G T ∧ Path.Meets (restricted L J) Set.univ T := by
    simp [A]
  obtain ⟨T,m,lo⟩ := exists_min_image A Finset.card ⟨S,(test S).mpr ⟨Subset.rfl,conn,full⟩⟩
  obtain ⟨ts,j,h⟩ := (test T).mp m
  obtain ⟨x⟩ := (joined_iff.mp j).nonempty
  have b := ((gr.restrict ts).short_path j h (fun V u v w =>
    (card_lt_card u).not_ge (lo V ((test V).mpr ⟨u.1.trans ts,v,w⟩))) x.property).1
  rw [show (1:ℝ)+δ-1 = δ by ring] at b
  have small : T.card ≤ ⌈6/δ⌉₊ := Nat.cast_le.mp (b.le.trans
    ((div_le_div_of_nonneg_right (by linarith only [hs] : 1+(1+δ) ≤ 6) hd.le).trans
      (Nat.le_ceil _)))
  refine ⟨T,ts.trans sub,s.mono ts,j,?_,small⟩
  intro i a
  obtain ⟨k,r⟩ := pat.copy T (ts.trans sub) small i a
  obtain ⟨v,vt,l⟩ := h k (Set.mem_univ _)
  exact ⟨v,vt,(r _ vt).mp l⟩

theorem Domains.first {κ : ℕ → Names} {D : Names} (h : Domains p d z δ L C D B κ)
    (space : SamplingSpace p U z) (ext : Extremal p F U d) (test : TestBounds p (z^120) z)
    (room : Room p) (rate : p.L - 1 = 1 + δ) (hd : 0 < δ)
    (pc : P ⊆ C) (s : Sampled d p.q (z^120) P) (conn : Joined d.G P)
    (full : Path.Meets L ↑d.A P) (small : P.card ≤ ⌈6/δ⌉₊)
    (mn : MinimumOrder d p.q (z^120) L D P) :
    ∃ f n, FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ) := by
  have sub := pc.trans h.sub
  have gr := h.rules.effective_growth test ext room (by linarith only [rate,hd])
    s sub h.pat h.safe small
  rw [rate] at gr
  have ne := h.rules.not_single space ext test room (h.ix.mates h.large
    (by linarith only [space.large])) sub s full
  obtain ⟨f,n,l,e,b,_,left,right⟩ := (gr.minimal_path Subset.rfl conn full
    (fun V u v w => (card_lt_card u).not_ge (mn V (u.1.trans sub) (s.mono u.1) v w))).resolve_left ne
  exact ⟨f,n,l,e,b,left,right,gr,s,full,fun i _ x m => h.rules.actual _ (sub m) i⟩

end
end AHC.State.Sample
