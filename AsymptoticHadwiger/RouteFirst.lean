import AsymptoticHadwiger.ReturnFull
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


/-- The exceptional label i' and the representatives can all be tested
on the sampled configuration P ∪ (W+v). -/
theorem FirstPath.route_first (path : FirstPath d p.q y L P f n (rounded p d) r)
    (prof : ProfileRules p d y C L) (pat : Patterns d L C J' k)
    (pc : P ⊆ C) (sc : insert v W ⊆ C)
    (size : P.card + ⌈(1+r)/(r-1)⌉₊ ≤ k) (base : P.card + 1 ≤ k)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sample : Sampled d p.q y (P ∪ insert v W))
    (g : Growth d.G (P ∪ insert v W) (rounded p d) (restricted L (insert i J')) r)
    (mn : MinimumFor d.G L (↑d.A) P v)
    (priv : PrivateAt L P (f n) i) (miss : ∀ u ∈ W, ¬L i u)
    (az : d.G.Adj (f 0) v) (con : Joined d.G (insert v W))
    (dis : Disjoint P (insert v W))
    (off : ∀ u ∈ P, u ≠ f n → ∀ x ∈ W, ¬d.G.Adj u x)
    (safe : ∀ u ∈ insert v W, u ∉ exceptions d p.q y P) :
    ∃ a ∈ insert i J', PrivateAt L P (f n) a ∧ ∀ u ∈ insert v W, ¬L a u := by
  let J : Set ℕ := insert i J'
  let special : J := ⟨i,Set.mem_insert i J'⟩
  have ad := path.line.inside 0 (Nat.zero_le _)
  obtain ⟨ends,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have bi : PrivateAt (restricted L J) P (f n) special := priv
  have init : i ∈ J := special.property
  by_contra! all
  have meets : AHC.Path.Meets (restricted L J) (privateFamily L P (f n) J) (insert v W) :=
    fun j m => all _ j.property m
  have vv := mem_insert_self v W
  obtain ⟨u,b,h⟩ := all i init priv
  have e : L i v := ((mem_insert.mp b).resolve_right (fun t => miss u t h)) ▸ h
  have only : PrivateAt (restricted L J) (insert v W) v special :=
    ⟨e,fun _ m p => (mem_insert.mp m).resolve_right (fun t => miss _ t p)⟩
  have inc (a) (l : L a (f 0)) : L a v := by
    have s : insert v P ⊆ C := insert_subset (sc vv) pc
    obtain ⟨j,c⟩ := pat.copy _ s ((card_insert_le _ _).trans base) a
      (prof.active _ (pc ad) _ l)
    let j₀ : J := ⟨j.val,Set.mem_insert_of_mem _ j.property⟩
    have ja : restricted L J j₀ (f 0) := (c _ (mem_insert_of_mem ad)).mpr l
    apply (c v (mem_insert_self _ _)).mp
    by_contra no
    exact g.different_profiles (mem_union_left _ ad) (mem_union_right _ vv)
      ja no only.1 (fun l => ends.diff (bi.2 _ ad l)) az
  have small := path.no_even_contact mn inc
  obtain ⟨T,t,m,j,meet,bound,form⟩ :=
    (g.restrict (show insert v W ⊆ P ∪ insert v W from subset_union_right)).return_path
      con meets (show special ∈ privateFamily L P (f n) J from bi) only
  have card : P.card + T.card ≤ k := (Nat.add_le_add_left
    (Nat.cast_le.mp (bound.le.trans (Nat.le_ceil _))) _).trans size
  have full := path.return_full prof pat pc (t.trans sc) card meet m inc (fun _ h => safe _ (t h))
  have pair := parity_sides path.line path.eq
  have par : n%2 = 0 := even_length (path.line.number path.growth path.len path.left path.right).toHyp
  have be : f n ∈ (parity f n 0).erase (f 0) :=
    mem_erase.mpr ⟨ends.diff.symm,in_parity.mpr ⟨n,le_rfl,par,rfl⟩⟩
  have cover : (parity f n 0).erase (f 0) ∪ parity f n 1 = P.erase (f 0) := by
    ext x
    have notOdd := path.odd_inside.2
    have eq : x ∈ parity f n 0 ∨ x ∈ parity f n 1 ↔ x ∈ P := by
      rw [← mem_union,pair.cover]
    simp only [mem_union,mem_erase,← eq]
    grind
  obtain ⟨a,l,unique⟩ := pat.private_copy pc ad (by omega) path.left
  have ma : Marked (restricted L J) P (f 0) := ⟨⟨a.val,Set.mem_insert_of_mem _ a.property⟩,l,unique⟩
  have sub : P ∪ T ⊆ P ∪ insert v W := union_subset_union Subset.rfl t
  have jt := pair.joined.union_edge j ad m az
  exact (g.restrict sub).return_conflict pair.joined (ends.left.delete pair.joined) ad ma
    cover (pair.disjoint.mono_left (erase_subset _ _))
    (pair.even.mono (show ↑((parity f n 0).erase (f 0)) ⊆ (↑(parity f n 0) : Set ℕ) from
      erase_subset _ _)) pair.odd (dis.mono_right t) m az be bi
    ⟨e,fun u h => only.2 u (t h)⟩ small
    (fun u h ne x b nz => off u h ne x ((mem_insert.mp (t b)).resolve_left nz))
    (fun _ => test.full vld room (sample.mono sub) jt full) form
end
end AHC.State.Sample
