import AsymptoticHadwiger.SubstituteInfo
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

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}


theorem support_full (h : FullAfter d T x ∨ FullAfter d T v) :
    Supports p d y (insert x (insert v T)) I ∅ := by
  refine Or.inl ⟨rfl,fun i m => ?_⟩
  rcases h with a|a
  · obtain ⟨t,b,e⟩ := a i m
    exact ⟨t,insert_subset_insert x (subset_insert v T) b,e⟩
  obtain ⟨t,b,e⟩ := a i m
  exact ⟨t,mem_insert_of_mem b,e⟩

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

theorem fixed_miss : ∀ k ∈ I₂, ¬d.G.Adj k i := by
  intro k h e
  have b := s.inside (mem_erase.mp (mem_erase.mp (s.odd h)).2).2
  have t := s.setup.rules.sees _ b _ (s.setup.pat.active s.chosen) e
  rcases mem_union.mp (s.odd2 h) with m|m
  · have a := mem_erase.mp (s.path.odd_inside.1 m)
    exact a.1 (s.priv.2 _ a.2 t)
  exact s.miss k m t

theorem odd_support
    (mx : Additional p d y C S x) (mv : Additional p d y C S v)
    (nx : ¬L i x) (nv : ¬L i v) :
    Supports p d y (insert x (insert v ((S.erase u).erase j))) (insert x (insert v I₂)) {i} := by
  have lab := s.setup.pat.active s.chosen
  have b := s.path.line.inside n le_rfl
  have safe := s.setup.safe i s.chosen
  have edge := s.setup.rules.actual _ (s.setup.sub b) _ s.priv.1 (safe _ (s.setup.sub b))
  have m : f n ∈ (S.erase u).erase j := mem_erase.mpr ⟨(mem_erase.mp (s.pj b)).1,s.pu b⟩
  refine Or.inr ⟨i,lab,rfl,⟨_,mem_insert_of_mem (mem_insert_of_mem m),edge⟩,?_,?_⟩
  · intro k t e
    rcases mem_insert.mp t with rfl|h
    · exact nx (s.setup.rules.sees _ mx.inside _ lab e)
    rcases mem_insert.mp h with rfl|h
    · exact nv (s.setup.rules.sees _ mv.inside _ lab e)
    exact s.fixed_miss _ h e
  have sub := s.odd.trans ((erase_subset _ _).trans ((erase_subset _ _).trans s.inside))
  exact fun _ t => safe _ (insert_subset mx.inside (insert_subset mv.inside sub) t)

theorem adjacent (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (mx : Substitute p d y L C S (f 0) x) (mv : Substitute p d y L C S (f 0) v) (ne : x ≠ v)
    (hx : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u x m₀ g)
    (hv : SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g)
    (budget : PairBudget p d y S x v {I₀.erase (f 0),I₁.erase (f 0),insert i I₂}) :
    d.G.Adj x v := by
  have pair : NeighbourPair d S (f 0) x v :=
    ⟨s.setup.rules.sub mx.1.inside,s.setup.rules.sub mv.1.inside,mx.1.out,mv.1.out,ne,mx.2.1,mv.2.1⟩
  have ad := s.path.line.inside 0 (Nat.zero_le _)
  have sub := (erase_subset (f 0) I₀).trans s.first
  have ind := s.ind0.mono (show ↑(I₀.erase (f 0)) ⊆ (↑I₀ : Set ℕ) from erase_subset _ _)
  have off := fun k m => And.intro (hx.first k m) (hv.first k m)
  refine pair.adjacent test vld room s.sampled.sub budget s.gains s.maximum hx.heavy hv.heavy
    s.js s.at0 s.at1 ⟨Subset.rfl,s.conn,s.ps ad,sub.trans (erase_subset _ _),ind,off,
      support_full (.inl hx.full)⟩ ?_ ?_ ?_ s.bothGain
  · intro e
    exact ⟨erase_subset _ _,s.del,s.pj ad,sub,ind,off,support_full (e.imp hx.del hv.del)⟩
  · intro nx nv
    exact ⟨erase_subset _ _,s.drop,s.pu ad,(erase_subset _ _).trans s.second,
      s.ind1.mono (show ↑(I₁.erase (f 0)) ⊆ (↑I₁ : Set ℕ) from erase_subset _ _),
      fun k m => ⟨hx.second nx k m,hv.second nv k m⟩,support_full (.inl hx.drop)⟩
  intro xm vm xa va
  obtain ⟨ox,nx⟩ := hx.last xm xa
  obtain ⟨ov,nv⟩ := hv.last vm va
  exact ⟨(erase_subset _ _).trans (erase_subset _ _),s.both,
    mem_erase.mpr ⟨(mem_erase.mp (s.pj ad)).1,s.pu ad⟩,s.odd,s.ind2,
    fun k m => ⟨ox k m,ov k m⟩,s.odd_support mx.1 mv.1 nx nv⟩
end Designations
end
end AHC.State.Sample
