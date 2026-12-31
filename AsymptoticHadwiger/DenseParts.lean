import AsymptoticHadwiger.SplitParts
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
open scoped Classical


theorem Parts.dense (r : Parts G (W \ Z) D) (src : Dense G W h)
    (loss : (Z.card:ℝ) ≤ h/2) (m : C ∈ D) : Dense G C (h/2) := by
  intro i mi
  have u := r.closed C m
  have c : hood G W i ⊆ hood G C i ∪ Z := by
    intro x hx
    obtain ⟨w,e⟩ := mem_filter.mp hx
    apply mem_union.mpr
    by_cases z : x ∈ Z
    · exact Or.inr z
    exact Or.inl (mem_filter.mpr ⟨u.2 i mi x (mem_sdiff.mpr ⟨w,z⟩) e,e⟩)
  have t : ((hood G W i).card:ℝ) ≤ (hood G C i).card + (Z.card:ℝ) := by
    exact_mod_cast (card_le_card c).trans (card_union_le _ _)
  linarith only [loss,t,src i ((mem_sdiff.mp (u.1 mi)).1)]

theorem Dense.size (r : Dense G C h) (ne : C.Nonempty) : h ≤ C.card := by
  obtain ⟨i,m⟩ := ne
  exact (r i m).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

theorem Parts.single (m : W.Nonempty) (G : SimpleGraph ℕ) : Parts G W {W} := by
  refine ⟨by simpa,?_,?_,fun x mx => ⟨W,mem_singleton_self _,mx⟩⟩
  · intro C c
    obtain rfl := mem_singleton.mp c
    exact ⟨Subset.rfl,fun _ _ _ e _ => e⟩
  simp

theorem thin_bound (v : Extremal p F U d) (test : TestBounds p y z)
    (f : Availability d p.q y a b k) (na : 0 ≤ a) (nb : 0 ≤ b) (nh : 0 < h)
    (cap : ⌊1/p.β⌋₊ + 1 ≤ k) (sub : W ⊆ d.O) (thin : Thin d.G W h) :
    (W.card:ℝ) < ((⌊1/p.β⌋₊:ℝ) + 1) * (b+h) := by
  by_contra! size
  obtain ⟨S,r,ind,sz⟩ := f.pick_thin (n:=⌊1/p.β⌋₊ + 1) nb nh sub thin (empty_ready _ _ _ na)
    (by simp [SimpleGraph.IsIndepSet]) (by simp) (by simpa only [card_empty,zero_add] using cap) (by push_cast; exact size)
  have high := test.card v r.toSampled ind
  simp only [card_empty,zero_add] at sz
  have le : ((⌊1/p.β⌋₊:ℝ)+1) ≤ S.card := by exact_mod_cast sz
  exact (Nat.lt_floor_add_one _).not_ge (le.trans high)
end
end AHC.State.Sample
