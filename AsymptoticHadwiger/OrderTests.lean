import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.BoundaryRoute

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}

variable {A : Names}

structure OrderTests (p : Params) (d : Data) (y δ z : ℝ) (k : ℕ) : Prop where
  bounds : TestBounds p y z
  extremal : ∃ F U, Extremal p F U d
  room : Room p
  routes : ∀ {L : ℕ → ℕ → Prop} {C P S : Names} {J : Set ℕ}
      {f : ℕ → ℕ} {n x v i h : ℕ},
    LightSetup p d y δ L C P J k f n →
    RouteData p d y L C P S J f n x v i h →
    (∃ a ∈ insert i J, PrivateAt L P (f n) a ∧ ¬AHC.Path.contact L (insert v S) a) ∧
    (∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ¬L a v)

open Filter in
theorem order_tests_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    OrderTests p d ((t:ℝ)^(0.12:ℝ)) δ (scale t) ⌈6/δ⌉₊ := by
  have h : δ ≤ 0.01 := by norm_num at *; linarith
  filter_upwards [rates₀.big,rates₀.room hd h,route_of_rates hd h rates₀] with t big room rt
  intro ht p F U d vld small
  obtain ⟨_,_,_,_,_,sz⟩ := scale_budget hd h ht big small
  have test := test_bounds hd ht big sz
  rw [show scale t^120 = (t:ℝ)^(0.12:ℝ) by rw [scale_pow ht]; norm_num] at test
  refine ⟨test,⟨F,U,vld⟩,room ht,?_⟩
  intro L C P S J f n x v i h l r
  obtain ⟨⟨a,j,m,b⟩,miss,_⟩ := rt ht vld small l r
  exact ⟨⟨a,j,m,by rintro ⟨u,o,e⟩; exact b u o e⟩,miss⟩

open Filter in
theorem order_tests (hd : 0 < δ) (hs : δ ≤ 1/100) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    OrderTests p d ((t:ℝ)^(0.12:ℝ)) δ (scale t) ⌈6/δ⌉₊ :=
  order_tests_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))

/-- A vertex outside the discarded classes and the full family at the
last end. The last field uses the maximal partial profile there. -/
structure RetainedGate (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (P B S A : Names) (f : ℕ → ℕ) (n x v q : ℕ)
    : Prop extends Gateway p d y P B S f n x v where
  right : ¬FullAt d.G L P (f n) (f (n-1)) v
  left : FullAt d.G L P (f 0) (f 1) v → v ∈ A
  shares : L q v → SharesAt L P (f 0) v

namespace Comparison
variable (c : Comparison p d y δ L C P B J k f n x i h)
include c

theorem at_left (t : OrderTests p d y δ z k)
    (a : RetainedGate p d y L P B S A f n x v q)
    (first : SharesAt L P (f 0) v) (last : SharesAt L P (f n) v) : v ∈ A := by
  obtain ⟨F,U,vld⟩ := t.extremal
  have l := c.setup
  have vc := c.sub a.mem
  have m : insert v P ⊆ B := insert_subset a.mem ((subset_insert x P).trans c.fixed)
  have samp := c.sample.mono m
  have g := l.rules.effective_growth t.bounds vld t.room (by linarith only [l.rate,l.pos])
    samp (m.trans c.sub) l.pat l.safe ((card_insert_le _ _).trans l.small)
  rw [l.rate] at g
  obtain ⟨u,r,e⟩ := a.odd
  have ends := l.first.both_ends t.bounds vld t.room
    (fun h => a.fresh (mem_insert_of_mem h)) samp
    (fun j _ => l.rules.actual v vc j) (l.minimum v vc samp) g ⟨u,r,e.symm⟩
  exact a.left ((ends.1 first last).resolve_right a.right)

end Comparison
end
end AHC.State.Sample
