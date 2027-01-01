import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.RouteSecond
import AsymptoticHadwiger.MissEnd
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

variable {X Y' : Names} {h₀ : ℕ}

theorem FirstPath.pattern_budget (path : FirstPath d q y L P f n w (1+δ))
    (hd : 0 < δ) (hs : δ ≤ 0.01) :
    P.card + ⌈(1+(1+δ))/((1+δ)-1)⌉₊ ≤ ⌈6/δ⌉₊ ∧ P.card + 2 ≤ ⌈6/δ⌉₊ := by
  have len := path.small
  rw [show 1+δ-1 = δ by ring] at len ⊢
  have upper := Nat.ceil_lt_add_one (show 0 ≤ (1+(1+δ))/δ by positivity)
  have h : 2*((1+(1+δ))/δ)+2 ≤ 6/δ := by
    field_simp
    linarith
  have k := Nat.le_ceil (6/δ)
  constructor <;> apply Nat.cast_le (α:=ℝ) |>.mp <;> push_cast <;> linarith

open Filter

/-- Lemma 16. The weights need not be normalised at the last vertex.
The hypotheses in LightSetup record the profile and minimum path
properties of the domain from Sections 4 and 6. -/
theorem route_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W : Names} {J : Set ℕ} {f : ℕ → ℕ} {n x v i j : ℕ},
    LightSetup p d y δ L C P J ⌈6/δ⌉₊ f n →
    RouteData p d y L C P W J f n x v i j →
    (∃ a ∈ insert i J, PrivateAt L P (f n) a ∧ ∀ u ∈ insert v W, ¬L a u) ∧
    (∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ¬L a v) ∧
    (∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ∀ u ∈ W, ¬L a u) := by
  filter_upwards [rates₀.big,rates₀.room hd hs] with t big room
  intro ht p y F U d vld small L C P W J f n x v i j l s
  obtain ⟨_,_,_,_,_,sz⟩ := scale_budget hd hs ht big small
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have rm : Room p := room ht
  have lab := l.rules.active _ (l.sub (l.first.line.inside n le_rfl)) i s.priv.1
  have g := l.rules.extra test vld rm (show 2 < p.L from lt_add_of_pos_right _ hd)
    s.sample s.sub l.pat l.safe lab s.safe
  have sub := union_subset_union (subset_insert x P) (show insert v W ⊆ insert v W from Subset.rfl)
  have vc := s.sub (mem_union_right _ (mem_insert_self v W))
  have m : insert v P ⊆ P ∪ insert v W :=
    insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
  have mn := l.minimum v vc (s.sample.mono (m.trans sub))
  obtain ⟨size,base⟩ := l.first.pattern_budget hd hs
  have path := l.first
  rw [← l.rate] at path size
  obtain ⟨u,h,e⟩ := s.vw
  have one := path.route_first l.rules l.pat l.sub (subset_union_right.trans s.sub)
    size l.small test vld rm (s.sample.mono sub) (g.restrict sub) mn s.priv s.miss s.av
    (s.con.add h e) (s.dis.mono_left (subset_insert _ _))
    (fun _ a b => s.off _ (mem_insert_of_mem (mem_erase.mpr ⟨b,a⟩)))
    (fun _ a => s.good _ (mem_insert_of_mem a))
  have two := s.route_second path test vld rm l.rules l.pat l.small mn g one
  exact ⟨one,two,path.route_third l.pat base s.smaller g s.out s.attach s.inc s.con
    s.vw s.av s.dis s.off s.rep s.start s.seen s.avoid one two⟩

theorem route (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W : Names} {J : Set ℕ} {f : ℕ → ℕ} {n x v i j : ℕ},
    LightSetup p d y δ L C P J ⌈6/δ⌉₊ f n →
    RouteData p d y L C P W J f n x v i j →
    (∃ a ∈ insert i J, PrivateAt L P (f n) a ∧ ∀ u ∈ insert v W, ¬L a u) ∧
    (∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ¬L a v) ∧
    (∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ∀ u ∈ W, ¬L a u) :=
  route_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
