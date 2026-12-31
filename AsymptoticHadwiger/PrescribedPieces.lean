import AsymptoticHadwiger.HeavySelection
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

variable {pieces : Finset Names}

/-- A prescription with no extra class conditions at the free end. -/
def Prescribed (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (B P : Names) (v : ℕ)
    (D : Finset Names) (i : ℕ) :=
  PrivateAt L P v i ∧ (∀ W ∈ D, ∀ x ∈ W, ¬L i x) ∧
    ∀ u ∈ B, u ∉ exceptional d q y i

/-- The fixed vertices are B. The end avoids exceptions involving B
and exceptions of the chosen label for every feasible list. -/
structure Preselection (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (B P : Names) (v : ℕ)
    (pieces : Finset Names) (k : ℕ) : Prop where
  avoidFixed : v ∉ exceptions d q y B
  labels : ∃ chooseLabel : Finset Names → ℕ, ∀ D ⊆ pieces, D.card ≤ k →
    (∃ i, Prescribed d q y L B P v D i) →
    Prescribed d q y L B P v D (chooseLabel D) ∧ v ∉ exceptional d q y (chooseLabel D)

theorem Preselection.contact (pre : Preselection d p.q y L B P v pieces k)
    (prof : ProfileRules p d y C L) (vc : v ∈ C) (vp : v ∈ P)
    (m : i ∈ misses d P) (priv : PrivateAt L P v i)
    (miss : ∀ W ∈ D, ∀ x ∈ W, ¬L i x) (sub : D ⊆ pieces)
    (small : D.card ≤ k) (inside : ∀ W ∈ D, W ⊆ C) :
    ∃ j ∈ d.A, d.G.Adj v j ∧ ∀ W ∈ D, ∀ x ∈ W, ¬d.G.Adj x j := by
  have exceptionalV : v ∈ exceptional d p.q y i :=
    by_contra fun e => m.2 v vp (prof.actual v vc i priv.1 e)
  obtain ⟨pick,ok⟩ := pre.labels
  obtain ⟨⟨a,b,_⟩,safe⟩ := ok D sub small
    ⟨i,priv,miss,fun u h e => avoids pre.avoidFixed m.1 ⟨u,h,e⟩ exceptionalV⟩
  have active := prof.active v vc _ a.1
  exact ⟨_,active,prof.actual v vc _ a.1 safe,fun W t x u edge =>
    b W t x u (prof.sees _ (inside W t u) _ active edge)⟩

theorem LightSetup.count (l : LightSetup p d (z^120) δ L C P J' k f n)
    (space : SamplingSpace p U z) (vld : Extremal p F U d) (room : Room p)
    (test : TestBounds p (z^120) z)
    (pre : Preselection d p.q (z^120) L B P (f n) pieces ⌈7/δ^2⌉₊)
    (m : i ∈ misses d P) (priv : PrivateAt L P (f n) i)
    (sub : D ⊆ pieces) (size : (D.card:ℝ) ≤ z^2)
    (inside : ∀ W ∈ D, W ⊆ C) (miss : ∀ W ∈ D, ∀ x ∈ W, ¬L i x)
    (apart : Separated d.G D)
    (reg : ∀ W ∈ D, Region d W (z^945))
    (adj : ∀ W ∈ D, z^945 ≤ (hood d.G W (f n)).card)
    (thick : ∀ W ∈ D, ∀ x ∈ W,
      z^945 ≤ ((W.filter fun u => rounded p d u = rounded p d x).card:ℝ))
    (heavy : ∀ W ∈ D, ∃ x ∈ W, δ*rounded p d (f n)/3 ≤ rounded p d x) :
    D.card < ⌈7/δ^2⌉₊ := by
  by_contra! many
  obtain ⟨Q,u,num⟩ := exists_subset_card_eq many
  have vp := l.first.line.inside n le_rfl
  obtain ⟨j,t,e,no⟩ := pre.contact l.rules (l.sub vp) vp m priv
    (D:=Q) (fun W h => miss W (u h)) (u.trans sub) num.le (fun W h => inside W (u h))
  suffices Q.card < ⌈7/δ^2⌉₊ from (ne_of_lt this) num
  apply test.count_high vld room l.rate l.pos t e no
    (fun W h T a => apart W (u h) T (u a)) (g:=4*z^80)
  apply space.select_high vld (l.first.sample.sub vp) t
    ((Nat.cast_le.mpr (card_le_card u)).trans size)
    (fun W h => reg W (u h)) (fun W h => adj W (u h))
  intro W h
  obtain ⟨x,r,b⟩ := heavy W (u h)
  refine (thick W (u h) x r).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro v a
  obtain ⟨w,eq⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨w,b.trans_eq eq.symm⟩
end
end AHC.State.Sample
