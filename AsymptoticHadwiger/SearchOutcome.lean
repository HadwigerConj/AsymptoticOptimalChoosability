import AsymptoticHadwiger.SearchAction
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}

namespace Run
variable {z : Run p} {i : Roots p.S p.t} {reward : ℝ}


theorem policy (h : p.Sound) :
    ∃ q : Search (Run p) (Roots p.S p.t), q.valid = Live ∧ q.gain = gain ∧
      ∀ F z, Live F z → Rule (p:=p) F (q.target F z) (q.reward F z) := by
  have act (F : Finset (Roots p.S p.t)) (z : Run p) :
      ∃ b pay after, Live F z → Action F z b pay after := by
    by_cases m : Live F z
    · obtain ⟨b,pay,after,e⟩ := m.action h
      exact ⟨b,pay,after,fun _ => e⟩
    exact ⟨0,fun _ => 0,fun _ => z,fun e => (m e).elim⟩
  choose b pay after ok using act
  let q : Search (Run p) (Roots p.S p.t) := {
    valid := Live
    next := after
    reward := pay
    target := b
    gain := gain
    step := by
      intro F y v i m
      have g := ((ok F y v).2.2 i m).2.2
      have same : (fun x y : Roots p.S p.t => Classical.propDecidable (x = y)) =
          (inferInstance : DecidableEq (Roots p.S p.t)) := Subsingleton.elim _ _
      rw [same]
      exact g
    range := fun F y v => ⟨(ok F y v).1,fun i m =>
      ⟨((ok F y v).2.2 i m).1,((ok F y v).2.2 i m).2.1⟩⟩ }
  exact ⟨q,rfl,rfl,fun F y v => (ok F y v).2.1⟩

def Outcome (p : Plan) :=
  ∃ z : Run p, Live ∅ z ∧
    p.L*(∑ j, (z.level j-1)) - 10*p.ξ*p.t ≤ mass p z.stage.A z.groups

def Sparse {V : Type} (G : SimpleGraph V) (Y : Finset V) (t : ℕ) (r : ℝ) :=
  ∀ u ∈ Y, ((Y.filter fun v => v ≠ u ∧ ¬G.Adj u v).card:ℝ) ≤ (t:ℝ)^(1-r/5)

theorem outcome {η r ξ L : ℝ} (he : η < 1) (hr : 0 < r)
    (hd : 0 < ξ) (hs : ξ ≤ 1) (hL : 2 ≤ L) (hu : L ≤ 11/5) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ (p : Plan) (Y : Names),
    p.t = t → p.L = L → p.ξ = ξ → p.r = r → p.Sound →
    (p.X.card:ℝ) ≤ (t:ℝ)^(1+η) → p.S ⊆ Y →
    Sparse p.G Y t r →
    Outcome p := by
  filter_upwards [search_order he hr hd hs hL hu] with t order
  intro p Y et eL ed er h size sub deg
  subst t L ξ r
  obtain ⟨q,valid,score,step⟩ := policy h
  obtain ⟨init,zero⟩ := initial h
  have first : q.valid univ (start p) := by rwa [valid]
  obtain ⟨z,final,inc⟩ := order h.loc size h.rootSize sub deg q first
    (fun F y v _ => step F y (by rwa [← valid]))
  rw [valid] at final
  rw [score,zero,gain] at inc
  exact ⟨z,final,by linarith only [inc]⟩
end Run
end
end AHC.Earlier
