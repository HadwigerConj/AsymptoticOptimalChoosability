import AsymptoticHadwiger.ErrorRounding
import AsymptoticHadwiger.ErrorCells
import AsymptoticHadwiger.ErrorParts
import AsymptoticHadwiger.ErrorAssignment

/-! Combining the two applications of Lemma 28 with assignment and rounding. -/
namespace AHC.Quantitative
open Real Finset Schedule Cells Local Levels
noncomputable section
open scoped Classical
variable {x : ℝ} {t : ℕ} {u : Schedule}

def LevelInput (u : Schedule) (t : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HadAtMost G t →
    ∃ l, Levelled (u.scales (timing u).width) G l t

def CellInput (x : ℝ) (u : Schedule) (t : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {l : V → ℕ} {D d : ℕ}, HadAtMost G t → Levelled (u.scales D) G l t →
    (d:ℝ) ≤ (cellRadius u+1)*log t → u.Supply G l t d (coeff x)

theorem Parameters.finite_bound (p : Parameters x u) (hx : (10:ℝ)^30 ≤ x)
    (ht : tower 6 (x^1000) ≤ (t:ℝ)) (lev : LevelInput u t) (tests : CellInput x u t) :
    FiniteBound x t := by
  let A := timing u
  have s := p.scales hx
  have B := budget hx ht
  have cl := p.clock hx
  have sk := (cell_radius s).add (s.num 1)
  have b := A.exponent_pos
  have large := B.log_one
  have big := B.two
  obtain ⟨C,c,part⟩ := colour_parts_size s B cl ((sk.add (s.num 2)).mono (by decide))
  have sz := c.mul ((s.num 1).add cl.degree)
  obtain ⟨lo,high⟩ := coeff_range (show 1200 ≤ x by linarith)
  have low : 1 ≤ coeff x := by linarith
  refine p.colour hx ht cl.slack (sz.mono (by decide)) ?_
  intro V W _ _ G minor lists cards
  obtain ⟨d,dp,small,regions⟩ := windows s B
  obtain ⟨l,valid⟩ := lev G minor
  obtain ⟨T⟩ := u.table (regions minor valid) (tests minor valid small)
  let F := nearby G l A.width
  have bound : Bounded F univ ((t:ℝ)^A.exponent) := u.nearby_degree valid
  have tp : 1 ≤ t := B.pos
  obtain ⟨z,ok⟩ := assign_windows s B cl (sk.mono (by decide)) p.spaced G F l valid bound small (T.checks tp) (T.nearby_checks tp dp A.wide)
  have pad : ((d+2:ℕ):ℝ) ≤ (cellRadius u+1+2)*log t := by
    push_cast
    linarith only [large,small]
  obtain ⟨r,diam,law⟩ := part _ pad
  obtain ⟨a,c⟩ := u.list_bounds low high t
  have weak : HadAtMost F t := weaker (fun _ _ e => e.1) minor
  obtain ⟨P,good⟩ := law F weak bound _ a (by omega) lists cards
  exact ⟨⟨cards,tp,l,valid,d,dp,T,z,ok,r,P,good,
    fun j v => parts_size b (by exact_mod_cast big) diam bound (P j) v⟩⟩

end
end AHC.Quantitative
