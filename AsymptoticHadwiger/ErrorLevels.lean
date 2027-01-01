import AsymptoticHadwiger.ErrorRecords
import AsymptoticHadwiger.ErrorPromotion
import AsymptoticHadwiger.ErrorPreparation

/-! Lemmas 25 and 26 at the precision used in (17.5). -/
namespace AHC.Quantitative
open Real Levels Finset
noncomputable section
open scoped Classical
variable {H : ℝ} {t : ℕ} {u : Schedule} (s : Scales H u) (B : Budget H t)
include s B

theorem record_bound_at {γ : ℝ} (sg : Size H γ 2) (high : γ < 1) :
    RecordBound u.K₀ t γ (u.ξ^3) := by
  have ht := B.pos
  have hl := B.log_one
  intro V _ _ G L U S minor stored
  obtain ⟨F,T,N,pack,cov,sub,⟨p⟩⟩ := stored
  obtain ⟨q,stable⟩ := p.stabilise
  have off : Disjoint (active F T U) U := disjoint_left.mpr fun _ m => pack.outside m
  have model := q.realise (pack.family U) off
    (fun _ m _ e => pack.connects m (sub _ m e))
  have stars := q.stars.count model minor ht hl
  obtain ⟨rank,inj,out⟩ := model.order minor ht
  have reserves := q.history.bound rank inj
    (fun v m => (Nat.cast_le.mpr (out v m)).trans (limit_estimate ht hl)) stable
    (fun a => count s B s.rank u.rank (s.xi.pow 3) sg high a)
  have num := pack.discarded U
  rw [← q.split,card_union_of_disjoint q.sep] at num
  have le := Nat.cast_le (α:=ℝ) |>.mpr num
  push_cast at le
  apply (pack.count cov).trans
  have total : (F.card:ℝ) ≤ (336*(t:ℝ)^γ*log t+(t:ℝ)^γ+1)*U.card := by
    linarith only [stars,reserves,le]
  unfold recordRate
  rw [mul_right_comm _ _ (U.card:ℝ)]
  exact mul_le_mul_of_nonneg_right total (by positivity)

theorem ready_at (D : ℕ) : (u.scales D).Ready t (allowance (Fin u.L)) := by
  have e := allowance_size s
  have a := B.power (B.upper (s.num 2)) (B.lower s.b)
  refine ⟨B.pos,B.log_one,a,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact record_bound_at s B ((s.ratio i).div (s.num 5)) ((u.scales D).high i)
  · intro i
    exact degree s B e (promotion_gap s B i)
  · change degreeCost ((t:ℝ)^u.b) (2*D+1) t ((t:ℝ)^(3+u.b*((2*D+1:ℕ):ℝ))) ≤ _
    rw [show (3:ℝ)+u.b*((2*D+1:ℕ):ℝ) = 1+(2+u.b*((2*D+1:ℕ):ℝ)) by ring]
    exact degree s B e (by linarith only [B.lower (s.num 1)])
  · have z := large s B (b:=u.b) (w:=1) (γ:=0) e
      (by push_cast; linarith only [B.lower s.b])
    rw [rpow_zero] at z
    exact z
  · intro i
    exact large s B (b:=u.b) (w:=u.H i-1) (γ:=u.r i/5) e
      (by linarith only [B.lower ((s.ratio i).div (s.num 2)),u.separation i,u.r_pos i])
  · intro i
    exact record s B (b:=u.b) (w:=u.H i-1) (γ:=u.r i/5) e
      ((s.ratio i).div (s.num 5)).pos
      (by linarith only [B.lower ((s.ratio i).div (s.num 2)),u.separation i,u.r_pos i])

theorem level_input : LevelInput u t := by
  intro V _ G minor
  exact (ready_at s B (timing u).width).levelled minor

end
end AHC.Quantitative
