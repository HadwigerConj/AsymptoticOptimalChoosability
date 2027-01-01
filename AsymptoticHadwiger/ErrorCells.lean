import AsymptoticHadwiger.ErrorLocalBudget
import AsymptoticHadwiger.WindowPartitions

/-! Prepared cells at finite precision. The radius bound is uniform in i. -/
namespace AHC.Quantitative
open Real Schedule Finset Cells Local Levels
noncomputable section
open scoped Classical
variable {H : ℝ} {u : Schedule} {t : ℕ}
def cellRadius (u : Schedule) := 5100/(u.ε/8)

variable (s : Scales H u) (B : Budget H t) (i : Fin u.L)
include s

theorem cell_radius : Size H (cellRadius u) 4 :=
  (s.num 5100).div (s.epsilon.div (s.num 8))

include B

theorem cell_scale :
    Scale t ((t:ℝ)^(u.α i)) ∧ 3*(cellRadius u*log t)*log t < (t:ℝ)^(u.α i)/64 := by
  have sk := cell_radius s
  have K := (s.num 1024).add ((s.num 256).mul sk)
  have low := B.polylog K.recip.pos (B.upper K.recip.recip)
    (B.upper (s.num 2)) (B.lower (s.alpha i))
  have p := sk.pos
  have ht := B.pos
  have l := B.log_one
  rw [rpow_two,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at low
  have hi : ((t:ℝ)^(u.α i))^13 ≤ t := by
    rw [← rpow_mul_natCast (by positivity)]
    exact (rpow_le_rpow_of_exponent_le B.time.le
      (show u.α i*((13:ℕ):ℝ) ≤ (1:ℝ) by push_cast; linarith only [u.exponent_small i])).trans
        (rpow_one _).le
  have b : log t ≤ log t ^ 2 := by nlinarith only [l]
  have f : 0 < cellRadius u*(log t)^2 := mul_pos p (pow_pos B.log_pos _)
  refine ⟨⟨ht,l,?_,hi⟩,?_⟩ <;> linarith only [b,low,f,l]

theorem cell_price :
    ((t:ℝ)^(u.c i))^u.J*(t/(t:ℝ)^(u.α i)) + (t:ℝ)^(1+u.β i)/(t:ℝ)^(u.c i) ≤
      u.ε/16*(t:ℝ)^(1-u.c i/4) := by
  have g := B.lower ((s.c i).div (s.num 2))
  have b := s.epsilon.div (s.num 32)
  have a := B.compare b.pos (B.upper b.recip)
    (show 1/log (log t) ≤ 1-u.c i/4-(u.c i*u.J + (1-u.α i)) by
      linarith only [g,u.c_width i,u.c_small i,u.exponent_pos i])
  have z := B.compare b.pos (B.upper b.recip)
    (show 1/log (log t) ≤ 1-u.c i/4-(1+u.β i-u.c i) by
      unfold Schedule.β; linarith only [g,u.c_pos i])
  have ht := zero_lt_one.trans B.time
  rw [rpow_add ht,rpow_sub ht,rpow_one,rpow_mul_natCast ht.le] at a
  rw [rpow_sub ht] at z
  linarith only [a,z]

theorem regions : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      HadAtMost G t → Bounded G univ ((t:ℝ)^(1+u.β i)) →
      ∀ (X : Finset V) (r : ℕ), (r:ℝ) ≤ cellRadius u*log t → Short G r X →
      pointMass (1-u.ε/8) X ∈
        attainable (Eligible G X ((t:ℝ)^(1+u.η i)) ((t:ℝ)^(1-u.c i/4))) 1 := by
  have h := cell_scale s B i
  have c := cell_price s B i
  have l := B.two
  intro V _ _ G minor d X r diam sh
  have tp : 1 < (t:ℝ) := by exact_mod_cast l
  have t0 := zero_lt_one.trans tp
  have q : 1 < (t:ℝ)^(u.c i) := one_lt_rpow tp (u.c_pos i)
  have degree : Bounded G univ (t*(t:ℝ)^(u.α i)) :=
    fun x m => (d x m).trans (u.degree_cap i tp.le)
  have eq : (t:ℝ)^(1+u.η i) = t*((t:ℝ)^(u.α i))^100 := by
    rw [rpow_add t0,rpow_one,← rpow_mul_natCast t0.le]
    have l : u.α i * ((100:ℕ):ℝ) = u.η i := by unfold α; push_cast; ring
    rw [l]
  rw [eq]
  have cut : Divides G X (t*((t:ℝ)^(u.α i))^100) (t/(t:ℝ)^(u.α i)) :=
    fun _ s => h.1.subsets minor degree sh diam h.2 s
  exact law (d.sub (subset_univ X)) cut q u.width_pos (by positivity) (by positivity)
    (div_nonneg u.positive.le (by norm_num)) c u.rounding_budget
    (by linarith only [u.ε_small])

theorem prepared_cells :
    ∃ r : ℕ, (r:ℝ) ≤ cellRadius u * log t ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        HadAtMost G t → Bounded G univ ((t:ℝ)^(1+u.β i)) →
        Nonempty (Prepared G r ((t:ℝ)^(1+u.η i)) ((t:ℝ)^(1-u.c i/4)) u.ε t) := by
  have part : AtScale t 1 (cellRadius u) (u.ε/8) := local_region s B
    ((s.epsilon.div (s.num 8)).mono (by decide)) (by linarith only [u.ε_small]) B.pos
  obtain ⟨d,l,hd,hl,R⟩ := part
  rw [Nat.cast_one,mul_one] at hd hl
  have diam := show (↑(max l d):ℝ) ≤ cellRadius u * log t by
    rw [Nat.cast_max]; exact max_le hl hd
  refine ⟨max l d,diam,?_⟩
  intro V _ _ G minor deg
  obtain ⟨P⟩ := R G minor
  obtain ⟨w⟩ := rules (fun X => regions s B i G minor deg X d hd)
  have law := trial (ε := u.ε/2) P w (by linarith only [u.ε_small])
    (by nlinarith only [u.positive,sq_nonneg u.ε])
  have cost := local_budget s B 1 (by decide) ((cell_radius s).mono (by decide))
    (((s.num 1).add (s.beta i)).mono (by decide)) (s.epsilon.mono (by decide))
  exact prepare law.some deg (by positivity) (cost _ (by simpa using diam) t le_rfl)

theorem windows :
    ∃ d : ℕ, 1 ≤ d ∧ (d:ℝ) ≤ (cellRadius u + 1)*log t ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : V → ℕ}
        {D : ℕ}, HadAtMost G t → Levelled (u.scales D) G l t →
        ∀ (i : Fin u.L) (q : ℕ), Nonempty (u.Partitions i G l q t d) := by
  have a := prepared_cells s B
  have big := B.log_one
  have pos := B.log_pos
  have k := (cell_radius s).pos
  let d := ⌈cellRadius u*log t⌉₊
  refine ⟨d,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · unfold d
    linarith only [big,Nat.ceil_lt_add_one (by positivity : 0 ≤ cellRadius u*log t)]
  intro V _ _ G l D minor level i q
  obtain ⟨r,rad,ready⟩ := a i
  obtain ⟨P⟩ := ready (u.ambient i G l q) (weaker (u.ambient_sub i) minor)
    (u.ambient_degree i level q)
  have le : r ≤ d := by exact_mod_cast rad.trans (Nat.le_ceil _)
  exact ⟨⟨P.vertices,fun j => (P.tiles j).enlarge le,P.failures⟩⟩

end
end AHC.Quantitative
