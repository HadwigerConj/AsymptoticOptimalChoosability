import AsymptoticHadwiger.HeavyPaths
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- A label seen in a connected set of light vertices must also be seen
at any sufficiently heavy vertex touching the set. -/
theorem Growth.light_contact (g : Growth G U w hit r)
    (sub : S ⊆ U) (j : Joined G S) (m : a ∈ U)
    (touch : ∃ x ∈ S, G.Adj x a) (seen : ∃ x ∈ S, hit i x)
    (light : ∀ v ∈ S, w v < h) (miss : ¬hit i a) : r*w a < 2*h := by
  obtain ⟨x,k,e⟩ := touch
  obtain ⟨v,b,s⟩ := seen
  obtain ⟨T,t,con,p,_,y,yT,u,only⟩ := (j.add k e).first (mem_insert_self a S)
    (P:=hit i) ⟨v,mem_insert_of_mem b,s⟩
  obtain ⟨f,n,l,h0,hn⟩ := con.line p yT
  have diff : a ≠ y := by rintro rfl; contradiction
  have len : 1 ≤ n := Nat.pos_of_ne_zero fun eq => diff (by rw [← hn,eq,h0])
  let D := vertices f n
  have ad : a ∈ D := mem_vertices.mpr ⟨_,Nat.zero_le _,h0⟩
  have yd : y ∈ D := mem_vertices.mpr ⟨_,le_rfl,hn⟩
  have fd : f 1 ∈ D := mem_vertices.mpr ⟨_,len,rfl⟩
  have d : D ⊆ U := l.sub.trans (t.trans (insert_subset m sub))
  have small (z) (k : z ∈ D) (ne : z ≠ a) := light z
    ((mem_insert.mp (t (l.sub k))).resolve_left ne)
  have fa : f 1 ≠ a := fun eq => Nat.one_ne_zero (l.inj 1 len 0 (Nat.zero_le _) (eq.trans h0.symm))
  have bound := small (f 1) fd fa
  have ay := small y yd diff.symm
  let V := ((D.erase a).erase y).erase (f 1)
  have vs : V ⊆ D := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have loss : (∑ z ∈ D, w z) ≤ (∑ z ∈ V, w z) + w a + w y + w (f 1) := by
    have my := mem_erase.mpr ⟨diff.symm,yd⟩
    have m1 := sum_erase_eq_sub (f:=w) ad
    have m2 := sum_erase_eq_sub (f:=w) my
    by_cases a1 : f 1 ∈ (D.erase a).erase y
    · have m3 := sum_erase_eq_sub (f:=w) a1
      unfold V
      linarith only [m1,m2,m3]
    unfold V
    rw [erase_eq_of_notMem a1]
    linarith only [m1,m2,g.positive _ (d fd)]
  obtain ⟨c,col⟩ := l.colours
  obtain ⟨X,sx,ind,total⟩ := (col.mono vs).heavy w
  have no (v) (m : v ∈ X) := mem_erase.mp (sx m)
  have out (v) (m : v ∈ X) := mem_erase.mp (no v m).2
  have ax : a ∉ X := fun t => (mem_erase.mp (out a t).2).1 rfl
  have off (v) (m : v ∈ X) : ¬G.Adj a v := by
    intro edge
    obtain ⟨j,w,rfl⟩ := mem_vertices.mp (vs (sx m))
    rw [← h0] at edge
    have := (l.adj 0 (Nat.zero_le _) _ w).mp edge
    exact (no _ m).1 (congrArg f (by omega))
  have independent : G.IsIndepSet ↑(insert a X) := by
    rw [← singleton_union]
    apply independent_across _ ind
    · intro v m
      obtain rfl := mem_singleton.mp m
      exact off
    simp [SimpleGraph.IsIndepSet]
  have a' (v) (m : v ∈ insert a X) : ¬hit i v := by
    rcases mem_insert.mp m with rfl|m
    · exact miss
    exact fun q => (out v m).1 (only _ (l.sub (vs (sx m))) q)
  have estimate := g.grow D d l.joined i ⟨y,yd,u⟩ _ (insert_subset ad (sx.trans vs)) independent a'
  rw [sum_insert ax] at estimate
  have wt : 0 ≤ ∑ x ∈ X, w x := sum_nonneg fun v m => (g.positive v (d (vs (sx m)))).le
  linarith only [estimate,total,loss,bound,ay,
    mul_nonneg (sub_nonneg.mpr g.factor.le) wt]
end
end AHC.Path
