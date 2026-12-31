import AsymptoticHadwiger.Components
import AsymptoticHadwiger.PathBounds
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Network.tip (N : Network ι) :
    N.w 0 < 2 * N.w N.n := by
  have pr := N.positive 0 (N.contains (by simp))
  have qr := N.positive N.n (N.contains (by simp))
  have u := N.factor
  have k : N.k ≤ 1 := (div_le_one (by linarith : 0 < N.r)).mpr u.le
  have kp : 0 ≤ N.k := by unfold Network.k; exact div_nonneg zero_le_one (by linarith)
  obtain ⟨a,b,c,_⟩ := N.path_weights
  have low := (le_max_right _ _).trans_lt a
  linarith only [low,b,c,mul_le_mul_of_nonneg_left (min_le_right (N.w 0) (N.w N.n)) kp,
    mul_le_mul_of_nonneg_right k qr.le,mul_le_mul_of_nonneg_right u.le pr.le]

theorem Network.above (N : Network ι) {v : ℕ} (m : v ≤ N.n) :
    (N.r-1)*N.w 0 < N.w v := by
  have p := N.factor
  have q : 0 < 1+N.r := by linarith
  have t := (mul_le_mul_of_nonneg_left (le_max_left _ _) q.le).trans_lt
    N.path_weights.2.2.2.2
  refine lt_trans ((lt_div_iff₀ q).mpr ?_) (N.vertex_weight v m)
  linarith only [mul_lt_mul_of_pos_left t (sub_pos.mpr p)]

/-- Some induced path between two private vertices uses only vertices
whose weight exceeds (r-1) times the weight of the first end. -/
theorem Growth.private_route (g : Growth G U w hit r) (j : Joined G U)
    (aU : a ∈ U) (bU : b ∈ U) (ma : Marked hit U a) (mb : Marked hit U b)
    (ne : a ≠ b) :
    w a < 2*w b ∧ ∃ T ⊆ U, Joined G T ∧ a ∈ T ∧ b ∈ T ∧
      ∀ x ∈ T, (r-1)*w a < w x := by
  obtain ⟨f,n,l,ha,hb⟩ := j.line aU bU
  have len : 0 < n := Nat.pos_of_ne_zero fun e => ne (by rw [← ha,← hb,e])
  let N := l.number g len (ha.symm ▸ ma) (hb.symm ▸ mb)
  rw [← ha,← hb]
  refine ⟨N.tip,_,l.sub,l.joined,mem_vertices.mpr ⟨_,Nat.zero_le _,rfl⟩,
    mem_vertices.mpr ⟨_,le_rfl,rfl⟩,?_⟩
  intro x h
  obtain ⟨k,m,rfl⟩ := mem_vertices.mp h
  exact N.above m

theorem Growth.first_contact (g : Growth G U w hit r) (j : Joined G U)
    (m : a ∈ U) (ma : Marked hit U a) (see : ∃ v ∈ U, hit i v)
    (miss : ¬hit i a) : ∃ v ∈ U, hit i v ∧ w a < 2*w v := by
  obtain ⟨S,s,c,t,_,x,k,b,u⟩ := j.first m see
  exact ⟨x,s k,b,((g.restrict s).private_route c t k (ma.mono s) ⟨i,b,u⟩
    (fun e => miss (e.symm ▸ b))).1⟩
end
end AHC.Path
