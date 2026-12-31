import AsymptoticHadwiger.LightBoundary
import AsymptoticHadwiger.LineEnds
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}
variable {k : ι} {f : ℕ → ℕ} {n : ℕ}


theorem Network.above_right (N : Network ι) {v : ℕ} (m : v ≤ N.n) :
    (N.r-1)*N.w N.n < N.w v := by
  have p := N.factor
  have q : 0 < 1+N.r := by linarith
  have t := (mul_le_mul_of_nonneg_left (le_max_right _ _) q.le).trans_lt
    N.path_weights.2.2.2.2
  refine lt_trans ((lt_div_iff₀ q).mpr ?_) (N.vertex_weight v m)
  linarith only [mul_lt_mul_of_pos_left t (sub_pos.mpr p)]

theorem Line.all_above (l : Line G D f n) (eq : vertices f n = D) (len : 0 < n)
    (g : Growth G D w hit (1+δ)) (ma : Marked hit D (f 0)) (mb : Marked hit D (f n)) :
    ∀ x ∈ D, δ*w (f n) < w x := by
  intro v m
  rw [← eq] at m
  obtain ⟨j,jl,rfl⟩ := mem_vertices.mp m
  have h := (l.number g len ma mb).above_right jl
  change (1+δ-1)*w (f n) < w (f j) at h
  simpa using h

structure LightSample (G : SimpleGraph ℕ) (w : ℕ → ℝ) (hit : ι → ℕ → Prop)
    (δ : ℝ) (D S : Finset ℕ) (b z : ℕ) : Prop where
  growth : Growth G (insert z (D ∪ S)) w hit (1+δ)
  joined : Joined G S
  reach : ∃ u ∈ S, G.Adj u b
  link : ∃ u ∈ S, G.Adj u z
  light : ∀ u ∈ S, w u < δ*w b/3

theorem LightSample.covers (s : LightSample G w hit δ D S b z)
    (m : x ∈ insert z (D ∪ S)) (touch : ∃ u ∈ S, G.Adj u x)
    (large : δ*w b ≤ w x) (seen : ∃ u ∈ S, hit i u) : hit i x := by
  by_contra no
  have g := s.growth
  have e := g.light_contact (subset_union_right.trans (subset_insert _ _)) s.joined m
    touch seen s.light no
  have p := g.positive x m
  linarith only [e,large,p,lt_mul_of_one_lt_left p g.factor]

theorem LightSample.sees (s : LightSample G w hit δ D S b z)
    (ba : b ≠ a) (aD : a ∈ D) (l : LeafAt G D b x) (con : Joined G D)
    (ma : PrivateAt hit D a i) (mb : PrivateAt hit D b k)
    (high : ∀ v ∈ D, δ*w b < w v)
    (o : O ⊆ D.erase b) (no : a ∉ O)
    (touch : z ∈ O ∨ ∃ v ∈ O, G.Adj v z) (seen : ∃ u ∈ S, hit k u) :
    hit k z ∧ δ*w b < w z ∧ (∀ u ∈ S, ¬hit i u) := by
  have sub : D ⊆ insert z (D ∪ S) := subset_union_left.trans (subset_insert _ _)
  have miss (u) (m : u ∈ S) (p : hit i u) : False :=
    ba (ma.2 b l.1 (s.covers (sub l.1) s.reach (high _ l.1).le ⟨u,m,p⟩))
  have out (u) (m : u ∈ D.erase b) (p : hit k u) :=
    (mem_erase.mp m).1 (mb.2 u (mem_erase.mp m).2 p)
  have t := sub (l.1)
  have p : 0 < δ*w b := mul_pos (by linarith only [s.growth.factor]) (s.growth.positive b t)
  have large (u) (m : u ∈ D) : 2*(δ*w b/3) ≤ w u := by linarith only [high u m,p]
  have d := o.trans (erase_subset _ _)
  have hz := s.growth.boundary_sees ((erase_subset b D).trans sub)
    (subset_union_right.trans (subset_insert _ _)) (mem_insert_self _ _)
    (l.delete con) s.joined o (mem_erase.mpr ⟨ba.symm,aD⟩) ma.1
    (fun v m => ma.2 v (mem_erase.mp m).2) miss
    (fun v m h => no (ma.2 v (d m) h ▸ m)) out seen (large _ aD)
    (fun v m => large _ (d m)) s.light touch s.link
  exact ⟨hz,s.growth.tall_boundary (mem_insert_self _ _) (d.trans sub)
    (fun v m => (high v (d m)).le) touch (fun v m => out v (o m)) hz,miss⟩
end
end AHC.Path
