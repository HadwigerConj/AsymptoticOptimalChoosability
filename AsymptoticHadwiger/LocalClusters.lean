import AsymptoticHadwiger.LocalBag
import AsymptoticHadwiger.LocalSeparators
import AsymptoticHadwiger.LocalDepth

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable [Fintype V]

open scoped Classical in
def ball (F : SimpleGraph V) (r : ℕ) (v : V) := univ.filter (Close F r v)

theorem mem_ball : w ∈ ball F r v ↔ Close F r v w := by
  classical
  simp [ball]

theorem ball_nonempty (F : SimpleGraph V) (r : ℕ) (v : V) : (ball F r v).Nonempty :=
  ⟨v,mem_ball.mpr self⟩

theorem least (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (v : V) :
    ∃ k, (∃ w, Close F (2*r) v w ∧ o w = k) ∧ ∀ u, Close F (2*r) v u → k ≤ o u := by
  obtain ⟨w,m,h⟩ := exists_min_image _ o (ball_nonempty F (2*r) v)
  exact ⟨o w,⟨w,mem_ball.mp m,rfl⟩,fun u a => h u (mem_ball.mpr a)⟩

def anchor (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (v : V) := (least F o r v).choose

theorem anchor_le (h : Close F (2*r) v w) : anchor F o r v ≤ o w :=
  (least F o r v).choose_spec.2 w h

theorem anchor_hit (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (v : V) :
    ∃ u n, n ≤ 2*r ∧ o u = anchor F o r v ∧ Steps F (rest o (anchor F o r v)) n v u := by
  obtain ⟨w,m,h⟩ := (least F o r v).choose_spec.1
  obtain ⟨n,b,p⟩ := m.steps (U := rest o (anchor F o r v)) (fun _ g => anchor_le g)
  exact ⟨w,n,b,h,p⟩

theorem across (a : Close F r z x) (b : Close F r z y) (c : Close F r z v) :
    ∃ n ≤ 2*r, Steps F (rest o (anchor F o r v)) n x y := by
  have h (u : V) (p : Close F r z u) : u ∈ rest o (anchor F o r v) :=
    anchor_le ((c.symm.add p).mono (by omega))
  obtain ⟨m,l,p⟩ := a.steps h
  obtain ⟨n,k,q⟩ := b.steps h
  exact ⟨m+n,by omega,(p.reverse (h x a)).append q⟩

/-- A cluster has a separator rank k and a centre w in an active
bag entry. Walks to the centre stay above its rank. -/
structure Fits (F : SimpleGraph V) (o : V → ℕ) (r k : ℕ) (w v : V) : Prop where
  above : k ≤ o v
  active : Layers.Active (bag F o v) (anchor F o r v) k (o w)
  reach : ∃ n ≤ 4*r, Steps F (rest o (o w)) n v w

open scoped Classical in
def cluster (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (a : ℕ × V) :=
  univ.filter (Fits F o r a.1 a.2)

theorem mem_cluster : v ∈ cluster F o r (k,w) ↔ Fits F o r k w v := by
  classical
  simp [cluster]

theorem cluster_short (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (a : ℕ × V) :
    Short F (8*r) (cluster F o r a) := by
  obtain ⟨k,w⟩ := a
  intro u hu v hv
  obtain ⟨i,m,p⟩ := (mem_cluster.mp hu).reach
  obtain ⟨j,n,q⟩ := (mem_cluster.mp hv).reach
  exact (p.close.add q.close.symm).mono (by omega)

end
end AHC.Local
