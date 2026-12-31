import AsymptoticHadwiger.RouteLabels
import AsymptoticHadwiger.ProfileRules
import AsymptoticHadwiger.ChooseEnd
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

/-- On the sampled set we may also use one label that has no exceptions there. -/
theorem ProfileRules.extra (prof : ProfileRules p d y C L)
    (h : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (hr : 2 < p.L) (s : Sampled d p.q y S) (sub : S ⊆ C)
    (pat : Patterns d L C J' k) (safe : ∀ i ∈ J', ∀ x ∈ C, x ∉ exceptional d p.q y i)
    (lab : i ∈ d.A) (ok : ∀ x ∈ S, x ∉ exceptional d p.q y i) :
    Growth d.G S (rounded p d) (restricted L (insert i J')) (p.L-1) := by
  have active : insert i J' ⊆ (↑d.A : Set ℕ) :=
    Set.insert_subset lab pat.active
  have avoids : ∀ j ∈ insert i J', ∀ x ∈ S, x ∉ exceptional d p.q y j := by
    rintro j (rfl|m) x a
    · exact ok x a
    exact safe j m x (sub a)
  apply h.representatives vld room s hr active avoids
  exact fun j m x a =>
    ⟨fun e => prof.actual x (sub a) j e (avoids j m x a),prof.sees x (sub a) j (active m)⟩

/-- The label missed by p and z can be chosen among the representatives. -/
theorem Patterns.pair_miss (pat : Patterns d L C J' k)
    (sub : insert x (insert v P) ⊆ C) (b : u ∈ P) (size : P.card + 2 ≤ k)
    (miss : ∃ i, PrivateAt L P u i ∧ ¬L i x ∧ ¬L i v) :
    ∃ j ∈ J', PrivateAt L P u j ∧ ¬L j x ∧ ¬L j v := by
  obtain ⟨i,r,a,t⟩ := miss
  have m : P ⊆ insert x (insert v P) := (subset_insert v P).trans (subset_insert _ _)
  have bound : (insert x (insert v P)).card ≤ k :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans size)
  obtain ⟨j,e⟩ := pat.copy _ sub bound i (pat.labels i u (sub (m b)) r.1)
  exact ⟨j.val,j.property,⟨(e _ (m b)).mpr r.1,fun y l h => r.2 y l ((e y (m l)).mp h)⟩,
    fun h => a ((e x (mem_insert_self _ _)).mp h),
    fun h => t ((e v (mem_insert_of_mem (mem_insert_self _ _))).mp h)⟩

/-- The partial vertex is x and the vertex at the opposite end is v. -/
theorem FirstPath.route_third (path : FirstPath d p.q y L P f n (rounded p d) r)
    (pat : Patterns d L C J' k) (size : P.card+2 ≤ k)
    (sub : insert x (insert v P) ⊆ C)
    (g : Growth d.G (insert x P ∪ insert v W) (rounded p d) (restricted L (insert i J')) r)
    (out : x ∉ P) (attach : ∀ u ∈ P.erase (f n), d.G.Adj u x ↔ u = f (n-1))
    (inc : ∀ i, L i x → L i (f n))
    (con : Joined d.G W) (touch : ∃ u ∈ W, d.G.Adj u v)
    (az : d.G.Adj (f 0) v) (dis : Disjoint (insert x P) (insert v W))
    (off : ∀ u ∈ insert x (P.erase (f n)), ∀ v ∈ W, ¬d.G.Adj u v)
    (rep : j ∈ J') (start : PrivateAt L P (f 0) j) (seen : L j v)
    (avoid : ∀ u ∈ W, ¬L j u)
    (one : ∃ a ∈ insert i J', PrivateAt L P (f n) a ∧ ∀ u ∈ insert v W, ¬L a u)
    (two : ∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ¬L a v) :
    ∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ∀ u ∈ W, ¬L a u := by
  obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  obtain ⟨c,col⟩ := path.line.colours
  rw [path.eq] at col
  have b := l.right.1
  have no : ¬L j x := fun e => l.diff.symm (start.2 _ b (inc j e))
  obtain ⟨a,m,priv,miss⟩ := one
  obtain ⟨q,nq,lab,nx,nv⟩ := pat.pair_miss sub b size two
  obtain ⟨w,t,e⟩ := touch
  have s := insert_subset_insert x (erase_subset (f n) P)
  let A : Set ℕ := insert i J'
  let j₀ : A := ⟨j,Set.mem_insert_of_mem i rep⟩
  let a₀ : A := ⟨a,m⟩
  let q₀ : A := ⟨q,Set.mem_insert_of_mem i nq⟩
  have ls : PrivateAt (restricted L A) P (f 0) j₀ := start
  have lp : PrivateAt (restricted L A) P (f n) a₀ := priv
  have lq : PrivateAt (restricted L A) P (f n) q₀ := lab
  obtain ⟨u,h,z,o⟩ := l.route_miss col out attach (g.restrict (union_subset_union s Subset.rfl))
    (con.add t e) az (dis.mono_left s) off
    ls seen avoid no lp miss lq nv nx
  exact ⟨u.val,h,z,o⟩
end
end AHC.State.Sample
