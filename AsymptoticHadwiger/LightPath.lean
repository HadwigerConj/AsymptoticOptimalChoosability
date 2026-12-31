import AsymptoticHadwiger.ReturnLast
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

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

variable {c' : ℕ → Bool} {l x₁ x₂ : ℕ}

/-- The second alternative only needs a connected set joining the ends.
For a path, take its internal vertices. -/
def LightPath (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C S : Names) (v x b : ℕ) : Prop :=
  d.G.Adj v x ∨
  (rounded p d b / 2 < rounded p d v ∧ ∃ T ⊆ C, Disjoint T (insert v (insert x S)) ∧
    Sampled d p.q y (insert v (insert x S) ∪ T) ∧
    Joined d.G T ∧ (∃ t ∈ T, d.G.Adj t v) ∧ (∃ t ∈ T, d.G.Adj t x) ∧
    (∀ t ∈ T, rounded p d t < δ * rounded p d b / 3) ∧
    ∀ t ∈ T, ∀ k, L k t → L k v ∧ L k x)

theorem LightPath.data (path : LightPath p d y δ L C S v x i)
    (hd : 0 < δ) (vc : v ∈ C) (xc : x ∈ C) (ne : v ≠ x)
    (pair : Sampled d p.q y (insert v (insert x S))) (hi : 0 < rounded p d i) :
    ∃ T, Connection p d y S T v x (2 * δ * rounded p d i / 3) ∧
      LightLink d.G (insert v (insert x T)) (rounded p d) L δ v x ∧
      insert v (insert x T) ⊆ C ∧ Sampled d p.q y (insert v (insert x T) ∪ S) := by
  have eq (T : Names) : insert v (insert x T) ∪ S = insert v (insert x S) ∪ T := by
    rw [insert_union,insert_union,insert_union,insert_union,union_comm T S]
  rcases path with e|⟨big,T,sub,dis,sam,j,a,b,low,prof⟩
  · exact ⟨∅,⟨by simpa using pair,by simp,by simp,Or.inl e⟩,LightLink.edge e,
      insert_subset vc (insert_subset xc (empty_subset _)),by rwa [eq,union_empty]⟩
  have bd (t) (m : t ∈ T) : 2 * rounded p d t ≤ 2 * δ * rounded p d i / 3 := by
    linarith only [low t m]
  refine ⟨T,⟨sam,dis,bd,Or.inr ⟨j,a,b⟩⟩,?_,insert_subset vc (insert_subset xc sub),
    by rwa [eq]⟩
  obtain ⟨t,m,e⟩ := a
  obtain ⟨u,h,f⟩ := b
  have inside (t) (m : t ∈ insert v (insert x T)) (a : t ≠ v) (b : t ≠ x) : t ∈ T :=
    (mem_insert.mp ((mem_insert.mp m).resolve_left a)).resolve_left b
  refine ⟨(j.add h f).add (mem_insert_of_mem m) e,mem_insert_self _ _,
    mem_insert_of_mem (mem_insert_self _ _),ne,?_,fun t m a b => prof _ (inside _ m a b)⟩
  intro t m a b
  linarith only [low t (inside t m a b),mul_lt_mul_of_pos_left big hd,mul_pos hd hi]

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


theorem light_connection
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p) (hs : δ ≤ 1/100)
    (app : ∀ z l, RouteData p d y L C P W J' f n j z i l →
      ∃ b, PrivateAt L P (f n) b ∧ ¬L b j ∧ ∀ t ∈ W, ¬L b t)
    (size : S.card + 2 ≤ ⌈6/δ⌉₊) (col : Proper d.G (insert (f n) W) c')
    (member : Substitute p d y L C S (f 0) v)
    (small : rounded p d v ≤ rounded p d (f 0))
    (extra : Additional p d y C S x) (outside : ¬Substitute p d y L C S (f 0) x)
    (mates : EndMates p d y L C P (f 0) (f n) x x₁ x₂)
    (priv : PrivateAt L P (f 0) l) (seen : L l x) (miss : ∀ t ∈ W, ¬L l t)
    (pair : Sampled d p.q y (insert v (insert x S)))
    (path : LightPath p d y δ L C S v x (f n)) :
    ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x := by
  have ne : v ≠ x := fun e => outside (e ▸ member)
  have hd := s.setup.pos
  have hp := s.path.growth.positive _ (s.path.line.inside n le_rfl)
  obtain ⟨T,conn,link,inside,sam⟩ := path.data hd member.1.inside extra.inside ne pair hp
  obtain ⟨far,ifW,_⟩ :=
    s.connection_cases test vld room app size member small extra outside mates
      priv seen miss link inside sam
  have off (t) (m : t ∈ W) (e : d.G.Adj t x) : False := by
    have touch := (show ∃ t ∈ W, d.G.Adj t x from ⟨_,m,e⟩)
    obtain ⟨ax,all⟩ := ifW touch
    have clean (u) (h : u ∈ P) (a : d.G.Adj u x) : False :=
      far _ (mem_erase.mpr ⟨fun eq => ax (eq ▸ a),h⟩) a
    obtain ⟨R,c,ret⟩ := s.return_set (s.extra_growth test vld room extra) touch seen miss
    rcases s.return_alternatives extra ret all with full|⟨full,k⟩
    · exact s.return_not_full test vld room hs extra ret clean member.1 member.2.1 ne
        small conn full
    exact s.return_last test vld room extra ret clean col touch priv seen miss full k
  have more : Connection p d y S T v x (δ * rounded p d (f n)) :=
    ⟨conn.sample,conn.dis,fun u h => by linarith only [conn.low _ h,mul_pos hd hp],conn.join⟩
  intro t b e
  obtain ⟨n,h⟩ := mem_erase.mp b
  rw [s.eq] at h
  rcases mem_union.mp h with k|k
  · rcases mem_insert.mp k with rfl|m
    · exact s.no_partial_edge test vld room member small extra outside priv seen more ne far off e.symm
    exact far _ (mem_erase.mpr ⟨n,m⟩) e
  exact off _ k e
end Designations
end
end AHC.State.Sample
