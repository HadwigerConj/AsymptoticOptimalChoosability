import AsymptoticHadwiger.LineEnds
import AsymptoticHadwiger.EndpointProfile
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


theorem TestBounds.bipartite_miss (h : TestBounds p y z) (v : Extremal p F U d)
    (room : Room p) (s : Sampled d p.q y P) (t : TwoSides d.G P E' O') :
    (misses d P).Nonempty := by
  by_contra w
  have seen (i) (m : i ∈ d.A) : ∃ x ∈ P, d.G.Adj x i := by
    by_contra! n
    exact w ⟨i,m,n⟩
  have a := h.full v room s t.joined seen (show E' ⊆ P from t.cover ▸ subset_union_left) t.even
  have b := h.full v room s t.joined seen (show O' ⊆ P from t.cover ▸ subset_union_right) t.odd
  rw [← t.cover,sum_union t.disjoint] at a b
  linarith only [a,b]

theorem FirstPath.not_both (s : FirstPath d p.q y L P f n (rounded p d) r)
    (h : TestBounds p y z) (v : Extremal p F U d) (room : Room p)
    (out : x ∉ P) (samp : Sampled d p.q y (insert x P))
    (eff : ∀ i ∈ d.A, L i x → x ∉ exceptional d p.q y i → d.G.Adj x i)
    (mn : MinimumFor d.G L (↑d.A) P x)
    (g : Growth d.G (insert x P) (rounded p d) L r)
    (touch : ∃ u ∈ P, u ≠ f 0 ∧ u ≠ f n ∧ d.G.Adj u x)
    (ca : CoversAt L P (f 0) x) (cb : CoversAt L P (f n) x) : False := by
  obtain ⟨l,da,_⟩ := s.line.ends s.eq s.len s.growth s.left s.right
  have sa : SharesAt L P (f 0) x := by
    obtain ⟨i,m,u⟩ := s.left
    exact ⟨i,⟨m,u⟩,ca i ⟨m,u⟩⟩
  have sb : SharesAt L P (f n) x := by
    obtain ⟨i,m,u⟩ := s.right
    exact ⟨i,⟨m,u⟩,cb i ⟨m,u⟩⟩
  obtain ⟨na,nb⟩ := l.both_nonadjacent mn g touch sa sb ca cb
  obtain ⟨u,m,a,_,e⟩ := touch
  have arm := mn.replace da.leaf da.conn (fun i _ => da.skip i)
    ⟨u,mem_erase.mpr ⟨a,m⟩,e⟩ ca
  have sides := parity_sides s.line s.eq
  have sub : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have off (t) (k : t ∈ parity f n 0) : ¬d.G.Adj t x := by
    intro edge
    have ne : t ≠ f 0 := fun p => na (p ▸ edge)
    have eq := (arm.2 t (mem_erase.mpr ⟨ne,sub k⟩)).mp edge
    obtain ⟨i,w,q,rfl⟩ := in_parity.mp k
    have := s.line.inj i w 1 s.len eq
    omega
  have pair : TwoSides d.G (insert x P) (insert x (parity f n 0)) (parity f n 1) := by
    refine ⟨sides.joined.add m e,by rw [insert_union,sides.cover],?_,?_,sides.odd⟩
    · exact disjoint_insert_left.mpr ⟨fun i => out ((show parity f n 1 ⊆ P from
        sides.cover ▸ subset_union_right) i),sides.disjoint⟩
    intro i mi j mj diff edge
    rcases mem_insert.mp mi with rfl|k <;> rcases mem_insert.mp mj with rfl|t
    · exact diff rfl
    · exact off _ t edge.symm
    · exact off _ k edge
    exact sides.even k t diff edge
  obtain ⟨i,mi⟩ := h.bipartite_miss v room samp pair
  have miss : i ∈ misses d P := ⟨mi.1,fun u k => mi.2 u (mem_insert_of_mem k)⟩
  obtain ⟨t,end',hit,only⟩ := s.private_miss miss
  have p' : t ∈ parity f n 0 ∧ L i x := by
    rcases mem_insert.mp end' with rfl|w
    · exact ⟨in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩,ca _ ⟨hit,only⟩⟩
    obtain rfl := mem_singleton.mp w
    have even : n%2 = 0 := even_length (s.line.number s.growth s.len s.left s.right).toHyp
    exact ⟨in_parity.mpr ⟨n,le_rfl,even,rfl⟩,cb _ ⟨hit,only⟩⟩
  have et : t ∈ exceptional d p.q y i := by
    by_contra n
    exact miss.2 _ (sub p'.1) (s.actual _ mi.1 _ (sub p'.1) hit n)
  have ex : x ∈ exceptional d p.q y i := by
    by_contra n
    exact mi.2 _ (mem_insert_self _ _) (eff _ mi.1 p'.2 n)
  have one := samp.separate _ (insert_subset_insert x sub) pair.even i mi.1
  exact out ((card_le_one.mp one t (mem_inter.mpr ⟨mem_insert_of_mem p'.1,et⟩)
    x (mem_inter.mpr ⟨mem_insert_self _ _,ex⟩)) ▸ sub p'.1)
end
end AHC.State.Sample
