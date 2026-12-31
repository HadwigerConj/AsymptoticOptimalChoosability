import AsymptoticHadwiger.FinalSample
import AsymptoticHadwiger.TwoEnds

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}

structure Gateway (p : Params) (d : Data) (y : ℝ) (P B S : Names)
    (f : ℕ → ℕ) (n x v : ℕ) : Prop where
  mem : v ∈ B
  fresh : v ∉ insert x P
  outside : v ∉ S
  odd : reaches d.G v (parity f n 1)
  link : reaches d.G v S
  safe : v ∉ exceptions d p.q y P

namespace Comparison
variable (c : Comparison p d y δ L C P B J k f n x i h)
include c

theorem data (test : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) (s : FinalSample p d y L P B S J (f n) x i h q)
    (a : Gateway p d y P B S f n x v)
    (av : d.G.Adj (f 0) v) (hv : L h v) :
    RouteData p d y L C P S J f n x v i h := by
  have t := union_subset c.fixed (insert_subset a.mem s.sub)
  have dis : Disjoint (insert x P) (insert v S) := by
    apply disjoint_left.mpr
    intro u m j
    exact (mem_insert.mp j).elim (fun e => a.fresh (e ▸ m)) (disjoint_left.mp s.dis m)
  obtain ⟨l,b,e⟩ := a.link
  obtain ⟨l',b',e'⟩ := s.edge
  refine ⟨t.trans c.sub,c.sample.mono t,c.out,dis,c.attach,c.bx,c.inc,c.partialEnd,
    c.priv,fun u m => c.safe _ (t m),s.con,⟨_,b',e'.symm⟩,⟨_,b,e.symm⟩,av,?_,
    fun u m l => s.miss ⟨_,m,l⟩,c.rep,c.start,hv,fun u m l => s.avoid ⟨_,m,l⟩,?_⟩
  · have no := (c.entrance s).separate (c.growth test vld room)
    have left : f 0 ∈ P.erase (f n) :=
      mem_erase.mpr ⟨(c.setup.first.line.ends c.setup.first.eq c.setup.first.len
        c.setup.first.growth c.setup.first.left c.setup.first.right).1.diff,
        c.setup.first.line.inside 0 (Nat.zero_le _)⟩
    have eq : insert (f 0) (insert x (middle P f n)) = insert x (P.erase (f n)) := by
      unfold middle
      rw [erase_right_comm,insert_comm,insert_erase left]
    rw [eq] at no
    exact fun u m w n edge => no u m ⟨w,n,edge⟩
  intro u m
  rcases mem_insert.mp m with rfl|b
  · exact c.good
  rcases mem_insert.mp b with rfl|r
  · exact a.safe
  exact s.safe _ r

end Comparison
end
end AHC.State.Sample
