import AsymptoticHadwiger.LightConnection
import AsymptoticHadwiger.Retains
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


structure LightLink (G : SimpleGraph ℕ) (T : Finset ℕ) (w : ℕ → ℝ)
    (hit : ι → ℕ → Prop) (δ : ℝ) (a b : ℕ) : Prop where
  joined : Joined G T
  left : a ∈ T
  right : b ∈ T
  ne : a ≠ b
  low : ∀ x ∈ T, x ≠ a → x ≠ b → w x ≤ δ*w a
  profiles : ∀ x ∈ T, x ≠ a → x ≠ b → ∀ j, hit j x → hit j a ∧ hit j b

theorem LightLink.edge (e : G.Adj a b) : LightLink G {a,b} w hit δ a b :=
  ⟨(Joined.single b).add (mem_singleton_self _) e.symm,mem_insert_self _ _,
    mem_insert_of_mem (mem_singleton_self _),e.ne,by simp,by simp⟩

variable {j k : ι}

/-- If the right end touches a connected set missing two labels of
the left end, one shared and one unshared, every label seen on the set
must be seen at an end, provided the left end has no neighbour there. -/
theorem LightLink.contact (l : LightLink G T w hit δ a b)
    (g : Growth G (T ∪ S) w hit (1+δ))
    (con : Joined G S) (off : ∀ x ∈ S, ¬G.Adj x a)
    (touch : ∃ x ∈ S, G.Adj x b) (out : a ∉ S)
    (ha : hit i a) (nb : ¬hit i b) (ni : ∀ x ∈ S, ¬hit i x)
    (hb : hit j b) (nj : ∀ x ∈ S, ¬hit j x)
    (seen : ∃ x ∈ S, hit k x) (ma : ¬hit k a) (mb : ¬hit k b) : False := by
  obtain ⟨x,m,e⟩ := touch
  obtain ⟨R,sub,c,xr,_,z,zr,h,only⟩ := con.first m seen
  have s := union_subset_union (Subset.refl T) sub
  have small := g.restrict s
  have p : Marked hit (T ∪ R) a := by
    refine ⟨i,ha,fun u t y => by_contra fun d => nb ?_⟩
    have uT := (mem_union.mp t).resolve_right fun v => ni _ (sub v) y
    exact (l.profiles _ uT d (fun e => nb (e ▸ y)) _ y).2
  have q : Marked hit (T ∪ R) z := by
    refine ⟨k,h,fun u t y => only _ ((mem_union.mp t).resolve_left fun v => ma ?_) y⟩
    exact (l.profiles _ v (fun e => ma (e ▸ y)) (fun e => mb (e ▸ y)) _ y).1
  have mem := mem_union_left R l.left
  have adj : G.Adj a b := by
    apply small.force_edge (l.joined.union_edge c l.right xr e.symm) p q mem
      (mem_union_right _ zr) (fun eq => out (eq ▸ sub zr))
    intro u t y d
    exact l.low _ ((mem_union.mp t).resolve_right fun v => off _ (sub v) y.symm) y.ne.symm d
  have sub' : insert a (insert b R) ⊆ T ∪ R :=
    insert_subset mem (insert_subset (mem_union_left _ l.right) subset_union_right)
  have r : Marked hit (insert b R) b :=
    ⟨j,hb,fun u t y => (mem_insert.mp t).resolve_right fun v => nj _ (sub v) y⟩
  exact (small.restrict sub').private_leaf (by simp [l.ne,show a ∉ R from fun m => out (sub m)])
    (c.add xr e) (mem_insert_of_mem zr) (mem_insert_self _ _) (q.mono sub') (p.mono sub') r
    adj (fun u t y => (mem_insert.mp t).resolve_right fun v => off _ (sub v) y.symm)
end
end AHC.Path
