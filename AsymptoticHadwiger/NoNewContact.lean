import AsymptoticHadwiger.MissingPair
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {j k : ι}

/-- Lemma 19(ii). If z sees i but its neighbour y misses i, the
component reached from y outside z cannot meet the third label. -/
theorem Growth.no_new_contact (g : Growth G (S ∪ insert z T) w hit r)
    (s : Joined G S) (p : Proper G S c) (del : Joined G (S.erase a))
    (t : Joined G T) (az : G.Adj a z) (as : a ∈ S) (yt : y ∈ T) (yz : G.Adj y z)
    (xs : x ∈ S.erase a) (dis : Disjoint S (insert z T))
    (start : PrivateAt hit S a i) (endHit : hit i z) (avoid : ∀ v ∈ T, ¬hit i v)
    (first : PrivateAt hit S x j) (miss : ∀ v ∈ insert z T, ¬hit j v)
    (second : ∀ u ∈ S, ¬hit k u) (no : ¬hit k z) :
    ∀ v ∈ T, ¬hit k v := by
  intro v m l
  obtain ⟨R,sub,jr,yr,_,u,ur,h,one⟩ := t.first yt (P:=hit k) ⟨v,m,l⟩
  have rT := insert_subset_insert z sub
  have sn : S ∪ R ⊆ S ∪ insert z T := union_subset_union Subset.rfl
    (sub.trans (subset_insert _ _))
  have ds := dis.mono_right (sub.trans (subset_insert z T))
  have ax := (mem_erase.mp xs).1.symm
  have ms : Marked hit (S ∪ R) a := ⟨i,start.1,fun w b e => start.2 _
    ((mem_union.mp b).resolve_right (fun a => avoid w (sub a) e)) e⟩
  have mx : Marked hit (S ∪ R) x := ⟨j,first.1,fun w b e => first.2 _
    ((mem_union.mp b).resolve_right (fun a => miss w (mem_insert_of_mem (sub a)) e)) e⟩
  have mu : Marked hit (S ∪ R) u := ⟨k,h,fun w b e => one _
    ((mem_union.mp b).resolve_left (fun a => second _ a e)) e⟩
  have off (v) (a' : v ∈ S) (w) (b : w ∈ R) (e : G.Adj v w) : False :=
    (g.restrict sn).no_three (s.union_edge jr a' b e) (mem_union_left _ as)
      (mem_union_left _ (mem_erase.mp xs).2) (mem_union_right _ ur) ms mx mu ax
      (fun eq => disjoint_left.mp ds (eq ▸ as : u ∈ S) ur)
      (fun eq => disjoint_left.mp ds (eq ▸ (mem_erase.mp xs).2 : u ∈ S) ur)
  exact (g.restrict (union_subset_union Subset.rfl rT)).miss_other s p del (jr.add yr yz)
    az as xs (dis.mono_right rT) off start endHit (fun _ m => avoid _ (sub m))
    first (fun _ m => miss _ (rT m)) second no u ur h
end
end AHC.Path
