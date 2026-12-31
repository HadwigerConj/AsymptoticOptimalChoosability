import AsymptoticHadwiger.ContainerQuery
namespace AHC.Containers
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {U E L T I : Finset V} {H A F : Finset (Finset V)}
    {m s k : ℕ} {q τ : ℝ}


def link (A : Finset (Finset V)) (s : ℕ) (L : Finset V) :=
  (part A s L).image fun E => E \ L

theorem link_free (h : T ∈ link A s L) : Disjoint T L := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact sdiff_disjoint

theorem link_back (h : T ∈ link A s L) : T ∪ L ∈ part A s L := by
  obtain ⟨E,k,rfl⟩ := mem_image.mp h
  rwa [sdiff_union_of_subset (mem_part.mp k).2.2.1]

theorem link_avoids (e : avoids A I) (sub : L ⊆ I) : avoids (link A s L) I :=
  fun _ m k => e _ (mem_part.mp (link_back m)).1 (union_subset k sub)

theorem link_scale (q : ℝ) (sub : F ⊆ link A s L) :
    mass q F * q^L.card = mass q (F.image fun T => T ∪ L) := by
  have cancel (T) (m : T ∈ F) : (T ∪ L) \ L = T := by
    have d := link_free (sub m)
    ext x
    simp only [mem_sdiff,mem_union]
    have b : x ∈ T → x ∉ L := fun h => disjoint_left.mp d h
    tauto
  unfold mass
  rw [sum_mul,sum_image]
  · exact sum_congr rfl fun T m => by rw [card_union_of_disjoint (link_free (sub m)),pow_add]
  intro T l R k eq
  exact (cancel T l).symm.trans ((congrArg (fun J => J \ L) eq).trans (cancel R k))

theorem Query.gain (p : Parameters m q τ) (h : Query A q τ s L) :
    τ < mass q (link A s L) := by
  apply lt_of_mul_lt_mul_right _ (pow_nonneg p.pos.le L.card)
  rw [link_scale q (A:=A) (s:=s) Subset.rfl]
  apply h.heavy.2.trans_le
  refine mass_mono p.pos.le ?_
  intro E k
  exact mem_image.mpr ⟨E \ L,mem_image_of_mem _ k,sdiff_union_of_subset (mem_part.mp k).2.2.1⟩

theorem Query.next_bound (p : Parameters m q τ) (h : Query A q τ s L)
    (n : T.Nonempty) (k : ℕ) : mass q (part (link A s L) k T) ≤ τ*q^T.card := by
  let D := part (link A s L) k T
  have sub : D ⊆ link A s L := filter_subset _ _
  rcases D.eq_empty_or_nonempty with empty|⟨R,l⟩
  · change mass q D ≤ _
    rw [empty,mass,sum_empty]
    exact mul_nonneg (p.pos.le.trans p.small) (pow_nonneg p.pos.le _)
  have d : Disjoint T L := (link_free (sub l)).mono_left (mem_part.mp l).2.2.1
  have ss : L ⊂ T ∪ L := by
    obtain ⟨x,b⟩ := n
    exact ⟨subset_union_right,fun a => disjoint_left.mp d b (a (mem_union_left _ b))⟩
  have high := h.high _ ss
  rw [card_union_of_disjoint d,pow_add,← mul_assoc] at high
  apply le_of_mul_le_mul_right _ (pow_pos p.pos L.card)
  rw [link_scale q sub]
  apply le_trans _ high
  apply mass_mono p.pos.le
  intro E e
  obtain ⟨J,m,rfl⟩ := mem_image.mp e
  obtain ⟨a,b,_⟩ := mem_part.mp (link_back (sub m))
  have k := (mem_part.mp m).2.2
  refine mem_part.mpr ⟨a,b,union_subset_union k.1 Subset.rfl,?_⟩
  intro z
  apply k.2
  intro x j
  exact (mem_union.mp (z (mem_union_left _ j))).resolve_right (disjoint_left.mp (link_free (sub m)) j)

theorem Query.yes (p : Parameters m q τ) (ok : Valid U m A q τ) (h : Query A q τ s L) :
    Batch U m q τ A (link A s L) (s-L.card) := by
  obtain ⟨E,k,e,b⟩ := h.heavy.witness p
  have top := (ok.edges E k).2.2
  have n := card_pos.mpr h.heavy.1
  have len := card_lt_card b
  refine ⟨by omega,?_,h.low _ (by omega),fun T u => h.next_bound p u _⟩
  intro T m
  obtain ⟨R,l,rfl⟩ := mem_image.mp m
  obtain ⟨r,size,sub⟩ := mem_part.mp l
  refine ⟨sdiff_subset.trans (ok.edges R r).1,sdiff_nonempty_of_card_lt_card (card_lt_card sub),
    by rw [card_sdiff_of_subset sub.1,size],?_⟩
  intro J j c
  have smaller := sdiff_ssubset sub.1 h.heavy.1
  exact ok.minimal R r J j ⟨c.trans smaller.1,fun v => smaller.2 (v.trans c)⟩
end
end AHC.Containers
