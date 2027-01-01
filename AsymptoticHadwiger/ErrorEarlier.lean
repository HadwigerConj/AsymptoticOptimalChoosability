import AsymptoticHadwiger.ErrorSearchRates

/-! Applying the finite weighted estimate after the root search. -/
namespace AHC.Earlier
open Finset Filter Real AHC.Quantitative AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {H₀ ξ η r g L : ℝ} {t : ℕ}

theorem terminal_finite {η α : ℝ} (transfer : WeightedAt L α ξ t)
    (hd : 0 < ξ) (hL : 2 ≤ L) (he : 2*η < 1/100000) (ha : η ≤ α)
    (B₀ : Budget H₀ t) (tiny₀ : η ≤ 1/10000000000) :
    ∀ {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
      {G : SimpleGraph V} {S : Finset V} {E : Multiset (Finset V)}
      {w f : V → ℝ} {level : R → ℝ} {r b total : ℝ},
    HadAtMost G t → ((univ \ S).card:ℝ) ≤ (t:ℝ)^(1+η) →
    (∀ I ∈ E, 2 ≤ I.card ∧ I.card ≤ ⌈(t:ℝ)^(2*η)⌉₊) →
    (∀ I ∈ E, (I ∩ S).card ≤ 1) →
    b ≤ 13/500 → exclusionCost ((t:ℝ)^(-b)) E ≤ 3*t →
    Restoration G S E w f r →
    Fintype.card R = t → (∀ j, r ≤ level j) →
    ∀ stamp : V → R, Set.InjOn stamp ↑S → (∀ v ∈ S, f v = level (stamp v)) →
    L*(∑ j, (level j-1)) - 10*ξ*t ≤ (∑ v ∈ S, w v) →
    total ≤ (∑ v ∈ univ \ S, w v) + (∑ v ∈ S, w v) + 8*ξ*t →
    total ≤ (L+20*ξ)*t := by
  have ht := B₀.pos
  intro V R _ _ _ G S E w f level r b total minor size lengths roots hb budget a num large
    stamp unique started selected loss
  obtain ⟨sz,bill⟩ := final_cost_finite he B₀ tiny₀ hb lengths budget
  have bound : Input t α G S E := by
    have h : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    refine ⟨minor,a.clique,size.trans (rpow_le_rpow_of_exponent_le h (by linarith)),sz,?_⟩
    linarith only [bill,Nat.cast_nonneg (α:=ℝ) (univ \ S).card]
  exact a.account (transfer V G S E bound roots _ a.dual) hd hL num large
    stamp unique started selected loss

theorem search_order_finite (he : η < 1) (hr : 0 < r)
    (hd : 0 < ξ) (hs : ξ ≤ 1) (hL : 2 ≤ L) (hu : L ≤ 11/5)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1)
    (tiny₀ : η ≤ 1/10000000000) :
    ∀ {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
      {X S Y : Finset V} {m : ℕ} {z : V → ℝ},
    LocalBound G X E m z → (X.card:ℝ) ≤ (t:ℝ)^(1+η) → S.card ≤ t → S ⊆ Y →
    (∀ u ∈ Y, ((Y.filter fun v => v ≠ u ∧ ¬G.Adj u v).card:ℝ) ≤ (t:ℝ)^(1-r/5)) →
    ∀ {σ : Type} (q : Search σ (Roots S t)) {s : σ}, q.valid univ s →
    (∀ A u, q.valid A u → ξ*t ≤ (A.card:ℝ) →
      q.target A u = 0 ∨ ∃ (I J : Finset V) (b : ℝ),
        I ⊆ positive X z ∧ Legal G E I ∧ b - ξ ≤ ∑ v ∈ I, adjusted G S L t z v ∧
        q.target A u = L*(b-1) ∧ J ⊆ S ∧ (J.card:ℝ) ≤ (t:ℝ)^(r/10) ∧
        (∀ v : ↥S, v.val ∈ J → Sum.inl v ∉ A) ∧
        ∀ v : ↥S, Sum.inl v ∈ A → (∀ x ∈ J, G.Adj x v.val) →
          2*ξ ≤ rootWeight G S t (adjusted G S L t z) I (Sum.inl v) →
          rootWeight G S t (adjusted G S L t z) I (Sum.inl v) ≤ q.reward A u (Sum.inl v)) →
    ∃ u, q.valid ∅ u ∧ q.gain s - 10*ξ*t ≤ q.gain u := by
  have rates := root_rates_finite he hr hd B₀ sx sr tiny₀
  intro V G E X S Y m z loc sz size sub deg σ q s init step
  obtain ⟨ht,e,b⟩ := rates
  refine selected_weight loc ht hd hs hL hu size ((mul_le_mul_of_nonneg_left sz (by norm_num : (0:ℝ) ≤ 1024)).trans e) q init ?_
  intro A u valid large
  rcases step A u valid large with done|⟨I,J,c,inX,ok,score,target,inside,num,old,take⟩
  · exact .inl done
  refine .inr ⟨I,J.biUnion (blocked G S t),c,inX,ok,score,target,
    rejected A J (blocked G S t) hd large b num ?_,?_⟩
  · intro x m
    exact (Nat.cast_le.mpr (blocked_size (G:=G) (t:=t) sub x)).trans (deg x (sub (inside m)))
  intro j m good amt
  cases j with
  | inl v => exact take v m (real_allowed A old m good) amt
  | inr i =>
    change 2*ξ ≤ 0 at amt
    linarith only [amt,hd]

namespace Run

theorem outcome_finite {η r ξ L : ℝ} (he : η < 1) (hr : 0 < r)
    (hd : 0 < ξ) (hs : ξ ≤ 1) (hL : 2 ≤ L) (hu : L ≤ 11/5)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1)
    (tiny₀ : η ≤ 1/10000000000) :
    ∀ (p : Plan) (Y : Names),
    p.t = t → p.L = L → p.ξ = ξ → p.r = r → p.Sound →
    (p.X.card:ℝ) ≤ (t:ℝ)^(1+η) → p.S ⊆ Y →
    Sparse p.G Y t r →
    Outcome p := by
  intro p Y et eL ed er h size sub deg
  subst t L ξ r
  obtain ⟨q,valid,score,step⟩ := policy h
  obtain ⟨init,zero⟩ := initial h
  have first : q.valid univ (start p) := by rwa [valid]
  obtain ⟨z,final,inc⟩ := search_order_finite he hr hd hs hL hu B₀ sx sr tiny₀ h.loc size h.rootSize sub deg q first
    (fun F y v _ => step F y (by rwa [← valid]))
  rw [valid] at final
  rw [score,zero,gain] at inc
  exact ⟨z,final,by linarith only [inc]⟩

theorem finish_finite {η α L ξ : ℝ} (transfer : WeightedAt L α ξ t)
    (hd : 0 < ξ) (hL : 2 ≤ L) (he : 2*η < 1/100000) (ha : η ≤ α)
    (B₀ : Budget H₀ t) (tiny₀ : η ≤ 1/10000000000) :
    ∀ p : Plan, p.t = t → p.L = L → p.ξ = ξ →
    p.m = ⌈(t:ℝ)^(2*η)⌉₊ → p.r ≤ 1 → p.Sound → HadAtMost p.G p.t →
    (p.X.card:ℝ) ≤ (t:ℝ)^(1+η) →
    ∀ z : Run p, Live ∅ z → (∃ c, Groups p.G z.stage.W z.roots z.block c) →
    p.L*(∑ j, (z.level j-1)) - 10*p.ξ*p.t ≤ mass p z.stage.A z.groups →
    (∑ v ∈ p.X, p.w v) ≤ (p.L+20*p.ξ)*p.t := by
  intro p et eL ed em hr h minor size z live groups gain
  subst t L ξ
  obtain ⟨c,g⟩ := groups
  obtain ⟨stamp,inj,started⟩ := live.clock h
  have ok := live.1
  have sep := ok.apart h
  have len := translated_bounds sep ok.whereAt ok.size
  have cost := (translated_cost sep ok.whereAt (p.base z.stage.l)).trans_le ok.ledger.cost_bound
  have level := h.exponent ok.level
  have cap : p.power z.stage.l ≤ 13/500 := by linarith only [level,hr]
  refine terminal_finite transfer hd hL he ha B₀ tiny₀ (level:=z.level) (g.contracted minor) ?_
    (fun I m => ⟨(len I m).1,(len I m).2.1.trans_eq em⟩) (fun I m => (len I m).2.2) cap cost
    (live.restoration h g) (roots_card h.rootSize) (fun j => live.2.past _ (notMem_empty j))
    stamp inj started (by rw [total_score]; exact gain) (live.total h)
  have eq := all_ordinary z.stage.A z.stage.W
  unfold ordinaryNames at eq
  rw [← card_image_of_injective _ (names_injective sep),eq]
  exact (Nat.cast_le.mpr (card_le_card ok.ordinary)).trans size

end Run

theorem earlier_named_finite {α L ξ r : ℝ} (transfer : WeightedAt L α ξ t)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1) :
    ∀ (G : SimpleGraph ℕ) (X S Y : Names) (E : Images) (z : ℕ → ℝ),
    HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    (∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊) →
    exclusionCost ((t:ℝ)^(-(r/40))) E ≤ 2*t →
    LocalBound G X E ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ z →
    ∑ v ∈ X, adjusted G S L t z v ≤ (L+20*ξ)*t := by
  obtain ⟨K,hK⟩ := int
  have hs : ξ < 1 := by linarith
  have hg : 0 < ξ*r/1000 := by positivity
  have gr : ξ*r/1000 ≤ r/1000 := by linarith only [mul_le_mul_of_nonneg_right hs.le hr.le]
  have ell : scaleExponent ξ r ≤ ξ/10000000000 := by
    unfold scaleExponent
    linarith only [mul_le_mul_of_nonneg_left cap hd.le]
  have he : 2*scaleExponent ξ r < 1/100000 := by linarith only [tiny,ell]
  have small : 2*scaleExponent ξ r < ξ*r/1000/1000 := by
    unfold scaleExponent
    linarith only [hg]
  have tiny₀ : scaleExponent ξ r ≤ 1/10000000000 := by linarith only [ell,hs]
  have bounds := search_bounds_finite hd hg gr small B₀ sx ((sx.mul sr).div (B₀.num 1000))
  have room := room_finite hd tiny B₀ sx sr
  intro G X S Y E z minor size apart degree common sub card sizes cost loc
  let p : Plan := ⟨G,X,S,z,E,L,ξ,r,t,⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊,K⟩
  have sound : p.Sound := by
    refine ⟨loc,card.trans_le (min_le_left _ _),apart.mono_left sub,hd,hK,hL,hu,hr,bounds,sizes,?_⟩
    have eq : p.base 0 = (t:ℝ)^(-(r/40)) := by simp [Plan.base,Plan.power,p]
    rw [eq]
    exact cost
  obtain ⟨z',live,gain⟩ := Run.outcome_finite (η:=scaleExponent ξ r) (by linarith only [he])
    hr hd hs.le hL hu B₀ sx sr tiny₀ p Y rfl rfl rfl rfl sound size sub degree
  exact Run.finish_finite transfer hd hL he (ell.trans ha.le) B₀ tiny₀ p rfl rfl rfl rfl cap sound minor size z' live
    (live.connect sound common apart sub card degree room) gain

theorem earlier_bound_finite {α L ξ r : ℝ} (transfer : WeightedAt L α ξ t)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      (X S Y : Finset V) (E : Multiset (Finset V)) (z : V → ℝ),
    HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    (∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊) →
    earlierCost t r E ≤ 2*t →
    LocalBound G X E ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ z →
    ∑ v ∈ X, adjusted G S L t z v ≤ (L+20*ξ)*t := by
  have ht := B₀.pos
  intro V _ G X S Y E z minor size apart degree common sub card sizes cost loc
  let e : V ↪ ℕ := ⟨fun x => (Fintype.equivFin V x).val,
    fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)⟩
  let w := Function.extend e z (fun _ => 0)
  have eq : ∀ v, w (e v) = z v := e.injective.extend_apply _ _
  have dis : Disjoint (Y.image e) (X.image e) := by
    refine disjoint_left.mpr ?_
    intro v b k
    obtain ⟨x,m,rfl⟩ := mem_image.mp b
    obtain ⟨y,l,s⟩ := mem_image.mp k
    exact disjoint_left.mp apart m (e.injective s ▸ l)
  rw [← named_score e eq]
  exact earlier_named_finite transfer hL hu hd tiny int ha hr cap B₀ sx sr _ _ _ _ _ _ (named_minor e ht minor)
    (by rwa [card_image_of_injective _ e.injective]) dis (named_sparse e degree)
    (named_common e common) (image_subset_image sub)
    (by simpa only [card_image_of_injective _ e.injective] using card)
    (named_lengths e sizes)
    ((named_cost e t (fun _ m => (sizes _ m).1) r).trans_le cost)
    (named_bound e loc eq)

end
end AHC.Earlier
