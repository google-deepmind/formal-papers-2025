module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09031.Defs
public import Papers.arxiv_2509_09031.FiniteAndCounterexamples

/-!
# Southern Border Vertices, Pervasive Subsets, and Near-Geodesics

Formalizes Sections 6.1–6.4 of Nguyen, Scott, and Seymour (*Asymptotic structure. II. Path-width
and additive quasi-isometry*, `arXiv:2509.09031v3`) under standard Lean axioms: southern border
vertices (`connected`, `connected_southernBorder_finite`), disjoint-bag upfinal/downfinal
sequences (`getupfinal`, `getdownfinal`, `getupfinal_pervasive`, `getdownfinal_pervasive`),
infinite subsets of pervasive sets (`IsUpPervasive.of_infinite_subset`,
`IsDownPervasive.of_infinite_subset`), the literal bipartite Ramsey refutation
(`not_bipartite_ramsey_literal`), and near-geodesics (`getneargeo`,
`getneargeo_with_singleton_down`).
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

/-! ### 1. Southern border vertices (Section 6.1) -/

private lemma walk_exists_adj_mem_not_mem {W : Type*} {H : SimpleGraph W} (P : Set W)
    {p q : W} (w : H.Walk p q) (hp : p ∈ P) (hq : q ∉ P) :
    ∃ u v : W, H.Adj u v ∧ u ∈ P ∧ v ∉ P := by
  induction w with
  | nil => exact absurd hp hq
  | @cons a b _ hab _ ih =>
    exact (em (b ∈ P)).elim (fun hb ↦ ih hb hq) fun hb ↦ ⟨a, b, hab, hp, hb⟩

private lemma exists_mem_compl_forall_mem_bag_of_finset {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB : H.IsLineDecomposition T B) {J : Set T}
    (hJ_init : IsInitialInterval J) {Y' : Finset W} (hY'_ne : Y'.Nonempty)
    (hY'_sub : ∀ v ∈ Y', IsSouthernBorderVertex B Jᶜ v) :
    ∃ t ∈ Jᶜ, ∀ v ∈ Y', v ∈ B t := by
  classical
  have hmem (v : W) (hv : v ∈ Y') : (∃ l ∈ Jᶜ, v ∈ B l) ∧ ∃ j ∈ J, v ∈ B j := by
    obtain ⟨⟨l, hlB, hlC⟩, hnsub⟩ := isSouthernBorderVertex_iff.mp (hY'_sub v hv)
    obtain ⟨j, hjB, hjC⟩ := Set.not_subset.mp hnsub
    simp only [mem_bagInterval_iff, Set.mem_compl_iff, not_not] at hlB hjB hjC
    exact ⟨⟨l, hlC, hlB⟩, ⟨j, hjC, hjB⟩⟩
  let f : {v : W // v ∈ Y'} → T := fun v ↦ (hmem v.1 v.2).1.choose
  let S := Y'.attach.image f
  have hS_ne : S.Nonempty := let ⟨v₀, hv₀⟩ := hY'_ne
    ⟨f ⟨v₀, hv₀⟩, Finset.mem_image_of_mem f (Finset.mem_attach _ ⟨v₀, hv₀⟩)⟩
  obtain ⟨y₀, _, hy₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  have htC : S.min' hS_ne ∈ Jᶜ := hy₀_eq ▸ (hmem y₀.1 y₀.2).1.choose_spec.1
  refine ⟨S.min' hS_ne, htC, fun v hv ↦ hB.inter_subset_of_le (le_of_lt (not_le.mp fun hle ↦
    htC ((isInitialInterval_iff J).mp hJ_init hle (hmem v hv).2.choose_spec.1)))
    (Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_attach _ ⟨v, hv⟩)))
    ⟨(hmem v hv).2.choose_spec.2, (hmem v hv).1.choose_spec.2⟩⟩

/-- Finiteness and bag-width bound for the southern border vertices of `Jᶜ`. -/
theorem connected_southernBorder_finite {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} {k : ℕ} (hB_w : H.IsLineDecompositionOfWidthLe T B k)
    {J : Set T} (hJ_init : IsInitialInterval J) :
    {v : W | IsSouthernBorderVertex B Jᶜ v}.Finite ∧
      {v : W | IsSouthernBorderVertex B Jᶜ v}.ncard ≤ k + 1 := by
  let hB_w' := isLineDecompositionOfWidthLe_iff.mp hB_w
  let Y : Set W := {v : W | IsSouthernBorderVertex B Jᶜ v}
  have hfinset (s : Finset W) (hs : (s : Set W) ⊆ Y) : s.card ≤ k + 1 := by
    by_cases hne : s.Nonempty
    · obtain ⟨t, _, ht⟩ :=
        exists_mem_compl_forall_mem_bag_of_finset hB_w'.1 hJ_init hne fun v hv ↦ hs hv
      exact ((Set.ncard_coe_finset s).symm.trans_le
        (Set.ncard_le_ncard (fun v hv ↦ ht v hv) (hB_w'.2 t).1)).trans (hB_w'.2 t).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hfin : Y.Finite := by
    by_contra hinf; obtain ⟨s, hs_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 2)
    have := hfinset s hs_sub; omega
  exact ⟨hfin, (Set.ncard_eq_toFinset_card Y hfin).trans_le
    (hfinset hfin.toFinset fun _ hx ↦ hfin.mem_toFinset.mp hx)⟩

/-- Theorem `connected`: any nontrivial initial/final partition `(J, Jᶜ)` of a nowhere-null
finite-width line-decomposition of a connected graph has a nonempty set of southern border
vertices, all contained in some bag `B t` (`t ∈ Jᶜ`). -/
theorem connected {W T : Type*} [LinearOrder T] [Nonempty T] {H : SimpleGraph W}
    {B : T → Set W} {k : ℕ} (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) {J : Set T}
    (hJ_init : IsInitialInterval J) (hJ_ne : J.Nonempty) (hL_ne : Jᶜ.Nonempty) :
    (∃ v : W, IsSouthernBorderVertex B Jᶜ v) ∧
      ∃ t ∈ Jᶜ, ∀ v : W, IsSouthernBorderVertex B Jᶜ v → v ∈ B t := by
  have hB := (isLineDecompositionOfWidthLe_iff.mp hB_w).1
  have hneB := (isNowhereNullLineDecomposition_iff.mp hB_nn).2
  let P : Set W := ⋃ t ∈ J, B t; let Q : Set W := ⋃ t ∈ Jᶜ, B t
  have hPQ_ne : (P ∩ Q).Nonempty := by
    by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hdisj
    obtain ⟨t₁, ht₁⟩ := hJ_ne; obtain ⟨t₂, ht₂⟩ := hL_ne
    obtain ⟨p, hp⟩ := hneB t₁; obtain ⟨q, hq⟩ := hneB t₂; obtain ⟨w⟩ := hH.preconnected p q
    obtain ⟨u, v, huv, huP, hvP⟩ := walk_exists_adj_mem_not_mem P w
      (Set.mem_biUnion ht₁ hp) fun hq' ↦ hdisj q ⟨hq', Set.mem_biUnion ht₂ hq⟩
    obtain ⟨t, hut, hvt⟩ := hB.exists_bag_of_adj huv
    exact (em (t ∈ J)).elim (fun htJ ↦ hvP (Set.mem_biUnion htJ hvt))
      fun htJ ↦ hdisj u ⟨huP, Set.mem_biUnion htJ hut⟩
  obtain ⟨v₀, hv₀P, hv₀Q⟩ := hPQ_ne
  obtain ⟨t₁, ht₁J, hv₀t₁⟩ := Set.mem_iUnion₂.mp hv₀P
  obtain ⟨t₂, ht₂C, hv₀t₂⟩ := Set.mem_iUnion₂.mp hv₀Q
  have hv₀_border : IsSouthernBorderVertex B Jᶜ v₀ := (isSouthernBorderVertex_iff).mpr
    ⟨⟨t₂, mem_bagInterval_iff.mpr hv₀t₂, ht₂C⟩,
      fun hsub ↦ hsub (mem_bagInterval_iff.mpr hv₀t₁) ht₁J⟩
  obtain ⟨hY_fin, _⟩ := connected_southernBorder_finite hB_w hJ_init
  obtain ⟨t, htC, ht_sub⟩ := exists_mem_compl_forall_mem_bag_of_finset hB hJ_init
    ⟨v₀, hY_fin.mem_toFinset.mpr hv₀_border⟩ fun v hv ↦ hY_fin.mem_toFinset.mp hv
  exact ⟨⟨v₀, hv₀_border⟩, t, htC, fun v hv ↦ ht_sub v (hY_fin.mem_toFinset.mpr hv)⟩

/-! ### 2. Upfinal and downfinal sequences (Section 6.2) -/

private lemma isNowhereNull_orderDual {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB_nn : H.IsNowhereNullLineDecomposition T B) :
    H.IsNowhereNullLineDecomposition Tᵒᵈ (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) :=
  isNowhereNullLineDecomposition_iff.mpr
    ⟨(isNowhereNullLineDecomposition_iff.mp hB_nn).1.orderDual,
      fun t ↦ (isNowhereNullLineDecomposition_iff.mp hB_nn).2 (OrderDual.ofDual t)⟩

private lemma isUpPervasive_orderDual_iff {W T : Type*} [LinearOrder T]
    {B : T → Set W} {X : Set W} :
    IsUpPervasive (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) X ↔ IsDownPervasive B X := by
  rw [isUpPervasive_iff, isDownPervasive_iff]
  have heq (t : Tᵒᵈ) : (⋃ t' ≤ t, B (OrderDual.ofDual t')) = ⋃ s ≥ OrderDual.ofDual t, B s :=
    Set.ext fun _ ↦ ⟨fun h ↦ let ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp h
      Set.mem_iUnion₂.mpr ⟨_, OrderDual.ofDual_le_ofDual.mp hs, hx⟩, fun h ↦
      let ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp h
      Set.mem_iUnion₂.mpr ⟨OrderDual.toDual s, OrderDual.ofDual_le_ofDual.mpr hs, hx⟩⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t ↦ let ⟨t', ht', h⟩ := h1 (OrderDual.toDual t)
      ⟨OrderDual.ofDual t', OrderDual.toDual_le_toDual.mp ht', h⟩,
    fun t ↦ by simpa [heq (OrderDual.toDual t)] using h2 (OrderDual.toDual t)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun t ↦ let ⟨t', ht', h⟩ := h1 (OrderDual.ofDual t)
      ⟨OrderDual.toDual t', OrderDual.ofDual_le_ofDual.mp ht', h⟩,
    fun t ↦ by rw [heq t]; exact h2 (OrderDual.ofDual t)⟩⟩

private lemma isUpfinal_orderDual_iff {T : Type*} [LinearOrder T] {S : Set T} :
    IsUpfinal (OrderDual.ofDual ⁻¹' S) ↔ IsDownfinal S := by
  rw [isUpfinal_iff, isDownfinal_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t ↦ let ⟨y, hy, hty⟩ := h1 (OrderDual.toDual t)
      ⟨OrderDual.ofDual y, hy, OrderDual.toDual_le_toDual.mp hty⟩,
    fun t ↦ (h2 (OrderDual.toDual t)).preimage OrderDual.toDual.injective.injOn⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun t ↦ let ⟨y, hy, hyt⟩ := h1 (OrderDual.ofDual t)
      ⟨OrderDual.toDual y, hy, OrderDual.ofDual_le_ofDual.mp hyt⟩,
    fun t ↦ (h2 (OrderDual.ofDual t)).preimage OrderDual.ofDual.injective.injOn⟩⟩

private lemma isUpperOpen_orderDual_iff {W T : Type*} [LinearOrder T] {B : T → Set W} :
    IsUpperOpen (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) ↔ IsLowerOpen B := by
  rw [isUpperOpen_iff, isLowerOpen_iff]; simp only [isUpPervasive_orderDual_iff]

/-- Every finite set `X` meeting `B t'` for arbitrarily large `t'` contains a singleton
up-pervasive vertex. -/
theorem exists_singleton_isUpPervasive_of_finite {W T : Type*} [LinearOrder T] [Nonempty T]
    {B : T → Set W} {X : Set W} (hX_fin : X.Finite)
    (hX_cov : ∀ t : T, ∃ t' : T, t ≤ t' ∧ (X ∩ B t').Nonempty) :
    ∃ x ∈ X, IsUpPervasive B {x} := by
  classical
  by_contra hnone; push Not at hnone
  have hbound (x : W) (hx : x ∈ X) : ∃ tx : T, ∀ t' : T, tx ≤ t' → x ∉ B t' := by
    by_contra hcon; push Not at hcon
    exact hnone x hx (isUpPervasive_iff.mpr ⟨fun t ↦ let ⟨t', ht', hx'⟩ := hcon t
      ⟨t', ht', x, rfl, hx'⟩, fun _ ↦ (Set.finite_singleton x).inter_of_left _⟩)
  have hSne : hX_fin.toFinset.Nonempty := let ⟨t₀⟩ := ‹Nonempty T›
    let ⟨_, _, x, hxX, _⟩ := hX_cov t₀; ⟨x, hX_fin.mem_toFinset.mpr hxX⟩
  let f : W → T := fun x ↦ if hx : x ∈ X then (hbound x hx).choose else Classical.arbitrary T
  let M : T := (hX_fin.toFinset.image f).max' (hSne.image f)
  obtain ⟨t', htM, x, hxX, hxB⟩ := hX_cov M
  have hf_eq : f x = (hbound x hxX).choose := by simp [f, hxX]
  exact (hbound x hxX).choose_spec t' (hf_eq ▸ (Finset.le_max' _ _
    (Finset.mem_image_of_mem f (hX_fin.mem_toFinset.mpr hxX))).trans htM) hxB

/-- Dual of `exists_singleton_isUpPervasive_of_finite` for down-pervasive singletons. -/
theorem exists_singleton_isDownPervasive_of_finite {W T : Type*} [LinearOrder T] [Nonempty T]
    {B : T → Set W} {X : Set W} (hX_fin : X.Finite)
    (hX_cov : ∀ t : T, ∃ t' : T, t' ≤ t ∧ (X ∩ B t').Nonempty) :
    ∃ x ∈ X, IsDownPervasive B {x} :=
  let ⟨x, hxX, hx_up⟩ := exists_singleton_isUpPervasive_of_finite (T := Tᵒᵈ) hX_fin fun t ↦
    let ⟨t', ht', hne⟩ := hX_cov (OrderDual.ofDual t)
    ⟨OrderDual.toDual t', OrderDual.ofDual_le_ofDual.mp ht', hne⟩
  ⟨x, hxX, isUpPervasive_orderDual_iff.mp hx_up⟩

private structure UpfinalPrefix {W T : Type*} [LinearOrder T]
    (B : T → Set W) (t₀ : T) (n : ℕ) where
  vals : Fin (n + 1) → T
  zero_eq : vals 0 = t₀
  strictMono : StrictMono vals
  pairwise_disjoint : Pairwise fun a b ↦ Disjoint (B (vals a)) (B (vals b))
  covers_Icc : ∀ t : T, t₀ ≤ t → t ≤ vals (Fin.last n) →
    ∃ h : Fin (n + 1), (B t ∩ B (vals h)).Nonempty

private def upfinalJtilde {W T ι : Type*} [LinearOrder T] (B : T → Set W) (t₀ : T)
    (f : ι → T) : Set T :=
  {t : T | t < t₀} ∪ {t : T | t₀ ≤ t ∧ ∃ h : ι, (B t ∩ B (f h)).Nonempty}

private lemma upfinalJtilde_isInitialInterval {W T ι : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB : H.IsLineDecomposition T B) {t₀ : T} {f : ι → T}
    (hcov : ∀ t i, t₀ ≤ t → t ≤ f i → ∃ j : ι, (B t ∩ B (f j)).Nonempty) :
    IsInitialInterval (upfinalJtilde B t₀ f) := by
  rw [isInitialInterval_iff]; intro a b hab hb
  by_cases ha : a < t₀; · exact Or.inl ha
  have hat₀ : t₀ ≤ a := not_lt.mp ha
  rcases hb with hb_lt | ⟨_, h, x, hxb, hxh⟩
  · exact absurd (hat₀.trans hab) (not_le_of_gt hb_lt)
  · exact Or.inr ⟨hat₀, if hah : a ≤ f h then hcov a h hat₀ hah else
      ⟨h, x, hB.inter_subset_of_le (not_le.mp hah).le hab ⟨hxh, hxb⟩, hxh⟩⟩

private noncomputable def getupfinalStep {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} {k : ℕ} (hH : H.Connected)
    (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hopen : IsUpperOpen B) (t₀ : T)
    (n : ℕ) (p : UpfinalPrefix B t₀ n) :
    {p' : UpfinalPrefix B t₀ (n + 1) // (∀ h : Fin (n + 1), p'.vals h.castSucc = p.vals h) ∧
      ∀ v : W, IsSouthernBorderVertex B (upfinalJtilde B t₀ p.vals)ᶜ v →
        v ∈ B (p'.vals (Fin.last (n + 1)))} := by
  have hB := (isLineDecompositionOfWidthLe_iff.mp hB_w).1
  have hJ_init := upfinalJtilde_isInitialInterval hB fun t h ht0 hth ↦
    p.covers_Icc t ht0 (hth.trans (p.strictMono.monotone (Fin.le_last h)))
  have hJ_ne : (upfinalJtilde B t₀ p.vals).Nonempty := ⟨t₀, Or.inr ⟨le_rfl, 0,
    by rw [p.zero_eq, Set.inter_self]; exact (isNowhereNullLineDecomposition_iff.mp hB_nn).2 t₀⟩⟩
  have hL_ne : (upfinalJtilde B t₀ p.vals)ᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    obtain ⟨x, _, hx⟩ := exists_singleton_isUpPervasive_of_finite
      (Set.finite_iUnion fun h ↦ ((isLineDecompositionOfWidthLe_iff.mp hB_w).2 (p.vals h)).1)
      fun t ↦ (hemp ▸ Set.mem_univ (max t t₀)).elim
        (fun hlt ↦ absurd (le_max_right t t₀) (not_le_of_gt hlt))
        fun ⟨_, h, x, hxt', hxh⟩ ↦ ⟨max t t₀, le_max_left t t₀, x,
          Set.mem_iUnion.mpr ⟨h, hxh⟩, hxt'⟩
    exact (isUpperOpen_iff _).mp hopen x hx
  have hconn := connected hH hB_nn hB_w hJ_init hJ_ne hL_ne
  let t_next : T := hconn.2.choose
  have ht_next_C : t_next ∈ (upfinalJtilde B t₀ p.vals)ᶜ := hconn.2.choose_spec.1
  have ht_next_sub := hconn.2.choose_spec.2
  have ht_next_ge : t₀ ≤ t_next := not_lt.mp fun hlt ↦ ht_next_C (Or.inl hlt)
  have ht_next_disj (h : Fin (n + 1)) : Disjoint (B t_next) (B (p.vals h)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ ht_next_C (Or.inr ⟨ht_next_ge, h, x, hx1, hx2⟩)
  have hlast_lt : p.vals (Fin.last n) < t_next := by
    by_contra hle; obtain ⟨h, x, hx1, hx2⟩ := p.covers_Icc t_next ht_next_ge (not_lt.mp hle)
    exact (ht_next_disj h).notMem_of_mem_left hx1 hx2
  let vals' : Fin (n + 2) → T := Fin.snoc p.vals t_next
  have hcast (i : Fin (n + 1)) : vals' i.castSucc = p.vals i :=
    Fin.snoc_castSucc (α := fun _ ↦ T) t_next p.vals i
  have hlast : vals' (Fin.last (n + 1)) = t_next := Fin.snoc_last (α := fun _ ↦ T) t_next p.vals
  have hmono' : StrictMono vals' := fun a b hab ↦ by
    cases a using Fin.lastCases with
    | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
    | cast i => cases b using Fin.lastCases with
      | last => rw [hcast, hlast]; exact (p.strictMono.monotone (Fin.le_last i)).trans_lt hlast_lt
      | cast j => rw [hcast, hcast]; exact p.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)
  have hdisj' : Pairwise fun a b ↦ Disjoint (B (vals' a)) (B (vals' b)) := fun a b hab ↦ by
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact absurd rfl hab
    · simp only [hlast, hcast]; exact ht_next_disj _
    · simp only [hlast, hcast]; exact (ht_next_disj _).symm
    · simp only [hcast]; exact p.pairwise_disjoint fun h ↦ hab (congrArg Fin.castSucc h)
  have hcov' : ∀ t : T, t₀ ≤ t → t ≤ vals' (Fin.last (n + 1)) →
      ∃ h : Fin (n + 2), (B t ∩ B (vals' h)).Nonempty := fun t ht0 htt ↦ by
    rw [hlast] at htt; by_cases htJ : t ∈ upfinalJtilde B t₀ p.vals
    · rcases htJ with hlt | ⟨_, h, hne⟩
      · exact absurd ht0 (not_le_of_gt hlt)
      · exact ⟨h.castSucc, by rwa [hcast]⟩
    · obtain ⟨v₀, hv₀⟩ := hconn.1
      obtain ⟨j, hjB, hjC⟩ := Set.not_subset.mp (isSouthernBorderVertex_iff.mp hv₀).2
      simp only [mem_bagInterval_iff, Set.mem_compl_iff, not_not] at hjB hjC
      exact ⟨Fin.last (n + 1), v₀, hB.inter_subset_of_le (not_lt.mp fun hle ↦
        htJ ((isInitialInterval_iff _).mp hJ_init hle.le hjC)) htt ⟨hjB, ht_next_sub v₀ hv₀⟩,
        hlast ▸ ht_next_sub v₀ hv₀⟩
  exact ⟨⟨vals', (hcast 0).trans p.zero_eq, hmono', hdisj', hcov'⟩, hcast,
    fun v hv ↦ by dsimp; rw [hlast]; exact ht_next_sub v hv⟩

/-- Theorem `getupfinal`: an upper-open nowhere-null finite-width line-decomposition of a
connected graph admits a strictly increasing sequence `seq` from `t₀` with pairwise disjoint bags
covering `[t₀, ∞)` up to `≤ 2` bags per `t`, yielding countable upfinal and up-pervasive sets. -/
theorem getupfinal {W T : Type*} [LinearOrder T] [Nonempty T] {H : SimpleGraph W}
    {B : T → Set W} {k : ℕ} (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hopen : IsUpperOpen B) (t₀ : T) :
    ∃ seq : ℕ → T, seq 0 = t₀ ∧ StrictMono seq ∧
      Pairwise (fun i j ↦ Disjoint (B (seq i)) (B (seq j))) ∧
      (∀ t : T, t₀ ≤ t → ∃ i : ℕ, (B t ∩ B (seq i)).Nonempty) ∧
      (∀ t : T, {i : ℕ | (B t ∩ B (seq i)).Nonempty}.Finite ∧
        {i : ℕ | (B t ∩ B (seq i)).Nonempty}.ncard ≤ 2) ∧
      (∀ t : T, {i : ℕ | seq i ≤ t}.Finite) ∧ IsUpfinal (Set.range seq) ∧
      (Set.range seq).Countable ∧ IsUpPervasive B (⋃ i : ℕ, B (seq i)) ∧
      (⋃ i : ℕ, B (seq i)).Countable ∧ (⋃ i : ℕ, B (seq i)).Infinite := by
  have hB := (isLineDecompositionOfWidthLe_iff.mp hB_w).1
  have hneB := (isNowhereNullLineDecomposition_iff.mp hB_nn).2
  have hfinB (t : T) := ((isLineDecompositionOfWidthLe_iff.mp hB_w).2 t).1
  let p0 : UpfinalPrefix B t₀ 0 := ⟨fun _ ↦ t₀, rfl, fun _ _ h ↦ absurd h (by omega),
    fun _ _ h ↦ absurd (Fin.ext (by omega)) h, fun t ht0 htt ↦
      ⟨0, by rw [le_antisymm htt ht0, Set.inter_self]; exact hneB t₀⟩⟩
  let step : ∀ n : ℕ, UpfinalPrefix B t₀ n :=
    Nat.rec p0 fun n p ↦ (getupfinalStep hH hB_nn hB_w hopen t₀ n p).1
  let seq : ℕ → T := fun n ↦ (step n).vals (Fin.last n)
  have hseq_eq : ∀ m k (hk : k < m + 1), (step m).vals ⟨k, hk⟩ = seq k := fun m ↦ by
    induction m with
    | zero => intro k hk; cases k with | zero => rfl | succ => omega
    | succ m ih =>
      intro k hk; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact ((getupfinalStep hH hB_nn hB_w hopen t₀ m (step m)).2.1 ⟨k, hlt⟩).trans (ih k hlt)
      · rfl
  have hseq0 : seq 0 = t₀ := (step 0).zero_eq
  have hmono : StrictMono seq := fun i j hij ↦ by
    rw [← hseq_eq j i (by omega), ← hseq_eq j j (by omega)]
    exact (step j).strictMono (Fin.mk_lt_mk.mpr hij)
  have hdisj : Pairwise fun i j ↦ Disjoint (B (seq i)) (B (seq j)) := fun i j hij ↦ by
    dsimp only; rw [← hseq_eq (max i j) i (by omega), ← hseq_eq (max i j) j (by omega)]
    exact (step (max i j)).pairwise_disjoint (fun h ↦ hij (by simpa using congrArg Fin.val h))
  have hatmost2 (t : T) : {i : ℕ | (B t ∩ B (seq i)).Nonempty}.Finite ∧
      {i : ℕ | (B t ∩ B (seq i)).Nonempty}.ncard ≤ 2 := by
    let Iset : Set ℕ := {i : ℕ | (B t ∩ B (seq i)).Nonempty}
    change Iset.Finite ∧ Iset.ncard ≤ 2
    by_cases hne : Iset.Nonempty
    · classical
      let h₀ := Nat.find hne
      have hsub : Iset ⊆ ({h₀, h₀ + 1} : Set ℕ) := fun j hj ↦ by
        have hle := Nat.find_min' hne hj; by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        obtain ⟨⟨_, hxt, hxh⟩, ⟨_, hyt, hyj⟩⟩ := And.intro (Nat.find_spec hne) hj
        exact (le_total t (seq (h₀ + 1))).elim
          (fun h ↦ (hdisj (by omega : h₀ + 1 ≠ j)).notMem_of_mem_left
            (hB.inter_subset_of_le h (hmono (by omega : h₀ + 1 < j)).le ⟨hyt, hyj⟩) hyj)
          fun h ↦ (hdisj (Nat.lt_succ_self h₀).ne).notMem_of_mem_left hxh
            (hB.inter_subset_of_le (hmono (Nat.lt_succ_self h₀)).le h ⟨hxh, hxt⟩)
      exact ⟨(Set.toFinite _).subset hsub, (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le h₀ {h₀ + 1}).trans (by simp))⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  have hcov : ∀ t : T, t₀ ≤ t → ∃ i : ℕ, (B t ∩ B (seq i)).Nonempty := by
    let Jtilde : Set T := upfinalJtilde B t₀ seq
    have hJ_init : IsInitialInterval Jtilde :=
      upfinalJtilde_isInitialInterval hB fun t i ht0 hti ↦ by
        rw [← hseq_eq i i (Nat.lt_succ_self i)] at hti
        obtain ⟨h, _⟩ := (step i).covers_Icc t ht0 hti
        exact ⟨h.1, by rwa [← hseq_eq i h.1 h.2]⟩
    have hJ_ne : Jtilde.Nonempty :=
      ⟨t₀, Or.inr ⟨le_rfl, 0, by rw [hseq0, Set.inter_self]; exact hneB t₀⟩⟩
    by_contra hnot; push Not at hnot; obtain ⟨tbad, htbad_ge, htbad_empty⟩ := hnot
    have hL_ne : Jtildeᶜ.Nonempty := ⟨tbad, fun hmem ↦ hmem.elim
      (fun hlt ↦ absurd htbad_ge (not_le_of_gt hlt))
      fun ⟨_, i, x, hx1, hx2⟩ ↦ Set.not_nonempty_iff_eq_empty.mpr (htbad_empty i) ⟨x, hx1, hx2⟩⟩
    obtain ⟨⟨y, hy⟩, tstar, htstarC, htstar_sub⟩ := connected hH hB_nn hB_w hJ_init hJ_ne hL_ne
    have hytstar := htstar_sub y hy
    have htstar_ge : t₀ ≤ tstar := not_lt.mp fun h ↦ htstarC (.inl h)
    obtain ⟨s, hsB, hsC⟩ := Set.not_subset.mp (isSouthernBorderVertex_iff.mp hy).2
    simp only [mem_bagInterval_iff, Set.mem_compl_iff, not_not] at hsB hsC
    rcases hsC with hslt | ⟨hst₀, i, _⟩
    · exact htstarC (Or.inr ⟨htstar_ge, 0, y, hytstar,
        by simpa [hseq0] using hB.inter_subset_of_le hslt.le htstar_ge ⟨hsB, hytstar⟩⟩)
    · have hJsub : upfinalJtilde B t₀ (step i).vals ⊆ Jtilde :=
        fun u hu ↦ hu.imp id fun ⟨hu0, h, hne⟩ ↦ ⟨hu0, h.1, by rwa [← hseq_eq i h.1 h.2]⟩
      exact htstarC (Or.inr ⟨htstar_ge, i + 1, y, hytstar, by
        rw [← hseq_eq (i + 1) (i + 1) (Nat.lt_succ_self (i + 1))]
        refine (getupfinalStep hH hB_nn hB_w hopen t₀ i (step i)).2.2 y
          ((isSouthernBorderVertex_iff).mpr ⟨⟨tstar, mem_bagInterval_iff.mpr hytstar,
            fun hmem ↦ htstarC (hJsub hmem)⟩, fun hsub ↦ hsub (mem_bagInterval_iff.mpr hsB)
              (Or.inr ⟨hst₀, ⟨i, Nat.lt_succ_self i⟩,
                by rwa [hseq_eq i i (Nat.lt_succ_self i)]⟩)⟩)⟩)
  have hfin_le (t : T) : {i : ℕ | seq i ≤ t}.Finite := by
    obtain ⟨i₀, _, hxt, hxi⟩ := hcov (max t t₀) (le_max_right t t₀)
    refine (Set.finite_le_nat i₀).subset fun j hj ↦ not_lt.mp fun hlt ↦
      (hdisj hlt.ne).notMem_of_mem_left hxi
        (hB.inter_subset_of_le (hmono hlt).le (hj.trans (le_max_left t t₀)) ⟨hxi, hxt⟩)
  have hex_gt (t : T) : ∃ j : ℕ, t < seq j := by
    by_contra hnone; push Not at hnone
    exact Set.infinite_univ ((Set.eq_univ_iff_forall.mpr hnone : {i | seq i ≤ t} = _) ▸ hfin_le t)
  have hupfinal : IsUpfinal (Set.range seq) := (isUpfinal_iff _).mpr
    ⟨fun t ↦ let ⟨j, hj⟩ := hex_gt t; ⟨seq j, ⟨j, rfl⟩, hj.le⟩, fun t ↦
      ((hfin_le t).image seq).subset fun _ ⟨⟨i, hi⟩, hy⟩ ↦
        ⟨i, by dsimp; rw [hi]; exact hy.le, hi⟩⟩
  have hperv : IsUpPervasive B (⋃ i : ℕ, B (seq i)) := (isUpPervasive_iff).mpr
    ⟨fun t ↦ let ⟨i, x, hxt, hxi⟩ := hcov (max t t₀) (le_max_right t t₀)
        ⟨max t t₀, le_max_left t t₀, x, Set.mem_iUnion.mpr ⟨i, hxi⟩, hxt⟩, fun t ↦ by
      obtain ⟨j, hj⟩ := hex_gt t
      refine ((Set.finite_le_nat j).biUnion fun i _ ↦ hfinB (seq i)).subset fun x ⟨hx1, hx2⟩ ↦ ?_
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx1
      simp only [Set.mem_iUnion, exists_prop] at hx2; obtain ⟨t', ht', hxt'⟩ := hx2
      exact (em (i ≤ j)).elim (fun hij ↦ Set.mem_biUnion hij hxi) fun hij ↦ absurd hxi
        ((hdisj (not_le.mp hij).ne).notMem_of_mem_left
          (hB.inter_subset_of_le (ht'.trans hj.le) (hmono (not_le.mp hij)).le ⟨hxt', hxi⟩))⟩
  exact ⟨seq, hseq0, hmono, hdisj, hcov, hatmost2, hfin_le, hupfinal,
    Set.countable_range seq, hperv, Set.countable_iUnion fun i ↦ (hfinB (seq i)).countable,
    Set.infinite_of_injective_forall_mem (f := fun i ↦ (hneB (seq i)).choose)
      (fun i j hij ↦ by_contra fun hne ↦ (hdisj hne).notMem_of_mem_left
        (hneB (seq i)).choose_spec
        (by dsimp only at hij; rw [hij]; exact (hneB (seq j)).choose_spec))
      fun i ↦ Set.mem_iUnion.mpr ⟨i, (hneB (seq i)).choose_spec⟩⟩

/-- Corollary of `getupfinal`: existence of countably infinite up-pervasive and upfinal sets. -/
theorem getupfinal_pervasive {W T : Type*} [LinearOrder T] [Nonempty T] {H : SimpleGraph W}
    {B : T → Set W} {k : ℕ} (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hopen : IsUpperOpen B) (t₀ : T) :
    (∃ Y : Set W, Y.Countable ∧ Y.Infinite ∧ IsUpPervasive B Y) ∧
      (∃ S : Set T, S.Countable ∧ S.Infinite ∧ IsUpfinal S) :=
  let ⟨seq, _, hmono, _, _, _, _, hup, hScnt, hperv, hYcnt, hYinf⟩ :=
    getupfinal hH hB_nn hB_w hopen t₀
  ⟨⟨⋃ i : ℕ, B (seq i), hYcnt, hYinf, hperv⟩,
    ⟨Set.range seq, hScnt, Set.infinite_range_of_injective hmono.injective, hup⟩⟩

/-- Dual of `getupfinal` for lower-open line-decompositions. -/
theorem getdownfinal {W T : Type*} [LinearOrder T] [Nonempty T] {H : SimpleGraph W}
    {B : T → Set W} {k : ℕ} (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hopen : IsLowerOpen B) (t₀ : T) :
    ∃ seq : ℕ → T, seq 0 = t₀ ∧ StrictAnti seq ∧
      Pairwise (fun i j ↦ Disjoint (B (seq i)) (B (seq j))) ∧
      (∀ t : T, t ≤ t₀ → ∃ i : ℕ, (B t ∩ B (seq i)).Nonempty) ∧
      (∀ t : T, {i : ℕ | (B t ∩ B (seq i)).Nonempty}.Finite ∧
        {i : ℕ | (B t ∩ B (seq i)).Nonempty}.ncard ≤ 2) ∧
      (∀ t : T, {i : ℕ | t ≤ seq i}.Finite) ∧ IsDownfinal (Set.range seq) ∧
      (Set.range seq).Countable ∧ IsDownPervasive B (⋃ i : ℕ, B (seq i)) ∧
      (⋃ i : ℕ, B (seq i)).Countable ∧ (⋃ i : ℕ, B (seq i)).Infinite := by
  obtain ⟨seq', h0, hmono, hdisj, hcov, hatmost2, hfin_le, hup, _, hperv, hUcnt, hUinf⟩ :=
    getupfinal hH (isNowhereNull_orderDual hB_nn) hB_w.orderDual
      (isUpperOpen_orderDual_iff.mpr hopen) (OrderDual.toDual t₀)
  let seq : ℕ → T := fun i ↦ OrderDual.ofDual (seq' i)
  have heq : OrderDual.ofDual ⁻¹' Set.range seq = Set.range seq' := by
    ext x; simp [seq, OrderDual.ofDual.injective.eq_iff]
  exact ⟨seq, h0, fun i j hij ↦ OrderDual.toDual_lt_toDual.mp (hmono hij), hdisj,
    fun t ht ↦ hcov (OrderDual.toDual t) (OrderDual.toDual_le_toDual.mpr ht),
    fun t ↦ hatmost2 (OrderDual.toDual t), fun t ↦ hfin_le (OrderDual.toDual t),
    isUpfinal_orderDual_iff.mp (heq.symm ▸ hup), Set.countable_range seq,
    isUpPervasive_orderDual_iff.mp hperv, hUcnt, hUinf⟩

/-- Corollary of `getdownfinal`: existence of a countably infinite down-pervasive set in `W` and
a countably infinite downfinal set in `T` when `B` is lower-open. -/
theorem getdownfinal_pervasive {W T : Type*} [LinearOrder T] [Nonempty T] {H : SimpleGraph W}
    {B : T → Set W} {k : ℕ} (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hopen : IsLowerOpen B) (t₀ : T) :
    (∃ Y : Set W, Y.Countable ∧ Y.Infinite ∧ IsDownPervasive B Y) ∧
      (∃ S : Set T, S.Countable ∧ S.Infinite ∧ IsDownfinal S) :=
  let ⟨seq, _, hanti, _, _, _, _, hdown, hScnt, hperv, hYcnt, hYinf⟩ :=
    getdownfinal hH hB_nn hB_w hopen t₀
  ⟨⟨⋃ i : ℕ, B (seq i), hYcnt, hYinf, hperv⟩,
    ⟨Set.range seq, hScnt, Set.infinite_range_of_injective hanti.injective, hdown⟩⟩

/-! ### 3. Infinite subsets of pervasive sets (Section 6.3) -/

/-- Theorem `subset`: every infinite subset of an up-pervasive set is up-pervasive. -/
theorem IsUpPervasive.of_infinite_subset {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB : H.IsLineDecomposition T B) {X X' : Set W}
    (hX : IsUpPervasive B X) (hsub : X' ⊆ X) (hinf : X'.Infinite) :
    IsUpPervasive B X' := by
  rw [isUpPervasive_iff] at hX ⊢
  refine ⟨fun t ↦ ?_, fun t ↦ (hX.2 t).subset (Set.inter_subset_inter_left _ hsub)⟩
  by_contra hnone; push Not at hnone
  refine hinf ((hX.2 t).subset fun x hx ↦ ⟨hsub hx, ?_⟩)
  obtain ⟨t', hxt'⟩ := hB.exists_mem_of_vertex x
  exact Set.mem_iUnion.mpr ⟨t', Set.mem_iUnion.mpr ⟨not_lt.mp fun hlt ↦
    Set.not_nonempty_iff_eq_empty.mpr (hnone t' hlt.le) ⟨x, hx, hxt'⟩, hxt'⟩⟩

/-- Dual of `IsUpPervasive.of_infinite_subset` for down-pervasive sets. -/
theorem IsDownPervasive.of_infinite_subset {W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB : H.IsLineDecomposition T B) {X X' : Set W}
    (hX : IsDownPervasive B X) (hsub : X' ⊆ X) (hinf : X'.Infinite) :
    IsDownPervasive B X' :=
  isUpPervasive_orderDual_iff.mp
    ((isUpPervasive_orderDual_iff.mpr hX).of_infinite_subset hB.orderDual hsub hinf)

/-- In an upper-open decomposition on a nonempty linear order, every up-pervasive set is
infinite. -/
theorem IsUpPervasive.infinite_of_isUpperOpen {W T : Type*} [LinearOrder T] [Nonempty T]
    {B : T → Set W} {X : Set W} (hX : IsUpPervasive B X) (hopen : IsUpperOpen B) :
    X.Infinite := fun hfin ↦
  let ⟨x, _, hx⟩ := exists_singleton_isUpPervasive_of_finite hfin (isUpPervasive_iff.mp hX).1
  (isUpperOpen_iff B).mp hopen x hx

/-- In a lower-open decomposition on a nonempty linear order, every down-pervasive set is
infinite. -/
theorem IsDownPervasive.infinite_of_isLowerOpen {W T : Type*} [LinearOrder T] [Nonempty T]
    {B : T → Set W} {X : Set W} (hX : IsDownPervasive B X) (hopen : IsLowerOpen B) :
    X.Infinite := fun hfin ↦
  let ⟨x, _, hx⟩ := exists_singleton_isDownPervasive_of_finite hfin (isDownPervasive_iff.mp hX).1
  (isLowerOpen_iff B).mp hopen x hx

/-! ### 4. Bipartite Ramsey refutation and `getneargeo` (Section 6.4) -/

/-- Counterexample refuting the literal infinite bipartite Ramsey claim: coloring `(m, n) : ℕ × ℕ`
by `0` if `m ≤ n` and `1` otherwise admits no monochromatic product of two infinite sets. -/
theorem not_bipartite_ramsey_literal :
    ¬ ∀ (c : ℕ → ℕ → Fin 2), ∃ (A' B' : Set ℕ) (k : Fin 2),
      A'.Infinite ∧ B'.Infinite ∧ ∀ a ∈ A', ∀ b ∈ B', c a b = k := by
  intro h; obtain ⟨A', B', k, hA, hB, hc⟩ := h (fun m n ↦ if m ≤ n then 0 else 1)
  fin_cases k
  · obtain ⟨b, hb⟩ := hB.nonempty
    obtain ⟨a, haA, ha⟩ := (hA.sdiff (Set.finite_le_nat b)).nonempty
    have hv := hc a haA b hb; simp [not_le.mp (by simpa using ha : ¬ a ≤ b)] at hv
  · obtain ⟨a, ha⟩ := hA.nonempty
    obtain ⟨b, hbB, hb⟩ := (hB.sdiff (Set.finite_le_nat a)).nonempty
    have hv := hc a ha b hbB; simp [(not_le.mp (by simpa using hb : ¬ b ≤ a)).le] at hv

private lemma walk_subwalk_length {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
  induction p with
  | nil =>
    intro i j hij hj; simp only [Walk.length_nil] at hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact ⟨.nil, rfl⟩
  | @cons a _ _ hab tail ih =>
    intro i j hij hj; rcases i with _ | i <;> rcases j with _ | j
    · exact ⟨.nil, rfl⟩
    · obtain ⟨q, hq⟩ := ih (Nat.zero_le j) (Nat.le_of_succ_le_succ hj)
      let w : G.Walk a (tail.getVert j) := Walk.cons hab (q.copy (Walk.getVert_zero tail) rfl)
      have hw : w.length = j + 1 - 0 := by rw [Walk.length_cons, Walk.length_copy, hq]; omega
      exact ⟨w, hw⟩
    · omega
    · obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hj)
      exact ⟨q, by simpa [Nat.succ_sub_succ] using hq⟩

private lemma walk_to_indexedGeodesic {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : (p.length : ℕ∞) = G.edist u v) :
    ∃ (I : Set ℤ) (P : IndexedPath G I),
      IsIndexedGeodesic P ∧ ∀ x ∈ p.support, x ∈ Set.range P.vert := by
  let n : ℕ := p.length; let I : Set ℤ := {i : ℤ | 0 ≤ i ∧ i ≤ (n : ℤ)}
  have hed {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
      G.edist (p.getVert a) (p.getVert b) = ((b - a : ℕ) : ℕ∞) := by
    obtain ⟨q2, hq2⟩ := walk_subwalk_length p hab hbn
    have hupper : G.edist (p.getVert a) (p.getVert b) ≤ ((b - a : ℕ) : ℕ∞) :=
      (edist_le q2).trans_eq (by simp [hq2])
    obtain ⟨d, hd⟩ :=
      ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hupper)
    obtain ⟨q1, hq1⟩ := walk_subwalk_length p (Nat.zero_le a) (hab.trans hbn)
    obtain ⟨q3, hq3⟩ := walk_subwalk_length p hbn le_rfl
    have htri : (n : ℕ∞) ≤ (a : ℕ∞) + ((d : ℕ∞) + ((n - b : ℕ) : ℕ∞)) :=
      (hp.trans_le (SimpleGraph.edist_triangle.trans
        (add_le_add le_rfl SimpleGraph.edist_triangle))).trans (by
          rw [← hd]
          exact add_le_add (by simpa [Walk.getVert_zero, hq1] using edist_le q1)
            (add_le_add le_rfl (by simpa [n, Walk.getVert_length, hq3] using edist_le q3)))
    have hsum : n ≤ a + (d + (n - b)) := by exact_mod_cast htri
    have hd_le : d ≤ b - a := by exact_mod_cast (hd.symm ▸ hupper : (d : ℕ∞) ≤ _)
    rw [← hd, show d = b - a by omega]
  have hed_any (i j : I) : G.edist (p.getVert i.1.toNat) (p.getVert j.1.toNat) =
      (Int.natAbs (j.1 - i.1) : ℕ∞) := by
    have := i.2.1; have := j.2.1; have := i.2.2; have := j.2.2
    rcases le_total i.1 j.1 with hij | hji
    · rw [hed (Int.toNat_le_toNat hij) (by omega),
        show j.1.toNat - i.1.toNat = Int.natAbs (j.1 - i.1) by omega]
    · rw [edist_comm, hed (Int.toNat_le_toNat hji) (by omega),
        show i.1.toNat - j.1.toNat = Int.natAbs (j.1 - i.1) by omega]
  let P : IndexedPath G I :=
    { vert := fun i ↦ p.getVert i.1.toNat
      injective := fun i j hij ↦ Subtype.ext (by
        dsimp only at hij
        have hz : Int.natAbs (j.1 - i.1) = 0 := by
          exact_mod_cast (by rw [← hed_any i j, hij, edist_self] : (Int.natAbs _ : ℕ∞) = 0)
        omega)
      adj_succ := fun i ⟨hi0, _⟩ ⟨_, hi1n⟩ ↦ by
        dsimp only; dsimp only [n] at hi1n
        rw [show (i + 1).toNat = i.toNat + 1 by omega]; exact p.adj_getVert_succ (by omega) }
  exact ⟨I, P, isIndexedGeodesic_iff.mpr
    ⟨(isIntInterval_iff I).mpr fun _ _ _ ⟨hi0, _⟩ ⟨_, hkn⟩ _ _ ↦ ⟨by omega, by omega⟩, hed_any⟩,
    fun x hx ↦ let ⟨k, hkx, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      ⟨⟨(k : ℤ), by omega, by omega⟩, by simpa [P] using hkx⟩⟩

private lemma exists_upPervasive_seq {V W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} (hB : H.IsLineDecomposition T B) {φ : V → W}
    (s : ℕ → T) {Y : Set V}
    (hY : (∃ y₀ : V, Y = {y₀} ∧ IsUpPervasive B {φ y₀}) ∨
      (Y.Infinite ∧ IsUpPervasive B (φ '' Y) ∧ Set.InjOn φ Y)) :
    ∃ ySeq : ℕ → V, (∀ m : ℕ, ySeq m ∈ Y) ∧
      ∀ m : ℕ, ∀ i ≤ m, ∃ t'' : T, s i ≤ t'' ∧ φ (ySeq m) ∈ B t'' := by
  classical
  rcases hY with ⟨y₀, rfl, hy₀⟩ | ⟨hY_inf, hY_up, hY_inj⟩
  · refine ⟨fun _ ↦ y₀, fun _ ↦ rfl, fun m i _ ↦ ?_⟩
    obtain ⟨t'', ht'', _, hx1, hx2⟩ := (isUpPervasive_iff.mp hy₀).1 (s i)
    exact ⟨t'', ht'', (Set.mem_singleton_iff.mp hx1) ▸ hx2⟩
  · have hy_ex (m : ℕ) : ∃ y ∈ Y, ∀ i ≤ m, ∃ t'' : T, s i ≤ t'' ∧ φ y ∈ B t'' := by
      have hU_fin : (⋃ i ∈ {i : ℕ | i ≤ m}, (φ '' Y ∩ ⋃ t' ≤ s i, B t')).Finite :=
        (Set.finite_le_nat m).biUnion fun i _ ↦ (isUpPervasive_iff.mp hY_up).2 (s i)
      obtain ⟨_, ⟨y, hyY, rfl⟩, hw_nU⟩ := ((hY_inf.image hY_inj).sdiff hU_fin).nonempty
      refine ⟨y, hyY, fun i him ↦ ?_⟩
      obtain ⟨t'', hyt''⟩ := hB.exists_mem_of_vertex (φ y)
      exact ⟨t'', not_lt.mp fun hlt ↦ hw_nU (Set.mem_biUnion him
        ⟨⟨y, hyY, rfl⟩, Set.mem_iUnion.mpr ⟨t'', Set.mem_iUnion.mpr ⟨hlt.le, hyt''⟩⟩⟩), hyt''⟩
    exact ⟨fun m ↦ (hy_ex m).choose, fun m ↦ (hy_ex m).choose_spec.1,
      fun m ↦ (hy_ex m).choose_spec.2⟩

/-- Core sequence construction for `getneargeo`, working unconditionally via pigeonhole on finite
prefixes rather than infinite bipartite Ramsey. -/
theorem getneargeo_core {V W T : Type*} [LinearOrder T] [Nonempty T] {G : SimpleGraph V}
    {H : SimpleGraph W} {B : T → Set W} {k C : ℕ} {φ : V → W} (hH : H.Connected)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 2 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ)
    (s : ℕ → T) (Y Z : Set V)
    (hY : (∃ y₀ : V, Y = {y₀} ∧ IsUpPervasive B {φ y₀}) ∨
      (Y.Infinite ∧ IsUpPervasive B (φ '' Y) ∧ Set.InjOn φ Y))
    (hZ : (∃ z₀ : V, Z = {z₀} ∧ IsDownPervasive B {φ z₀}) ∨
      (Z.Infinite ∧ IsDownPervasive B (φ '' Z) ∧ Set.InjOn φ Z)) :
    ∃ v : ℕ → V,
      (∀ n : ℕ, φ (v n) ∈ B (s n)) ∧
      ∀ N : ℕ, ∃ (I : Set ℤ) (P : IndexedPath G I),
        IsIndexedGeodesic P ∧
        (∃ y ∈ Y, y ∈ Set.range P.vert) ∧
        (∃ z ∈ Z, z ∈ Set.range P.vert) ∧
        ∀ i < N, G.vertexSetEdist {v i} (Set.range P.vert) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
  classical
  have hB := (isLineDecompositionOfWidthLe_iff.mp hB_w).1
  have hG : G.Connected := hφ.connected_iff.mpr hH
  obtain ⟨ySeq, hySeq_mem, hySeq_ge⟩ := exists_upPervasive_seq hB s hY
  obtain ⟨zSeq, hzSeq_mem, hzSeq_le⟩ := exists_upPervasive_seq hB.orderDual
    (fun i ↦ OrderDual.toDual (s i)) (hZ.elim
      (fun ⟨z₀, h1, h2⟩ ↦ Or.inl ⟨z₀, h1, isUpPervasive_orderDual_iff.mpr h2⟩)
      fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, isUpPervasive_orderDual_iff.mpr h2, h3⟩)
  let P (m : ℕ) := (hG.exists_walk_length_eq_edist (ySeq m) (zSeq m)).choose
  have hP_len (m : ℕ) := (hG.exists_walk_length_eq_edist (ySeq m) (zSeq m)).choose_spec
  let ψ : W → V := fun w ↦ (hφ_surj w).choose
  have hψ (w : W) : φ (ψ w) = w := (hφ_surj w).choose_spec
  let Wn (n : ℕ) : Set V := ψ '' B (s n)
  have hjump (n m : ℕ) (hnm : n ≤ m) : ∃ w ∈ Wn n,
      G.vertexSetEdist {w} {u : V | u ∈ (P m).support} ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
    obtain ⟨t'', hsn_le, hy_mem⟩ := hySeq_ge m n hnm
    obtain ⟨t', hle_sn, hz_mem⟩ := hzSeq_le m n hnm
    obtain ⟨x, hx_rev, hx_dist⟩ := shortjump_walk hB (by omega) hφ
      (OrderDual.toDual_le_toDual.mp hle_sn) hsn_le hz_mem hy_mem (P m).reverse
    rw [Walk.support_reverse, List.mem_reverse] at hx_rev
    obtain ⟨a, ha, b, hbB, hab⟩ := (vertexSetEdist_le_iff_exists _).mp hx_dist
    rw [Set.mem_singleton_iff] at ha; subst ha
    refine ⟨ψ b, ⟨b, hbB, rfl⟩, (G.vertexSetEdist_le_edist (Set.mem_singleton _) hx_rev).trans ?_⟩
    have hbound := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 x (ψ b)
      (lt_of_le_of_lt (by rwa [hψ]) (ENat.natCast_lt_top (C - 1)))
    rw [hψ] at hbound; rw [edist_comm]
    calc G.edist x (ψ b) ≤ ((C - 1 : ℕ) : ℕ∞) * H.edist (φ x) b + (C : ℕ∞) := hbound
      _ ≤ ((C - 1 : ℕ) : ℕ∞) * ((C - 1 : ℕ) : ℕ∞) + (C : ℕ∞) := by gcongr
      _ = (((C - 1) * (C - 1) + C : ℕ) : ℕ∞) := by norm_cast
      _ ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr
        (by zify [show 1 ≤ C by omega, show 1 ≤ C ^ 2 by nlinarith]; nlinarith)
  let Good (n : ℕ) (f : Fin n → V) : Prop := (∀ i : Fin n, φ (f i) ∈ B (s i.1)) ∧
    {m : ℕ | n ≤ m ∧ ∀ i : Fin n,
      G.vertexSetEdist {f i} {u : V | u ∈ (P m).support} ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)}.Infinite
  let extend (n : ℕ) (p : {f : Fin n → V // Good n f}) :
      {q : {f : Fin (n + 1) → V // Good (n + 1) f} // ∀ i : Fin n, q.1 i.castSucc = p.1 i} := by
    let M' : Set ℕ := {m : ℕ | n ≤ m ∧ ∀ i : Fin n,
      G.vertexSetEdist {p.1 i} {u : V | u ∈ (P m).support} ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞)} \ {n}
    let _ : Infinite M' := (p.2.2.sdiff (Set.finite_singleton n)).to_subtype
    let _ : Finite (Wn n) :=
      (((isLineDecompositionOfWidthLe_iff.mp hB_w).2 (s n)).1.image ψ).to_subtype
    let ω : M' → Wn n := fun m ↦
      ⟨(hjump n m.1 m.2.1.1).choose, (hjump n m.1 m.2.1.1).choose_spec.1⟩
    have hex := Finite.exists_infinite_fiber ω; let w : Wn n := hex.choose
    let f' : Fin (n + 1) → V := Fin.snoc p.1 w.1
    refine ⟨⟨f', Fin.lastCases (let ⟨b, hbB, hbw⟩ := w.2
        by simpa only [f', Fin.snoc_last, Fin.val_last, ← hbw, hψ] using hbB)
      (fun j ↦ by simpa only [f', Fin.snoc_castSucc, Fin.val_castSucc] using p.2.1 j),
      ((Set.infinite_coe_iff.mp hex.choose_spec).image Subtype.val_injective.injOn).mono ?_⟩,
      fun i ↦ by simp [f']⟩
    rintro _ ⟨⟨m, hm⟩, hm_eq, rfl⟩
    refine ⟨lt_of_le_of_ne hm.1.1 (fun h ↦ hm.2 (Set.mem_singleton_iff.mpr h.symm)),
      Fin.lastCases (by simpa only [f', Fin.snoc_last, ← (congrArg Subtype.val hm_eq :
        (ω ⟨m, hm⟩).1 = w.1)] using (hjump n m hm.1.1).choose_spec.2)
        (fun j ↦ by simpa only [f', Fin.snoc_castSucc] using hm.1.2 j)⟩
  let pref : ∀ n : ℕ, {f : Fin n → V // Good n f} := Nat.rec
    ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using Set.infinite_univ⟩ fun n p ↦ (extend n p).1
  let v : ℕ → V := fun n ↦ (pref (n + 1)).1 (Fin.last n)
  have hv_eq : ∀ N i (hiN : i < N), (pref N).1 ⟨i, hiN⟩ = v i := by
    intro N; induction N with
    | zero => intro i hiN; omega
    | succ N ih =>
      intro i hiN; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hiN) with hlt | rfl
      · exact ((extend N (pref N)).2 ⟨i, hlt⟩).trans (ih i hlt)
      · rfl
  refine ⟨v, fun n ↦ (pref (n + 1)).2.1 (Fin.last n), fun N ↦ ?_⟩
  obtain ⟨m, _, hm_dist⟩ := (pref N).2.2.nonempty
  obtain ⟨I, P_geo, hP_geo, hP_sup⟩ := walk_to_indexedGeodesic (P m) (hP_len m)
  refine ⟨I, P_geo, hP_geo, ⟨ySeq m, hySeq_mem m, hP_sup _ (Walk.start_mem_support _)⟩,
    ⟨zSeq m, hzSeq_mem m, hP_sup _ (Walk.end_mem_support _)⟩, fun i hiN ↦ ?_⟩
  obtain ⟨a, ha, u, hu, hau⟩ :=
    (vertexSetEdist_le_iff_exists _).mp (hv_eq N i hiN ▸ hm_dist ⟨i, hiN⟩)
  exact (vertexSetEdist_le_iff_exists _).mpr ⟨a, ha, u, hP_sup u hu, hau⟩

private lemma exists_upPervasive_source {V W T : Type*} [LinearOrder T] [Nonempty T]
    {H : SimpleGraph W} {B : T → Set W} {k : ℕ} {φ : V → W} (hH : H.Connected)
    (hB_nn : H.IsNowhereNullLineDecomposition T B) (hB_w : H.IsLineDecompositionOfWidthLe T B k)
    (hφ_surj : Function.Surjective φ) (t₀ : T) :
    ∃ Y : Set V, (∃ y₀ : V, Y = {y₀} ∧ IsUpPervasive B {φ y₀}) ∨
      (Y.Infinite ∧ IsUpPervasive B (φ '' Y) ∧ Set.InjOn φ Y) := by
  classical
  by_cases hopen : IsUpperOpen B
  · obtain ⟨⟨X, _, hX_inf, hX_up⟩, _⟩ := getupfinal_pervasive hH hB_nn hB_w hopen t₀
    let ψ : W → V := fun w ↦ (hφ_surj w).choose
    have hψ (w : W) : φ (ψ w) = w := (hφ_surj w).choose_spec
    have himg : φ '' (ψ '' X) = X := by
      ext w; exact ⟨by rintro ⟨_, ⟨_, hx, rfl⟩, rfl⟩; rwa [hψ],
        fun hx ↦ ⟨ψ w, ⟨w, hx, rfl⟩, hψ w⟩⟩
    exact ⟨ψ '' X, Or.inr ⟨fun hfin ↦ hX_inf (himg ▸ hfin.image φ), by rwa [himg],
      by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ heq; rw [hψ, hψ] at heq; rw [heq]⟩⟩
  · rw [isUpperOpen_iff] at hopen; push Not at hopen
    obtain ⟨x₀, hx₀⟩ := hopen; obtain ⟨y₀, hy₀⟩ := hφ_surj x₀
    exact ⟨{y₀}, Or.inl ⟨y₀, rfl, hy₀ ▸ hx₀⟩⟩

private lemma getneargeo_on_set {V W T : Type*} [LinearOrder T] [Nonempty T] {G : SimpleGraph V}
    {H : SimpleGraph W} {B : T → Set W} {k C : ℕ} {φ : V → W} (hH : H.Connected)
    (hB_nn : H.IsNowhereNullLineDecomposition T B) (hB_w : H.IsLineDecompositionOfWidthLe T B k)
    (hC : 2 ≤ C) (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ)
    {S : Set T} (hS_cnt : S.Countable) (hS_inf : S.Infinite) {Z : Set V}
    (hZ : (∃ z₀ : V, Z = {z₀} ∧ IsDownPervasive B {φ z₀}) ∨
      (Z.Infinite ∧ IsDownPervasive B (φ '' Z) ∧ Set.InjOn φ Z)) :
    ∃ v : S → V, (∀ s : S, φ (v s) ∈ B s.1) ∧ ∀ X : Finset S,
      ∃ (I : Set ℤ) (P : IndexedPath G I), IsIndexedGeodesic P ∧
        (∃ z ∈ Z, z ∈ Set.range P.vert) ∧
        ∀ s ∈ X, G.vertexSetEdist {v s} (Set.range P.vert) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨t₀, _⟩ := hS_inf.nonempty
  obtain ⟨f, hf_surj⟩ := hS_cnt.exists_surjective hS_inf.nonempty
  obtain ⟨Y, hY⟩ := exists_upPervasive_source hH hB_nn hB_w hφ_surj t₀
  obtain ⟨v, hv_bag, hv_geo⟩ := getneargeo_core hH hB_w hC hφ hφ_surj (fun n ↦ (f n).1) Y Z hY hZ
  let idx : S → ℕ := fun a ↦ (hf_surj a).choose
  refine ⟨fun a ↦ v (idx a), fun a ↦ ?_, fun X ↦ ?_⟩
  · rw [← congrArg Subtype.val (hf_surj a).choose_spec]; exact hv_bag (idx a)
  · obtain ⟨I, P, hP, _, hz, hdist⟩ := hv_geo ((X.image idx).sup id + 1)
    exact ⟨I, P, hP, hz, fun a haX ↦ hdist (idx a)
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem idx haX)))⟩

/-- Theorem `getneargeo`: for any countably infinite `S ⊆ T` and surjective
`(C - 1, C)`-quasi-isometry `φ : G → H` (`C ≥ 2`), there exists a selection `v : S → V` with
`φ (v s) ∈ B s.1` such that every finite subset `X : Finset S` lies within distance `C ^ 2 - 1` of
some geodesic `P` in `G`. -/
theorem getneargeo {V W T : Type*} [LinearOrder T] [Nonempty T] {G : SimpleGraph V}
    {H : SimpleGraph W} {B : T → Set W} {k C : ℕ} {φ : V → W} (hH : H.Connected)
    (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 2 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ)
    {S : Set T} (hS_cnt : S.Countable) (hS_inf : S.Infinite) :
    ∃ v : S → V,
      (∀ s : S, φ (v s) ∈ B s.1) ∧
      ∀ X : Finset S, ∃ (I : Set ℤ) (P : IndexedPath G I),
        IsIndexedGeodesic P ∧
        ∀ s ∈ X, G.vertexSetEdist {v s} (Set.range P.vert) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
  obtain ⟨t₀, _⟩ := hS_inf.nonempty
  obtain ⟨Z, hZ⟩ := exists_upPervasive_source hH (isNowhereNull_orderDual hB_nn)
    hB_w.orderDual hφ_surj (OrderDual.toDual t₀)
  obtain ⟨v, hv_bag, hv_geo⟩ := getneargeo_on_set hH hB_nn hB_w hC hφ hφ_surj hS_cnt hS_inf
    (hZ.elim (fun ⟨z₀, h1, h2⟩ ↦ Or.inl ⟨z₀, h1, isUpPervasive_orderDual_iff.mp h2⟩)
      fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, isUpPervasive_orderDual_iff.mp h2, h3⟩)
  exact ⟨v, hv_bag, fun X ↦ let ⟨I, P, hP, _, hdist⟩ := hv_geo X; ⟨I, P, hP, hdist⟩⟩

/-- Singleton-down variant of `getneargeo` (used in `tidyneargeo`): when a down-pervasive
singleton `{φ z₀}` exists, every finite subset `X : Finset S` is within distance `C ^ 2 - 1` of a
geodesic `P` that passes through `z₀`. -/
theorem getneargeo_with_singleton_down {V W T : Type*} [LinearOrder T] [Nonempty T]
    {G : SimpleGraph V} {H : SimpleGraph W} {B : T → Set W} {k C : ℕ} {φ : V → W}
    (hH : H.Connected) (hB_nn : H.IsNowhereNullLineDecomposition T B)
    (hB_w : H.IsLineDecompositionOfWidthLe T B k) (hC : 2 ≤ C)
    (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ) (hφ_surj : Function.Surjective φ)
    {S : Set T} (hS_cnt : S.Countable) (hS_inf : S.Infinite)
    (hz₀ : ∃ z₀ : V, IsDownPervasive B {φ z₀}) :
    ∃ z₀ : V, IsDownPervasive B {φ z₀} ∧
      ∃ v : S → V,
        (∀ s : S, φ (v s) ∈ B s.1) ∧
        ∀ X : Finset S, ∃ (I : Set ℤ) (P : IndexedPath G I),
          IsIndexedGeodesic P ∧
          z₀ ∈ Set.range P.vert ∧
          ∀ s ∈ X, G.vertexSetEdist {v s} (Set.range P.vert) ≤ ((C ^ 2 - 1 : ℕ) : ℕ∞) := by
  obtain ⟨z₀, hz₀_down⟩ := hz₀
  obtain ⟨v, hv_bag, hv_geo⟩ :=
    getneargeo_on_set hH hB_nn hB_w hC hφ hφ_surj hS_cnt hS_inf (Or.inl ⟨z₀, rfl, hz₀_down⟩)
  exact ⟨z₀, hz₀_down, v, hv_bag, fun X ↦
    let ⟨I, P, hP, ⟨_, hz_mem, hz_range⟩, hdist⟩ := hv_geo X
    ⟨I, P, hP, (Set.mem_singleton_iff.mp hz_mem) ▸ hz_range, hdist⟩⟩

end Papers.arxiv_2509_09031
