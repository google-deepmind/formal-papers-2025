module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.ExtensionLemmaStep

/-!
# First Extension Lemma for $L_{\mathbb{T}}$-Embeddings

This module finishes Section 4 Part 2 (`cantor_robinson.tex`, Lemma 14, lines 2546–3582) for
Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with pairing"* (`arXiv:2509.15191v1`):

1. `firstExtensionLemma`: iterates `advanceStage` from the stabilized base stage
   `W ∩ wSet (k + d) X` until all orbits in `wSet k (insert a X)` are covered, producing a
   `Good` $L_{\mathbb{T}}$-embedding $G : \mathcal{W}_k(X \cup \{a\}) \to \mathbb{T}$ agreeing
   with $F$ on $\mathcal{W}_k(X)$.
2. `firstExtensionLemma_of_isLTIsoOn`: specializes `firstExtensionLemma` to a `Good`
   $L_{\mathbb{T}}$-isomorphism $F : \mathcal{W}_{k+N}(X) \cong \mathcal{W}_{k+N}(Y)$ with
   $F[X] = Y$, yielding a `Good` $L_{\mathbb{T}}$-isomorphism
   $G : \mathcal{W}_k(X \cup \{a\}) \cong \mathcal{W}_k(Y \cup \{G(a)\})$ agreeing with $F$ on
   $\mathcal{W}_k(X)$ and satisfying $G[X \cup \{a\}] = Y \cup \{G(a)\}$.
3. `firstExtensionLemma_unguarded_counterexample`: exhibits a concrete counterexample showing that
   the literal statement at `cantor_robinson.tex:2546–2556` without backward `bPair`-child
   reflection (or surjectivity onto $\mathcal{W}_{k+N}(F[X])$) fails on $X = \{\mathsf{d}^0_1\}$,
   $a = \mathsf{d}^0_0$, $k = 0$, $N = 5$,
   $F(\mathsf{d}^m_1) = \langle \mathsf{d}^0_0, \mathsf{d}^m_0 \rangle^{\mathcal{B}}$.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

/-! ### First Extension Lemma -/

private theorem firstExtensionLemma_stage {k N : ℕ} {X : Set ↥TSet} (hX : X.Finite) (a : ↥TSet)
    (hN : 2 * (vSet k (insert a X)).ncard + 1 ≤ N) {F : ↥TSet → ↥TSet}
    (hgoodF : IsGoodOn (wSet (k + N) X) F) (hF : IsLTEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X) :
    ∃ (d : ℕ) (stF : ExtStage k d N X a F), d < N ∧ stF.dom = wSet k (insert a X) := by
  classical
  let W := wSet k (insert a X)
  have hfinV : (vSet k (insert a X)).Finite := vSet_finite k (hX.insert a)
  let S : Finset ↥TSet := hfinV.toFinset
  have hS_card : S.card = (vSet k (insert a X)).ncard := (Set.ncard_eq_toFinset_card _ hfinV).symm
  have hS_cov : ∀ w ∈ W, ∃ v ∈ S, w ∈ tOrbit v := by
    intro w hw
    rcases mem_wSet_iff.mp hw with ⟨r, v, hv, rfl⟩
    exact ⟨v, hfinV.mem_toFinset.mpr hv, r, rfl⟩
  obtain ⟨d, hstab, T₀, hT₀S, hT₀card, hT₀base⟩ := exists_stable_base_depth a hS_cov
  have hd_le_S : d ≤ S.card := hT₀card ▸ Finset.card_le_card hT₀S
  have hd_lt_N : d < N := by omega
  let st₀ : ExtStage k d N X a F := {
    q := 0
    dom := W ∩ wSet (k + d) X
    map := F
    rk := fun _ ↦ 0
    base_sub := Set.Subset.rfl
    dom_sub := Set.inter_subset_left
    dom_closed_succ := fun w hw ↦ ⟨wSet_closed_tSucc k (insert a X) w hw.1,
      wSet_closed_tSucc (k + d) X w hw.2⟩
    dom_closed_pred := fun w hw ↦ ⟨wSet_closed_tPred k (insert a X) w hw.1,
      wSet_closed_tPred (k + d) X w hw.2⟩
    dom_step_down := stable_base_step_down hstab
    agree_base := fun _ _ ↦ rfl
    good := hgoodF.mono (Set.inter_subset_right.trans (wSet_mono_left (by omega) X))
    emb := hF.mono (Set.inter_subset_right.trans (wSet_mono_left (by omega) X))
    rk_le := fun _ _ ↦ le_rfl
    rk_zero_iff := fun _ hw ↦ ⟨fun _ ↦ hw, fun _ ↦ rfl⟩
    rk_tSuccZ := fun _ _ _ ↦ rfl
    fresh_or_built := fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
    orbit_count := fun _ ↦
      ⟨∅, Finset.empty_subset _, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  }
  have hrem_ind : ∀ R : ℕ, ∀ st : ExtStage k d N X a F,
      (S.filter (fun v ↦ v ∉ st.dom)).card ≤ R →
      ∃ stF : ExtStage k d N X a F, stF.dom = W := by
    intro R
    induction R with
    | zero =>
      intro st hR
      refine ⟨st, Set.Subset.antisymm st.dom_sub fun w hwW ↦ ?_⟩
      rcases hS_cov w hwW with ⟨v, hvS, r, rfl⟩
      have hvD : v ∈ st.dom := by
        by_contra hnot
        have hmem : v ∈ S.filter (fun u ↦ u ∉ st.dom) := Finset.mem_filter.mpr ⟨hvS, hnot⟩
        have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      exact (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
        (fun z hz ↦ st.emb.tSucc_eq hz) r hvD).1
    | succ R ih =>
      intro st hR
      by_cases hfull : st.dom = W
      · exact ⟨st, hfull⟩
      · have hnot_full : (W \ st.dom).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hfull (Set.Subset.antisymm st.dom_sub hemp)
        obtain ⟨T, hTS, hTcard, hTprop⟩ := st.orbit_count hS_cov
        rcases hnot_full with ⟨wStar, hwStarW, hwStarD⟩
        rcases hS_cov wStar hwStarW with ⟨vStar, hvStarS, rStar, rfl⟩
        have hvStarD : vStar ∉ st.dom := fun hD ↦ hwStarD
          (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
            (fun z hz ↦ st.emb.tSucc_eq hz) rStar hD).1
        have hdisj_T0_T : Disjoint T₀ T := Finset.disjoint_left.mpr fun v hv0 hvT ↦
          (hTprop v hvT).2 (hT₀base v hv0)
        have hvStar_not_T0T : vStar ∉ T₀ ∪ T := by
          rw [Finset.mem_union]; rintro (hv0 | hvT)
          · have hvStarW : vStar ∈ W := vSet_subset_wSet k (insert a X)
              (hfinV.mem_toFinset.mp hvStarS)
            exact hvStarD (st.base_sub ⟨hvStarW, hT₀base vStar hv0⟩)
          · exact hvStarD (hTprop vStar hvT).1
        have hcard_bound : d + st.q + 1 ≤ S.card := by
          have hsub : insert vStar (T₀ ∪ T) ⊆ S :=
            Finset.insert_subset hvStarS (Finset.union_subset hT₀S hTS)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hvStar_not_T0T, Finset.card_union_of_disjoint hdisj_T0_T,
            hT₀card, hTcard] at hle
          omega
        have hq_bound : d + 2 * (st.q + 1) < N := by omega
        obtain ⟨st', _, hssub, _⟩ :=
          advanceStage hX hgoodF hF hreflect st hq_bound ⟨tSuccZ rStar vStar, hwStarW, hwStarD⟩
        have hlt_rem : (S.filter (fun v ↦ v ∉ st'.dom)).card <
            (S.filter (fun v ↦ v ∉ st.dom)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · rcases Set.exists_of_ssubset hssub with ⟨z, hz', hzNot⟩
            rcases hS_cov z (st'.dom_sub hz') with ⟨u, huS, s, rfl⟩
            have hu' : u ∈ st'.dom := by
              have := (IsLTHomOn.tSuccZ_of_closed st'.dom_closed_succ st'.dom_closed_pred
                (fun x hx ↦ st'.emb.tSucc_eq hx) (-s) hz').1
              rwa [← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
            have huNot : u ∉ st.dom := fun huD ↦ hzNot
              (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
                (fun x hx ↦ st.emb.tSucc_eq hx) s huD).1
            exact ⟨u, Finset.mem_filter.mpr ⟨huS, huNot⟩, fun h ↦ (Finset.mem_filter.mp h).2 hu'⟩
          · intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, fun huD ↦ hu.2 (hssub.1 huD)⟩
        exact ih st' (by omega)
  obtain ⟨stF, hdomF⟩ := hrem_ind S.card st₀ (by convert Finset.card_filter_le S _)
  exact ⟨d, stF, hd_lt_N, hdomF⟩

/-- First Extension Lemma (Lemma 14, `cantor_robinson.tex`, lines 2546–3582) under backward
`bPair`-child reflection (automatically satisfied by every
$L_{\mathbb{T}}$-isomorphism $\mathcal{W}_{k+N}(X) \cong \mathcal{W}_{k+N}(Y)$ with $F[X] = Y$).
Given $k \in \mathbb{N}$, a finite set $X \subseteq \mathbb{T}$, $a \in \mathbb{T}$,
$N \ge 2 |\mathcal{V}_k(X \cup \{a\})| + 1$, and a `Good` $L_{\mathbb{T}}$-embedding
$F : \mathcal{W}_{k+N}(X) \to \mathbb{T}$ with backward `bPair`-child reflection, there exists a
`Good` $L_{\mathbb{T}}$-embedding $G : \mathcal{W}_k(X \cup \{a\}) \to \mathbb{T}$ agreeing with
$F$ on $\mathcal{W}_k(X)$. -/
theorem firstExtensionLemma {k N : ℕ} {X : Set ↥TSet} (hX : X.Finite) (a : ↥TSet)
    (hN : 2 * (vSet k (insert a X)).ncard + 1 ≤ N) {F : ↥TSet → ↥TSet}
    (hgoodF : IsGoodOn (wSet (k + N) X) F) (hF : IsLTEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X) :
    ∃ G : ↥TSet → ↥TSet,
      IsGoodOn (wSet k (insert a X)) G ∧
      IsLTEmbeddingOn (wSet k (insert a X)) G ∧
      ∀ w ∈ wSet k X, G w = F w := by
  obtain ⟨d, stF, _, hdomF⟩ := firstExtensionLemma_stage hX a hN hgoodF hF hreflect
  refine ⟨stF.map, hdomF ▸ stF.good, hdomF ▸ stF.emb, fun w hw ↦ ?_⟩
  exact stF.agree_base w ⟨wSet_mono_right k (Set.subset_insert a X) hw,
    wSet_mono_left (Nat.le_add_right k d) X hw⟩

/-- Isomorphism-preserving form of the First Extension Lemma: if
$F : \mathcal{W}_{k+N}(X) \cong \mathcal{W}_{k+N}(Y)$ is a `Good` $L_{\mathbb{T}}$-isomorphism
with $F[X] = Y$ and $N \ge 2 |\mathcal{V}_k(X \cup \{a\})| + 1$, then there exists a `Good`
$L_{\mathbb{T}}$-isomorphism
$G : \mathcal{W}_k(X \cup \{a\}) \cong \mathcal{W}_k(Y \cup \{G(a)\})$ agreeing with $F$ on
$\mathcal{W}_k(X)$ and satisfying $G[X \cup \{a\}] = Y \cup \{G(a)\}$. -/
theorem firstExtensionLemma_of_isLTIsoOn {k N : ℕ} {X Y : Set ↥TSet} (hX : X.Finite) (a : ↥TSet)
    (hN : 2 * (vSet k (insert a X)).ncard + 1 ≤ N) {F : ↥TSet → ↥TSet}
    (hgoodF : IsGoodOn (wSet (k + N) X) F)
    (hiso : IsLTIsoOn (wSet (k + N) X) (wSet (k + N) Y) F) (hXY : F '' X = Y) :
    ∃ G : ↥TSet → ↥TSet,
      IsGoodOn (wSet k (insert a X)) G ∧
      IsLTIsoOn (wSet k (insert a X)) (wSet k (insert (G a) Y)) G ∧
      G '' (insert a X) = insert (G a) Y ∧
      ∀ w ∈ wSet k X, G w = F w := by
  classical
  have hreflect := bPair_reflect_of_isLTIsoOn hiso hXY
  obtain ⟨d, stF, hd_lt_N, hdomF⟩ :=
    firstExtensionLemma_stage hX a hN hgoodF hiso.isLTEmbeddingOn hreflect
  let G := stF.map
  have hgoodG : IsGoodOn (wSet k (insert a X)) G := hdomF ▸ stF.good
  have hembG : IsLTEmbeddingOn (wSet k (insert a X)) G := hdomF ▸ stF.emb
  have hagree : ∀ w ∈ wSet k X, G w = F w := fun w hw ↦
    stF.agree_base w ⟨wSet_mono_right k (Set.subset_insert a X) hw,
      wSet_mono_left (Nat.le_add_right k d) X hw⟩
  have hGX : G '' X = Y := by
    rw [← hXY]; ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hagree x (subset_wSet k X hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hagree x (subset_wSet k X hx)⟩
  have hGins : G '' insert a X = insert (G a) Y := by rw [Set.image_insert_eq, hGX]
  have hleaf_G : ∀ w ∈ wSet k (insert a X), (∃ (n : ℕ) (m : ℤ), w.1 = dConst n m) →
      ∃ (n' : ℕ) (m' : ℤ), (G w).1 = dConst n' m' := by
    intro w hw hdw
    have hwDom : w ∈ stF.dom := hdomF.symm ▸ hw
    by_cases hrk0 : stF.rk w = 0
    · have hwBase := (stF.rk_zero_iff w hwDom).mp hrk0
      have hGwF : G w = F w := stF.agree_base w hwBase
      rcases TSet_eq_dConst_or_bPair (F w).2 with hleaf | ⟨y₀, y₁, hbp⟩
      · exact hGwF ▸ hleaf
      · obtain ⟨⟨u₀, hu₀, hu₀F⟩, ⟨u₁, hu₁, hu₁F⟩⟩ :=
          hreflect (k + d) (by omega) w hwBase.2 y₀ y₁ hbp
        have hw_top : w ∈ wSet (k + N) X := wSet_mono_left (by omega) X hwBase.2
        have hu₀_top : u₀ ∈ wSet (k + N) X := wSet_mono_left (by omega) X hu₀
        have hu₁_top : u₁ ∈ wSet (k + N) X := wSet_mono_left (by omega) X hu₁
        have hw_bp : w.1 = bPair u₀.1 u₁.1 :=
          (hiso.isLTEmbeddingOn.isLTMinusEmbeddingOn.bPair_iff hu₀_top hu₁_top hw_top).mpr
            (by rw [hu₀F, hu₁F]; exact hbp)
        rcases hdw with ⟨n, m, hnm⟩
        exact absurd (hnm.symm.trans hw_bp) (dConst_ne_bPair n m _ _)
    · rcases stF.fresh_or_built w hwDom (Nat.pos_of_ne_zero hrk0) with
        hd0 | ⟨u, _, v, _, _, _, hbp⟩ | ⟨r, m, v, _, _, hrm⟩ | ⟨r, n, v, hn3, _, _, ham⟩ |
        ⟨n', m', _, hdw', _⟩
      · change ∃ n' m', (stF.map w).1 = dConst n' m'
        rw [stF.good.fixes_dZero hwDom hd0]
        exact hdw
      · rcases hdw with ⟨n, m, hnm⟩
        exact absurd (hnm.symm.trans hbp) (dConst_ne_bPair n m _ _)
      · rcases hdw with ⟨n, m', hnm⟩
        have hbp : w.1 = bPair (rMap (m - 1) v.1) (tSuccZ r v).1 := hrm.trans (tSuccZ_rMap_eq r m v)
        exact absurd (hnm.symm.trans hbp) (dConst_ne_bPair n m' _ _)
      · rcases hdw with ⟨n', m', hnm⟩
        have hbp : w.1 = bPair (aMap (n - 1) v.1) (tSuccZ r v).1 :=
          ham.trans (tSuccZ_aMap_eq r (by omega) v)
        exact absurd (hnm.symm.trans hbp) (dConst_ne_bPair n' m' _ _)
      · exact ⟨n', m', hdw'⟩
  have hGsuccZ : ∀ (s : ℤ) {x : ↥TSet}, x ∈ wSet k (insert a X) → G (tSuccZ s x) = tSuccZ s (G x) :=
    fun s {_} hx ↦ (IsLTHomOn.tSuccZ_of_closed (wSet_closed_tSucc k (insert a X))
      (wSet_closed_tPred k (insert a X)) (fun z hz ↦ hembG.tSucc_eq hz) s hx).2
  have himage_r : ∀ r ≤ k, G '' wSet r (insert a X) = wSet r (insert (G a) Y) := by
    intro r
    induction r with
    | zero =>
      intro _
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases mem_wSet_iff.mp hx with ⟨s, u, hu, rfl⟩
        rw [vSet_zero] at hu
        rw [hGsuccZ s (subset_wSet k _ hu)]
        exact tSuccZ_mem_wSet s (subset_wSet 0 _ (hGins ▸ ⟨u, hu, rfl⟩))
      · intro hy
        rcases mem_wSet_iff.mp hy with ⟨s, z, hz, rfl⟩
        rw [vSet_zero] at hz
        rcases hGins.symm ▸ hz with ⟨u, hu, rfl⟩
        exact ⟨tSuccZ s u, tSuccZ_mem_wSet s (subset_wSet 0 _ hu),
          hGsuccZ s (subset_wSet k _ hu)⟩
    | succ r ih =>
      intro hrk
      have ihr := ih (Nat.le_of_succ_le hrk)
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases mem_wSet_iff.mp hx with ⟨s, u, hu, rfl⟩
        rw [hGsuccZ s (wSet_mono_left hrk _ (vSet_subset_wSet (r + 1) _ hu))]
        apply tSuccZ_mem_wSet s
        rcases mem_vSet_succ_iff.mp hu with hu_prev | ⟨p, hp, hup⟩
        · exact wSet_mono_left (Nat.le_succ r) _
            (ihr ▸ ⟨u, vSet_subset_wSet r _ hu_prev, rfl⟩)
        · have hpW : p ∈ wSet r (insert a X) := vSet_subset_wSet r _ hp
          have hGp : G p ∈ wSet r (insert (G a) Y) := ihr ▸ ⟨p, hpW, rfl⟩
          rw [mem_tChildren_iff] at hup
          rcases hup with ⟨v, hp_eq | hp_eq⟩
          · have hch := bPair_mem_wSet_elim hpW hp_eq
            have hGbp : (G p).1 = bPair (G u).1 (G v).1 :=
              (hembG.isLTMinusEmbeddingOn.bPair_iff (wSet_mono_left hrk _ hch.1)
                (wSet_mono_left hrk _ hch.2)
                (wSet_mono_left (Nat.le_of_succ_le hrk) _ hpW)).mp hp_eq
            exact (bPair_mem_wSet_elim hGp hGbp).1
          · have hch := bPair_mem_wSet_elim hpW hp_eq
            have hGbp : (G p).1 = bPair (G v).1 (G u).1 :=
              (hembG.isLTMinusEmbeddingOn.bPair_iff (wSet_mono_left hrk _ hch.1)
                (wSet_mono_left hrk _ hch.2)
                (wSet_mono_left (Nat.le_of_succ_le hrk) _ hpW)).mp hp_eq
            exact (bPair_mem_wSet_elim hGp hGbp).2
      · intro hy
        rcases mem_wSet_iff.mp hy with ⟨s, z, hz, rfl⟩
        rcases mem_vSet_succ_iff.mp hz with hz_prev | ⟨q, hq, hzq⟩
        · have hq_mem : z ∈ G '' wSet r (insert a X) := ihr.symm ▸ vSet_subset_wSet r _ hz_prev
          rcases hq_mem with ⟨x, hx, rfl⟩
          exact ⟨tSuccZ s x, tSuccZ_mem_wSet s (wSet_mono_left (Nat.le_succ r) _ hx),
            hGsuccZ s (wSet_mono_left (Nat.le_of_succ_le hrk) _ hx)⟩
        · have hqW : q ∈ wSet r (insert (G a) Y) := vSet_subset_wSet r _ hq
          rcases ihr.symm ▸ hqW with ⟨p, hp, rfl⟩
          have hpK : p ∈ wSet k (insert a X) := wSet_mono_left (Nat.le_of_succ_le hrk) _ hp
          rw [mem_tChildren_iff] at hzq
          rcases hzq with ⟨z', hq_eq | hq_eq⟩
          · rcases TSet_eq_dConst_or_bPair p.2 with hleaf | ⟨p₀, p₁, hp_eq⟩
            · rcases hleaf_G p hpK hleaf with ⟨n', m', hGm⟩
              exact absurd (hGm.symm.trans hq_eq) (dConst_ne_bPair n' m' _ _)
            · have hch := bPair_mem_wSet_elim hp hp_eq
              have hGbp : (G p).1 = bPair (G p₀).1 (G p₁).1 :=
                (hembG.isLTMinusEmbeddingOn.bPair_iff (wSet_mono_left hrk _ hch.1)
                  (wSet_mono_left hrk _ hch.2) hpK).mp hp_eq
              have hpair := hGbp.symm.trans hq_eq
              rw [bPair_inj] at hpair
              have hz_eq : G p₀ = z := Subtype.ext hpair.1
              exact ⟨tSuccZ s p₀, tSuccZ_mem_wSet s hch.1,
                by rw [hGsuccZ s (wSet_mono_left hrk _ hch.1), hz_eq]⟩
          · rcases TSet_eq_dConst_or_bPair p.2 with hleaf | ⟨p₀, p₁, hp_eq⟩
            · rcases hleaf_G p hpK hleaf with ⟨n', m', hGm⟩
              exact absurd (hGm.symm.trans hq_eq) (dConst_ne_bPair n' m' _ _)
            · have hch := bPair_mem_wSet_elim hp hp_eq
              have hGbp : (G p).1 = bPair (G p₀).1 (G p₁).1 :=
                (hembG.isLTMinusEmbeddingOn.bPair_iff (wSet_mono_left hrk _ hch.1)
                  (wSet_mono_left hrk _ hch.2) hpK).mp hp_eq
              have hpair := hGbp.symm.trans hq_eq
              rw [bPair_inj] at hpair
              have hz_eq : G p₁ = z := Subtype.ext hpair.2
              exact ⟨tSuccZ s p₁, tSuccZ_mem_wSet s hch.2,
                by rw [hGsuccZ s (wSet_mono_left hrk _ hch.2), hz_eq]⟩
  exact ⟨G, hgoodG, isLTIsoOn_iff.mpr ⟨hembG, himage_r k le_rfl⟩, hGins, hagree⟩

/-! ### Counterexample to the unguarded First Extension Lemma -/

/-- Counterexample showing that the literal hypothesis of Lemma 14
(`cantor_robinson.tex`, lines 2546–2556) — requiring only a
`Good` $L_{\mathbb{T}}$-embedding $F : \mathcal{W}_{k+N}(X) \to \mathbb{T}$ without surjectivity
onto $\mathcal{W}_{k+N}(F[X])$ or backward `bPair`-child reflection — does not guarantee a `Good`
$L_{\mathbb{T}}$-embedding $G : \mathcal{W}_k(X \cup \{a\}) \to \mathbb{T}$ agreeing with $F$ on
$\mathcal{W}_k(X)$.

Explicitly, take $X = \{\mathsf{d}^0_1\}$, $a = \mathsf{d}^0_0$, $k = 0$, $N = 5$, and
$F(\mathsf{d}^m_1) = \langle \mathsf{d}^0_0, \mathsf{d}^m_0 \rangle^{\mathcal{B}}$. Any `Good`
extension $G$ to $\mathcal{W}_0(\{\mathsf{d}^0_1, \mathsf{d}^0_0\})$ must fix $\mathsf{d}^0_0$,
so $G(\mathsf{d}^0_1) = \langle \mathsf{d}^0_0, \mathsf{d}^0_0 \rangle^{\mathcal{B}} =
\langle G(\mathsf{d}^0_0), G(\mathsf{d}^0_0) \rangle^{\mathcal{B}}$, contradicting the backward
`bPair` preservation of an $L_{\mathbb{T}}$-embedding since
$\mathsf{d}^0_1 \neq \langle \mathsf{d}^0_0, \mathsf{d}^0_0 \rangle^{\mathcal{B}}$. -/
theorem firstExtensionLemma_unguarded_counterexample :
    ∃ (X : Set ↥TSet) (a : ↥TSet) (k N : ℕ) (F : ↥TSet → ↥TSet),
      X.Finite ∧ 2 * (vSet k (insert a X)).ncard + 1 ≤ N ∧
      IsGoodOn (wSet (k + N) X) F ∧
      IsLTEmbeddingOn (wSet (k + N) X) F ∧
      ¬ ∃ G : ↥TSet → ↥TSet,
        IsGoodOn (wSet k (insert a X)) G ∧
        IsLTEmbeddingOn (wSet k (insert a X)) G ∧
        ∀ w ∈ wSet k X, G w = F w := by
  let d00 : ↥TSet := ⟨dConst 0 0, dConst_mem_TSet 0 0⟩
  let d10 : ↥TSet := ⟨dConst 1 0, dConst_mem_TSet 1 0⟩
  let F : ↥TSet → ↥TSet := fun w ↦
    ⟨bPair d00.1 (dConst 0 (tChi w)),
      bPair_mem_TSet d00.2 (dConst_mem_TSet 0 (tChi w))⟩
  have hwSet_eq : ∀ r : ℕ, wSet r ({d10} : Set ↥TSet) =
      {w : ↥TSet | ∃ m : ℤ, w.1 = dConst 1 m} := fun r ↦ by
    ext w
    rw [wSet_dConst_singleton r 1 0]
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
  have hF_eval : ∀ (m : ℤ), F ⟨dConst 1 m, dConst_mem_TSet 1 m⟩ =
      ⟨bPair (dConst 0 0) (dConst 0 m),
        bPair_mem_TSet (dConst_mem_TSet 0 0) (dConst_mem_TSet 0 m)⟩ := fun m ↦ by
    apply Subtype.ext
    change bPair (dConst 0 0) (dConst 0 (tChi ⟨dConst 1 m, _⟩)) = bPair (dConst 0 0) (dConst 0 m)
    rw [tChi_dConst]
  have hcard_le : (vSet 0 (insert d00 ({d10} : Set ↥TSet))).ncard ≤ 2 := by
    rw [vSet_zero]
    exact (Set.ncard_insert_le d00 ({d10} : Set ↥TSet)).trans (by simp)
  refine ⟨{d10}, d00, 0, 5, F, Set.finite_singleton d10, by omega, ?_, ?_, ?_⟩
  · rw [isGoodOn_iff]
    refine ⟨fun w hw _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [hwSet_eq] at hw
      rcases hw with ⟨m, hm⟩
      refine ⟨?_, ?_⟩
      · rw [isDZero_def]; rintro ⟨r, hr⟩
        exact absurd (hr.symm.trans hm) (by intro h; have := dConst_inj.mp h; omega)
      · rw [isDZero_def]; rintro ⟨r, hr⟩
        exact dConst_ne_bPair 0 r _ _ hr.symm
    · exact (tChi_bPair d00 ⟨dConst 0 (tChi w), dConst_mem_TSet 0 (tChi w)⟩).trans
        (tChi_dConst 0 (tChi w))
  · rw [isLTEmbeddingOn_iff, isLTMinusEmbeddingOn_iff]
    refine ⟨fun w _ ↦ ?_, fun u hu v hv huv ↦ ?_,
      fun u v w hu hv hw ↦ ?_, fun n hn u w hu hw ↦ ?_, fun m u w hu hw ↦ ?_⟩
    · have hpair := tSucc_bPair d00 ⟨dConst 0 (tChi w), dConst_mem_TSet 0 (tChi w)⟩
      apply Subtype.ext
      change bPair (dConst 0 0) (dConst 0 (tChi (tSucc w))) =
        (tSucc ⟨bPair d00.1 (dConst 0 (tChi w)), _⟩).1
      rw [hpair, tChi_tSucc, tSucc_dConst]
    · rw [hwSet_eq] at hu hv
      rcases hu with ⟨m₁, hm₁⟩
      rcases hv with ⟨m₂, hm₂⟩
      have hu_eq : u = ⟨dConst 1 m₁, dConst_mem_TSet 1 m₁⟩ := Subtype.ext hm₁
      have hv_eq : v = ⟨dConst 1 m₂, dConst_mem_TSet 1 m₂⟩ := Subtype.ext hm₂
      subst hu_eq; subst hv_eq
      rw [hF_eval, hF_eval, Subtype.ext_iff] at huv
      dsimp only at huv
      rw [bPair_inj] at huv
      have hm : m₁ = m₂ := (dConst_inj.mp huv.2).2
      subst hm; rfl
    · rw [hwSet_eq] at hw
      rcases hw with ⟨m, hm⟩
      refine ⟨fun h ↦ absurd (hm.symm.trans h) (dConst_ne_bPair 1 m _ _), fun h ↦ ?_⟩
      rw [bPair_inj] at h
      exact absurd h.1 (dConst_ne_bPair 0 0 _ _)
    · rw [hwSet_eq] at hw
      rcases hw with ⟨r, hr⟩
      refine ⟨fun h ↦ absurd (hr.symm.trans h) (dConst_ne_aMap 1 r hn _), fun h ↦ ?_⟩
      rw [aMap_eq_bPair hn, bPair_inj] at h
      exact absurd h.2 (dConst_ne_bPair 0 (tChi w) _ _)
    · rw [hwSet_eq] at hw
      rcases hw with ⟨r, hr⟩
      refine ⟨fun h ↦ absurd (hr.symm.trans h) (dConst_ne_rMap 1 r m _), fun h ↦ ?_⟩
      rw [rMap_eq_bPair, bPair_inj] at h
      exact absurd h.2 (dConst_ne_bPair 0 (tChi w) _ _)
  · rintro ⟨G, hgoodG, hembG, hagree⟩
    have hd0_mem : d00 ∈ wSet 0 (insert d00 ({d10} : Set ↥TSet)) :=
      subset_wSet 0 _ (Set.mem_insert _ _)
    have hd10_w0 : d10 ∈ wSet 0 ({d10} : Set ↥TSet) := subset_wSet 0 _ rfl
    have hd10_mem : d10 ∈ wSet 0 (insert d00 ({d10} : Set ↥TSet)) :=
      wSet_mono_right 0 (Set.subset_insert _ _) hd10_w0
    have hGd0 : G d00 = d00 :=
      hgoodG.fixes_dZero hd0_mem (by rw [isDZero_def]; exact ⟨0, rfl⟩)
    have hGd10 : (G d10).1 = bPair (G d00).1 (G d00).1 := by
      rw [hagree d10 hd10_w0, hF_eval 0, hGd0]
    have hd10_bp : d10.1 = bPair d00.1 d00.1 :=
      (hembG.isLTMinusEmbeddingOn.bPair_iff hd0_mem hd0_mem hd10_mem).mpr hGd10
    exact dConst_ne_bPair 1 0 (dConst 0 0) (dConst 0 0) hd10_bp

end Papers.arxiv_2509_15191
