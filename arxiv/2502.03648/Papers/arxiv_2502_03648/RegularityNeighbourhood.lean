module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03648.RegularityFiniteness

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Neighborhood Isolation Scale on the Regularity Set $\mathcal{R}_a$

Constructs a positive spatial isolation radius $\varepsilon_1 > 0$ and a positive modulus lower
bound $\varepsilon_2 > 0$ around the finite zero set of any $\varphi \in \mathcal{R}_a$ so that:
- zeros in $[a, 0] \cup \{1, \dots, N\}$ and boundary points $\{a, 0, 1, \dots, N\}$ are mutually
  separated by more than $4\varepsilon_1$;
- on $[z - 2\varepsilon_1, z + 2\varepsilon_1] \cap [-r, 0]$ around every zero $z \in [a, 0]$,
  $\dot\varphi$ maintains the sign of $\dot\varphi(z)$ with $|\dot\varphi| \ge \varepsilon_1$;
- outside $\bigcup_{z \in Z} (z - \varepsilon_1, z + \varepsilon_1)$, $|\varphi| \ge \varepsilon_2$.

## Main declarations

- `exists_regularSet_nbhd_scale`: spatial isolation radius $\varepsilon_1 > 0$ and uniform lower
  bound $\varepsilon_2 > 0$ on $|\varphi|$ away from the zero set of $\varphi \in \mathcal{R}_a$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.2 ( (ii)): `exists_regularSet_nbhd_scale`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section NeighbourhoodScale

/-- Spatial isolation scale $\varepsilon_1 > 0$ and positive lower bound $\varepsilon_2 > 0$ on
$|\varphi|$ outside $\bigcup_{z \in Z} (z - \varepsilon_1, z + \varepsilon_1)$ for
$\varphi \in \mathcal{R}_a$ ( (ii)). -/
theorem exists_regularSet_nbhd_scale {δ r a : ℝ} (hr : 0 < r) (ha : a ∈ Ico (-r) 0)
    {N : ℕ} {φ : PhaseSpace r N} (hφ : φ ∈ RegularSet δ r N a) :
    ∃ (Zfin : Finset ℝ) (ε₁ ε₂ : ℝ),
      (∀ s, s ∈ Zfin ↔ s ∈ truncKSet a N ∧ extendByZero r N φ s = 0) ∧
      0 < ε₁ ∧ 0 < ε₂ ∧ ε₁ < 1 / 4 ∧ a + 4 * ε₁ < 0 ∧
      (∀ z₁ ∈ Zfin, ∀ z₂ ∈ Zfin, z₁ ≠ z₂ → 4 * ε₁ < |z₁ - z₂|) ∧
      (∀ z ∈ Zfin, z ≠ a → 4 * ε₁ < |z - a|) ∧
      (∀ z ∈ Zfin, z ≠ 0 → 4 * ε₁ < |z|) ∧
      (∀ z ∈ Zfin, ∀ m ∈ Icc 1 N, (m : ℝ) ≠ z → 4 * ε₁ < |z - (m : ℝ)|) ∧
      (∀ z ∈ Zfin, z ∈ Icc a 0 →
        2 * ε₁ ≤ |segDeriv r N φ z| ∧
        ∀ s ∈ Icc (-r) 0, |s - z| ≤ 2 * ε₁ →
          0 < segDeriv r N φ s * segDeriv r N φ z ∧ ε₁ ≤ |segDeriv r N φ s|) ∧
      (extendByZero r N φ a ≠ 0 →
        ∀ s ∈ Icc (max (-r) (a - 2 * ε₁)) a, extendByZero r N φ s ≠ 0) ∧
      (∀ s ∈ truncKSet (max (-r) (a - ε₁)) N \ ⋃ z ∈ Zfin, Ioo (z - ε₁) (z + ε₁),
        extendByZero r N φ s ≠ 0 ∧ ε₂ ≤ |extendByZero r N φ s|) := by
  classical
  have hZ_fin : {s ∈ truncKSet a N | extendByZero r N φ s = 0}.Finite :=
    finite_zeroSet_of_mem_regularSet hr ha hφ
  have hφ_c1 : IsC1Segment r N φ := hφ.1.2.1
  have hφ_cont : ContinuousOn (extendByZero r N φ) (Icc (-r) 0) := hφ_c1.continuousOn
  have hd_cont : ContinuousOn (segDeriv r N φ) (Icc (-r) 0) := continuousOn_segDeriv hr N hφ_c1
  let Zfin := hZ_fin.toFinset
  let P := Zfin ∪ {a, 0} ∪ (Finset.Icc 1 N).image (fun m : ℕ ↦ (m : ℝ))
  let pairs := P.offDiag
  have hex_pair_sep : ∃ d_sep > 0, ∀ p ∈ pairs, 4 * d_sep < |p.1 - p.2| := by
    by_cases hp : pairs.Nonempty
    · let m := pairs.inf' hp (fun p ↦ |p.1 - p.2|)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp_mem
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp_mem).2.2)
      refine ⟨m / 8, by linarith, fun p hp_mem ↦ ?_⟩
      have hle : m ≤ |p.1 - p.2| := Finset.inf'_le _ hp_mem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      exact ⟨1, zero_lt_one, fun p hp_mem ↦ by simp [hp] at hp_mem⟩
  obtain ⟨d_sep, hd_sep, hpair_sep⟩ := hex_pair_sep
  let Z_Icc := Zfin.filter (fun z ↦ z ∈ Icc a 0)
  have hex_deriv_sep : ∃ d_der > 0, ∀ z ∈ Z_Icc,
      2 * d_der ≤ |segDeriv r N φ z| ∧
      ∀ s ∈ Icc (-r) 0, |s - z| ≤ 2 * d_der →
        0 < segDeriv r N φ s * segDeriv r N φ z ∧ d_der ≤ |segDeriv r N φ s| := by
    by_cases hz : Z_Icc.Nonempty
    · have hper_z : ∀ z ∈ Z_Icc, ∃ dz > 0,
          2 * dz ≤ |segDeriv r N φ z| ∧
          ∀ s ∈ Icc (-r) 0, |s - z| ≤ 2 * dz →
            0 < segDeriv r N φ s * segDeriv r N φ z ∧ dz ≤ |segDeriv r N φ s| := by
        intro z hz_mem
        have hz_prop := Finset.mem_filter.mp hz_mem
        have hz0 : extendByZero r N φ z = 0 := (hZ_fin.mem_toFinset.mp hz_prop.1).2
        have hdz_ne : segDeriv r N φ z ≠ 0 := hφ.1.2.2 z hz_prop.2 hz0
        have hdz_pos : 0 < |segDeriv r N φ z| := abs_pos.mpr hdz_ne
        obtain ⟨δz, hδz_pos, hball⟩ := Metric.continuousWithinAt_iff.mp
          (hd_cont z (Icc_subset_Icc_left ha.1 hz_prop.2)) (|segDeriv r N φ z| / 2)
          (half_pos hdz_pos)
        refine ⟨min (|segDeriv r N φ z| / 4) (δz / 4),
          lt_min (by linarith) (by linarith), ?_, ?_⟩
        · have : min (|segDeriv r N φ z| / 4) (δz / 4) ≤ |segDeriv r N φ z| / 4 :=
            min_le_left _ _
          linarith
        · intro s hs hdist
          have hlt_δz : dist s z < δz := by
            rw [Real.dist_eq]
            have : min (|segDeriv r N φ z| / 4) (δz / 4) ≤ δz / 4 := min_le_right _ _
            linarith
          have hs_dist := hball hs hlt_δz
          rw [Real.dist_eq, abs_lt] at hs_dist
          have hmin_le : min (|segDeriv r N φ z| / 4) (δz / 4) ≤ |segDeriv r N φ z| / 4 :=
            min_le_left _ _
          rcases lt_or_gt_of_ne hdz_ne with hneg | hpos
          · rw [abs_of_neg hneg] at hs_dist hmin_le
            have hs_neg : segDeriv r N φ s < 0 := by linarith [hs_dist.2]
            refine ⟨mul_pos_of_neg_of_neg hs_neg hneg, ?_⟩
            rw [abs_of_neg hs_neg, abs_of_neg hneg]
            exact hmin_le.trans (by linarith [hs_dist.2])
          · rw [abs_of_pos hpos] at hs_dist hmin_le
            have hs_pos : 0 < segDeriv r N φ s := by linarith [hs_dist.1]
            refine ⟨mul_pos hs_pos hpos, ?_⟩
            rw [abs_of_pos hs_pos, abs_of_pos hpos]
            exact hmin_le.trans (by linarith [hs_dist.1])
      choose dz_fn hdz_pos hdz_spec using hper_z
      let d_der := Z_Icc.inf' hz (fun z ↦ if h : z ∈ Z_Icc then dz_fn z h else 1)
      have hd_der_pos : 0 < d_der := by
        rw [Finset.lt_inf'_iff]
        intro z hz_mem
        rw [dite_eq_left hz_mem]
        exact hdz_pos z hz_mem
      refine ⟨d_der, hd_der_pos, fun z hz_mem ↦ ?_⟩
      have hle : d_der ≤ dz_fn z hz_mem := by
        have := Finset.inf'_le (fun z ↦ if h : z ∈ Z_Icc then dz_fn z h else 1) hz_mem
        rwa [dite_eq_left hz_mem] at this
      obtain ⟨h1, h2⟩ := hdz_spec z hz_mem
      refine ⟨by linarith, fun s hs hdist ↦ ?_⟩
      obtain ⟨h2a, h2b⟩ := h2 s hs (by linarith)
      exact ⟨h2a, hle.trans h2b⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hz
      exact ⟨1, zero_lt_one, fun z hz_mem ↦ by simp [hz] at hz_mem⟩
  obtain ⟨d_der, hd_der, hderiv_sep⟩ := hex_deriv_sep
  have hex_a_sep : ∃ d_a > 0, extendByZero r N φ a ≠ 0 →
      ∀ s ∈ Icc (max (-r) (a - 2 * d_a)) a, extendByZero r N φ s ≠ 0 := by
    by_cases ha0 : extendByZero r N φ a = 0
    · exact ⟨1, zero_lt_one, fun hne ↦ absurd ha0 hne⟩
    · obtain ⟨δa, hδa_pos, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hφ_cont a ⟨ha.1, ha.2.le⟩) (|extendByZero r N φ a| / 2)
        (half_pos (abs_pos.mpr ha0))
      refine ⟨δa / 4, by linarith, fun _ s hs hs0 ↦ ?_⟩
      have hsIcc : s ∈ Icc (-r) 0 := ⟨(le_max_left _ _).trans hs.1, hs.2.trans ha.2.le⟩
      have hdist : dist s a < δa := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        have : a - 2 * (δa / 4) ≤ s := (le_max_right _ _).trans hs.1
        linarith
      have hd := hball hsIcc hdist
      rw [Real.dist_eq, hs0, zero_sub, abs_neg] at hd
      linarith [abs_pos.mpr ha0]
  obtain ⟨d_a, hd_a, ha_sep⟩ := hex_a_sep
  let ε₁ := min (min (1 / 16) (-a / 8)) (min (min d_sep d_der) d_a)
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min (by norm_num) (by linarith [ha.2])) (lt_min (lt_min hd_sep hd_der) hd_a)
  have hε₁_dsep : ε₁ ≤ d_sep :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hZa_sep : ∀ z ∈ Zfin, z ≠ a → 4 * ε₁ < |z - a| := by
    intro z hz hne
    have haP : a ∈ P := Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
    have hlt := hpair_sep (z, a) (Finset.mem_offDiag.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hz), haP, hne⟩)
    linarith
  have ha_no_zero : extendByZero r N φ a ≠ 0 →
      ∀ s ∈ Icc (max (-r) (a - 2 * ε₁)) a, extendByZero r N φ s ≠ 0 := by
    intro hne s hs
    have hle : ε₁ ≤ d_a := (min_le_right _ _).trans (min_le_right _ _)
    refine ha_sep hne s ⟨?_, hs.2⟩
    have hs_right : a - 2 * ε₁ ≤ s := (le_max_right _ _).trans hs.1
    exact max_le ((le_max_left _ _).trans hs.1) (by linarith)
  let Kout := truncKSet (max (-r) (a - ε₁)) N \ ⋃ z ∈ Zfin, Ioo (z - ε₁) (z + ε₁)
  have hKout_comp : IsCompact Kout := by
    have hcl1 : IsClosed (truncKSet (max (-r) (a - ε₁)) N) :=
      isClosed_Icc.union ((Set.finite_Icc 1 N).image _).isClosed
    have hop : IsOpen (⋃ z ∈ Zfin, Ioo (z - ε₁) (z + ε₁)) :=
      isOpen_biUnion fun _ _ ↦ isOpen_Ioo
    have hsubK : truncKSet (max (-r) (a - ε₁)) N ⊆ KSet r N := by
      rintro s (hsIcc | hsNat)
      · exact Or.inl ⟨(le_max_left _ _).trans hsIcc.1, hsIcc.2⟩
      · exact Or.inr hsNat
    exact (isCompact_KSet r N).of_isClosed_subset (hcl1.sdiff hop) (sdiff_subset.trans hsubK)
  have hKout_cont : ContinuousOn (extendByZero r N φ) Kout := by
    have hsubK : Kout ⊆ KSet r N := by
      rintro s ⟨hsIcc | hsNat, _⟩
      · exact Or.inl ⟨(le_max_left _ _).trans hsIcc.1, hsIcc.2⟩
      · exact Or.inr hsNat
    have hdom : Continuous (Kout.domRestrict (extendByZero r N φ)) := by
      convert φ.continuous.comp (continuous_subtype_val.subtype_mk
        fun x : Kout ↦ hsubK x.2) using 1
      ext x
      exact extendByZero_of_mem φ (hsubK x.2)
    exact continuousOn_iff_continuous_domRestrict.mpr hdom
  have hKout_ne : ∀ s ∈ Kout, extendByZero r N φ s ≠ 0 := by
    rintro s ⟨hs_tr, hs_not_in⟩ hs0
    simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at hs_not_in
    rcases hs_tr with hsIcc | hsNat
    · by_cases hsa : a ≤ s
      · have hsZ : s ∈ Zfin := hZ_fin.mem_toFinset.mpr ⟨Or.inl ⟨hsa, hsIcc.2⟩, hs0⟩
        linarith [hs_not_in s hsZ (by linarith)]
      · push Not at hsa
        have ha_not_Z : a ∉ Zfin := fun haZ ↦ by
          have ha_low : a - ε₁ ≤ s := (le_max_right _ _).trans hsIcc.1
          have ha0 : extendByZero r N φ a = 0 := (hZ_fin.mem_toFinset.mp haZ).2
          have hsa_sub : Icc s a ⊆ Icc (-r) 0 :=
            Icc_subset_Icc ((le_max_left _ _).trans hsIcc.1) ha.2.le
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (extendByZero r N φ)
            (segDeriv r N φ) hsa (hφ_cont.mono hsa_sub) fun u hu ↦
              ((hasDerivWithinAt_extendByZero N hφ_c1
                (hsa_sub (Ioo_subset_Icc_self hu))).mono hsa_sub).hasDerivAt
                (Icc_mem_nhds hu.1 hu.2)
          rw [ha0, hs0, sub_self, zero_div] at hslope
          have hξ_dist : |ξ - a| ≤ 2 * ε₁ := by
            rw [abs_of_neg (sub_neg.mpr hξ.2)]; linarith [hξ.1]
          have hder_pos := ((hderiv_sep a (Finset.mem_filter.mpr ⟨haZ, ⟨le_rfl, ha.2.le⟩⟩)).2
            ξ (hsa_sub (Ioo_subset_Icc_self hξ)) (by
              have : ε₁ ≤ d_der :=
                (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
              linarith)).2
          rw [hslope, abs_zero] at hder_pos
          linarith [hd_der]
        have ha_ne : extendByZero r N φ a ≠ 0 := fun ha0 ↦
          ha_not_Z (hZ_fin.mem_toFinset.mpr ⟨Or.inl ⟨le_rfl, ha.2.le⟩, ha0⟩)
        have hs_right : a - ε₁ ≤ s := (le_max_right _ _).trans hsIcc.1
        have hlow : max (-r) (a - 2 * ε₁) ≤ s :=
          max_le ((le_max_left _ _).trans hsIcc.1) (by linarith)
        exact ha_no_zero ha_ne s ⟨hlow, hsa.le⟩ hs0
    · have hsZ : s ∈ Zfin := hZ_fin.mem_toFinset.mpr ⟨Or.inr hsNat, hs0⟩
      linarith [hs_not_in s hsZ (by linarith)]
  have hex_eps2 : ∃ ε₂ > 0, ∀ s ∈ Kout, ε₂ ≤ |extendByZero r N φ s| := by
    by_cases hKne : Kout.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hKout_comp.exists_isMinOn hKne
        (continuous_abs.comp_continuousOn hKout_cont)
      refine ⟨|extendByZero r N φ x₀|, abs_pos.mpr (hKout_ne x₀ hx₀), fun s hs ↦ hmin hs⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun s hs ↦ by simp [hKne] at hs⟩
  obtain ⟨ε₂, hε₂_pos, hKout_bound⟩ := hex_eps2
  refine ⟨Zfin, ε₁, ε₂, fun s ↦ hZ_fin.mem_toFinset, hε₁_pos, hε₂_pos, ?_, ?_, ?_, hZa_sep,
    ?_, ?_, ?_, ha_no_zero, fun s hs ↦ ⟨hKout_ne s hs, hKout_bound s hs⟩⟩
  · have : ε₁ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  · have : ε₁ ≤ -a / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [ha.2]
  · intro z₁ hz₁ z₂ hz₂ hne
    have hlt := hpair_sep (z₁, z₂) (Finset.mem_offDiag.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hz₁),
       Finset.mem_union_left _ (Finset.mem_union_left _ hz₂), hne⟩)
    linarith
  · intro z hz hne
    have h0P : (0 : ℝ) ∈ P := Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
    have hlt := hpair_sep (z, 0) (Finset.mem_offDiag.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hz), h0P, hne⟩)
    simpa using (by linarith : 4 * ε₁ < |z - 0|)
  · intro z hz m hm hne
    have hmP : (m : ℝ) ∈ P :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr hm, rfl⟩)
    have hlt := hpair_sep (z, (m : ℝ)) (Finset.mem_offDiag.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hz), hmP, hne.symm⟩)
    linarith
  · intro z hz hzIcc
    have hle : ε₁ ≤ d_der :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨h1, h2⟩ := hderiv_sep z (Finset.mem_filter.mpr ⟨hz, hzIcc⟩)
    refine ⟨by linarith, fun s hs hdist ↦ ?_⟩
    obtain ⟨h2a, h2b⟩ := h2 s hs (by linarith)
    exact ⟨h2a, hle.trans h2b⟩

end NeighbourhoodScale

end Papers.arxiv_2502_03648
