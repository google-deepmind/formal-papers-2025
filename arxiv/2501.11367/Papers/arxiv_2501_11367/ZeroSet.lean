module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Multidim.Basic
public import Papers.arxiv_2501_11367.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zero Set, Multiplicity One, Line Dichotomy, and Level-2 Tiling

Structural consequences of the zero-set equation for spectra of the two-segment probability
measure `twoSegmentMeasure t` from M. N. Kolountzakis and S. Wu,
*Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367`):

1. **Spectral separation, nonemptiness, and infiniteness**: uniform separation of any orthonormal
   exponential family (`exists_pos_le_dist_of_orthonormal_expCharLp`,
   `exists_pos_le_dist_of_isSpectralPair`), nonemptiness (`nonempty_of_isSpectralPair`),
   origin-normalized translation (`exists_isSpectralPair_zero_mem`), and infiniteness of every
   spectrum of `twoSegmentMeasure t` (`infinite_of_isSpectralPair_twoSegmentMeasure`).
2. **Multiplicity 1**: injectivity of both coordinate projections on any spectrum of
   `twoSegmentMeasure t` (`injOn_fst_of_isSpectralPair_twoSegmentMeasure`,
   `injOn_snd_of_isSpectralPair_twoSegmentMeasure`) and nonvanishing of coordinates off the origin
   (`fst_ne_zero_of_mem_of_zero_mem`, `snd_ne_zero_of_mem_of_zero_mem`).
3. **Impossibility of integer-lattice spectra**: Parseval contradiction ruling out
   `Λ ⊆ Set.range (zLatticeVec (d := 2))`
   (`not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure`).
4. **Greenfeld–Lev union lemma and line dichotomy**:
   `subset_left_or_subset_right_of_sub_subset_union` and
   `sub_eq_div_of_isSpectralPair_twoSegmentMeasure`.
5. **Level-2 sinc-squared tiling and uniform unit-interval density bounds**:
   `two_eq_tsum_unitSinc_sq_of_isSpectralPair`, `two_eq_tsum_unitSinc_sq_fst`,
   `two_eq_tsum_unitSinc_sq_snd`, `fourierMeasure_centeredCube_one`,
   `two_eq_tsum_fourier_centeredCube_fst`, `finite_inter_Icc_fst_of_isSpectralPair`,
   `ncard_fst_inter_Icc_le_four`, `finite_inter_Icc_snd_of_isSpectralPair`,
   `ncard_snd_inter_Icc_le_four`, `finite_fst_inter_Icc_of_isSpectralPair`,
   `finite_snd_inter_Icc_of_isSpectralPair`, `finite_inter_Icc_of_isSpectralPair`,
   `finite_inter_Icc_snd_strip_of_isSpectralPair`,
   `exists_pos_le_abs_sub_fst_of_isSpectralPair`, and
   `exists_pos_le_abs_sub_snd_of_isSpectralPair`.

## Main declarations

* `exists_pos_le_dist_of_orthonormal_expCharLp`, `exists_pos_le_dist_of_isSpectralPair`,
  `nonempty_of_isSpectralPair`, `exists_isSpectralPair_zero_mem`,
  `infinite_of_isSpectralPair_twoSegmentMeasure`
* `injOn_fst_of_isSpectralPair_twoSegmentMeasure`,
  `injOn_snd_of_isSpectralPair_twoSegmentMeasure`,
  `fst_ne_zero_of_mem_of_zero_mem`, `snd_ne_zero_of_mem_of_zero_mem`
* `not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure`
* `subset_left_or_subset_right_of_sub_subset_union`,
  `sub_eq_div_of_isSpectralPair_twoSegmentMeasure`
* `two_eq_tsum_unitSinc_sq_of_isSpectralPair`, `two_eq_tsum_unitSinc_sq_fst`,
  `two_eq_tsum_unitSinc_sq_snd`, `fourierMeasure_centeredCube_one`,
  `two_eq_tsum_fourier_centeredCube_fst`, `finite_inter_Icc_fst_of_isSpectralPair`,
  `ncard_fst_inter_Icc_le_four`, `finite_inter_Icc_snd_of_isSpectralPair`,
  `ncard_snd_inter_Icc_le_four`, `finite_fst_inter_Icc_of_isSpectralPair`,
  `finite_snd_inter_Icc_of_isSpectralPair`, `finite_inter_Icc_of_isSpectralPair`,
  `finite_inter_Icc_snd_strip_of_isSpectralPair`,
  `exists_pos_le_abs_sub_fst_of_isSpectralPair`,
  `exists_pos_le_abs_sub_snd_of_isSpectralPair`

## Source correspondence

* `sticks.tex`:
  * Section 2 (`\label{s:zero-set}`, `\eqref{two-groups}`, lines 329–361) and
    `\label{th:lines}`: `subset_left_or_subset_right_of_sub_subset_union`,
    `sub_eq_div_of_isSpectralPair_twoSegmentMeasure`.
  * Remark `\label{rem:z2}` (lines 363–373): `injOn_fst_of_isSpectralPair_twoSegmentMeasure`,
    `injOn_snd_of_isSpectralPair_twoSegmentMeasure`, `fst_ne_zero_of_mem_of_zero_mem`,
    `snd_ne_zero_of_mem_of_zero_mem`, `not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure`.
  * Section 4, Lemma `\label{l:tiling}` (`\eqref{2-tiling}`, lines 560–578):
    `two_eq_tsum_unitSinc_sq_of_isSpectralPair`, `two_eq_tsum_unitSinc_sq_fst`,
    `two_eq_tsum_fourier_centeredCube_fst`, `finite_inter_Icc_fst_of_isSpectralPair`,
    `ncard_fst_inter_Icc_le_four`, `exists_pos_le_abs_sub_fst_of_isSpectralPair`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Spectral separation, nonemptiness, and infiniteness -/

section SpectralBasics

/-- Any orthonormal family of exponential characters in `L^2(μ)` for a Borel probability
measure `μ` on `EuclideanSpace ℝ (Fin d)` is uniformly separated in norm. -/
theorem exists_pos_le_dist_of_orthonormal_expCharLp {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    ∃ δ > 0, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂ := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_fourierMeasure μ).continuousAt (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hclose := hball (by simpa [dist_eq_norm, norm_sub_rev] using hlt : dist (l₂ - l₁) 0 < δ)
  rw [(orthonormal_expCharLp_iff μ Λ).mp h l₁ hl₁ l₂ hl₂ hne,
    fourierMeasure_zero_eq_one, dist_zero_left, norm_one] at hclose
  linarith

/-- Any spectrum `Λ` of a spectral pair `(μ, Λ)` is uniformly discrete. -/
theorem exists_pos_le_dist_of_isSpectralPair {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsSpectralPair μ Λ) :
    ∃ δ > 0, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂ := by
  have := hΛ.isProbabilityMeasure
  exact exists_pos_le_dist_of_orthonormal_expCharLp hΛ.orthonormal

/-- Any spectrum in a spectral pair is nonempty. -/
theorem nonempty_of_isSpectralPair {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectralPair μ Λ) : Λ.Nonempty := by
  have := hΛ.isProbabilityMeasure
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hQ := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp hΛ 0
  rw [hne, spectralSum_empty] at hQ
  norm_num at hQ

/-- Any spectral pair can be translated so that the spectrum contains the origin `0`. -/
theorem exists_isSpectralPair_zero_mem {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectralPair μ Λ) :
    ∃ l₀ ∈ Λ, IsSpectralPair μ ((· + (-l₀)) '' Λ) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ (· + (-l₀)) '' Λ := by
  obtain ⟨l₀, hl₀⟩ := nonempty_of_isSpectralPair hΛ
  exact ⟨l₀, hl₀, hΛ.image_add_right (-l₀), l₀, hl₀, add_neg_cancel l₀⟩

private lemma exists_orthonormal_fin_twoSegmentMeasure (t : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ w : Fin N → Lp ℂ 2 (twoSegmentMeasure t), Orthonormal ℂ w := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let I : Fin N → Set ℝ :=
    fun j ↦ Set.Ico (t + (j : ℝ) / N) (t + ((j : ℝ) + 1) / N)
  let ψ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun j p ↦ if p 1 = 0 ∧ p 0 ∈ I j then 1 else 0
  have hψ_meas : ∀ j : Fin N, Measurable (ψ j) := fun j ↦ by
    have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0 ∧ p 0 ∈ I j} :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable (measurableSet_singleton 0)).inter
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Ico)
    exact Measurable.ite hs measurable_const measurable_const
  have hψ_mem : ∀ j : Fin N, MemLp (ψ j) 2 (twoSegmentMeasure t) := fun j ↦
    MemLp.of_bound (hψ_meas j).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [ψ]; split_ifs <;> simp)
  let v : Fin N → Lp ℂ 2 (twoSegmentMeasure t) := fun j ↦ (hψ_mem j).toLp (ψ j)
  have hv_orth : ∀ j k : Fin N, j ≠ k → ⟪v j, v k⟫_ℂ = 0 := fun j k hjk ↦ by
    rw [L2.inner_def]
    have hae : (fun p ↦ ⟪(v j : EuclideanSpace ℝ (Fin 2) → ℂ) p,
        (v k : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[twoSegmentMeasure t] 0 := by
      filter_upwards [(hψ_mem j).coeFn_toLp, (hψ_mem k).coeFn_toLp] with p hpj hpk
      rw [hpj, hpk, RCLike.inner_apply, Pi.zero_apply]
      dsimp only [ψ]
      by_cases h1 : p 1 = 0 ∧ p 0 ∈ I j
      · by_cases h2 : p 1 = 0 ∧ p 0 ∈ I k
        · exfalso
          have hne_val : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne_val with hlt | hlt
          · have hle : ((j : ℝ) + 1) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
            have hdiv : ((j : ℝ) + 1) / N ≤ (k : ℝ) / N := div_le_div_of_nonneg_right hle hN_pos.le
            linarith [h1.2.2, h2.2.1]
          · have hle : ((k : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
            have hdiv : ((k : ℝ) + 1) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hle hN_pos.le
            linarith [h2.2.2, h1.2.1]
        · have hpk : p 0 ∉ I k := fun hk ↦ h2 ⟨h1.1, hk⟩
          simp [h1, hpk]
      · simp [h1]
    rw [integral_congr_ae hae]
    simp
  have hv_ne : ∀ j : Fin N, v j ≠ 0 := fun j hj ↦ by
    have h0 : (⟪v j, v j⟫_ℂ).re = 0 := by rw [hj, inner_zero_left, Complex.zero_re]
    have hinner : ⟪v j, v j⟫_ℂ = ∫ p, ψ j p ∂(twoSegmentMeasure t) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_mem j).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply]
      dsimp only [ψ]
      split_ifs <;> simp
    have hhoriz : (fun x ↦ ψ j (horizEmbed x)) = (I j).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x
      simp [ψ, Set.indicator_apply]
    have hint_real : Integrable ((I j).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const
        (hs := (Real.volume_Ico.trans_lt ENNReal.ofReal_lt_top).ne)).integrable_indicator
        measurableSet_Ico
    have hint_ind : Integrable ((I j).indicator (fun _ ↦ (1 : ℂ))) volume :=
      (Complex.ofRealCLM.integrable_comp hint_real).congr (ae_of_all _ fun x ↦ by
        dsimp only
        by_cases hx : x ∈ I j <;> simp [hx])
    have hint_C : IntervalIntegrable (fun x ↦ ψ j (horizEmbed x)) volume t (t + 1) := by
      rw [hhoriz]
      exact hint_ind.intervalIntegrable
    have hval := integral_horiz_twoSegmentMeasure t hint_C fun y _ hy0 ↦ by simp [ψ, hy0]
    rw [hhoriz] at hval
    have hre : (∫ p, ψ j p ∂(twoSegmentMeasure t)).re =
        (1 / 2 : ℝ) * ∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℝ)) x := by
      rw [hval, Complex.real_smul, Complex.re_ofReal_mul]
      congr 1
      have hre_eq : (fun x : ℝ ↦ Complex.reCLM ((I j).indicator (fun _ ↦ (1 : ℂ)) x)) =
          (I j).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ I j <;> simp [hx]
      rw [← hre_eq]
      exact (Complex.reCLM.intervalIntegral_comp_comm
        (hint_ind.intervalIntegrable : IntervalIntegrable _ volume t (t + 1))).symm
    rw [hinner, hre] at h0
    have hI_int : ∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℝ)) x =
        volume.real (Set.Ioc t (t + 1) ∩ I j) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
    have hsub : Set.Ioo (t + (j : ℝ) / N) (t + ((j : ℝ) + 1) / N) ⊆
        Set.Ioc t (t + 1) ∩ I j := fun x ⟨hx1, hx2⟩ ↦ by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN_pos.le
      have hj1 : ((j : ℝ) + 1) / N ≤ 1 := (div_le_one hN_pos).mpr (by
        exact_mod_cast Nat.succ_le_of_lt j.isLt)
      exact ⟨⟨by linarith, by linarith⟩, ⟨hx1.le, hx2⟩⟩
    have hfin_set : volume (Set.Ioc t (t + 1) ∩ I j) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt
        (Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top)).ne
    have hvol_pos : 0 < volume.real (Set.Ioo (t + (j : ℝ) / N) (t + ((j : ℝ) + 1) / N)) := by
      rw [Real.volume_real_Ioo, add_sub_add_left_eq_sub, ← sub_div, add_sub_cancel_left,
        max_eq_left (one_div_nonneg.mpr hN_pos.le)]
      exact one_div_pos.mpr hN_pos
    have hpos_int : 0 < ∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℝ)) x := by
      rw [hI_int]
      exact hvol_pos.trans_le (measureReal_mono hsub hfin_set)
    linarith
  let w : Fin N → Lp ℂ 2 (twoSegmentMeasure t) := fun j ↦ ((‖v j‖⁻¹ : ℝ) : ℂ) • v j
  refine ⟨w, ?_⟩
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hjk : j = k
  · subst hjk
    dsimp only [w]
    simp only [↓reduceIte]
    rw [inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne j))]
    norm_num
  · simp only [w, hjk, ↓reduceIte, inner_smul_left, inner_smul_right, hv_orth j k hjk, mul_zero]

/-- Every spectrum `Λ` of `twoSegmentMeasure t` is infinite. -/
theorem infinite_of_isSpectralPair_twoSegmentMeasure {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    Λ.Infinite := by
  classical
  intro hfin
  let N : ℕ := Λ.ncard + 1
  obtain ⟨w, hw_orth⟩ := exists_orthonormal_fin_twoSegmentMeasure t N (Nat.succ_pos _)
  have hlin : LinearIndependent ℂ w := hw_orth.linearIndependent
  let rng := Set.range fun l : Λ ↦ expCharLp (twoSegmentMeasure t) l.1
  let S : Submodule ℂ (Lp ℂ 2 (twoSegmentMeasure t)) := Submodule.span ℂ rng
  have : Fintype Λ := hfin.fintype
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hS_closed : IsClosed (S : Set (Lp ℂ 2 (twoSegmentMeasure t))) :=
    S.isClosed_of_finiteDimensional
  have hS_top : S = ⊤ := by
    have hcl : S.topologicalClosure = S := SetLike.coe_injective hS_closed.closure_eq
    rw [← hcl]
    exact hΛ.dense_span
  have : Module.Finite ℂ (Lp ℂ 2 (twoSegmentMeasure t)) :=
    Module.Finite.equiv (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ S hS_top.symm)).symm
  have hcard1 : N ≤ Module.finrank ℂ (Lp ℂ 2 (twoSegmentMeasure t)) := by
    simpa [Fintype.card_fin] using hlin.fintype_card_le_finrank
  have hcard2 : Module.finrank ℂ (Lp ℂ 2 (twoSegmentMeasure t)) ≤ Fintype.card Λ := by
    have hfin_rng : rng.Finite := Set.finite_range _
    have hle : Module.finrank ℂ S ≤ hfin_rng.toFinset.card := by
      simpa [S] using finrank_span_le_card (R := ℂ) rng
    have hrng_eq : hfin_rng.toFinset =
        Finset.univ.image (fun l : Λ ↦ expCharLp (twoSegmentMeasure t) l.1) := by
      ext y; simp [rng]
    have hrng_card : hfin_rng.toFinset.card ≤ Fintype.card Λ := by
      rw [hrng_eq]; exact Finset.card_image_le
    rw [← finrank_top ℂ (Lp ℂ 2 (twoSegmentMeasure t)), ← hS_top]
    exact hle.trans hrng_card
  have hncard : Fintype.card Λ = Λ.ncard := by
    have h1 : Fintype.card Λ = hfin.toFinset.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset.symm)).trans
        (Fintype.card_coe hfin.toFinset)
    have h2 : Λ.ncard = hfin.toFinset.card := by
      conv_lhs => rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
    omega
  omega

end SpectralBasics

/-! ### 2. Multiplicity 1 -/

section MultiplicityOne

/-- Any spectrum `Λ` of `twoSegmentMeasure t` projects injectively onto the first coordinate. -/
theorem injOn_fst_of_isSpectralPair_twoSegmentMeasure {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    Set.InjOn (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) Λ := by
  intro l₁ hl₁ l₂ hl₂ h0
  by_contra hne
  have hzero : fourierMeasure (twoSegmentMeasure t) (l₂ - l₁) = 0 :=
    (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal l₁ hl₁ l₂ hl₂ hne
  have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
  have hsub0 : (l₂ - l₁) 0 = 0 := by simp [h0]
  rw [hsub0, unitSinc_zero, abs_one] at habs
  have hsub1 : (l₂ - l₁) 1 = 0 := by
    by_contra h1
    linarith [abs_unitSinc_lt_one_of_ne_zero h1]
  exact hne (sub_eq_zero.mp (by ext i; fin_cases i <;> simp [hsub0, hsub1])).symm

/-- Any spectrum `Λ` of `twoSegmentMeasure t` projects injectively onto the second coordinate. -/
theorem injOn_snd_of_isSpectralPair_twoSegmentMeasure {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    Set.InjOn (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) Λ := by
  have hswap := (isSpectralPair_swap_iff t Λ).mpr hΛ
  have hinj := injOn_fst_of_isSpectralPair_twoSegmentMeasure hswap
  intro l₁ hl₁ l₂ hl₂ h1
  apply swapEuclideanFinTwo.injective
  exact hinj ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩ (by simpa using h1)

/-- Every nonzero element of a spectrum `Λ` of `twoSegmentMeasure t` containing `0` has nonzero
first coordinate. -/
theorem fst_ne_zero_of_mem_of_zero_mem {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ)
    {l : EuclideanSpace ℝ (Fin 2)} (hl : l ∈ Λ) (hne : l ≠ 0) : l 0 ≠ 0 := fun hz ↦
  hne (injOn_fst_of_isSpectralPair_twoSegmentMeasure hΛ hl h0 (by simp [hz]))

/-- Every nonzero element of a spectrum `Λ` of `twoSegmentMeasure t` containing `0` has nonzero
second coordinate. -/
theorem snd_ne_zero_of_mem_of_zero_mem {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ)
    {l : EuclideanSpace ℝ (Fin 2)} (hl : l ∈ Λ) (hne : l ≠ 0) : l 1 ≠ 0 := fun hz ↦
  hne (injOn_snd_of_isSpectralPair_twoSegmentMeasure hΛ hl h0 (by simp [hz]))

end MultiplicityOne

/-! ### 3. Impossibility of integer-lattice spectra -/

section NotSubsetZLattice

/-- No spectrum `Λ` of `twoSegmentMeasure t` containing `0` can be contained in the integer
lattice `ℤ²`. -/
theorem not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ¬ Λ ⊆ Set.range (zLatticeVec (d := 2)) := by
  intro hsub
  let ρ := twoSegmentMeasure t
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ if p 1 = 0 then 1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
      (measurableSet_singleton 0)) measurable_const measurable_const
  have hf_mem : MemLp f 2 ρ := MemLp.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
    dsimp only [f]; split_ifs <;> simp)
  let fLp : Lp ℂ 2 ρ := hf_mem.toLp f
  have hnorm_inner : ⟪fLp, fLp⟫_ℂ = (1 / 2 : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun p ↦ ⟪(fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p,
        (fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[ρ] f := by
      filter_upwards [hf_mem.coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply]
      dsimp only [f]
      split_ifs <;> simp
    rw [integral_congr_ae hae]
    have hhoriz : (fun x ↦ f (horizEmbed x)) = fun _ ↦ (1 : ℂ) := by ext x; simp [f]
    have hint : IntervalIntegrable (fun x ↦ f (horizEmbed x)) volume t (t + 1) := by
      rw [hhoriz]; exact intervalIntegrable_const
    rw [integral_horiz_twoSegmentMeasure t hint fun y _ hy0 ↦ by simp [f, hy0], hhoriz,
      intervalIntegral.integral_const]
    simp [Complex.real_smul]
  obtain ⟨b, hb⟩ := (isSpectralPair_iff_exists_hilbertBasis ρ Λ).mp hΛ
  have hcoeff : ∀ l : Λ, ⟪b l, fLp⟫_ℂ = if l.1 = 0 then (1 / 2 : ℂ) else 0 := fun l ↦ by
    rw [hb l, L2.inner_def]
    have hae : (fun p ↦ ⟪(expCharLp ρ l.1 : EuclideanSpace ℝ (Fin 2) → ℂ) p,
        (fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[ρ]
        fun p ↦ expChar (-l.1) p * f p := by
      filter_upwards [expCharLp_ae_eq ρ l.1, hf_mem.coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expChar]
    rw [integral_congr_ae hae]
    have hhoriz : (fun x ↦ expChar (-l.1) (horizEmbed x) * f (horizEmbed x)) =
        fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((-(l.1 0) : ℝ) * (x : ℂ))) := by
      ext x
      simp only [f, horizEmbed_apply_one, ↓reduceIte, mul_one, expChar_horizEmbed, PiLp.neg_apply]
    have hint : IntervalIntegrable
        (fun x ↦ expChar (-l.1) (horizEmbed x) * f (horizEmbed x)) volume t (t + 1) := by
      rw [hhoriz]
      exact (Continuous.intervalIntegrable (by fun_prop) t (t + 1))
    rw [integral_horiz_twoSegmentMeasure t hint fun y _ hy0 ↦ by simp [f, hy0], hhoriz,
      integral_exp_Icc_unit, unitSinc_neg, Complex.real_smul]
    split_ifs with hl0
    · simp [hl0]
    · have hl0_fst : l.1 0 ≠ 0 := fst_ne_zero_of_mem_of_zero_mem hΛ h0 l.2 hl0
      obtain ⟨k, hk⟩ := hsub l.2
      have hk0 : k 0 ≠ 0 := fun hz ↦ hl0_fst (by rw [← hk, zLatticeVec_apply, hz, Int.cast_zero])
      have hsinc : unitSinc (l.1 0) = 0 := by
        rw [← hk, zLatticeVec_apply, unitSinc_int]
        simp [hk0]
      simp [hsinc]
  have hparseval := (b.hasSum_inner_mul_inner fLp fLp).tsum_eq
  let l0 : Λ := ⟨0, h0⟩
  have hsingle : (∑' l : Λ, ⟪fLp, b l⟫_ℂ * ⟪b l, fLp⟫_ℂ) =
      ⟪fLp, b l0⟫_ℂ * ⟪b l0, fLp⟫_ℂ := by
    refine tsum_eq_single l0 fun l hl ↦ ?_
    have hlne : l.1 ≠ 0 := fun hz ↦ hl (Subtype.ext hz)
    simp [hcoeff l, hlne]
  rw [hsingle] at hparseval
  have hl0_coeff : ⟪b l0, fLp⟫_ℂ = (1 / 2 : ℂ) := by simp [hcoeff l0, l0]
  have hl0_conj : ⟪fLp, b l0⟫_ℂ = (1 / 2 : ℂ) := by
    rw [← inner_conj_symm, hl0_coeff,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [hl0_coeff, hl0_conj, hnorm_inner] at hparseval
  norm_num at hparseval

end NotSubsetZLattice

/-! ### 4. Greenfeld–Lev union lemma and line dichotomy -/

section LineDichotomy

/-- Greenfeld–Lev union lemma: if `0 ∈ Λ` and every difference `a - b` of elements of `Λ` lies
in `H₁ ∪ H₂` for two additive subgroups `H₁, H₂`, then `Λ ⊆ H₁` or `Λ ⊆ H₂`. -/
theorem subset_left_or_subset_right_of_sub_subset_union {G : Type*} [AddCommGroup G]
    (H₁ H₂ : AddSubgroup G) (Λ : Set G) (h0 : (0 : G) ∈ Λ)
    (hdiff : ∀ a ∈ Λ, ∀ b ∈ Λ, a - b ∈ H₁ ∨ a - b ∈ H₂) :
    (∀ a ∈ Λ, a ∈ H₁) ∨ (∀ a ∈ Λ, a ∈ H₂) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨a, ha, ha1⟩, ⟨b, hb, hb2⟩⟩ := hnot
  have ha2 : a ∈ H₂ := by
    rcases hdiff a ha 0 h0 with h | h
    · exact False.elim (ha1 (by simpa using h))
    · simpa using h
  have hb1 : b ∈ H₁ := by
    rcases hdiff b hb 0 h0 with h | h
    · simpa using h
    · exact False.elim (hb2 (by simpa using h))
  rcases hdiff a ha b hb with h | h
  · exact ha1 (by simpa using H₁.add_mem h hb1)
  · exact hb2 (by simpa using H₂.sub_mem ha2 h)

/-- For `t ≠ -1 / 2`, every element `l` of a spectrum `Λ` of `twoSegmentMeasure t` containing
`0` satisfies `l 1 - l 0 = k / (2 * t + 1)` for some `k : ℤ`. -/
theorem sub_eq_div_of_isSpectralPair_twoSegmentMeasure {t : ℝ} (ht : t ≠ -1 / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ∀ l ∈ Λ, ∃ k : ℤ, l 1 - l 0 = (k : ℝ) / (2 * t + 1) := by
  have ht0 : 2 * t + 1 ≠ 0 := by intro h; apply ht; linarith
  let H₁ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) := zLattice 2
  let H₂ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {ξ | ∃ k : ℤ, ξ 1 - ξ 0 = (k : ℝ) / (2 * t + 1)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        simp only [PiLp.add_apply, Int.cast_add]
        linear_combination hk₁ + hk₂
      neg_mem' := by
        rintro a ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        simp only [PiLp.neg_apply, Int.cast_neg]
        linear_combination -hk }
  have hdiff : ∀ a ∈ Λ, ∀ b ∈ Λ, a - b ∈ H₁ ∨ a - b ∈ H₂ := fun a ha b hb ↦ by
    by_cases hab : a = b
    · left
      subst hab
      rw [sub_self]
      exact H₁.zero_mem
    · have hzero : fourierMeasure (twoSegmentMeasure t) (a - b) = 0 :=
        (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal b hb a ha
          (Ne.symm hab)
      have hz := (fourierMeasure_twoSegmentMeasure_eq_zero_iff t (a - b)).mp hzero
      have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
      by_cases hs0 : unitSinc ((a - b) 0) = 0
      · left
        rw [hs0, abs_zero] at habs
        have hs1 : unitSinc ((a - b) 1) = 0 := abs_eq_zero.mp habs.symm
        obtain ⟨m, _, hm⟩ := unitSinc_eq_zero_iff.mp hs0
        obtain ⟨n, _, hn⟩ := unitSinc_eq_zero_iff.mp hs1
        refine mem_zLattice_iff.mpr ⟨![m, n], ?_⟩
        ext i
        fin_cases i <;> simp [hm, hn]
      · right
        have hs0C : (unitSinc ((a - b) 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
        have him : (Complex.exp (Real.pi * Complex.I *
            (((a - b) 0 - (a - b) 1) * (2 * t + 1) : ℂ))).im = 0 := by
          rcases abs_eq_abs.mp habs with heq | heq
          · have heqC : (unitSinc ((a - b) 1) : ℂ) = (unitSinc ((a - b) 0) : ℂ) := by
              exact_mod_cast heq.symm
            rw [heqC] at hz
            have hexp : Complex.exp (Real.pi * Complex.I *
                (((a - b) 0 - (a - b) 1) * (2 * t + 1) : ℂ)) = -1 := by
              apply mul_right_cancel₀ hs0C
              simpa using hz
            rw [hexp]
            simp
          · have heqC : -(unitSinc ((a - b) 1) : ℂ) = (unitSinc ((a - b) 0) : ℂ) := by
              exact_mod_cast heq.symm
            rw [heqC] at hz
            have hexp : Complex.exp (Real.pi * Complex.I *
                (((a - b) 0 - (a - b) 1) * (2 * t + 1) : ℂ)) = 1 := by
              apply mul_right_cancel₀ hs0C
              simpa using hz
            rw [hexp]
            simp
        rw [show Real.pi * Complex.I *
              ((↑((a - b) 0) - ↑((a - b) 1)) * (2 * (t : ℂ) + 1)) =
            ((Real.pi * (((a - b) 0 - (a - b) 1) * (2 * t + 1)) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.exp_mul_I] at him
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp him
        have hmul : ((a - b) 0 - (a - b) 1) * (2 * t + 1) = k :=
          mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        refine ⟨-k, ?_⟩
        push_cast
        rw [eq_div_iff ht0]
        linarith
  rcases subset_left_or_subset_right_of_sub_subset_union H₁ H₂ Λ h0 hdiff with hL | hR
  · exfalso
    apply not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure hΛ h0
    intro l hl
    exact mem_zLattice_iff.mp (hL l hl)
  · intro l hl
    exact hR l hl

end LineDichotomy

/-! ### 5. Level-2 tiling and uniform unit-interval density bounds -/

section LevelTwoTiling

/-- Level-2 sinc-squared tiling identity indexed over a spectrum `Λ` of `twoSegmentMeasure t`. -/
theorem two_eq_tsum_unitSinc_sq_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (x : ℝ) :
    Summable (fun l : Λ ↦ unitSinc (x - l.1 0) ^ 2) ∧
      (∑' l : Λ, unitSinc (x - l.1 0) ^ 2) = 2 := by
  let ρ := twoSegmentMeasure t
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    if p 1 = 0 then Complex.exp (-(2 * Real.pi * Complex.I) * (x * p 0 : ℂ)) else 0
  have hf_meas : Measurable f := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * (x * p 0 : ℂ)) := by fun_prop
    exact Measurable.ite ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
      (measurableSet_singleton 0)) hcont.measurable measurable_const
  have hf_mem : MemLp f 2 ρ := MemLp.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
    dsimp only [f]
    split_ifs
    · rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) * p 0) =
        ((-(2 * Real.pi * (x * p 0)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · simp)
  let fLp : Lp ℂ 2 ρ := hf_mem.toLp f
  have hnorm_inner : (⟪fLp, fLp⟫_ℂ).re = 1 / 2 := by
    have hinner : ⟪fLp, fLp⟫_ℂ = (1 / 2 : ℂ) := by
      rw [L2.inner_def]
      have hae : (fun p ↦ ⟪(fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p,
          (fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[ρ]
          fun p ↦ if p 1 = 0 then (1 : ℂ) else 0 := by
        filter_upwards [hf_mem.coeFn_toLp] with p hp
        rw [hp]
        dsimp only [f]
        split_ifs
        · rw [inner_self_eq_norm_sq_to_K,
            show -(2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) * p 0) =
              ((-(2 * Real.pi * (x * p 0)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
          norm_num
        · simp
      rw [integral_congr_ae hae]
      have hhoriz : (fun s ↦ if (horizEmbed s) 1 = 0 then (1 : ℂ) else 0) = fun _ ↦ 1 := by
        ext s; simp
      have hint : IntervalIntegrable (fun s ↦ if (horizEmbed s) 1 = 0 then (1 : ℂ) else 0)
          volume t (t + 1) := by
        rw [hhoriz]; exact intervalIntegrable_const
      rw [integral_horiz_twoSegmentMeasure t hint fun y _ hy0 ↦ by simp [hy0], hhoriz,
        intervalIntegral.integral_const]
      simp [Complex.real_smul]
    rw [hinner]
    norm_num
  obtain ⟨b, hb⟩ := (isSpectralPair_iff_exists_hilbertBasis ρ Λ).mp hΛ
  have hcoeff : ∀ l : Λ,
      (⟪fLp, b l⟫_ℂ * ⟪b l, fLp⟫_ℂ).re = unitSinc (x - l.1 0) ^ 2 / 4 := fun l ↦ by
    have hb_inner : ⟪b l, fLp⟫_ℂ =
        (1 / 2 : ℂ) *
          (Complex.exp (-(Real.pi * Complex.I) * ((x - l.1 0) * (2 * t + 1) : ℂ)) *
            (unitSinc (x - l.1 0) : ℂ)) := by
      rw [hb l, L2.inner_def]
      have hae : (fun p ↦ ⟪(expCharLp ρ l.1 : EuclideanSpace ℝ (Fin 2) → ℂ) p,
          (fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[ρ]
          fun p ↦ expChar (-l.1) p * f p := by
        filter_upwards [expCharLp_ae_eq ρ l.1, hf_mem.coeFn_toLp] with p hp1 hp2
        rw [hp1, hp2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expChar]
      rw [integral_congr_ae hae]
      have hhoriz : (fun s ↦ expChar (-l.1) (horizEmbed s) * f (horizEmbed s)) =
          fun s : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((x - l.1 0 : ℝ) * (s : ℂ))) := by
        ext s
        simp only [f, horizEmbed_apply_one, ↓reduceIte, horizEmbed_apply_zero, expChar_horizEmbed,
          PiLp.neg_apply, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hint : IntervalIntegrable
          (fun s ↦ expChar (-l.1) (horizEmbed s) * f (horizEmbed s)) volume t (t + 1) := by
        rw [hhoriz]
        exact (Continuous.intervalIntegrable (by fun_prop) t (t + 1))
      rw [integral_horiz_twoSegmentMeasure t hint fun y _ hy0 ↦ by simp [f, hy0], hhoriz,
        integral_exp_Icc_unit, Complex.real_smul]
      norm_num
    rw [← inner_conj_symm fLp (b l), mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, hb_inner, norm_mul, norm_mul]
    have hexp_norm : ‖Complex.exp (-(Real.pi * Complex.I) *
        ((x - l.1 0) * (2 * t + 1) : ℂ))‖ = 1 := by
      rw [show -(Real.pi * Complex.I) * (((x : ℂ) - (l.1 0 : ℂ)) * (2 * (t : ℂ) + 1)) =
        ((-(Real.pi * ((x - l.1 0) * (2 * t + 1))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hre := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner fLp fLp)
  simp only [Complex.reCLM_apply, hnorm_inner, hcoeff] at hre
  have hsum := hre.mul_left 4
  have hsum' : HasSum (fun l : Λ ↦ unitSinc (x - l.1 0) ^ 2) 2 := by
    refine hsum.congr_fun (fun l ↦ by ring) |>.trans_eq (by norm_num)
  exact ⟨hsum'.summable, hsum'.tsum_eq⟩

/-- Level-2 sinc-squared tiling identity indexed over the first-coordinate projection of `Λ`. -/
theorem two_eq_tsum_unitSinc_sq_fst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (x : ℝ) :
    Summable (fun l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ↦
        unitSinc (x - l₁.1) ^ 2) ∧
      (∑' l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ,
        unitSinc (x - l₁.1) ^ 2) = 2 := by
  let e : Λ ≃ ↥((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ) :=
    Equiv.Set.imageOfInjOn (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) Λ
      (injOn_fst_of_isSpectralPair_twoSegmentMeasure hΛ)
  obtain ⟨hsum, htsum⟩ := two_eq_tsum_unitSinc_sq_of_isSpectralPair hΛ x
  refine ⟨e.summable_iff.mp hsum, ?_⟩
  rw [← e.tsum_eq]
  exact htsum

private lemma image_snd_eq_image_fst_swap (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ =
      (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' (swapEuclideanFinTwo '' Λ) := by
  ext v
  simp only [Set.mem_image, exists_exists_and_eq_and, swapEuclideanFinTwo_apply_zero]

/-- Level-2 sinc-squared tiling identity indexed over the second-coordinate projection of `Λ`. -/
theorem two_eq_tsum_unitSinc_sq_snd {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (y : ℝ) :
    Summable (fun l₂ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ ↦
        unitSinc (y - l₂.1) ^ 2) ∧
      (∑' l₂ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ,
        unitSinc (y - l₂.1) ^ 2) = 2 := by
  rw [image_snd_eq_image_fst_swap]
  exact two_eq_tsum_unitSinc_sq_fst ((isSpectralPair_swap_iff t Λ).mpr hΛ) y

/-- Exact Fourier transform of Lebesgue measure restricted to the centered unit interval
`[-1/2, 1/2)`. -/
theorem fourierMeasure_centeredCube_one (u : ℝ) :
    fourierMeasure (volume.restrict (centeredCube 1)) (Gabor.realEquivEuclideanFinOne u) =
      (unitSinc u : ℂ) := by
  let φ := Gabor.realEquivEuclideanFinOne
  have himg : φ '' Set.Ico (-(1 / 2 : ℝ)) (1 / 2) = centeredCube 1 := by
    ext v
    simp only [Set.mem_image, Set.mem_Ico, mem_centeredCube_iff, φ]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      simpa using hx
    · intro hv
      refine ⟨v 0, hv 0, ?_⟩
      ext i
      fin_cases i
      simp
  rw [fourierMeasure_def, ← himg,
    Gabor.measurePreserving_realEquivEuclideanFinOne.setIntegral_image_emb
      φ.toHomeomorph.measurableEmbedding _ _]
  have heq : (fun s : ℝ ↦ expChar (φ u) (φ s)) =
      fun s : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((u : ℂ) * (s : ℂ))) := by
    ext s
    rw [expChar_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [φ, Gabor.realEquivEuclideanFinOne_apply, star_trivial, mul_comm s u]
    push_cast
    rfl
  rw [heq, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    show (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I) * ((u : ℂ) * (s : ℂ)))) =
      ∫ s in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1),
        Complex.exp (-(2 * Real.pi * Complex.I) * ((u : ℂ) * (s : ℂ))) by norm_num,
    integral_exp_Icc_unit]
  norm_num

/-- Level-2 tiling of the real line by `|widehat{1_{[-1/2, 1/2]}}|^2` along the
first-coordinate projection of any spectrum `Λ` of `twoSegmentMeasure t`. -/
theorem two_eq_tsum_fourier_centeredCube_fst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (x : ℝ) :
    Summable (fun l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ↦
        ‖fourierMeasure (volume.restrict (centeredCube 1))
          (Gabor.realEquivEuclideanFinOne (x - l₁.1))‖ ^ 2) ∧
      (∑' l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ,
        ‖fourierMeasure (volume.restrict (centeredCube 1))
          (Gabor.realEquivEuclideanFinOne (x - l₁.1))‖ ^ 2) = 2 := by
  simpa only [fourierMeasure_centeredCube_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    two_eq_tsum_unitSinc_sq_fst hΛ x

private lemma two_div_five_lt_unitSinc_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    (2 / 5 : ℝ) < unitSinc u ^ 2 := by
  have hge : 2 / Real.pi ≤ |unitSinc u| := by
    by_cases hu0 : u = 0
    · subst hu0
      rw [unitSinc_zero, abs_one, div_le_one Real.pi_pos]
      linarith [Real.two_le_pi]
    · have hθ0 : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
      have hθ1 : Real.pi * |u| ≤ Real.pi / 2 := by
        linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
      have hsin := Real.mul_le_sin hθ0 hθ1
      have hsin_abs : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
        calc 2 * |u| = 2 / Real.pi * (Real.pi * |u|) := by
              field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * |u|) := hsin
          _ ≤ |Real.sin (Real.pi * |u|)| := le_abs_self _
          _ = |Real.sin (Real.pi * u)| := by
              rcases le_total 0 u with hu_nn | hu_np
              · rw [abs_of_nonneg hu_nn]
              · rw [abs_of_nonpos hu_np, mul_neg, Real.sin_neg, abs_neg]
      rw [unitSinc_of_ne_zero hu0, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hu0))]
      calc 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
        _ ≤ |Real.sin (Real.pi * u)| := hsin_abs
  have hpi_lt : Real.pi ^ 2 < 10 := by
    have hlt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h4 : (2 / 5 : ℝ) < (2 / Real.pi) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith
  have hsq : (2 / Real.pi) ^ 2 ≤ unitSinc u ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (div_nonneg zero_le_two Real.pi_pos.le) hge 2
  exact h4.trans_le hsq

private lemma finset_card_fst_inter_Icc_le_four {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a : ℝ)
    (F : Finset ↥((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ))
    (hF : ∀ l₁ ∈ F, l₁.1 ∈ Set.Icc a (a + 1)) : F.card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  have h5 : (5 : ℝ) ≤ F.card := by exact_mod_cast hlt
  obtain ⟨hsum, htsum⟩ := two_eq_tsum_unitSinc_sq_fst hΛ (a + 1 / 2)
  have hlow : (2 : ℝ) < ∑ l₁ ∈ F, unitSinc (a + 1 / 2 - l₁.1) ^ 2 := by
    have hterm : ∀ l₁ ∈ F, (2 / 5 : ℝ) < unitSinc (a + 1 / 2 - l₁.1) ^ 2 := fun l₁ hl₁ ↦ by
      have hm := hF l₁ hl₁
      exact two_div_five_lt_unitSinc_sq (abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩)
    have hsum_lt : ∑ _l₁ ∈ F, (2 / 5 : ℝ) < ∑ l₁ ∈ F, unitSinc (a + 1 / 2 - l₁.1) ^ 2 :=
      Finset.sum_lt_sum (fun l₁ hl₁ ↦ (hterm l₁ hl₁).le)
        ⟨_, (Finset.card_pos.mp (by omega)).choose_spec, hterm _
          ((Finset.card_pos.mp (by omega)).choose_spec)⟩
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    linarith
  have hle : ∑ l₁ ∈ F, unitSinc (a + 1 / 2 - l₁.1) ^ 2 ≤
      ∑' l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ,
        unitSinc (a + 1 / 2 - l₁.1) ^ 2 :=
    hsum.sum_le_tsum F fun _ _ ↦ sq_nonneg _
  linarith

/-- Any unit interval `[a, a + 1]` meets the first-coordinate projection of `Λ` in a finite
set. -/
theorem finite_inter_Icc_fst_of_isSpectralPair {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc a (a + 1)).Finite := by
  classical
  let Λ₁ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  let T : Set Λ₁ := {l₁ : Λ₁ | l₁.1 ∈ Set.Icc a (a + 1)}
  have hT_fin : T.Finite := by
    by_contra hinf
    obtain ⟨F, hFT, hF5⟩ := (Set.Infinite.exists_subset_card_eq (Set.not_finite.mp hinf) 5)
    have hle := finset_card_fst_inter_Icc_le_four hΛ a F fun l₁ hl₁ ↦ hFT hl₁
    omega
  have himg : Λ₁ ∩ Set.Icc a (a + 1) = Subtype.val '' T := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_right, exists_eq_right, T]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2⟩⟩
  rw [himg]
  exact hT_fin.image Subtype.val

/-- Any unit interval `[a, a + 1]` contains at most `4` points of the first-coordinate
projection of a spectrum `Λ` of `twoSegmentMeasure t`. -/
theorem ncard_fst_inter_Icc_le_four {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc a (a + 1)).ncard ≤ 4 := by
  classical
  let Λ₁ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  let S := Λ₁ ∩ Set.Icc a (a + 1)
  have hfin : S.Finite := finite_inter_Icc_fst_of_isSpectralPair hΛ a
  let F : Finset Λ₁ := hfin.toFinset.subtype (· ∈ Λ₁)
  have hF_sub : ∀ l₁ ∈ F, l₁.1 ∈ Set.Icc a (a + 1) := fun l₁ hl₁ ↦ by
    have hm : l₁.1 ∈ S := (hfin.mem_toFinset).mp ((Finset.mem_subtype).mp hl₁)
    exact hm.2
  have hcard : S.ncard = F.card := by
    rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
    refine Finset.card_bij (fun x hx ↦ ⟨x, ((hfin.mem_toFinset).mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_subtype.mpr hx
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro l₁ hl₁
      exact ⟨l₁.1, Finset.mem_subtype.mp hl₁, rfl⟩
  rw [hcard]
  exact finset_card_fst_inter_Icc_le_four hΛ a F hF_sub

/-- Any unit interval `[a, a + 1]` meets the second-coordinate projection of `Λ` in a finite
set. -/
theorem finite_inter_Icc_snd_of_isSpectralPair {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ ∩ Set.Icc a (a + 1)).Finite := by
  rw [image_snd_eq_image_fst_swap]
  exact finite_inter_Icc_fst_of_isSpectralPair ((isSpectralPair_swap_iff t Λ).mpr hΛ) a

/-- Any unit interval `[a, a + 1]` contains at most `4` points of the second-coordinate
projection of a spectrum `Λ` of `twoSegmentMeasure t`. -/
theorem ncard_snd_inter_Icc_le_four {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ ∩ Set.Icc a (a + 1)).ncard ≤ 4 := by
  rw [image_snd_eq_image_fst_swap]
  exact ncard_fst_inter_Icc_le_four ((isSpectralPair_swap_iff t Λ).mpr hΛ) a

/-- Any bounded closed interval `[a, b]` meets the first-coordinate projection of `Λ` in a
finite set. -/
theorem finite_fst_inter_Icc_of_isSpectralPair {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a b : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc a b).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (b - a)
  have hsub : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc a b ⊆
      ⋃ k ∈ Finset.range (N + 1),
        ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc (a + k) (a + k + 1)) := by
    intro x ⟨hxΛ, hxa, hxb⟩
    let k : ℕ := ⌊x - a⌋₊
    have hk_lt : k < N + 1 := by
      have hk_le : (k : ℝ) ≤ x - a := Nat.floor_le (sub_nonneg.mpr hxa)
      have hk_nat : k ≤ N := Nat.cast_le.mp (hk_le.trans (by linarith))
      omega
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hxΛ, ?_, ?_⟩
    · linarith [Nat.floor_le (sub_nonneg.mpr hxa)]
    · linarith [Nat.lt_floor_add_one (x - a)]
  exact ((Finset.finite_toSet (Finset.range (N + 1))).biUnion fun k _ ↦
    finite_inter_Icc_fst_of_isSpectralPair hΛ (a + k)).subset hsub

/-- Any bounded closed interval `[a, b]` meets the second-coordinate projection of `Λ` in a
finite set. -/
theorem finite_snd_inter_Icc_of_isSpectralPair {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a b : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ ∩ Set.Icc a b).Finite := by
  rw [image_snd_eq_image_fst_swap]
  exact finite_fst_inter_Icc_of_isSpectralPair ((isSpectralPair_swap_iff t Λ).mpr hΛ) a b

/-- Any vertical strip `{l | l 0 ∈ Set.Icc a b}` meets any spectrum `Λ` of `twoSegmentMeasure t`
in a finite set. -/
theorem finite_inter_Icc_of_isSpectralPair {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) (a b : ℝ) :
    {l ∈ Λ | l 0 ∈ Set.Icc a b}.Finite := by
  have hfin := finite_fst_inter_Icc_of_isSpectralPair hΛ a b
  have himg : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' {l ∈ Λ | l 0 ∈ Set.Icc a b} =
      (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc a b := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨l, ⟨hl, hlab⟩, hle⟩ ↦ ⟨⟨l, hl, hle⟩, hle ▸ hlab⟩,
      fun ⟨⟨l, hl, hle⟩, hlab⟩ ↦ ⟨l, ⟨hl, hle.symm ▸ hlab⟩, hle⟩⟩
  exact Set.Finite.of_finite_image (f := fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0)
    (himg ▸ hfin) ((injOn_fst_of_isSpectralPair_twoSegmentMeasure hΛ).mono fun _ h ↦ h.1)

/-- Any horizontal strip `{l | l 1 ∈ Set.Icc a b}` meets any spectrum `Λ` of
`twoSegmentMeasure t` in a finite set. -/
theorem finite_inter_Icc_snd_strip_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (a b : ℝ) :
    {l ∈ Λ | l 1 ∈ Set.Icc a b}.Finite := by
  have hfin := finite_snd_inter_Icc_of_isSpectralPair hΛ a b
  have himg : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' {l ∈ Λ | l 1 ∈ Set.Icc a b} =
      (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ ∩ Set.Icc a b := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨l, ⟨hl, hlab⟩, hle⟩ ↦ ⟨⟨l, hl, hle⟩, hle ▸ hlab⟩,
      fun ⟨⟨l, hl, hle⟩, hlab⟩ ↦ ⟨l, ⟨hl, hle.symm ▸ hlab⟩, hle⟩⟩
  exact Set.Finite.of_finite_image (f := fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1)
    (himg ▸ hfin) ((injOn_snd_of_isSpectralPair_twoSegmentMeasure hΛ).mono fun _ h ↦ h.1)

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-Real.sin t + t) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s - 1 + s ^ 2 / 2) (-Real.sin t + t) t := by
      refine ((Real.hasDerivAt_cos t).sub_const 1).add ?_
      simpa using (hasDerivAt_pow 2 t).div_const 2
    convert hd using 1
    ext s
    dsimp [g]
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv]
        linarith [Real.sin_le (Set.mem_Ioi.mp ht).le]
  have hle := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [g] at hle
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at hle
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := fun t ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1
      ring
    exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub hc)
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv]
        linarith [one_sub_sq_div_two_le_cos (Set.mem_Ioi.mp ht).le]
  have hle := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [g] at hle
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at hle
  linarith

private lemma one_sub_pi_sq_div_six_le_unitSinc (v : ℝ) :
    1 - (Real.pi * v) ^ 2 / 6 ≤ unitSinc v := by
  wlog hv : 0 ≤ v
  · simpa [unitSinc_neg] using this (-v) (neg_nonneg.mpr (le_of_not_ge hv))
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · have hpi_v : 0 < Real.pi * v := mul_pos Real.pi_pos hv_pos
    have hsin := sub_cube_div_six_le_sin hpi_v.le
    rw [unitSinc_of_ne_zero hv_pos.ne', le_div_iff₀ hpi_v]
    nlinarith

private lemma abs_unitSinc_le_one_sub_sq_div_two {u : ℝ} (hu : |u| ≤ 1) :
    |unitSinc u| ≤ 1 - u ^ 2 / 2 := by
  wlog hu0 : 0 ≤ u
  · simpa [unitSinc_neg] using this (by rwa [abs_neg]) (neg_nonneg.mpr (le_of_not_ge hu0))
  rw [abs_of_nonneg hu0] at hu
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have hθ0 : 0 < Real.pi * u := mul_pos Real.pi_pos hu_pos
    have hθ_le : Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * u) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθ_le
    have hcos_nn : 0 ≤ Real.cos (Real.pi * u / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin_le : Real.sin (Real.pi * u / 2) ≤ Real.pi * u / 2 :=
      Real.sin_le (by linarith)
    have hdiv_le : Real.sin (Real.pi * u / 2) / (Real.pi * u / 2) ≤ 1 :=
      (div_le_one (by linarith)).mpr hsin_le
    have hsin_double : Real.sin (Real.pi * u) =
        2 * Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2) := by
      simpa [two_mul, add_halves] using Real.sin_two_mul (Real.pi * u / 2)
    have hcos_double : Real.cos (Real.pi * u / 2) =
        1 - 2 * Real.sin (Real.pi * u / 4) ^ 2 := by
      have h := Real.cos_two_mul' (Real.pi * u / 4)
      rw [show 2 * (Real.pi * u / 4) = Real.pi * u / 2 by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Real.pi * u / 4)]
    have hsin_quarter : u / 2 ≤ Real.sin (Real.pi * u / 4) := by
      have h := Real.mul_le_sin (x := Real.pi * u / 4) (by linarith) (by linarith [Real.pi_pos])
      have heq : 2 / Real.pi * (Real.pi * u / 4) = u / 2 := by field_simp [Real.pi_ne_zero]; ring
      linarith
    have hsq_quarter : (u / 2) ^ 2 ≤ Real.sin (Real.pi * u / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsin_quarter 2
    rw [unitSinc_of_ne_zero hu_pos.ne', abs_div, abs_of_pos hθ0, abs_of_nonneg hsin_nn,
      hsin_double]
    have hrew : 2 * Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2) / (Real.pi * u) =
        (Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) * Real.cos (Real.pi * u / 2) := by
      field_simp [hθ0.ne']
    rw [hrew]
    calc (Real.sin (Real.pi * u / 2) / (Real.pi * u / 2)) * Real.cos (Real.pi * u / 2)
        ≤ 1 * Real.cos (Real.pi * u / 2) := mul_le_mul_of_nonneg_right hdiv_le hcos_nn
      _ = 1 - 2 * Real.sin (Real.pi * u / 4) ^ 2 := by rw [one_mul, hcos_double]
      _ ≤ 1 - 2 * (u / 2) ^ 2 := by linarith
      _ = 1 - u ^ 2 / 2 := by ring

/-- The first-coordinate projection of any spectrum `Λ` of `twoSegmentMeasure t` is uniformly
discrete. -/
theorem exists_pos_le_abs_sub_fst_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    ∃ δ₁ > 0, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ₁ ≤ |l₂ 0 - l₁ 0| := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_dist_of_isSpectralPair hΛ
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le_one : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le_δ : δ' ≤ δ := min_le_left δ 1
  refine ⟨δ' / 5, by positivity, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let ξ := l₂ - l₁
  have hξ0 : |ξ 0| < δ' / 5 := hlt
  have hdist : δ' ≤ ‖ξ‖ := by
    simpa [ξ, dist_eq_norm, norm_sub_rev] using hδ'_le_δ.trans (hsep l₁ hl₁ l₂ hl₂ hne)
  have hnorm_le : ‖ξ‖ ≤ |ξ 0| + |ξ 1| := by
    have hsq : ‖ξ‖ ^ 2 ≤ (|ξ 0| + |ξ 1|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_abs (ξ 0), sq_abs (ξ 1), abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
    exact le_of_sq_le_sq hsq (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hξ1_gt : δ' / 2 ≤ |ξ 1| := by linarith
  have hzero : fourierMeasure (twoSegmentMeasure t) ξ = 0 :=
    (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal l₁ hl₁ l₂ hl₂ hne
  have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
  have hupper : |unitSinc (ξ 1)| ≤ 1 - δ' ^ 2 / 8 := by
    by_cases hbig : 1 ≤ |ξ 1|
    · have hne1 : ξ 1 ≠ 0 := abs_pos.mp (by linarith)
      have hdec := abs_unitSinc_le_inv_pi_mul_abs hne1
      have hinv1 : (Real.pi * |ξ 1|)⁻¹ ≤ (Real.pi)⁻¹ :=
        inv_anti₀ Real.pi_pos (by nlinarith [Real.pi_pos])
      have hinv2 : (Real.pi)⁻¹ ≤ 1 / 2 :=
        (inv_le_comm₀ Real.pi_pos (by norm_num)).mpr (by simpa using Real.two_le_pi)
      have h78 : (1 / 2 : ℝ) ≤ 1 - δ' ^ 2 / 8 := by
        nlinarith [sq_nonneg δ', mul_self_le_mul_self hδ'_pos.le hδ'_le_one]
      linarith
    · push Not at hbig
      have hu := abs_unitSinc_le_one_sub_sq_div_two hbig.le
      have hsq_le : (δ' / 2) ^ 2 ≤ ξ 1 ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hξ1_gt 2
      linarith
  have hlower : 1 - δ' ^ 2 / 8 < |unitSinc (ξ 0)| := by
    have h1 := one_sub_pi_sq_div_six_le_unitSinc (ξ 0)
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpiξ : (Real.pi * ξ 0) ^ 2 < (4 * (δ' / 5)) ^ 2 := by
      rw [← sq_abs (Real.pi * ξ 0), abs_mul, abs_of_pos Real.pi_pos]
      have hmul : Real.pi * |ξ 0| < 4 * (δ' / 5) :=
        mul_lt_mul' hpi_lt.le hξ0 (abs_nonneg _) (by norm_num)
      exact sq_lt_sq' (by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg (ξ 0))]) hmul
    have h6 : (Real.pi * ξ 0) ^ 2 / 6 < δ' ^ 2 / 8 := by nlinarith [sq_pos_of_pos hδ'_pos]
    exact lt_of_lt_of_le (by linarith) (h1.trans (le_abs_self _))
  linarith

/-- The second-coordinate projection of any spectrum `Λ` of `twoSegmentMeasure t` is uniformly
discrete. -/
theorem exists_pos_le_abs_sub_snd_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    ∃ δ₂ > 0, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ₂ ≤ |l₂ 1 - l₁ 1| := by
  obtain ⟨δ₂, hδ₂, hsep⟩ :=
    exists_pos_le_abs_sub_fst_of_isSpectralPair ((isSpectralPair_swap_iff t Λ).mpr hΛ)
  refine ⟨δ₂, hδ₂, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  have hne' : swapEuclideanFinTwo l₁ ≠ swapEuclideanFinTwo l₂ :=
    fun heq ↦ hne (swapEuclideanFinTwo.injective heq)
  simpa using hsep (swapEuclideanFinTwo l₁) ⟨l₁, hl₁, rfl⟩
    (swapEuclideanFinTwo l₂) ⟨l₂, hl₂, rfl⟩ hne'

end LevelTwoTiling

end Papers.arxiv_2501_11367
