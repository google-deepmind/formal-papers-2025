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

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2501_11367.Periodicity

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Off-Diagonal Frequencies, Line Uniqueness, and Non-Spectrality for Irrational Shifts

Formalization of the irrational-shift non-spectrality theorem for the two-segment probability
measure `twoSegmentMeasure t` from M. N. Kolountzakis and S. Wu,
*Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367`):

1. **Infinite off-diagonal spectrum**: every spectrum `Λ` of `twoSegmentMeasure t` contains
   infinitely many points off the diagonal `{ξ | ξ 0 = ξ 1}`
   (`infinite_off_diag_of_isSpectralPair`).
2. **At most one spectrum point per line**: when `t` is irrational and `0 ∈ Λ`, each line
   `ξ 1 - ξ 0 = k / (2 * t + 1)` (`k : ℤ`) meets `Λ` in at most one point
   (`subsingleton_inter_antiDiagLine_of_isSpectralPair`).
3. **Non-spectrality for irrational shifts**: when `t` is irrational, `twoSegmentMeasure t` admits
   no spectrum (`not_isSpectralPair_twoSegmentMeasure_of_irrational`,
   `not_isSpectralMeasure_twoSegmentMeasure_of_irrational`).

## Main declarations

* `infinite_off_diag_of_isSpectralPair`
* `subsingleton_inter_antiDiagLine_of_isSpectralPair`
* `not_isSpectralPair_twoSegmentMeasure_of_irrational`
* `not_isSpectralMeasure_twoSegmentMeasure_of_irrational`

## Source correspondence

* `sticks.tex`:
  * Section 4, Lemma `\label{l:non-diagonal}` (lines 653–659):
    `infinite_off_diag_of_isSpectralPair`.
  * Section 4, Lemma `\label{l:only-one-per-line}` (`\eqref{0-line}`, `\eqref{ortho}`,
    `\eqref{ortho1}`, lines 664–704): `subsingleton_inter_antiDiagLine_of_isSpectralPair`.
  * Section 1.2, Theorem `\label{th:t-irrational}` (lines 317–319) and Section 4,
    `\begin{proof}[Proof of Theorem \ref{th:t-irrational}]` (`\eqref{periodic-sets}`,
    lines 707–724): `not_isSpectralPair_twoSegmentMeasure_of_irrational`,
    `not_isSpectralMeasure_twoSegmentMeasure_of_irrational`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Infinitely many off-diagonal spectrum points -/

section OffDiagonal

private lemma exists_orthonormal_antisymm_twoSegmentMeasure (t : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ w : Fin N → Lp ℂ 2 (twoSegmentMeasure t),
      Orthonormal ℂ w ∧
      ∀ (j : Fin N) (l : EuclideanSpace ℝ (Fin 2)),
        l 0 = l 1 → ⟪expCharLp (twoSegmentMeasure t) l, w j⟫_ℂ = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let I : Fin N → Set ℝ :=
    fun j ↦ Set.Ico (t + (j : ℝ) / N) (t + ((j : ℝ) + 1) / N)
  have hI_disj : ∀ {j k : Fin N}, j ≠ k → Disjoint (I j) (I k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    have hne_val : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hlt
    · have hle : ((j : ℝ) + 1) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiv : ((j : ℝ) + 1) / N ≤ (k : ℝ) / N := div_le_div_of_nonneg_right hle hN_pos.le
      linarith [hxj.2, hxk.1]
    · have hle : ((k : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiv : ((k : ℝ) + 1) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hle hN_pos.le
      linarith [hxk.2, hxj.1]
  let ψ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ := fun j p ↦
    if p 1 = 0 ∧ p 0 ∈ I j then 1
    else if p 0 = 0 ∧ p 1 ∈ I j then -1
    else 0
  have hψ_meas : ∀ j : Fin N, Measurable (ψ j) := fun j ↦ by
    have hs1 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0 ∧ p 0 ∈ I j} :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
        (measurableSet_singleton 0)).inter
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Ico)
    have hs2 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ p 1 ∈ I j} :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
        (measurableSet_singleton 0)).inter
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurableSet_Ico)
    exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)
  have hψ_mem : ∀ j : Fin N, MemLp (ψ j) 2 (twoSegmentMeasure t) := fun j ↦
    MemLp.of_bound (hψ_meas j).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [ψ]
      split_ifs <;> simp)
  let v : Fin N → Lp ℂ 2 (twoSegmentMeasure t) := fun j ↦ (hψ_mem j).toLp (ψ j)
  have hv_orth : ∀ j k : Fin N, j ≠ k → ⟪v j, v k⟫_ℂ = 0 := fun j k hjk ↦ by
    rw [L2.inner_def]
    have hae : (fun p ↦ ⟪(v j : EuclideanSpace ℝ (Fin 2) → ℂ) p,
        (v k : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[twoSegmentMeasure t] 0 := by
      filter_upwards [(hψ_mem j).coeFn_toLp, (hψ_mem k).coeFn_toLp] with p hpj hpk
      rw [hpj, hpk, RCLike.inner_apply, Pi.zero_apply]
      by_cases hj1 : p 1 = 0 ∧ p 0 ∈ I j
      · by_cases hk1 : p 1 = 0 ∧ p 0 ∈ I k
        · exact False.elim (Set.disjoint_left.mp (hI_disj hjk) hj1.2 hk1.2)
        · by_cases hk2 : p 0 = 0 ∧ p 1 ∈ I k
          · have hp0 : p = 0 := by ext i; fin_cases i <;> simp [hk2.1, hj1.1]
            exact False.elim (Set.disjoint_left.mp (hI_disj hjk)
              (by simpa [hp0] using hj1.2) (by simpa [hp0] using hk2.2))
          · have hψk0 : ψ k p = 0 := by simp [ψ, hk1, hk2]
            simp [hψk0]
      · by_cases hj2 : p 0 = 0 ∧ p 1 ∈ I j
        · by_cases hk1 : p 1 = 0 ∧ p 0 ∈ I k
          · have hp0 : p = 0 := by ext i; fin_cases i <;> simp [hj2.1, hk1.1]
            exact False.elim (Set.disjoint_left.mp (hI_disj hjk)
              (by simpa [hp0] using hj2.2) (by simpa [hp0] using hk1.2))
          · by_cases hk2 : p 0 = 0 ∧ p 1 ∈ I k
            · exact False.elim (Set.disjoint_left.mp (hI_disj hjk) hj2.2 hk2.2)
            · have hψk0 : ψ k p = 0 := by simp [ψ, hk1, hk2]
              simp [hψk0]
        · have hψj0 : ψ j p = 0 := by simp [ψ, hj1, hj2]
          simp [hψj0]
    rw [integral_congr_ae hae]
    simp
  have hψ_horiz_ae : ∀ j : Fin N,
      (fun x ↦ ψ j (horizEmbed x)) =ᵐ[volume] (I j).indicator (fun _ ↦ (1 : ℂ)) := fun j ↦ by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : ℝ | ¬ ψ j (horizEmbed x) = (I j).indicator (fun _ ↦ (1 : ℂ)) x} ⊆ {0} := by
      intro x hx
      by_contra hx0
      have hx_ne : x ≠ 0 := Set.mem_singleton_iff.not.mp hx0
      apply hx
      simp only [ψ, horizEmbed_apply_one, horizEmbed_apply_zero, true_and, hx_ne, false_and,
        ↓reduceIte, Set.indicator_apply]
    exact measure_mono_null hsub (measure_singleton 0)
  have hψ_vert_ae : ∀ j : Fin N,
      (fun y ↦ ψ j (vertEmbed y)) =ᵐ[volume] (I j).indicator (fun _ ↦ (-1 : ℂ)) := fun j ↦ by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {y : ℝ | ¬ ψ j (vertEmbed y) = (I j).indicator (fun _ ↦ (-1 : ℂ)) y} ⊆ {0} := by
      intro y hy
      by_contra hy0
      have hy_ne : y ≠ 0 := Set.mem_singleton_iff.not.mp hy0
      apply hy
      simp only [ψ, vertEmbed_apply_one, vertEmbed_apply_zero, hy_ne, false_and, true_and,
        ↓reduceIte, Set.indicator_apply]
    exact measure_mono_null hsub (measure_singleton 0)
  have hint_ind : ∀ j : Fin N, Integrable ((I j).indicator (fun _ ↦ (1 : ℂ))) volume := fun j ↦ by
    have hint_real : Integrable ((I j).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const
        (hs := (Real.volume_Ico.trans_lt ENNReal.ofReal_lt_top).ne)).integrable_indicator
        measurableSet_Ico
    exact (Complex.ofRealCLM.integrable_comp hint_real).congr (ae_of_all _ fun x ↦ by
      dsimp only
      by_cases hx : x ∈ I j <;> simp [hx])
  have hv_ne : ∀ j : Fin N, v j ≠ 0 := fun j hj ↦ by
    have h0 : (⟪v j, v j⟫_ℂ).re = 0 := by rw [hj, inner_zero_left, Complex.zero_re]
    have hinner : ⟪v j, v j⟫_ℂ = ∫ p, ⟪ψ j p, ψ j p⟫_ℂ ∂(twoSegmentMeasure t) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_mem j).coeFn_toLp] with p hp
      rw [hp]
    have hsq_horiz : (fun x ↦ ⟪ψ j (horizEmbed x), ψ j (horizEmbed x)⟫_ℂ) =ᵐ[volume]
        (I j).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hψ_horiz_ae j] with x hx
      rw [hx]
      by_cases hxI : x ∈ I j <;> simp [hxI]
    have hsq_vert : (fun y ↦ ⟪ψ j (vertEmbed y), ψ j (vertEmbed y)⟫_ℂ) =ᵐ[volume]
        (I j).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hψ_vert_ae j] with y hy
      rw [hy]
      by_cases hyI : y ∈ I j <;> simp [hyI]
    have hsq_int : IntervalIntegrable
        (fun x ↦ ⟪ψ j (horizEmbed x), ψ j (horizEmbed x)⟫_ℂ) volume t (t + 1) :=
      (hint_ind j).intervalIntegrable.congr_ae hsq_horiz.symm.restrict
    have hsq_int_v : IntervalIntegrable
        (fun y ↦ ⟪ψ j (vertEmbed y), ψ j (vertEmbed y)⟫_ℂ) volume t (t + 1) :=
      (hint_ind j).intervalIntegrable.congr_ae hsq_vert.symm.restrict
    have hmem_sq : Integrable (fun p ↦ ⟪ψ j p, ψ j p⟫_ℂ) (twoSegmentMeasure t) :=
      (integrable_twoSegmentMeasure_iff t).mpr ⟨hsq_int, hsq_int_v⟩
    rw [hinner, integral_twoSegmentMeasure t hmem_sq,
      intervalIntegral.integral_congr_ae (hsq_horiz.mono fun _ h _ ↦ h),
      intervalIntegral.integral_congr_ae (hsq_vert.mono fun _ h _ ↦ h)] at h0
    have hre : (((1 / 2 : ℝ) • ∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℂ)) x) +
        ((1 / 2 : ℝ) • ∫ y in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℂ)) y)).re =
        ∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hre_eq : (fun x : ℝ ↦ Complex.reCLM ((I j).indicator (fun _ ↦ (1 : ℂ)) x)) =
          (I j).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ I j <;> simp [hx]
      have hre_int : (∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℂ)) x).re =
          ∫ x in t..(t + 1), (I j).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [← hre_eq]
        exact (Complex.reCLM.intervalIntegral_comp_comm
          ((hint_ind j).intervalIntegrable : IntervalIntegrable _ volume t (t + 1))).symm
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hre_int]
      ring
    rw [hre] at h0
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
  have hv_diag : ∀ (j : Fin N) (l : EuclideanSpace ℝ (Fin 2)),
      l 0 = l 1 → ⟪expCharLp (twoSegmentMeasure t) l, v j⟫_ℂ = 0 := fun j l hdiag ↦ by
    rw [L2.inner_def]
    have hae : (fun p ↦ ⟪(expCharLp (twoSegmentMeasure t) l : EuclideanSpace ℝ (Fin 2) → ℂ) p,
        (v j : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[twoSegmentMeasure t]
        fun p ↦ expChar (-l) p * ψ j p := by
      filter_upwards [expCharLp_ae_eq (twoSegmentMeasure t) l, (hψ_mem j).coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expChar]
    rw [integral_congr_ae hae]
    have hcont_exp : Continuous (fun s : ℝ ↦ expChar (-l) (horizEmbed s)) := by
      have heq : (fun s : ℝ ↦ expChar (-l) (horizEmbed s)) =
          fun s : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((-(l 0) : ℝ) * (s : ℂ))) := by
        ext s; simp [expChar_horizEmbed]
      rw [heq]; fun_prop
    have hint_h : IntervalIntegrable
        (fun s ↦ expChar (-l) (horizEmbed s) * ψ j (horizEmbed s)) volume t (t + 1) := by
      have hae_h : (fun s ↦ expChar (-l) (horizEmbed s) * ψ j (horizEmbed s)) =ᵐ[volume]
          fun s ↦ expChar (-l) (horizEmbed s) * (I j).indicator (fun _ ↦ (1 : ℂ)) s := by
        filter_upwards [hψ_horiz_ae j] with s hs
        rw [hs]
      have hbdd : ∀ᵐ s ∂volume, ‖expChar (-l) (horizEmbed s)‖ ≤ 1 := ae_of_all _ fun s ↦ by
        rw [expChar_horizEmbed, show -(2 * (Real.pi : ℂ) * Complex.I) * (((-l) 0 : ℂ) * s) =
          ((-(2 * Real.pi * ((-l) 0 * s)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      exact ((hint_ind j).bdd_mul hcont_exp.aestronglyMeasurable
        hbdd).intervalIntegrable.congr_ae hae_h.symm.restrict
    have hae_vh : (fun s ↦ expChar (-l) (vertEmbed s) * ψ j (vertEmbed s)) =ᵐ[volume]
        fun s ↦ -(expChar (-l) (horizEmbed s) * ψ j (horizEmbed s)) := by
      filter_upwards [hψ_horiz_ae j, hψ_vert_ae j] with s hsh hsv
      have hexp_eq : expChar (-l) (vertEmbed s) = expChar (-l) (horizEmbed s) := by
        simp [expChar_horizEmbed, expChar_vertEmbed, hdiag]
      rw [hexp_eq, hsh, hsv]
      by_cases hsI : s ∈ I j <;> simp [hsI]
    have hint_v : IntervalIntegrable
        (fun s ↦ expChar (-l) (vertEmbed s) * ψ j (vertEmbed s)) volume t (t + 1) :=
      hint_h.neg.congr_ae hae_vh.symm.restrict
    have hint_all : Integrable (fun p ↦ expChar (-l) p * ψ j p) (twoSegmentMeasure t) :=
      (integrable_twoSegmentMeasure_iff t).mpr ⟨hint_h, hint_v⟩
    rw [integral_twoSegmentMeasure t hint_all,
      intervalIntegral.integral_congr_ae (hae_vh.mono fun _ h _ ↦ h),
      intervalIntegral.integral_neg]
    simp
  let w : Fin N → Lp ℂ 2 (twoSegmentMeasure t) := fun j ↦ ((‖v j‖⁻¹ : ℝ) : ℂ) • v j
  refine ⟨w, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro j k
    by_cases hjk : j = k
    · subst hjk
      dsimp only [w]
      simp only [↓reduceIte]
      rw [inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne j))]
      norm_num
    · simp only [w, hjk, ↓reduceIte, inner_smul_left, inner_smul_right, hv_orth j k hjk, mul_zero]
  · intro j l hdiag
    simp only [w, inner_smul_right, hv_diag j l hdiag, mul_zero]

/-- Any spectrum `Λ` of `twoSegmentMeasure t` contains infinitely many points off the diagonal
`{ξ | ξ 0 = ξ 1}`. -/
theorem infinite_off_diag_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    {l ∈ Λ | l 0 ≠ l 1}.Infinite := by
  classical
  intro hfin
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {l ∈ Λ | l 0 ≠ l 1}
  let N : ℕ := D.ncard + 1
  obtain ⟨w, hw_orth, hw_diag⟩ :=
    exists_orthonormal_antisymm_twoSegmentMeasure t N (Nat.succ_pos _)
  obtain ⟨b, hb⟩ := (isSpectralPair_iff_exists_hilbertBasis (twoSegmentMeasure t) Λ).mp hΛ
  have : Fintype D := hfin.fintype
  let ι : D → Λ := fun d ↦ ⟨d.1, d.2.1⟩
  have hι_inj : Function.Injective ι := fun d₁ d₂ h ↦
    Subtype.ext (congrArg (Subtype.val : Λ → EuclideanSpace ℝ (Fin 2)) h)
  let S : Submodule ℂ (Lp ℂ 2 (twoSegmentMeasure t)) :=
    Submodule.span ℂ (Set.range fun d : D ↦ b (ι d))
  have hw_mem : ∀ j : Fin N, w j ∈ S := fun j ↦ by
    let g : Λ → Lp ℂ 2 (twoSegmentMeasure t) := fun l ↦ (b.repr (w j) l) • b l
    have hsupp : ∀ l ∉ Set.range ι, g l = 0 := by
      intro l hl
      have hdiag : l.1 0 = l.1 1 := by
        by_contra hne
        exact hl ⟨⟨l.1, l.2, hne⟩, Subtype.ext rfl⟩
      have hcoeff0 : b.repr (w j) l = 0 := by
        rw [b.repr_apply_apply, hb l]
        exact hw_diag j l.1 hdiag
      simp [g, hcoeff0]
    have hsum_fin : HasSum g (∑ d : D, g (ι d)) :=
      (hι_inj.hasSum_iff hsupp).mp (hasSum_fintype (g ∘ ι))
    have hsum_repr : HasSum g (w j) := b.hasSum_repr (w j)
    rw [hsum_repr.unique hsum_fin]
    exact Submodule.sum_mem S fun d _ ↦
      S.smul_mem _ (Submodule.subset_span ⟨d, rfl⟩)
  let wS : Fin N → S := fun j ↦ ⟨w j, hw_mem j⟩
  have hwS_lin : LinearIndependent ℂ wS := by
    refine LinearIndependent.of_comp S.subtype ?_
    exact hw_orth.linearIndependent
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hcard1 : N ≤ Module.finrank ℂ S := by
    simpa [Fintype.card_fin] using hwS_lin.fintype_card_le_finrank
  have hcard2 : Module.finrank ℂ S ≤ Fintype.card D := by
    have hfin_rng : (Set.range fun d : D ↦ b (ι d)).Finite := Set.finite_range _
    have hle : Module.finrank ℂ S ≤ hfin_rng.toFinset.card := by
      simpa [S] using finrank_span_le_card (R := ℂ) (Set.range fun d : D ↦ b (ι d))
    have hrng_eq : hfin_rng.toFinset = Finset.univ.image (fun d : D ↦ b (ι d)) := by
      ext y; simp
    have hrng_card : hfin_rng.toFinset.card ≤ Fintype.card D := by
      rw [hrng_eq]; exact Finset.card_image_le
    exact hle.trans hrng_card
  have hncard : Fintype.card D = D.ncard := by
    have h1 : Fintype.card D = hfin.toFinset.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset.symm)).trans
        (Fintype.card_coe hfin.toFinset)
    have h2 : D.ncard = hfin.toFinset.card := by
      dsimp only [D]
      rw (occs := [1]) [← Set.Finite.coe_toFinset hfin]
      exact Set.ncard_coe_finset hfin.toFinset
    omega
  omega

end OffDiagonal

/-! ### 2. At most one spectrum point per line `y - x = k / (2 * t + 1)` -/

section AntiDiagonalLines

private lemma not_mem_range_intCast_of_sub_eq_div {t : ℝ} (ht : Irrational t)
    {k : ℤ} (hk : k ≠ 0) {l : EuclideanSpace ℝ (Fin 2)}
    (hl : l 1 - l 0 = (k : ℝ) / (2 * t + 1))
    (hzero : fourierMeasure (twoSegmentMeasure t) l = 0) :
    l 0 ∉ Set.range (Int.cast : ℤ → ℝ) ∧ l 1 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have ht_half : 2 * t + 1 ≠ 0 := by
    intro h
    apply ht.ne_rat (-1 / 2 : ℚ)
    push_cast
    linarith
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
  have hboth : ∀ (m : ℤ), l 0 = m → ∀ (n : ℤ), l 1 = n → False := by
    intro m hm n hn
    have hdiff : ((n - m : ℤ) : ℝ) * (2 * t + 1) = (k : ℝ) := by
      push_cast
      rw [← hm, ← hn, hl, div_mul_cancel₀ _ ht_half]
    have hnm_ne : n - m ≠ 0 := by
      intro hnm0
      rw [hnm0, Int.cast_zero, zero_mul] at hdiff
      exact hk_real hdiff.symm
    have hnm_real : ((n - m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnm_ne
    have hdiv : 2 * t + 1 = (k : ℝ) / ((n - m : ℤ) : ℝ) := by
      rw [eq_div_iff hnm_real, mul_comm]
      exact hdiff
    apply ht.ne_rat (((k : ℚ) / (n - m : ℚ) - 1) / 2)
    push_cast at hdiv ⊢
    linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    by_cases hm0 : m = 0
    · subst hm0
      rw [← hm, Int.cast_zero, unitSinc_zero, abs_one] at habs
      have hl1 : l 1 = 0 := by
        by_contra h1
        linarith [abs_unitSinc_lt_one_of_ne_zero h1]
      exact hboth 0 hm.symm 0 (by simpa using hl1)
    · have hs0 : unitSinc (l 0) = 0 := by
        rw [← hm, unitSinc_int, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
      rw [hs0, abs_zero] at habs
      obtain ⟨n, _, hn⟩ := unitSinc_eq_zero_iff.mp (abs_eq_zero.mp habs.symm)
      exact hboth m hm.symm n hn
  · rintro ⟨n, hn⟩
    by_cases hn0 : n = 0
    · subst hn0
      rw [← hn, Int.cast_zero, unitSinc_zero, abs_one] at habs
      have hl0 : l 0 = 0 := by
        by_contra h0
        linarith [abs_unitSinc_lt_one_of_ne_zero h0]
      exact hboth 0 (by simpa using hl0) 0 hn.symm
    · have hs1 : unitSinc (l 1) = 0 := by
        rw [← hn, unitSinc_int, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
      rw [hs1, abs_zero] at habs
      obtain ⟨m, _, hm⟩ := unitSinc_eq_zero_iff.mp (abs_eq_zero.mp habs)
      exact hboth m hm n hn.symm

private lemma add_int_mul_unitSinc_add_int {x : ℝ} (hx : x ≠ 0) (n : ℤ) (hxn : x + n ≠ 0) :
    (x + n) * unitSinc (x + n) = (-1 : ℝ) ^ n * (x * unitSinc x) := by
  rw [unitSinc_of_ne_zero hxn, unitSinc_of_ne_zero hx]
  calc (x + n) * (Real.sin (Real.pi * (x + n)) / (Real.pi * (x + n)))
      = Real.sin (Real.pi * (x + n)) / Real.pi := by field_simp [Real.pi_ne_zero, hxn]
    _ = ((-1 : ℝ) ^ n * Real.sin (Real.pi * x)) / Real.pi := by
          rw [mul_add, mul_comm Real.pi (n : ℝ), Real.sin_add_int_mul_pi]
    _ = (-1 : ℝ) ^ n * (x * (Real.sin (Real.pi * x) / (Real.pi * x))) := by
          field_simp [Real.pi_ne_zero, hx]

private lemma eq_of_zeroSet_diag_shift {t : ℝ} (ht : t ≠ -1 / 2)
    {k : ℤ} (hk : k ≠ 0) {l : EuclideanSpace ℝ (Fin 2)}
    (hl : l 1 - l 0 = (k : ℝ) / (2 * t + 1))
    (hl0_not_int : l 0 ∉ Set.range (Int.cast : ℤ → ℝ))
    (hl1_not_int : l 1 ∉ Set.range (Int.cast : ℤ → ℝ))
    {n : ℤ} (hn : n ≠ 0)
    (hzero1 : fourierMeasure (twoSegmentMeasure t) l = 0)
    (hzero2 : fourierMeasure (twoSegmentMeasure t)
      (l + WithLp.toLp 2 ![(n : ℝ), (n : ℝ)]) = 0) : False := by
  have ht0 : 2 * t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have hl0_ne : l 0 ≠ 0 := fun h ↦ hl0_not_int ⟨0, by simp [h]⟩
  have hl1_ne : l 1 ≠ 0 := fun h ↦ hl1_not_int ⟨0, by simp [h]⟩
  have hl0n_ne : l 0 + n ≠ 0 := fun h ↦ hl0_not_int ⟨-n, by push_cast; linarith⟩
  have hl1n_ne : l 1 + n ≠ 0 := fun h ↦ hl1_not_int ⟨-n, by push_cast; linarith⟩
  have hs1_ne : unitSinc (l 1) ≠ 0 := fun h ↦ by
    obtain ⟨m, _, hm⟩ := unitSinc_eq_zero_iff.mp h
    exact hl1_not_int ⟨m, hm.symm⟩
  let E : ℂ := Complex.exp (Real.pi * Complex.I * ((l 0 - l 1) * (2 * t + 1) : ℂ))
  have hz1 : E * (unitSinc (l 0) : ℂ) = -(unitSinc (l 1) : ℂ) :=
    (fourierMeasure_twoSegmentMeasure_eq_zero_iff t l).mp hzero1
  have hz2_raw := (fourierMeasure_twoSegmentMeasure_eq_zero_iff t
    (l + WithLp.toLp 2 ![(n : ℝ), (n : ℝ)])).mp hzero2
  have hcoord0 : (l + WithLp.toLp 2 ![(n : ℝ), (n : ℝ)]) 0 = l 0 + n := by simp
  have hcoord1 : (l + WithLp.toLp 2 ![(n : ℝ), (n : ℝ)]) 1 = l 1 + n := by simp
  rw [hcoord0, hcoord1] at hz2_raw
  have hexp_eq : Complex.exp (Real.pi * Complex.I *
      (((l 0 + n : ℝ) - (l 1 + n : ℝ)) * (2 * t + 1) : ℂ)) = E := by
    dsimp [E]
    congr 2
    push_cast
    ring
  rw [hexp_eq] at hz2_raw
  have hstep1 : (((l 0 + n) * unitSinc (l 0 + n) : ℝ) : ℂ) * E * ((l 1 + n : ℝ) : ℂ) =
      -(((l 1 + n) * unitSinc (l 1 + n) : ℝ) : ℂ) * ((l 0 + n : ℝ) : ℂ) := by
    calc (((l 0 + n) * unitSinc (l 0 + n) : ℝ) : ℂ) * E * ((l 1 + n : ℝ) : ℂ)
        = ((l 0 + n : ℝ) : ℂ) * (E * (unitSinc (l 0 + n) : ℂ)) * ((l 1 + n : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((l 0 + n : ℝ) : ℂ) * (-(unitSinc (l 1 + n) : ℂ)) * ((l 1 + n : ℝ) : ℂ) := by
            rw [hz2_raw]
      _ = -(((l 1 + n) * unitSinc (l 1 + n) : ℝ) : ℂ) * ((l 0 + n : ℝ) : ℂ) := by
            push_cast; ring
  rw [add_int_mul_unitSinc_add_int hl0_ne n hl0n_ne,
    add_int_mul_unitSinc_add_int hl1_ne n hl1n_ne] at hstep1
  push_cast at hstep1
  have hstep2 : (((-1 : ℝ) ^ n : ℝ) : ℂ) * (-(unitSinc (l 1) : ℂ)) *
      ((l 0 : ℂ) * ((l 1 + n : ℝ) : ℂ)) =
      (((-1 : ℝ) ^ n : ℝ) : ℂ) * (-(unitSinc (l 1) : ℂ)) *
        ((l 1 : ℂ) * ((l 0 + n : ℝ) : ℂ)) := by
    calc (((-1 : ℝ) ^ n : ℝ) : ℂ) * (-(unitSinc (l 1) : ℂ)) *
          ((l 0 : ℂ) * ((l 1 + n : ℝ) : ℂ))
        = (((-1 : ℝ) ^ n : ℝ) : ℂ) * (E * (unitSinc (l 0) : ℂ)) *
            ((l 0 : ℂ) * ((l 1 + n : ℝ) : ℂ)) := by rw [hz1]
      _ = (((-1 : ℝ) ^ n : ℝ) : ℂ) * ((l 0 : ℂ) * (unitSinc (l 0) : ℂ)) * E *
            ((l 1 + n : ℝ) : ℂ) := by push_cast; ring
      _ = -(((-1 : ℝ) ^ n : ℝ) : ℂ) * ((l 1 : ℂ) * (unitSinc (l 1) : ℂ)) *
            ((l 0 + n : ℝ) : ℂ) := by push_cast; linear_combination hstep1
      _ = (((-1 : ℝ) ^ n : ℝ) : ℂ) * (-(unitSinc (l 1) : ℂ)) *
            ((l 1 : ℂ) * ((l 0 + n : ℝ) : ℂ)) := by push_cast; ring
  have hfac_ne : (((-1 : ℝ) ^ n : ℝ) : ℂ) * (-(unitSinc (l 1) : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (zpow_ne_zero n (by norm_num)))
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs1_ne))
  have hpolyC := mul_left_cancel₀ hfac_ne hstep2
  have hpoly : l 0 * (l 1 + n) = l 1 * (l 0 + n) := by
    have hre := congrArg Complex.re hpolyC
    simpa using hre
  have hcoord_eq : l 0 = l 1 :=
    mul_right_cancel₀ (Int.cast_ne_zero.mpr hn) (by linarith)
  have hk0 : (k : ℝ) = 0 := by
    have hdiv0 : (k : ℝ) / (2 * t + 1) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right ht0
  exact hk (Int.cast_eq_zero.mp hk0)

/-- When `t` is irrational and `0 ∈ Λ`, each line `y - x = k / (2 * t + 1)` (`k : ℤ`) meets a
spectrum `Λ` of `twoSegmentMeasure t` in at most one point. -/
theorem subsingleton_inter_antiDiagLine_of_isSpectralPair {t : ℝ} (ht : Irrational t)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) (k : ℤ) :
    {l ∈ Λ | l 1 - l 0 = (k : ℝ) / (2 * t + 1)}.Subsingleton := by
  have ht_half : t ≠ -1 / 2 := fun h ↦ ht.ne_rat (-1 / 2 : ℚ) (by push_cast; exact h)
  have ht0 : 2 * t + 1 ≠ 0 := fun h ↦ ht_half (by linarith)
  intro l ⟨hl, hl_line⟩ l' ⟨hl', hl'_line⟩
  by_contra hne
  have hzero_diff : fourierMeasure (twoSegmentMeasure t) (l' - l) = 0 :=
    (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal l hl l' hl' hne
  have hdiag : (l' - l) 0 = (l' - l) 1 := by
    simp only [PiLp.sub_apply]
    linear_combination hl_line - hl'_line
  obtain ⟨n, hn, hn0⟩ :=
    (fourierMeasure_twoSegmentMeasure_eq_zero_iff_of_coord_eq hdiag).mp hzero_diff
  have h0_sub : l' 0 - l 0 = (n : ℝ) := hn0
  have h1_sub : l' 1 - l 1 = (n : ℝ) := hdiag.symm.trans hn0
  have hl'_eq : l' = l + WithLp.toLp 2 ![(n : ℝ), (n : ℝ)] := by
    ext i
    fin_cases i
    · simp only [PiLp.add_apply]; change l' 0 = l 0 + n; linarith
    · simp only [PiLp.add_apply]; change l' 1 = l 1 + n; linarith
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_div, sub_eq_zero] at hl_line hl'_line
    have hexists_diag : ∃ m : ℤ, m ≠ 0 ∧ WithLp.toLp 2 ![(m : ℝ), (m : ℝ)] ∈ Λ := by
      by_cases hl0 : l = 0
      · refine ⟨n, hn, ?_⟩
        convert hl' using 1
        rw [hl'_eq, hl0, zero_add]
      · have hzero_l : fourierMeasure (twoSegmentMeasure t) l = 0 := by
          simpa using (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp
            hΛ.orthonormal 0 h0 l hl (Ne.symm hl0)
        obtain ⟨m, hm, hm0⟩ :=
          (fourierMeasure_twoSegmentMeasure_eq_zero_iff_of_coord_eq hl_line.symm).mp hzero_l
        refine ⟨m, hm, ?_⟩
        convert hl using 1
        ext i; fin_cases i <;> simp [hm0, hl_line]
    obtain ⟨m, hm, hu⟩ := hexists_diag
    obtain ⟨w, hw, hw_ne⟩ := (infinite_off_diag_of_isSpectralPair hΛ).nonempty
    obtain ⟨k', hw_line⟩ := sub_eq_div_of_isSpectralPair_twoSegmentMeasure ht_half hΛ h0 w hw
    have hk' : k' ≠ 0 := by
      intro hk'0
      subst hk'0
      simp only [Int.cast_zero, zero_div, sub_eq_zero] at hw_line
      exact hw_ne hw_line.symm
    have hw0 : w ≠ 0 := fun h ↦ hw_ne (by simp [h])
    have hwu : w ≠ WithLp.toLp 2 ![(m : ℝ), (m : ℝ)] := fun h ↦ hw_ne (by simp [h])
    have hzero_w : fourierMeasure (twoSegmentMeasure t) w = 0 := by
      simpa using (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp
        hΛ.orthonormal 0 h0 w hw (Ne.symm hw0)
    have hzero_wu : fourierMeasure (twoSegmentMeasure t)
        (w + WithLp.toLp 2 ![((-m : ℤ) : ℝ), ((-m : ℤ) : ℝ)]) = 0 := by
      have hdiff_eq : w - WithLp.toLp 2 ![(m : ℝ), (m : ℝ)] =
          w + WithLp.toLp 2 ![((-m : ℤ) : ℝ), ((-m : ℤ) : ℝ)] := by
        ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rw [← hdiff_eq]
      exact (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp
        hΛ.orthonormal _ hu w hw (Ne.symm hwu)
    obtain ⟨hw0_not_int, hw1_not_int⟩ :=
      not_mem_range_intCast_of_sub_eq_div ht hk' hw_line hzero_w
    exact eq_of_zeroSet_diag_shift ht_half hk' hw_line hw0_not_int hw1_not_int
      (neg_ne_zero.mpr hm) hzero_w hzero_wu
  · have hl0 : l ≠ 0 := fun h ↦ hk (by
      simp only [h, PiLp.zero_apply, sub_zero] at hl_line
      exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hl_line.symm).resolve_right ht0))
    have hl'0 : l' ≠ 0 := fun h ↦ hk (by
      simp only [h, PiLp.zero_apply, sub_zero] at hl'_line
      exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hl'_line.symm).resolve_right ht0))
    have hzero_l : fourierMeasure (twoSegmentMeasure t) l = 0 := by
      simpa using (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp
        hΛ.orthonormal 0 h0 l hl (Ne.symm hl0)
    have hzero_l' : fourierMeasure (twoSegmentMeasure t) l' = 0 := by
      simpa using (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp
        hΛ.orthonormal 0 h0 l' hl' (Ne.symm hl'0)
    obtain ⟨hl0_not_int, hl1_not_int⟩ :=
      not_mem_range_intCast_of_sub_eq_div ht hk hl_line hzero_l
    exact eq_of_zeroSet_diag_shift ht_half hk hl_line hl0_not_int hl1_not_int hn hzero_l
      (hl'_eq ▸ hzero_l')

end AntiDiagonalLines

/-! ### 3. Non-spectrality of `twoSegmentMeasure t` for irrational `t` -/

section IrrationalNonSpectral

private lemma irrational_two_div_two_mul_add_one {t : ℝ} (ht : Irrational t) :
    Irrational (2 / (2 * t + 1)) := by
  have ht0 : 2 * t + 1 ≠ 0 := by
    intro h
    apply ht.ne_rat (-1 / 2 : ℚ)
    push_cast
    linarith
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero] at hr
    exact two_ne_zero ((div_eq_zero_iff.mp hr.symm).resolve_right ht0)
  have hr_real : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
  have hmul : (r : ℝ) * (2 * t + 1) = 2 := by
    rw [hr, div_mul_cancel₀ _ ht0]
  have hdiv : 2 * t + 1 = 2 / (r : ℝ) := by
    rw [eq_div_iff hr_real, mul_comm]
    exact hmul
  apply ht.ne_rat (((2 / r - 1) / 2 : ℚ))
  push_cast
  linarith

private lemma injective_fract_mul_of_irrational {α : ℝ} (hα : Irrational α) :
    Function.Injective (fun k : ℤ ↦ Int.fract ((k : ℝ) * α)) := by
  intro k₁ k₂ h
  by_contra hne
  have hsub : ((k₁ - k₂ : ℤ) : ℝ) * α =
      ((⌊(k₁ : ℝ) * α⌋ - ⌊(k₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
    simp only [Int.fract] at h
    push_cast
    linarith
  have hk_real : ((k₁ - k₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hdiv : α = ((⌊(k₁ : ℝ) * α⌋ - ⌊(k₂ : ℝ) * α⌋ : ℤ) : ℝ) / ((k₁ - k₂ : ℤ) : ℝ) := by
    rw [eq_div_iff hk_real, mul_comm]
    exact hsub
  apply hα.ne_rat ((⌊(k₁ : ℝ) * α⌋ - ⌊(k₂ : ℝ) * α⌋ : ℚ) / (k₁ - k₂ : ℚ))
  push_cast at hdiv ⊢
  exact hdiv

private lemma mem_iff_add_int_mul_of_mem_iff_add {S : Set ℝ} {T : ℝ}
    (hper : ∀ x : ℝ, x ∈ S ↔ x + T ∈ S) (q : ℤ) (x : ℝ) :
    x ∈ S ↔ x + (q : ℝ) * T ∈ S := by
  have hnat : ∀ n : ℕ, ∀ y : ℝ, y ∈ S ↔ y + (n : ℝ) * T ∈ S := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
        intro y
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, ih, hper]
  rcases le_or_gt 0 q with hq | hq
  · lift q to ℕ using hq
    exact hnat q x
  · have hq_neg : 0 ≤ -q := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq_neg
    have hq_eq : q = -(n : ℤ) := by omega
    subst hq_eq
    have hshift : (x + ((-(n : ℤ) : ℤ) : ℝ) * T) + (n : ℝ) * T = x := by
      push_cast; ring
    conv_lhs => rw [← hshift]
    exact (hnat n (x + ((-(n : ℤ) : ℤ) : ℝ) * T)).symm

private lemma exists_int_mul_add_mem_Ico {S : Set ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x : ℝ, x ∈ S ↔ x + T ∈ S) {x : ℝ} (hx : x ∈ S) :
    ∃ q : ℤ, ∃ a ∈ S ∩ Set.Ico 0 T, x = (q : ℝ) * T + a := by
  let q : ℤ := ⌊x / T⌋
  let a : ℝ := x - (q : ℝ) * T
  have ha0 : 0 ≤ a := by
    dsimp [a, q]
    have hle : ((⌊x / T⌋ : ℤ) : ℝ) ≤ x / T := Int.floor_le (x / T)
    have hmul := (le_div_iff₀ hT).mp hle
    linarith
  have haT : a < T := by
    dsimp [a, q]
    have hlt := Int.lt_floor_add_one (x / T)
    have hmul := (div_lt_iff₀ hT).mp hlt
    linarith
  have haS : a ∈ S := by
    have ha_eq : a = x + ((-q : ℤ) : ℝ) * T := by
      dsimp [a]; push_cast; ring
    rw [ha_eq]
    exact (mem_iff_add_int_mul_of_mem_iff_add hper (-q) x).mp hx
  exact ⟨q, a, ⟨haS, ha0, haT⟩, by dsimp [a]; ring⟩

/-- For any irrational `t`, `twoSegmentMeasure t` admits no spectrum `Λ`. -/
theorem not_isSpectralPair_twoSegmentMeasure_of_irrational {t : ℝ} (ht : Irrational t)
    (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsSpectralPair (twoSegmentMeasure t) Λ := by
  intro hΛ₀
  obtain ⟨l₀, _, hΛ, h0⟩ := exists_isSpectralPair_zero_mem hΛ₀
  let Λ' : Set (EuclideanSpace ℝ (Fin 2)) := (· + (-l₀)) '' Λ
  have ht_half : t ≠ -1 / 2 := fun h ↦ ht.ne_rat (-1 / 2 : ℚ) (by push_cast; exact h)
  obtain ⟨m₁, hm₁_pos, hm₁_per⟩ :=
    exists_pos_half_int_period_fst_of_isSpectralPair ht_half hΛ h0
  obtain ⟨m₂, hm₂_pos, hm₂_per⟩ :=
    exists_pos_half_int_period_snd_of_isSpectralPair ht_half hΛ h0
  let T₁ : ℝ := (m₁ : ℝ) / 2
  let T₂ : ℝ := (m₂ : ℝ) / 2
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; positivity
  have hT₂_pos : 0 < T₂ := by dsimp [T₂]; positivity
  let Λ₁ : Set ℝ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ'
  let Λ₂ : Set ℝ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ'
  let A : Set ℝ := Λ₁ ∩ Set.Ico 0 T₁
  let B : Set ℝ := Λ₂ ∩ Set.Ico 0 T₂
  have hA_fin : A.Finite :=
    (finite_fst_inter_Icc_of_isSpectralPair hΛ 0 T₁).subset
      (Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self)
  have hB_fin : B.Finite :=
    (finite_snd_inter_Icc_of_isSpectralPair hΛ 0 T₂).subset
      (Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self)
  let φ : ℤ → ℝ := fun k ↦ Int.fract ((k : ℝ) * (2 / (2 * t + 1)))
  have hφ_inj : Function.Injective φ :=
    injective_fract_mul_of_irrational (irrational_two_div_two_mul_add_one ht)
  let F : Set ℝ := (fun p : ℝ × ℝ ↦ Int.fract (2 * (p.2 - p.1))) '' (A ×ˢ B)
  have hF_fin : F.Finite := (hA_fin.prod hB_fin).image _
  let K : Set ℤ := φ ⁻¹' F
  have hK_fin : K.Finite := hF_fin.preimage hφ_inj.injOn
  have hΛ'_sub : Λ' ⊆ ⋃ k ∈ K, {l ∈ Λ' | l 1 - l 0 = (k : ℝ) / (2 * t + 1)} := by
    intro l hl
    obtain ⟨q₁, a, haA, hl0_eq⟩ := exists_int_mul_add_mem_Ico hT₁_pos hm₁_per ⟨l, hl, rfl⟩
    obtain ⟨q₂, b, hbB, hl1_eq⟩ := exists_int_mul_add_mem_Ico hT₂_pos hm₂_per ⟨l, hl, rfl⟩
    obtain ⟨k, hk_line⟩ := sub_eq_div_of_isSpectralPair_twoSegmentMeasure ht_half hΛ h0 l hl
    have hfract_eq : φ k = Int.fract (2 * (b - a)) := by
      dsimp only at hl0_eq hl1_eq
      have hk_mul : (k : ℝ) * (2 / (2 * t + 1)) = 2 * (l 1 - l 0) := by
        rw [hk_line]; ring
      have hdiff_int : 2 * (l 1 - l 0) =
          2 * (b - a) + ((q₂ * (m₂ : ℤ) - q₁ * (m₁ : ℤ) : ℤ) : ℝ) := by
        rw [hl0_eq, hl1_eq]
        dsimp [T₁, T₂]
        push_cast
        ring
      dsimp [φ]
      rw [hk_mul, hdiff_int, Int.fract_add_intCast]
    have hkK : k ∈ K := ⟨(a, b), ⟨haA, hbB⟩, hfract_eq.symm⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hkK, hl, hk_line⟩
  have hΛ'_fin : Λ'.Finite :=
    (hK_fin.biUnion fun k _ ↦
      (subsingleton_inter_antiDiagLine_of_isSpectralPair ht hΛ h0 k).finite).subset hΛ'_sub
  exact infinite_of_isSpectralPair_twoSegmentMeasure hΛ hΛ'_fin

/-- For any irrational `t`, `twoSegmentMeasure t` is not a spectral measure. -/
theorem not_isSpectralMeasure_twoSegmentMeasure_of_irrational {t : ℝ} (ht : Irrational t) :
    ¬ IsSpectralMeasure (twoSegmentMeasure t) := by
  rintro ⟨Λ, hΛ⟩
  exact not_isSpectralPair_twoSegmentMeasure_of_irrational ht Λ hΛ

end IrrationalNonSpectral

end Papers.arxiv_2501_11367
