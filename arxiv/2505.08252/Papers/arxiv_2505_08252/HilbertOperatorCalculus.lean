module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v2,
   https://arxiv.org/abs/2505.08252v2, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Hilbert-Space Operator Calculus, Generalized Minkowski Inequality, and Fractional Series

Develops Hilbert-space functional-analytic and fractional-calculus infrastructure for eigenfunction
expansions on separable Hilbert spaces:
1. Eigenbasis self-adjoint operator and fractional power calculus (`LinearPMap`);
2. Generalized Minkowski integral inequality for `L²`-Bochner sums (`MeasureTheory`);
3. Hilbert-space AC differentiation, FTC, and Caputo projection (`MeasureTheory`);
4. Hilbert-basis series continuity, operator domain/action, and termwise fractional calculus.

## Main declarations

* `Papers.«arxiv-2505.08252».LinearPMap.inner_eigenbasis_apply_of_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.hasLowerBound_of_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.isNonnegative_of_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.spectralPVM_eq_realSpectralPVM`,
  `Papers.«arxiv-2505.08252».LinearPMap.spectralPVM_eq_eigenbasisPVM`,
  `Papers.«arxiv-2505.08252».LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.norm_sq_rpow_apply_eq_tsum_of_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.inner_eigenbasis_rpow_apply`,
  `Papers.«arxiv-2505.08252».LinearPMap.domain_le_rpow_domain_of_le`,
  `Papers.«arxiv-2505.08252».LinearPMap.mul_norm_le_norm_rpow_apply_of_hilbertBasis`.
* `Papers.«arxiv-2505.08252».MeasureTheory.sum_norm_integral_sq_le`,
  `Papers.«arxiv-2505.08252».MeasureTheory.sum_norm_setIntegral_Ioo_sq_le`,
  `Papers.«arxiv-2505.08252».MeasureTheory.tsum_norm_setIntegral_Ioo_sq_le`,
  `Papers.«arxiv-2505.08252».MeasureTheory.tsum_norm_setIntegral_Ioo_sq_le_of_bound`.
* `Papers.«arxiv-2505.08252».MeasureTheory.hilbert_ae_differentiableAt_of_ac`,
  `Papers.«arxiv-2505.08252».MeasureTheory.inner_eigenbasis_riemannLiouvilleIntegral`,
  `Papers.«arxiv-2505.08252».MeasureTheory.inner_eigenbasis_riemannLiouvilleDeriv`,
  `Papers.«arxiv-2505.08252».MeasureTheory.ae_riemannLiouvilleIntegrable_deriv_of_ac`,
  `Papers.«arxiv-2505.08252».MeasureTheory.inner_eigenbasis_caputoDeriv_of_ac`,
  `Papers.«arxiv-2505.08252».MeasureTheory.ae_inner_eigenbasis_caputoDeriv_of_ac`.
* `Papers.«arxiv-2505.08252».HilbertBasis.continuousOn_tsum_of_tendstoUniformlyOn`,
  `Papers.«arxiv-2505.08252».HilbertBasis.continuousOn_tsum_of_tail_lt`,
  `Papers.«arxiv-2505.08252».HilbertBasis.continuousOn_tsum_of_Ico_lt`,
  `Papers.«arxiv-2505.08252».HilbertBasis.continuousOn_tsum_of_norm_sq_le`,
  `Papers.«arxiv-2505.08252».LinearPMap.mem_domain_and_apply_of_hasSum_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.mem_domain_of_tsum_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.apply_tsum_hilbertBasis`,
  `Papers.«arxiv-2505.08252».LinearPMap.mem_domain_of_tsum_hilbertBasis_of_hasLowerBound`,
  `Papers.«arxiv-2505.08252».LinearPMap.apply_tsum_hilbertBasis_of_hasLowerBound`,
  `MeasureTheory.riemannLiouvilleIntegral_tsum_hilbertBasis_of_integrable`,
  `Papers.«arxiv-2505.08252».MeasureTheory.riemannLiouvilleIntegral_tsum_hilbertBasis_of_bound`,
  `Papers.«arxiv-2505.08252».MeasureTheory.norm_sq_riemannLiouvilleIntegral_tail_le_of_bound`,
  `Papers.«arxiv-2505.08252».MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_ac`,
  `Papers.«arxiv-2505.08252».MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis`,
  `Papers.«arxiv-2505.08252».MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound`.

## Source correspondence

* `main.tex` (arXiv:2505.08252): Section 1 (`\label{defsol}`),
  Section 2 (`\label{Lemma6}`), Section 3 (`\label{def}`, `\label{eq3}`, `\label{Asj}`).
-/

@[expose] public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter HilbertBasis LinearPMap MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval LinearPMap NNReal lp

section Helpers

private lemma inner_eq_of_hasSum_hilbertBasis {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HilbertBasis ι ℂ H)
    {a : ι → ℂ} {x : H} (hhas : HasSum (fun k : ι ↦ a k • v k) x) (k : ι) :
    ⟪v k, x⟫_ℂ = a k := by
  classical
  have hite : (fun j : ι ↦ (innerSL ℂ (v k)) (a j • v j)) =
      fun j : ι ↦ if j = k then a k else 0 := by
    ext j; rw [innerSL_apply_apply, inner_smul_right]
    by_cases hjk : j = k
    · subst hjk
      have h1 : ⟪v j, v j⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.1 v.orthonormal) j j
      rw [ite_eq_left rfl, h1, mul_one]
    · have h0 : ⟪v k, v j⟫_ℂ = 0 := by
        simpa [Ne.symm hjk] using (orthonormal_iff_ite.1 v.orthonormal) k j
      rw [ite_eq_right hjk, h0, mul_zero]
  exact ((hasSum_ite_eq k (a k)).unique (hite ▸ hhas.mapL (innerSL ℂ (v k)))).symm

private lemma hasSum_of_summable_norm_sq_hilbertBasis {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HilbertBasis ι ℂ H)
    {a : ι → ℂ} (ha : Summable fun k : ι ↦ ‖a k‖ ^ 2) :
    ∃ x : H, HasSum (fun k : ι ↦ a k • v k) x ∧ (∀ k : ι, ⟪v k, x⟫_ℂ = a k) ∧
      ‖x‖ ^ 2 = ∑' k : ι, ‖a k‖ ^ 2 := by
  have hmem : Memℓp a 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 (by simpa using ha)
  let x : H := v.repr.symm ⟨a, hmem⟩
  have hin : ∀ k : ι, ⟪v k, x⟫_ℂ = a k := fun k ↦ by
    rw [← v.repr_apply_apply, v.repr.apply_symm_apply]
  refine ⟨x, v.hasSum_repr_symm ⟨a, hmem⟩, hin, ?_⟩
  rw [← v.tsum_norm_sq_inner x]; exact tsum_congr fun k ↦ by rw [hin k]

private lemma inner_sum_range_hilbertBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H)
    (a : ℕ → ℂ) (n k : ℕ) :
    ⟪v k, ∑ j ∈ Finset.range n, a j • v j⟫_ℂ = if k < n then a k else 0 := by
  rw [inner_sum]; simp_rw [inner_smul_right]
  by_cases hk : k < n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · have h1 : ⟪v k, v k⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.1 v.orthonormal) k k
      rw [h1, mul_one]
    · intro j _ hj; have h0 : ⟪v k, v j⟫_ℂ = 0 := by
        simpa [hj.symm] using (orthonormal_iff_ite.1 v.orthonormal) k j
      rw [h0, mul_zero]
    · intro hk'; exact False.elim (hk' (Finset.mem_range.2 hk))
  · rw [ite_eq_right hk]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 : ⟪v k, v j⟫_ℂ = 0 := by
      simpa [show k ≠ j from fun h ↦ hk (h ▸ Finset.mem_range.1 hj)] using
        (orthonormal_iff_ite.1 v.orthonormal) k j
    rw [h0, mul_zero]

end Helpers

/-! ### 1. Eigenbasis Unbounded Self-Adjoint Operator and Fractional Power Calculus -/

namespace LinearPMap

section EigenbasisFractional

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Basis-coordinate evaluation `⟪v k, A x⟫_ℂ = (lam k : ℂ) * ⟪v k, x⟫_ℂ` on `A.domain`. -/
theorem inner_eigenbasis_apply_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (x : A.domain) (k : ι) : ⟪v k, A x⟫_ℂ = (lam k : ℂ) * ⟪v k, (x : H)⟫_ℂ := by
  obtain ⟨hk, hAk⟩ := hv k
  have hsym := (hA.isFormalAdjoint ⟨v k, hk⟩ x).symm
  rwa [hAk, inner_smul_left, Complex.conj_ofReal] at hsym

/-- If eigenvalues in a Hilbert eigenbasis satisfy `∀ k, c ≤ lam k`, then `A.HasLowerBound c`. -/
theorem hasLowerBound_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {c : ℝ} (hc : ∀ k : ι, c ≤ lam k) : A.HasLowerBound c := fun x ↦ by
  have hterm : ∀ k : ι, ((lam k * ‖⟪v k, (x : H)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ⟪(x : H), v k⟫_ℂ * ⟪v k, A x⟫_ℂ := fun k ↦ by
    have hmul : (starRingEnd ℂ) ⟪v k, (x : H)⟫_ℂ * ⟪v k, (x : H)⟫_ℂ =
        ((‖⟪v k, (x : H)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [RCLike.conj_mul]; norm_cast
    rw [inner_eigenbasis_apply_of_hilbertBasis hA v hv x k,
      (inner_conj_symm (𝕜 := ℂ) (x : H) (v k)).symm]
    calc ((lam k * ‖⟪v k, (x : H)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
        = (lam k : ℂ) * ((starRingEnd ℂ) ⟪v k, (x : H)⟫_ℂ * ⟪v k, (x : H)⟫_ℂ) := by
            rw [hmul]; push_cast; ring
      _ = _ := by ring
  have hre_has : HasSum (fun k : ι ↦ lam k * ‖⟪v k, (x : H)⟫_ℂ‖ ^ 2)
      (Complex.reCLM ⟪(x : H), A x⟫_ℂ) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      ((v.hasSum_inner_mul_inner (x : H) (A x)).congr_fun hterm).mapL Complex.reCLM
  rw [show RCLike.re ⟪(x : H), A x⟫_ℂ = ∑' k : ι, lam k * ‖⟪v k, (x : H)⟫_ℂ‖ ^ 2 by
      simpa only [RCLike.re_to_complex, Complex.reCLM_apply] using hre_has.tsum_eq.symm,
    ← v.tsum_norm_sq_inner (x : H), ← tsum_mul_left]
  exact ((v.summable_norm_sq_inner (x : H)).mul_left c).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)) hre_has.summable

/-- A self-adjoint operator with nonnegative eigenvalues in a Hilbert eigenbasis is nonnegative. -/
theorem isNonnegative_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ι, 0 ≤ lam k) : A.IsNonnegative :=
  hasLowerBound_of_hilbertBasis hA v hv hlam

/-- Identification of `A.spectralPVM hA` and `A.realSpectralPVM hA`. -/
theorem spectralPVM_eq_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.spectralPVM hA = A.realSpectralPVM hA := by
  have hz : (-Complex.I).im ≠ 0 := by simp
  refine eq_realSpectralPVM_of_integral_resolvent hA (hz := hz) ?_
  have hsym : TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz =
      LinearPMap.resolventSymbol (-Complex.I) hz := by
    ext r; rw [TauCeti.ProjValMeasure.resolventSymbol_apply, LinearPMap.resolventSymbol_apply]
  rw [hsym]; exact spectralPVM_resolvent hA hz

/-- Identification of `A.spectralPVM hA` with `TauCeti.ProjValMeasure.eigenbasisPVM v lam`. -/
theorem spectralPVM_eq_eigenbasisPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k) :
    A.spectralPVM hA = TauCeti.ProjValMeasure.eigenbasisPVM v lam :=
  (spectralPVM_eq_realSpectralPVM hA).trans (realSpectralPVM_eq_eigenbasisPVM hA v hv)

private lemma lintegral_rpow_eigenbasisPVM_diag {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ι, 0 ≤ lam k) (ε : ℝ) (x : H) :
    ∫⁻ r : ℝ, ENNReal.ofReal (((max r 0) ^ ε) ^ 2) ∂((A.spectralPVM hA).diag x) =
      ∑' k : ι, ENNReal.ofReal ((lam k) ^ (2 * ε) * ‖⟪v k, x⟫_ℂ‖ ^ 2) := by
  rw [spectralPVM_eq_eigenbasisPVM hA v hv, TauCeti.ProjValMeasure.eigenbasisPVM_diag,
    lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _
      (((measurable_max_zero_rpow ε).pow_const 2).ennreal_ofReal), smul_eq_mul,
    max_eq_left (hlam k), ← Real.rpow_natCast ((lam k) ^ ε) 2, ← Real.rpow_mul (hlam k),
    show ε * (2 : ℕ) = 2 * ε by ring, ENNReal.ofReal_mul (Real.rpow_nonneg (hlam k) _),
    mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Domain characterization `x ∈ dom(A^ε) ↔ Summable fun k ↦ (lam k) ^ (2 * ε) * ‖⟪v k, x⟫_ℂ‖ ^ 2`.
-/
theorem mem_rpow_domain_iff_summable_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ι, 0 ≤ lam k) (ε : ℝ) (x : H) :
    x ∈ (A.rpow hA hA_nn ε).domain ↔
      Summable fun k : ι ↦ (lam k) ^ (2 * ε) * ‖⟪v k, x⟫_ℂ‖ ^ 2 := by
  rw [mem_rpow_domain_iff]
  have hfin : Integrable (fun r : ℝ ↦ ((max r 0) ^ ε) ^ 2) ((A.spectralPVM hA).diag x) ↔
      ∫⁻ r : ℝ, ENNReal.ofReal (((max r 0) ^ ε) ^ 2) ∂((A.spectralPVM hA).diag x) < ∞ := by
    simp only [Integrable, HasFiniteIntegral,
      ((measurable_max_zero_rpow ε).pow_const 2).aestronglyMeasurable, true_and,
      show (fun r : ℝ ↦ ‖((max r 0) ^ ε) ^ 2‖ₑ) = fun r ↦ ENNReal.ofReal (((max r 0) ^ ε) ^ 2)
        from funext fun r ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hfin, lintegral_rpow_eigenbasisPVM_diag hA v hv hlam ε x]
  refine ⟨fun hlt ↦ (ENNReal.summable_toReal hlt.ne).congr fun k ↦ ENNReal.toReal_ofReal
      (mul_nonneg (Real.rpow_nonneg (hlam k) _) (sq_nonneg _)), fun hsum ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg (hlam k) _)
      (sq_nonneg _)) hsum]; exact ENNReal.ofReal_lt_top⟩

/-- Parseval norm identity `‖A^ε x‖ ^ 2 = ∑' k, (lam k) ^ (2 * ε) * ‖⟪v k, x⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_rpow_apply_eq_tsum_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ι, 0 ≤ lam k) (ε : ℝ) (x : (A.rpow hA hA_nn ε).domain) :
    ‖A.rpow hA hA_nn ε x‖ ^ 2 = ∑' k : ι, (lam k) ^ (2 * ε) * ‖⟪v k, (x : H)⟫_ℂ‖ ^ 2 := by
  have hsum := (mem_rpow_domain_iff_summable_of_hilbertBasis hA hA_nn v hv hlam ε (x : H)).1 x.2
  rw [norm_sq_rpow_apply, MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((measurable_max_zero_rpow ε).pow_const 2).aestronglyMeasurable,
    lintegral_rpow_eigenbasisPVM_diag hA v hv hlam ε (x : H), ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (hlam k) _) (sq_nonneg _)) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hlam k) _)
      (sq_nonneg _))]

/-- Eigenbasis action `⟪v k, A^ε x⟫_ℂ = ((lam k ^ ε : ℝ) : ℂ) * ⟪v k, x⟫_ℂ` on `dom(A^ε)`. -/
theorem inner_eigenbasis_rpow_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ι, 0 ≤ lam k) (ε : ℝ) (x : (A.rpow hA hA_nn ε).domain) (k : ι) :
    ⟪v k, A.rpow hA hA_nn ε x⟫_ℂ = ((lam k ^ ε : ℝ) : ℂ) * ⟪v k, (x : H)⟫_ℂ := by
  obtain ⟨N, hN⟩ := exists_nat_ge |lam k ^ ε|
  refine tendsto_nhds_unique
    (Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (tendsto_rpow_apply hA hA_nn ε x))
    (tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_)
  rw [spectralPVM_eq_realSpectralPVM hA,
    inner_eigenbasis_integral_realSpectralPVM hA v hv _ (x : H) k, borelCutSymbol_apply,
    max_eq_left (hlam k)]
  simp [hN.trans (Nat.cast_le.mpr hn)]

/-- Domain inclusion `A.domain ≤ (A.rpow hA hA_nn ε).domain` for `0 ≤ ε ≤ 1`. -/
theorem domain_le_rpow_domain_of_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    A.domain ≤ (A.rpow hA hA_nn ε).domain := by
  rcases eq_or_lt_of_le hε0 with rfl | hpos
  · intro x _; rw [mem_rpow_domain_iff]
    exact Integrable.of_bound ((measurable_max_zero_rpow 0).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun r ↦ by simp)
  · have h1 : (A.rpow hA hA_nn 1).domain = A.domain := by rw [rpow_one hA hA_nn]
    rw [← h1]; exact rpow_domain_le_of_le hA hA_nn hpos hε1

/-- Coercivity `c ^ ε * ‖x‖ ≤ ‖A^ε x‖` for `0 < c ≤ lam k` and `0 ≤ ε`. -/
theorem mul_norm_le_norm_rpow_apply_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ k : ι, c ≤ lam k) {ε : ℝ} (hε : 0 ≤ ε)
    (x : (A.rpow hA hA_nn ε).domain) : c ^ ε * ‖(x : H)‖ ≤ ‖A.rpow hA hA_nn ε x‖ := by
  have hlam : ∀ k : ι, 0 ≤ lam k := fun k ↦ hc_pos.le.trans (hc k)
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  have htsum := ((v.summable_norm_sq_inner (x : H)).mul_left (c ^ (2 * ε))).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc_pos.le (hc k) (by linarith))
      (sq_nonneg _))
    ((mem_rpow_domain_iff_summable_of_hilbertBasis hA hA_nn v hv hlam ε (x : H)).1 x.2)
  rw [tsum_mul_left, v.tsum_norm_sq_inner (x : H),
    ← norm_sq_rpow_apply_eq_tsum_of_hilbertBasis hA hA_nn v hv hlam ε x] at htsum
  rw [mul_pow, ← Real.rpow_natCast (c ^ ε) 2, ← Real.rpow_mul hc_pos.le,
    show ε * ((2 : ℕ) : ℝ) = 2 * ε by norm_num; ring]
  exact htsum

end EigenbasisFractional

end LinearPMap

/-! ### 2. Generalized Minkowski Integral Inequality -/

namespace MeasureTheory

section Minkowski

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hnn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_sq']
    nlinarith [ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi),
      mul_nonneg (ha j (Finset.mem_insert_self j s)) hnn]

private lemma integrable_sqrt_sum_norm_sq {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι)
    (g : ι → α → E) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ Real.sqrt (∑ i ∈ s, ‖g i x‖ ^ 2)) μ := by
  refine (integrable_finsetSum s fun i hi ↦ (hg i hi).norm).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum s
      fun i hi ↦ (continuous_pow 2).comp_aestronglyMeasurable (hg i hi).aestronglyMeasurable.norm))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
    (sum_sq_le_sq_sum_of_nonneg s fun _ _ ↦ norm_nonneg _)

/-- **Generalized Minkowski integral inequality (finite sum, general s-finite measure)**:
`∑ i ∈ s, ‖∫ x, g i x ∂μ‖ ^ 2 ≤ (∫ x, √(∑ i ∈ s, ‖g i x‖ ^ 2) ∂μ) ^ 2`. -/
theorem sum_norm_integral_sq_le {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    (s : Finset ι) (g : ι → α → E) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∑ i ∈ s, ‖∫ x, g i x ∂μ‖ ^ 2 ≤ (∫ x, Real.sqrt (∑ i ∈ s, ‖g i x‖ ^ 2) ∂μ) ^ 2 := by
  classical
  have hsqrt_int := integrable_sqrt_sum_norm_sq s g hg
  let n : ℕ := s.card; let e : ↥s ≃ Fin n := s.equivFin
  let f : Fin n → α → ℝ≥0∞ := fun j x ↦ ‖g (e.symm j).1 x‖ₑ
  have hf_ae : ∀ j, AEMeasurable (f j) μ := fun j ↦ (hg _ (e.symm j).2).aestronglyMeasurable.eNorm
  let m : Fin n → α → ℝ≥0∞ := fun j ↦ (hf_ae j).mk (f j)
  have hF_meas : Measurable (fun p : Fin n × α ↦ m p.1 p.2) := by
    rw [show (fun p : Fin n × α ↦ m p.1 p.2) =
        fun p ↦ ∑ j : Fin n, if p.1 = j then m j p.2 else 0 from funext fun p ↦ by simp]
    exact Finset.measurable_fun_sum Finset.univ fun j _ ↦ Measurable.ite
      (measurable_fst (measurableSet_singleton j)) ((hf_ae j).measurable_mk.comp measurable_snd)
      measurable_const
  choose S hS_sub _ hS_null using fun j ↦
    exists_measurable_superset_of_null (ae_iff.1 (hf_ae j).ae_eq_mk)
  have hae_prod : Function.uncurry f =ᵐ[(Measure.count : Measure (Fin n)).prod μ]
      fun p : Fin n × α ↦ m p.1 p.2 :=
    ae_iff.2 (measure_mono_null (fun p hp ↦ Set.mk_mem_prod (Set.mem_univ p.1)
      (Set.mem_iUnion.2 ⟨p.1, hS_sub p.1 hp⟩))
      (by rw [Measure.prod_prod, measure_iUnion_null hS_null, mul_zero]))
  have hsq_enn := ENNReal.rpow_le_rpow (TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure (Fin n))) (ν := μ)
    (hF_meas.aemeasurable.congr hae_prod.symm) (p := 2) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hsq_enn
  have hL : ∫⁻ j : Fin n, (∫⁻ x, f j x ∂μ) ^ (2 : ℝ) ∂Measure.count =
      ENNReal.ofReal (∑ i ∈ s, (∫ x, ‖g i x‖ ∂μ) ^ 2) := by
    rw [lintegral_fintype]; simp only [f, Measure.count_singleton, mul_one]
    simp_rw [fun j ↦ show (∫⁻ x, ‖g (e.symm j).1 x‖ₑ ∂μ) ^ (2 : ℝ) =
        ENNReal.ofReal ((∫ x, ‖g (e.symm j).1 x‖ ∂μ) ^ 2) by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg _ (e.symm j).2),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num),
        Real.rpow_two], ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    congr 1; rw [Equiv.sum_comp e.symm (fun i : ↥s ↦ (∫ x, ‖g i.1 x‖ ∂μ) ^ 2)]
    exact Finset.sum_coe_sort s (fun i ↦ (∫ x, ‖g i x‖ ∂μ) ^ 2)
  have hR : ∫⁻ x, (∫⁻ j : Fin n, f j x ^ (2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ) ∂μ =
      ENNReal.ofReal (∫ x, Real.sqrt (∑ i ∈ s, ‖g i x‖ ^ 2) ∂μ) := by
    calc _ = ∫⁻ x, ‖Real.sqrt (∑ i ∈ s, ‖g i x‖ ^ 2)‖ₑ ∂μ := lintegral_congr fun x ↦ by
          rw [lintegral_fintype]; simp only [f, Measure.count_singleton, mul_one]
          have hinner : ∑ j : Fin n, ‖g (e.symm j).1 x‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (∑ i ∈ s, ‖g i x‖ ^ 2) := by
            simp_rw [fun j ↦ show ‖g (e.symm j).1 x‖ₑ ^ (2 : ℝ) =
                ENNReal.ofReal (‖g (e.symm j).1 x‖ ^ 2) by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                Real.rpow_two], ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
            congr 1; rw [Equiv.sum_comp e.symm (fun i : ↥s ↦ ‖g i.1 x‖ ^ 2)]
            exact Finset.sum_coe_sort s (fun i ↦ ‖g i x‖ ^ 2)
          rw [hinner, ENNReal.ofReal_rpow_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
            ← Real.sqrt_eq_rpow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal (∫ x, ‖Real.sqrt (∑ i ∈ s, ‖g i x‖ ^ 2)‖ ∂μ) :=
          (ofReal_integral_norm_eq_lintegral_eNorm hsqrt_int).symm
      _ = _ := congrArg ENNReal.ofReal (integral_congr_ae (Eventually.of_forall fun _ ↦
          Real.norm_of_nonneg (Real.sqrt_nonneg _)))
  rw [hL, hR, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (by norm_num), Real.rpow_two] at hsq_enn
  exact (Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_integral_norm _) 2).trans
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq_enn)

/-- **Generalized Minkowski integral inequality on `(0, t)` (finite sum)**. -/
theorem sum_norm_setIntegral_Ioo_sq_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {t : ℝ} (_ht : 0 ≤ t) (g : ι → ℝ → E)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Ioo 0 t)) :
    ∑ i ∈ s, ‖∫ η in Ioo 0 t, g i η‖ ^ 2 ≤
      (∫ η in Ioo 0 t, Real.sqrt (∑ i ∈ s, ‖g i η‖ ^ 2)) ^ 2 :=
  sum_norm_integral_sq_le (μ := volume.restrict (Ioo 0 t)) s g hg

/-- **Generalized Minkowski integral inequality on `(0, t)` (countable `tsum` over `ℕ`)**. -/
theorem tsum_norm_setIntegral_Ioo_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (g : ℕ → ℝ → E) (hg : ∀ k : ℕ, IntegrableOn (g k) (Ioo 0 t))
    (hsum : ∀ᵐ η ∂volume.restrict (Ioo 0 t), Summable fun k : ℕ ↦ ‖g k η‖ ^ 2)
    (hint : IntegrableOn (fun η ↦ Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2)) (Ioo 0 t)) :
    Summable (fun k : ℕ ↦ ‖∫ η in Ioo 0 t, g k η‖ ^ 2) ∧
      ∑' k : ℕ, ‖∫ η in Ioo 0 t, g k η‖ ^ 2 ≤
        (∫ η in Ioo 0 t, Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2)) ^ 2 := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖∫ η in Ioo 0 t, g k η‖ ^ 2 ≤
      (∫ η in Ioo 0 t, Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2)) ^ 2 := fun N ↦
    (sum_norm_setIntegral_Ioo_sq_le (Finset.range N) ht g fun k _ ↦ hg k).trans
      (pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.sqrt_nonneg _)
        (integral_mono_ae (integrable_sqrt_sum_norm_sq (Finset.range N) g fun k _ ↦ hg k)
          hint (hsum.mono fun _ hη ↦ Real.sqrt_le_sqrt
            (hη.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _))) 2)
  have hsumm := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩

/-- **Generalized Minkowski integral inequality on `(0, t)` with `L¹` majorant**. -/
theorem tsum_norm_setIntegral_Ioo_sq_le_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℝ} (ht : 0 ≤ t) (g : ℕ → ℝ → E) {B : ℝ → ℝ}
    (hg : ∀ k : ℕ, IntegrableOn (g k) (Ioo 0 t))
    (hsum : ∀ᵐ η ∂volume.restrict (Ioo 0 t), Summable fun k : ℕ ↦ ‖g k η‖ ^ 2)
    (hB_int : IntegrableOn B (Ioo 0 t))
    (hB : ∀ᵐ η ∂volume.restrict (Ioo 0 t), Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2) ≤ B η) :
    Summable (fun k : ℕ ↦ ‖∫ η in Ioo 0 t, g k η‖ ^ 2) ∧
      ∑' k : ℕ, ‖∫ η in Ioo 0 t, g k η‖ ^ 2 ≤ (∫ η in Ioo 0 t, B η) ^ 2 := by
  have hint_sqrt : IntegrableOn (fun η ↦ Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2)) (Ioo 0 t) :=
    hB_int.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_tendsto_ae atTop (f := fun N η ↦ ∑ k ∈ Finset.range N, ‖g k η‖ ^ 2)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
          (continuous_pow 2).comp_aestronglyMeasurable (hg k).aestronglyMeasurable.norm)
        (hsum.mono fun _ hη ↦ hη.hasSum.tendsto_sum_nat)))
      (hB.mono fun _ hη ↦ by rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)])
  obtain ⟨hsumm, hle⟩ := tsum_norm_setIntegral_Ioo_sq_le ht g hg hsum hint_sqrt
  exact ⟨hsumm, hle.trans (pow_le_pow_left₀
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.sqrt_nonneg _)
    (integral_mono_ae hint_sqrt hB_int hB) 2)⟩

end Minkowski

/-! ### 3. Hilbert-Space AC Differentiation, FTC, and Caputo Projection -/

section HilbertAC

private lemma complex_ae_differentiableAt_and_ftc_of_ac {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : AbsolutelyContinuousOnInterval c a b) :
    (∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ c t) ∧
      IntervalIntegrable (deriv c) volume a b ∧
      (∀ t ∈ Icc a b, ∫ s in a..t, deriv c s = c t - c a) := by
  have hre : AbsolutelyContinuousOnInterval (fun t ↦ (c t).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have him : AbsolutelyContinuousOnInterval (fun t ↦ (c t).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have hsum_fn : (fun s ↦ ((c s).re : ℂ) + ((c s).im : ℂ) * Complex.I) = c := by
    ext s; exact Complex.re_add_im (c s)
  have hderiv_eq : ∀ᵐ t, t ∈ uIcc a b → deriv c t =
      ((deriv (fun s ↦ (c s).re) t : ℝ) : ℂ) +
        ((deriv (fun s ↦ (c s).im) t : ℝ) : ℂ) * Complex.I := by
    filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with t htr hti ht
    have h1 : HasDerivAt (fun s ↦ ((c s).re : ℂ)) ((deriv (fun s ↦ (c s).re) t : ℝ) : ℂ) t := by
      convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (htr ht).hasDerivAt); all_goals simp
    have h2 : HasDerivAt (fun s ↦ ((c s).im : ℂ) * Complex.I)
        (((deriv (fun s ↦ (c s).im) t : ℝ) : ℂ) * Complex.I) t := by
      convert ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hti ht).hasDerivAt).mul_const Complex.I); all_goals simp
    have htot := h1.add h2
    change HasDerivAt (fun s ↦ ((c s).re : ℂ) + ((c s).im : ℂ) * Complex.I) _ t at htot
    rw [hsum_fn] at htot; exact htot.deriv
  have hint_re : IntervalIntegrable (fun t ↦ ((deriv (fun s ↦ (c s).re) t : ℝ) : ℂ)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.1,
      Complex.ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.2⟩
  have hint_im :
      IntervalIntegrable (fun t ↦ ((deriv (fun s ↦ (c s).im) t : ℝ) : ℂ) * Complex.I) volume a b :=
    ⟨(Complex.ofRealCLM.integrable_comp him.intervalIntegrable_deriv.1).mul_const Complex.I,
      (Complex.ofRealCLM.integrable_comp him.intervalIntegrable_deriv.2).mul_const Complex.I⟩
  refine ⟨by filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with t htr hti ht
             rw [← hsum_fn]; exact (Complex.ofRealCLM.differentiableAt.comp t (htr ht)).add
               ((Complex.ofRealCLM.differentiableAt.comp t (hti ht)).mul_const Complex.I),
    (hint_re.add hint_im).congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hderiv_eq.mono fun t ht hm ↦ (ht (uIoc_subset_uIcc hm)).symm), fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hre_c : ∫ x in a..t, ((deriv (fun s ↦ (c s).re) x : ℝ) : ℂ) =
      ((∫ x in a..t, deriv (fun s ↦ (c s).re) x : ℝ) : ℂ) := by
    convert Complex.ofRealCLM.intervalIntegral_comp_comm
      (hre.intervalIntegrable_deriv.mono_set hsub); all_goals simp
  have him_c : ∫ x in a..t, ((deriv (fun s ↦ (c s).im) x : ℝ) : ℂ) =
      ((∫ x in a..t, deriv (fun s ↦ (c s).im) x : ℝ) : ℂ) := by
    convert Complex.ofRealCLM.intervalIntegral_comp_comm
      (him.intervalIntegrable_deriv.mono_set hsub); all_goals simp
  rw [intervalIntegral.integral_congr_ae
      (hderiv_eq.mono fun _ hs hm ↦ hs (hsub (uIoc_subset_uIcc hm))),
    intervalIntegral.integral_add (hint_re.mono_set hsub) (hint_im.mono_set hsub),
    intervalIntegral.integral_mul_const, hre_c, him_c,
    (hre.mono hsub).integral_deriv_eq_sub, (him.mono hsub).integral_deriv_eq_sub]
  apply Complex.ext <;> simp

private lemma tendsto_finset_sum_nhds {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {s : Finset ι} {f : ι → α → β} {g : ι → β}
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma exists_intervalIntegrable_deriv_series {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : ℝ} (hT : 0 ≤ T) (v : HilbertBasis ι ℂ H) {c : ι → ℝ → ℂ} {B : ℝ → ℝ}
    (hc_ii : ∀ k : ι, IntervalIntegrable (deriv (c k)) volume 0 T)
    (hc_sum : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Summable fun k : ι ↦ ‖deriv (c k) s‖ ^ 2)
    (hB_int : IntegrableOn B (Ioo 0 T))
    (hB : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Real.sqrt (∑' k : ι, ‖deriv (c k) s‖ ^ 2) ≤ B s) :
    ∃ w : ℝ → H, IntervalIntegrable w volume 0 T ∧ ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      HasSum (fun k : ι ↦ deriv (c k) s • v k) (w s) ∧
        (∀ k : ι, ⟪v k, w s⟫_ℂ = deriv (c k) s) ∧ ‖w s‖ ≤ B s := by
  classical
  let w : ℝ → H := fun s ↦
    if h : Memℓp (fun k : ι ↦ deriv (c k) s) 2 then v.repr.symm ⟨fun k ↦ deriv (c k) s, h⟩ else 0
  have hw_props : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      HasSum (fun k : ι ↦ deriv (c k) s • v k) (w s) ∧
        (∀ k : ι, ⟪v k, w s⟫_ℂ = deriv (c k) s) ∧ ‖w s‖ ≤ B s := by
    filter_upwards [hc_sum, hB] with s hsum hBs
    have hmem : Memℓp (fun k : ι ↦ deriv (c k) s) 2 :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 (by simpa using hsum)
    have hw_eq : w s = v.repr.symm ⟨fun k ↦ deriv (c k) s, hmem⟩ := by simp [w, hmem]
    have hin : ∀ k : ι, ⟪v k, w s⟫_ℂ = deriv (c k) s := fun k ↦ by
      rw [hw_eq, ← v.repr_apply_apply, v.repr.apply_symm_apply]
    have hsq : ‖w s‖ ^ 2 = ∑' k : ι, ‖deriv (c k) s‖ ^ 2 := by
      rw [← v.tsum_norm_sq_inner (w s)]; exact tsum_congr fun k ↦ by rw [hin k]
    exact ⟨by rw [hw_eq]; exact v.hasSum_repr_symm ⟨fun k ↦ deriv (c k) s, hmem⟩,
      hin, by rwa [← Real.sqrt_sq (norm_nonneg _), hsq]⟩
  exact ⟨w, (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2
    (hB_int.mono' (aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun F s ↦ ∑ k ∈ F, deriv (c k) s • v k)
      (fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun k _ ↦
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1
          (hc_ii k)).aestronglyMeasurable).smul_const (v k))
      (hw_props.mono fun _ ⟨hhas, _⟩ ↦ hhas)) (hw_props.mono fun _ ⟨_, _, h⟩ ↦ h)), hw_props⟩

private lemma inner_intervalIntegral_eq_sub_of_deriv {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) (v : HilbertBasis ι ℂ H) {c : ι → ℝ → ℂ} {w : ℝ → H}
    (hw_ii : IntervalIntegrable w volume 0 T)
    (hw_in : ∀ k : ι, ∀ᵐ s ∂volume.restrict (Ioo 0 T), ⟪v k, w s⟫_ℂ = deriv (c k) s)
    (hc_ftc : ∀ k : ι, ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, deriv (c k) s = c k t - c k 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : ι) :
    ⟪v k, ∫ s in (0 : ℝ)..t, w s⟫_ℂ = c k t - c k 0 := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hsub_uIoc : Ι 0 t ⊆ Ι 0 T := by
    rw [uIoc_of_le ht.1, uIoc_of_le hT]; exact Ioc_subset_Ioc_right ht.2
  have hae_uIoc := hw_in k
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le hT,
    ae_restrict_iff' measurableSet_uIoc] at hae_uIoc
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  change L (∫ s in (0 : ℝ)..t, w s) = _
  rw [← L.intervalIntegral_comp_comm (hw_ii.mono_set hsub)]
  change (∫ s in (0 : ℝ)..t, ⟪v k, w s⟫_ℂ) = _
  rw [intervalIntegral.integral_congr_ae (hae_uIoc.mono fun _ hs hm ↦ hs (hsub_uIoc hm)),
    hc_ftc k t ht]

/-- **Hilbert-space AC differentiation and Fundamental Theorem of Calculus**:
for `u : ℝ → H` with `hu : AbsolutelyContinuousOnInterval u 0 T` (`0 ≤ T`) and a countable Hilbert
basis `v`, `u` is a.e. differentiable on `(0, T)`, `deriv u` is interval integrable on `[0, T]`,
and `∫ s in 0..t, deriv u s = u t - u 0` for all `t ∈ [0, T]`. -/
theorem hilbert_ae_differentiableAt_of_ac {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hu : AbsolutelyContinuousOnInterval u 0 T)
    (v : HilbertBasis ι ℂ H) :
    (∀ᵐ t, t ∈ Ioo 0 T → DifferentiableAt ℝ u t) ∧
      IntervalIntegrable (deriv u) volume 0 T ∧
      (∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, deriv u s = u t - u 0) := by
  classical
  rcases eq_or_lt_of_le hT with rfl | _
  · refine ⟨Eventually.of_forall fun _ ht ↦ False.elim (lt_asymm ht.1 ht.2),
      IntervalIntegrable.refl, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
  · let c : ι → ℝ → ℂ := fun k t ↦ ⟪v k, u t⟫_ℂ
    have hc_prop : ∀ k : ι, (∀ᵐ t, t ∈ uIcc 0 T → DifferentiableAt ℝ (c k) t) ∧
        IntervalIntegrable (deriv (c k)) volume 0 T ∧
        (∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, deriv (c k) s = c k t - c k 0) := fun k ↦
      complex_ae_differentiableAt_and_ftc_of_ac hT
        (((innerSL ℂ (v k)).restrictScalars ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval hu)
    have hsub_Ioo : Ioo 0 T ⊆ Ι 0 T := by rw [uIoc_of_le hT]; exact Ioo_subset_Ioc_self
    have hm_int : IntegrableOn (fun t ↦ (TauCeti.metricDerivative u t).toReal) (Ioo 0 T) :=
      ⟨(hu.aemeasurable_metricDerivative.mono_set hsub_Ioo).ennreal_toReal.aestronglyMeasurable,
        lt_of_le_of_lt ((lintegral_mono fun _ ↦ by
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le).trans
          (lintegral_mono_set hsub_Ioo)) hu.lintegral_metricDerivative_lt_top⟩
    have hae_bound : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Summable (fun k : ι ↦ ‖deriv (c k) t‖ ^ 2) ∧
          Real.sqrt (∑' k : ι, ‖deriv (c k) t‖ ^ 2) ≤ (TauCeti.metricDerivative u t).toReal := by
      have hm_lt : ∀ᵐ t, t ∈ Ioo 0 T → TauCeti.metricDerivative u t < ∞ := by
        have ht :=
          ae_lt_top' hu.aemeasurable_metricDerivative hu.lintegral_metricDerivative_lt_top.ne
        rw [ae_restrict_iff' measurableSet_uIoc] at ht; exact ht.mono fun _ h hm ↦ h (hsub_Ioo hm)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(ae_all_iff.2 fun k ↦ (hc_prop k).1).mono fun t ht hm k ↦ ht k hm,
        hu.ae_tendsto_metricDerivative, hm_lt] with t ht_diff ht_met ht_lt ht_mem
      have ht_uIcc : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht_mem
      have hfin : ∀ F : Finset ι,
          ∑ k ∈ F, ‖deriv (c k) t‖ ^ 2 ≤ (TauCeti.metricDerivative u t).toReal ^ 2 := fun F ↦ by
        refine le_of_tendsto_of_tendsto' (tendsto_finset_sum_nhds fun k _ ↦
            (((ht_diff ht_uIcc k).hasDerivAt.tendsto_slope).norm).pow 2)
          ((((ENNReal.continuousAt_toReal (ht_lt ht_mem).ne).tendsto.comp
            (ht_met ht_uIcc)).pow 2).congr' (eventually_nhdsWithin_of_forall fun s _ ↦ by
              change (edist (u s) (u t) / edist s t).toReal ^ 2 = ‖slope u t s‖ ^ 2
              rw [ENNReal.toReal_div, edist_dist, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
                ENNReal.toReal_ofReal dist_nonneg, slope_def_module, norm_smul, norm_inv,
                Real.norm_eq_abs, dist_eq_norm, Real.dist_eq, div_eq_inv_mul])) fun s ↦ ?_
        have hsl : ∀ k : ι, slope (c k) t s = ⟪v k, slope u t s⟫_ℂ := fun k ↦ by
          rw [slope_def_module, slope_def_module, Complex.real_smul,
            ← Complex.coe_smul (s - t)⁻¹ (u s - u t), inner_smul_right, inner_sub_right]
        simp_rw [hsl]
        exact ((v.summable_norm_sq_inner (slope u t s)).sum_le_tsum F
          fun _ _ ↦ sq_nonneg _).trans_eq (v.tsum_norm_sq_inner (slope u t s))
      exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin, Real.sqrt_le_iff.mpr
        ⟨ENNReal.toReal_nonneg, Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩⟩
    obtain ⟨w, hw_ii, hw_props⟩ := exists_intervalIntegrable_deriv_series hT v
      (fun k ↦ (hc_prop k).2.1) (hae_bound.mono fun _ h ↦ h.1) hm_int
      (hae_bound.mono fun _ h ↦ h.2)
    have hu_int : ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, w s = u t - u 0 := fun t ht ↦ by
      apply v.repr.injective; ext k; rw [v.repr_apply_apply, v.repr_apply_apply, inner_sub_right]
      exact inner_intervalIntegral_eq_sub_of_deriv hT v hw_ii
        (fun j ↦ hw_props.mono fun _ ⟨_, hin, _⟩ ↦ hin j) (fun j ↦ (hc_prop j).2.2) ht k
    have hae_hasDeriv : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt u (w t) t := by
      filter_upwards [hw_ii.ae_hasDerivAt_integral] with t ht ht_mem
      refine ((ht (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht_mem) 0
        (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)).const_add (u 0)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht_mem.1 ht_mem.2] with s hs; rw [hu_int s hs, add_sub_cancel]
    have hderiv_u_eq : ∀ᵐ t ∂volume.restrict (Ι 0 T), deriv u t = w t := by
      rw [uIoc_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ae_restrict_iff' measurableSet_Ioo]
      exact hae_hasDeriv.mono fun t ht hmem ↦ (ht hmem).deriv
    refine ⟨hae_hasDeriv.mono fun _ ht hmem ↦ (ht hmem).differentiableAt,
      hw_ii.congr_ae (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        rw [ae_restrict_iff' measurableSet_uIoc] at hderiv_u_eq
        exact hderiv_u_eq.mono fun t ht hm ↦ (ht hm).symm), fun t ht ↦ ?_⟩
    rw [← hu_int t ht]; refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_uIoc] at hderiv_u_eq
    have hsub_uIoc : Ι 0 t ⊆ Ι 0 T := by
      rw [uIoc_of_le ht.1, uIoc_of_le hT]; exact Ioc_subset_Ioc_right ht.2
    exact hderiv_u_eq.mono fun s hs hm ↦ hs (hsub_uIoc hm)

/-- Eigenbasis projection of `riemannLiouvilleIntegral`. -/
theorem inner_eigenbasis_riemannLiouvilleIntegral {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : HilbertBasis ι ℂ H) {α a t : ℝ} {f : ℝ → H}
    (hf : RiemannLiouvilleIntegrable α a f t) (k : ι) :
    ⟪v k, riemannLiouvilleIntegral α a f t⟫_ℂ =
      riemannLiouvilleIntegral α a (fun s ↦ ⟪v k, f s⟫_ℂ) t := by
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  change L (∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • f s) = _
  rw [← L.integral_comp_comm hf]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [L.map_smul]; rfl

/-- Eigenbasis projection of `riemannLiouvilleDeriv` when `riemannLiouvilleIntegral (1 - α) a f`
exists near `t` and is differentiable at `t`. -/
theorem inner_eigenbasis_riemannLiouvilleDeriv {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : HilbertBasis ι ℂ H) {α a t : ℝ} {f : ℝ → H}
    (hf : ∀ᶠ s in 𝓝 t, RiemannLiouvilleIntegrable (1 - α) a f s)
    (hdiff : DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - α) a f) t) (k : ι) :
    ⟪v k, riemannLiouvilleDeriv α a f t⟫_ℂ =
      riemannLiouvilleDeriv α a (fun s ↦ ⟪v k, f s⟫_ℂ) t := by
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  have h1 : HasDerivAt (fun s ↦ L (riemannLiouvilleIntegral (1 - α) a f s))
      (L (riemannLiouvilleDeriv α a f t)) t := by
    simpa only [Function.comp_def, riemannLiouvilleDeriv_def] using
      L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  rw [riemannLiouvilleDeriv_def]
  exact (h1.congr_of_eventuallyEq (hf.mono fun s hs ↦
    (inner_eigenbasis_riemannLiouvilleIntegral v hs k).symm)).deriv.symm

/-- For `u ∈ AC([0, T]; H)` (with countable Hilbert basis `v`) and `ρ < 1`,
`RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t` holds for almost every `t ∈ Ioo 0 T`. -/
theorem ae_riemannLiouvilleIntegrable_deriv_of_ac {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hu : AbsolutelyContinuousOnInterval u 0 T)
    (v : HilbertBasis ι ℂ H) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t := by
  have hσ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hG : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos hσ
  have hdu_int : IntegrableOn (deriv u) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1
      (hilbert_ae_differentiableAt_of_ac hT hu v).2.1
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ S.indicator (fun p ↦
    ENNReal.ofReal ((p.1 - p.2) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) * ‖deriv u p.2‖ₑ) (t, s)
  have hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ) :=
    ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).ennreal_ofReal.aemeasurable.mul
      (hdu_int.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).indicator hS
  have hbound : ∫⁻ s, ∫⁻ t, K t s ∂μ ∂μ < ∞ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal (T ^ (1 - ρ) / Real.Gamma (2 - ρ)) *
        ∫⁻ s, ‖deriv u s‖ₑ ∂μ) ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdu_int.2)
    rw [← lintegral_const_mul'' _ hdu_int.aestronglyMeasurable.eNorm]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hcongr : (fun t ↦ K t s) =ᵐ[μ] fun t ↦
        ‖deriv u s‖ₑ * (Ioo s T).indicator
          (fun t ↦ ENNReal.ofReal ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ))) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · simp [K, S, hst, indicator_of_mem (show t ∈ Ioo s T from ⟨hst, ht.2⟩), mul_comm]
      · simp [K, S, hst, show t ∉ Ioo s T from fun h ↦ hst h.1]
    have h_ind_meas : AEMeasurable ((Ioo s T).indicator fun t ↦
        ENNReal.ofReal ((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ))) μ :=
      (Measurable.indicator
        (((measurable_id.sub measurable_const).pow_const _).div_const _).ennreal_ofReal
        measurableSet_Ioo).aemeasurable
    rw [lintegral_congr_ae hcongr, lintegral_const_mul'' _ h_ind_meas,
      lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ ((1 - ρ) - 1)) volume s T := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := T - s) (by linarith)).comp_sub_right s
    have hcomp : ∫ t in Ioo s T, (t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ) =
        (T - s) ^ (1 - ρ) / Real.Gamma (2 - ρ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
          (fun r : ℝ ↦ r ^ ((1 - ρ) - 1)) s, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero,
        show (2 : ℝ) - ρ = (1 - ρ) + 1 by ring, Real.Gamma_add_one hσ.ne']
      field_simp [hσ.ne', hG.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).1 h1).div_const _)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ ht
            exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hG.le), hcomp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG2 : 0 < Real.Gamma (2 - ρ) := Real.Gamma_pos_of_pos (by linarith)
    gcongr; all_goals linarith [hs.1, hs.2]
  have hleft_lt : ∫⁻ t, ∫⁻ s, K t s ∂μ ∂μ < ∞ := by rwa [lintegral_lintegral_swap hK_meas]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_lt_top' hK_meas.lintegral_prod_right' hleft_lt.ne] with t ht ht_fin
  rw [riemannLiouvilleIntegrable_iff]
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  refine ⟨((((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).div_const _).aestronglyMeasurable
      measurableSet_Ioo).smul (hdu_int.mono_set hsub).aestronglyMeasurable), ?_⟩
  rw [HasFiniteIntegral, ← Measure.restrict_restrict_of_subset hsub,
    ← lintegral_indicator measurableSet_Ioo]
  refine (lintegral_congr_ae ?_).trans_lt ht_fin
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hst : s < t
  · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, hst⟩), eNorm_smul,
      Real.eNorm_eq_ofReal (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hst).le _) hG.le)]
    simp [K, S, hst]
  · simp [K, S, hst, show s ∉ Ioo 0 t from fun h ↦ hst h.2]

/-- **Eigenbasis Caputo projection for AC curves**: if `u ∈ AC([0, T]; H)`, `t ∈ [0, T]`, and
`RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t`, then
`⟪v k, caputoDeriv ρ 0 u t⟫_ℂ = caputoDeriv ρ 0 (fun s ↦ ⟪v k, u s⟫_ℂ) t`. -/
theorem inner_eigenbasis_caputoDeriv_of_ac {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hu : AbsolutelyContinuousOnInterval u 0 T)
    (v : HilbertBasis ι ℂ H) {ρ t : ℝ} (_hρ : ρ ∈ Ioo 0 1) (ht : t ∈ Icc 0 T)
    (hRL : RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t) (k : ι) :
    ⟪v k, caputoDeriv ρ 0 u t⟫_ℂ = caputoDeriv ρ 0 (fun s ↦ ⟪v k, u s⟫_ℂ) t := by
  rw [caputoDeriv_def, caputoDeriv_def, inner_eigenbasis_riemannLiouvilleIntegral v hRL k,
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(hilbert_ae_differentiableAt_of_ac hT hu v).1] with s hs hs_mem
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  have hcomp : (fun r ↦ ⟪v k, u r⟫_ℂ) = L ∘ u := rfl
  rw [hcomp, (L.hasFDerivAt.comp_hasDerivAt s
    (hs ⟨hs_mem.1, hs_mem.2.trans_le ht.2⟩).hasDerivAt).deriv]; rfl

/-- Almost-everywhere Caputo projection for `u ∈ AC([0, T]; H)` without `hRL` at `t`. -/
theorem ae_inner_eigenbasis_caputoDeriv_of_ac {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hu : AbsolutelyContinuousOnInterval u 0 T)
    (v : HilbertBasis ι ℂ H) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) (k : ι) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⟪v k, caputoDeriv ρ 0 u t⟫_ℂ = caputoDeriv ρ 0 (fun s ↦ ⟪v k, u s⟫_ℂ) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_riemannLiouvilleIntegrable_deriv_of_ac hT hu v hρ.2] with t ht hRL
  exact inner_eigenbasis_caputoDeriv_of_ac hT hu v hρ (Ioo_subset_Icc_self ht) hRL k

end HilbertAC

end MeasureTheory

/-! ### 4. Hilbert-Basis Series Convergence and Termwise Operator/Calculus Lemmas -/

namespace HilbertBasis

section SeriesContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Uniform convergence of finite partial sums on `S ⊆ ℝ` with `ContinuousOn` coefficients implies
`ContinuousOn` of `t ↦ ∑' k, c k t • v k`. -/
theorem continuousOn_tsum_of_tendstoUniformlyOn (v : HilbertBasis ℕ ℂ H) {c : ℕ → ℝ → ℂ}
    {S : Set ℝ} (hc_cont : ∀ k : ℕ, ContinuousOn (c k) S)
    (hunif : TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, c k t • v k)
      (fun t ↦ ∑' k : ℕ, c k t • v k) atTop S) :
    ContinuousOn (fun t ↦ ∑' k : ℕ, c k t • v k) S := by
  refine hunif.continuousOn ((Eventually.of_forall fun N ↦ ?_).frequently)
  induction N with
  | zero => simp [continuousOn_const]
  | succ N ih =>
    refine ContinuousOn.congr (ih.add ((hc_cont N).smul (continuousOn_const (c := v N))))
      fun t _ ↦ by simp [Finset.sum_range_succ]

/-- Uniform squared-tail convergence on `S ⊆ ℝ` implies `ContinuousOn (t ↦ ∑' k, c k t • v k)`. -/
theorem continuousOn_tsum_of_tail_lt (v : HilbertBasis ℕ ℂ H) {c : ℕ → ℝ → ℂ} {S : Set ℝ}
    (hc_cont : ∀ k : ℕ, ContinuousOn (c k) S)
    (hc_sum : ∀ t ∈ S, Summable fun k : ℕ ↦ ‖c k t‖ ^ 2)
    (hc_tail : ∀ ε > 0, ∃ N : ℕ, ∀ t ∈ S, ∑' k : ℕ, ‖c (k + N) t‖ ^ 2 < ε) :
    ContinuousOn (fun t ↦ ∑' k : ℕ, c k t • v k) S := by
  refine continuousOn_tsum_of_tendstoUniformlyOn v hc_cont
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := hc_tail (ε ^ 2) (sq_pos_of_pos hε)
  refine eventually_atTop.2 ⟨N, fun n hn t ht ↦ ?_⟩
  obtain ⟨u, hhas, hinner, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v (hc_sum t ht)
  have hdist : dist (∑' k : ℕ, c k t • v k) (∑ k ∈ Finset.range n, c k t • v k) ^ 2 =
      ∑' k : ℕ, ‖c (k + n) t‖ ^ 2 := by
    rw [hhas.tsum_eq, dist_eq_norm, ← v.tsum_norm_sq_inner]
    simp_rw [inner_sub_right, hinner, inner_sum_range_hilbertBasis,
      show ∀ k : ℕ, ‖c k t - (if k < n then c k t else 0)‖ ^ 2 =
        if k < n then 0 else ‖c k t‖ ^ 2 from fun k ↦ by split_ifs <;> simp]
    have hs : Summable fun k : ℕ ↦ if k < n then (0 : ℝ) else ‖c k t‖ ^ 2 :=
      (hc_sum t ht).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> simp)
    rw [← hs.sum_add_tsum_nat_add n,
      Finset.sum_eq_zero (fun k hk ↦ by simp [Finset.mem_range.1 hk]), zero_add]
    exact tsum_congr fun k ↦ by simp [show ¬k + n < n by omega]
  have hmono : ∑' k : ℕ, ‖c (k + n) t‖ ^ 2 ≤ ∑' k : ℕ, ‖c (k + N) t‖ ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsp := ((summable_nat_add_iff N).2 (hc_sum t ht)).sum_add_tsum_nat_add m
    have hnn : 0 ≤ ∑ k ∈ Finset.range m, ‖c (k + N) t‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcg : ∑' k : ℕ, ‖c (k + (m + N)) t‖ ^ 2 = ∑' k : ℕ, ‖c (k + m + N) t‖ ^ 2 :=
      tsum_congr fun k ↦ by ring_nf
    linarith
  exact (sq_lt_sq₀ dist_nonneg hε.le).1 (hdist.trans_lt (hmono.trans_lt (hN t ht)))

/-- Uniform Cauchy tail bound over `Finset.Ico m n` on `S ⊆ ℝ` implies `ContinuousOn`. -/
theorem continuousOn_tsum_of_Ico_lt (v : HilbertBasis ℕ ℂ H) {c : ℕ → ℝ → ℂ} {S : Set ℝ}
    (hc_cont : ∀ k : ℕ, ContinuousOn (c k) S)
    (hc_Ico : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → ∀ t ∈ S,
      ∑ k ∈ Finset.Ico m n, ‖c k t‖ ^ 2 < ε) :
    ContinuousOn (fun t ↦ ∑' k : ℕ, c k t • v k) S := by
  have hc_sum : ∀ t ∈ S, Summable fun k : ℕ ↦ ‖c k t‖ ^ 2 := fun t ht ↦ by
    obtain ⟨N, hN⟩ := hc_Ico 1 one_pos
    refine summable_of_sum_range_le (c := (∑ k ∈ Finset.range N, ‖c k t‖ ^ 2) + 1)
      (fun _ ↦ sq_nonneg _) fun M ↦ ?_
    rcases le_or_gt M N with hMN | hNM
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
        (fun _ _ _ ↦ sq_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
    · rw [← Finset.sum_range_add_sum_Ico _ hNM.le]
      exact add_le_add_right (hN N M le_rfl hNM.le t ht).le _
  refine continuousOn_tsum_of_tail_lt v hc_cont hc_sum fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hc_Ico (ε / 2) (half_pos hε)
  refine ⟨N, fun t ht ↦ lt_of_le_of_lt (((summable_nat_add_iff N).2
    (hc_sum t ht)).tsum_le_of_sum_range_le fun M ↦ ?_) (half_lt_self hε)⟩
  have hsh : ∑ k ∈ Finset.range M, ‖c (k + N) t‖ ^ 2 = ∑ k ∈ Finset.Ico N (N + M), ‖c k t‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm N k]
  rw [hsh]; exact (hN N (N + M) le_rfl (Nat.le_add_right N M) t ht).le

/-- Weierstrass M-test in `ℓ²` for `ContinuousOn` of `t ↦ ∑' k, c k t • v k`. -/
theorem continuousOn_tsum_of_norm_sq_le (v : HilbertBasis ℕ ℂ H) {c : ℕ → ℝ → ℂ} {S : Set ℝ}
    {M : ℕ → ℝ} (hc_cont : ∀ k : ℕ, ContinuousOn (c k) S) (hM : Summable M)
    (hle : ∀ k : ℕ, ∀ t ∈ S, ‖c k t‖ ^ 2 ≤ M k) :
    ContinuousOn (fun t ↦ ∑' k : ℕ, c k t • v k) S := by
  refine continuousOn_tsum_of_Ico_lt v hc_cont fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hM.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨N, fun m n hm hmn t ht ↦ ?_⟩
  calc ∑ k ∈ Finset.Ico m n, ‖c k t‖ ^ 2 ≤ ∑ k ∈ Finset.Ico m n, M k :=
        Finset.sum_le_sum fun k _ ↦ hle k t ht
    _ = ∑ k ∈ Finset.range n, M k - ∑ k ∈ Finset.range m, M k := by
        rw [← Finset.sum_range_add_sum_Ico M hmn, add_sub_cancel_left]
    _ ≤ dist (∑ k ∈ Finset.range n, M k) (∑ k ∈ Finset.range m, M k) := by
        rw [Real.dist_eq]; exact le_abs_self _
    _ < ε := hN n (hm.trans hmn) m hm

end SeriesContinuity

end HilbertBasis

namespace LinearPMap

section SeriesOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Domain membership and termwise action of `A` from `HasSum (fun k ↦ a k • v k) x`. -/
theorem mem_domain_and_apply_of_hasSum_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {x : H} {a : ι → ℂ} (hhas : HasSum (fun k : ι ↦ a k • v k) x)
    (hdom : Summable fun k : ι ↦ (lam k) ^ 2 * ‖a k‖ ^ 2) :
    ∃ hx : x ∈ A.domain, HasSum (fun k : ι ↦ ((lam k : ℂ) * a k) • v k) (A ⟨x, hx⟩) ∧
      A ⟨x, hx⟩ = ∑' k : ι, ((lam k : ℂ) * a k) • v k := by
  have hinner := inner_eq_of_hasSum_hilbertBasis v hhas
  have hx : x ∈ A.domain := by
    rw [mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv]
    simpa only [hinner] using hdom
  have hhas_A : HasSum (fun k : ι ↦ ((lam k : ℂ) * a k) • v k) (A ⟨x, hx⟩) :=
    (v.hasSum_repr (A ⟨x, hx⟩)).congr_fun fun k ↦ by
      rw [v.repr_apply_apply, inner_eigenbasis_apply_of_hilbertBasis hA v hv ⟨x, hx⟩ k, hinner k]
  exact ⟨hx, hhas_A, hhas_A.tsum_eq.symm⟩

/-- Domain membership for a `tsum` Hilbert-basis series `u t = ∑' k, c k t • v k`. -/
theorem mem_domain_of_tsum_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {u : ℝ → H} {c : ι → ℝ → ℂ} {t : ℝ} (hu : u t = ∑' k : ι, c k t • v k)
    (hc_l2 : Summable fun k : ι ↦ ‖c k t‖ ^ 2)
    (hc_dom : Summable fun k : ι ↦ (lam k) ^ 2 * ‖c k t‖ ^ 2) : u t ∈ A.domain := by
  obtain ⟨_, hhas, _, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hc_l2
  rw [hu, hhas.tsum_eq]; exact (mem_domain_and_apply_of_hasSum_hilbertBasis hA v hv hhas hc_dom).1

/-- Termwise action of `A` on a `tsum` Hilbert-basis series `u t = ∑' k, c k t • v k`. -/
theorem apply_tsum_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {u : ℝ → H} {c : ι → ℝ → ℂ} {t : ℝ} (hu : u t = ∑' k : ι, c k t • v k)
    (hc_l2 : Summable fun k : ι ↦ ‖c k t‖ ^ 2)
    (hc_dom : Summable fun k : ι ↦ (lam k) ^ 2 * ‖c k t‖ ^ 2)
    (hx : u t ∈ A.domain := mem_domain_of_tsum_hilbertBasis hA v hv hu hc_l2 hc_dom) :
    A ⟨u t, hx⟩ = ∑' k : ι, ((lam k : ℂ) * c k t) • v k := by
  obtain ⟨_, hhas, _, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hc_l2
  exact (mem_domain_and_apply_of_hasSum_hilbertBasis hA v hv
    (by rwa [hu, hhas.tsum_eq]) hc_dom).2.2

private lemma summable_l2_of_hasLowerBound {ι : Type*} {lam : ι → ℝ} {a : ι → ℂ}
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hlam : ∀ k : ι, c₀ ≤ lam k)
    (hdom : Summable fun k : ι ↦ (lam k) ^ 2 * ‖a k‖ ^ 2) : Summable fun k : ι ↦ ‖a k‖ ^ 2 := by
  refine (hdom.mul_left (c₀⁻¹ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hsq : c₀ ^ 2 ≤ (lam k) ^ 2 := pow_le_pow_left₀ hc₀.le (hlam k) 2
  calc ‖a k‖ ^ 2 = c₀⁻¹ ^ 2 * (c₀ ^ 2 * ‖a k‖ ^ 2) := by field_simp [hc₀.ne']
    _ ≤ c₀⁻¹ ^ 2 * ((lam k) ^ 2 * ‖a k‖ ^ 2) := by gcongr

/-- Domain membership for `u t = ∑' k, c k t • v k` when eigenvalues satisfy `0 < c₀ ≤ lam k`. -/
theorem mem_domain_of_tsum_hilbertBasis_of_hasLowerBound {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hlam : ∀ k : ι, c₀ ≤ lam k)
    {u : ℝ → H} {c : ι → ℝ → ℂ} {t : ℝ} (hu : u t = ∑' k : ι, c k t • v k)
    (hc_dom : Summable fun k : ι ↦ (lam k) ^ 2 * ‖c k t‖ ^ 2) : u t ∈ A.domain :=
  mem_domain_of_tsum_hilbertBasis hA v hv hu (summable_l2_of_hasLowerBound hc₀ hlam hc_dom) hc_dom

/-- Termwise action of `A` on `u t = ∑' k, c k t • v k` when eigenvalues satisfy `0 < c₀ ≤ lam k`.
-/
theorem apply_tsum_hilbertBasis_of_hasLowerBound {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (hv : ∀ k : ι, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hlam : ∀ k : ι, c₀ ≤ lam k)
    {u : ℝ → H} {c : ι → ℝ → ℂ} {t : ℝ} (hu : u t = ∑' k : ι, c k t • v k)
    (hc_dom : Summable fun k : ι ↦ (lam k) ^ 2 * ‖c k t‖ ^ 2)
    (hx : u t ∈ A.domain :=
      mem_domain_of_tsum_hilbertBasis_of_hasLowerBound hA v hv hc₀ hlam hu hc_dom) :
    A ⟨u t, hx⟩ = ∑' k : ι, ((lam k : ℂ) * c k t) • v k :=
  apply_tsum_hilbertBasis hA v hv hu (summable_l2_of_hasLowerBound hc₀ hlam hc_dom) hc_dom hx

end SeriesOperator

end LinearPMap

namespace MeasureTheory

section TermwiseFractional

/-- Termwise `riemannLiouvilleIntegral` for a Hilbert-basis series `u s = ∑' k, c k s • v k` when
`u` is `RiemannLiouvilleIntegrable α a u t`. -/
theorem riemannLiouvilleIntegral_tsum_hilbertBasis_of_integrable {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : HilbertBasis ι ℂ H) {c : ι → ℝ → ℂ} {u : ℝ → H} {α a t : ℝ}
    (hu_int : RiemannLiouvilleIntegrable α a u t)
    (hc_sum : ∀ᵐ s ∂volume.restrict (Ioo a t), Summable fun k : ι ↦ ‖c k s‖ ^ 2)
    (hu_eq : ∀ᵐ s ∂volume.restrict (Ioo a t), u s = ∑' k : ι, c k s • v k) :
    (∀ k : ι, RiemannLiouvilleIntegrable α a (c k) t) ∧
      HasSum (fun k : ι ↦ riemannLiouvilleIntegral α a (c k) t • v k)
        (riemannLiouvilleIntegral α a u t) ∧
      riemannLiouvilleIntegral α a u t =
        ∑' k : ι, riemannLiouvilleIntegral α a (c k) t • v k := by
  have hinner_ae : ∀ k : ι, ∀ᵐ s ∂volume.restrict (Ioo a t), ⟪v k, u s⟫_ℂ = c k s := fun k ↦ by
    filter_upwards [hc_sum, hu_eq] with s hsum hus
    obtain ⟨_, hhas, hin, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hsum
    rw [hus, hhas.tsum_eq, hin k]
  have hRL_c : ∀ k : ι, RiemannLiouvilleIntegrable α a (c k) t := fun k ↦ by
    let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
    exact ((L.integrable_comp hu_int).congr (Eventually.of_forall fun s ↦ L.map_smul _ _)).congr
      ((hinner_ae k).mono fun s hs ↦ by
        change ((t - s) ^ (α - 1) / Real.Gamma α) • ⟪v k, u s⟫_ℂ = _; rw [hs])
  have hhas : HasSum (fun k : ι ↦ riemannLiouvilleIntegral α a (c k) t • v k)
      (riemannLiouvilleIntegral α a u t) := by
    refine (v.hasSum_repr (riemannLiouvilleIntegral α a u t)).congr_fun fun k ↦ ?_
    rw [v.repr_apply_apply, inner_eigenbasis_riemannLiouvilleIntegral v hu_int k]
    congr 1; exact setIntegral_congr_ae measurableSet_Ioo
      (((ae_restrict_iff' measurableSet_Ioo).1 (hinner_ae k)).mono fun _ hs hm ↦ by
        simp only [hs hm])
  exact ⟨hRL_c, hhas, hhas.tsum_eq.symm⟩

/-- Termwise `riemannLiouvilleIntegral` for `u s = ∑' k, c k s • v k` under an `L¹((a, t))` bound.
-/
theorem riemannLiouvilleIntegral_tsum_hilbertBasis_of_bound {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : HilbertBasis ι ℂ H) {c : ι → ℝ → ℂ} {u : ℝ → H} {B : ℝ → ℝ} {α a t : ℝ}
    (hc_meas : ∀ k : ι, AEStronglyMeasurable (c k) (volume.restrict (Ioo a t)))
    (hc_sum : ∀ᵐ s ∂volume.restrict (Ioo a t), Summable fun k : ι ↦ ‖c k s‖ ^ 2)
    (hu_eq : ∀ᵐ s ∂volume.restrict (Ioo a t), u s = ∑' k : ι, c k s • v k)
    (hB_int : IntegrableOn B (Ioo a t))
    (hB : ∀ᵐ s ∂volume.restrict (Ioo a t),
      |(t - s) ^ (α - 1) / Real.Gamma α| * Real.sqrt (∑' k : ι, ‖c k s‖ ^ 2) ≤ B s) :
    RiemannLiouvilleIntegrable α a u t ∧ (∀ k : ι, RiemannLiouvilleIntegrable α a (c k) t) ∧
      HasSum (fun k : ι ↦ riemannLiouvilleIntegral α a (c k) t • v k)
        (riemannLiouvilleIntegral α a u t) ∧
      riemannLiouvilleIntegral α a u t =
        ∑' k : ι, riemannLiouvilleIntegral α a (c k) t • v k := by
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo a t)) :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun F s ↦ ∑ k ∈ F, c k s • v k)
      (fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun k _ ↦ (hc_meas k).smul_const (v k))
      (by filter_upwards [hc_sum, hu_eq] with s hsum hus
          obtain ⟨_, hhas, _, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hsum
          rwa [hus, hhas.tsum_eq])
  have hRL_u : RiemannLiouvilleIntegrable α a u t := by
    rw [riemannLiouvilleIntegrable_iff]
    refine hB_int.mono' ((((((measurable_const.sub measurable_id).pow_const _).div_const
      _).aestronglyMeasurable)).smul hu_meas) ?_
    filter_upwards [hc_sum, hu_eq, hB] with s hsum hus hBs
    obtain ⟨x, hhas, _, hsq⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hsum
    rw [norm_smul, Real.norm_eq_abs, hus, hhas.tsum_eq, ← Real.sqrt_sq (norm_nonneg x), hsq]
    exact hBs
  exact ⟨hRL_u, riemannLiouvilleIntegral_tsum_hilbertBasis_of_integrable v hRL_u hc_sum hu_eq⟩

/-- Quantitative Minkowski `L²`-tail bound for `riemannLiouvilleIntegral` on `(0, t)`. -/
theorem norm_sq_riemannLiouvilleIntegral_tail_le_of_bound {c : ℕ → ℝ → ℂ} {B : ℝ → ℝ}
    {α t : ℝ} (ht : 0 ≤ t) (N : ℕ) (hc : ∀ k : ℕ, RiemannLiouvilleIntegrable α 0 (c (k + N)) t)
    (hsum : ∀ᵐ s ∂volume.restrict (Ioo 0 t), Summable fun k : ℕ ↦ ‖c (k + N) s‖ ^ 2)
    (hB_int : IntegrableOn B (Ioo 0 t))
    (hB : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      |(t - s) ^ (α - 1) / Real.Gamma α| * Real.sqrt (∑' k : ℕ, ‖c (k + N) s‖ ^ 2) ≤ B s) :
    Summable (fun k : ℕ ↦ ‖riemannLiouvilleIntegral α 0 (c (k + N)) t‖ ^ 2) ∧
      ∑' k : ℕ, ‖riemannLiouvilleIntegral α 0 (c (k + N)) t‖ ^ 2 ≤ (∫ s in Ioo 0 t, B s) ^ 2 := by
  let g : ℕ → ℝ → ℂ := fun k s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • c (k + N) s
  have hcongr : ∀ s, (fun k ↦ ‖g k s‖ ^ 2) =
      fun k ↦ ((t - s) ^ (α - 1) / Real.Gamma α) ^ 2 * ‖c (k + N) s‖ ^ 2 := fun s ↦ by
    ext k; simp only [g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simpa only [g, riemannLiouvilleIntegral_def] using tsum_norm_setIntegral_Ioo_sq_le_of_bound ht g
    (fun k ↦ by simpa only [g, ← riemannLiouvilleIntegrable_iff] using hc k)
    (hsum.mono fun s hs ↦ by rw [hcongr s]; exact hs.mul_left _) hB_int
    (hB.mono fun s hBs ↦ by
      rw [hcongr s, tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; exact hBs)

/-- Termwise Caputo series expansion for `u ∈ AC([0, T]; H)` when `RiemannLiouvilleIntegrable`. -/
theorem caputoDeriv_tsum_hilbertBasis_of_ac {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hu : AbsolutelyContinuousOnInterval u 0 T)
    (v : HilbertBasis ι ℂ H) {ρ t : ℝ} (hρ : ρ ∈ Ioo 0 1) (ht : t ∈ Icc 0 T)
    (hRL : RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t) :
    HasSum (fun k : ι ↦ caputoDeriv ρ 0 (fun s ↦ ⟪v k, u s⟫_ℂ) t • v k) (caputoDeriv ρ 0 u t) ∧
      caputoDeriv ρ 0 u t = ∑' k : ι, caputoDeriv ρ 0 (fun s ↦ ⟪v k, u s⟫_ℂ) t • v k := by
  have hhas : HasSum (fun k : ι ↦ caputoDeriv ρ 0 (fun s ↦ ⟪v k, u s⟫_ℂ) t • v k)
      (caputoDeriv ρ 0 u t) :=
    (v.hasSum_repr (caputoDeriv ρ 0 u t)).congr_fun fun k ↦ by
      rw [v.repr_apply_apply, inner_eigenbasis_caputoDeriv_of_ac hT hu v hρ ht hRL k]
  exact ⟨hhas, hhas.tsum_eq.symm⟩

/-- Constructing `u ∈ AC([0, T]; H)` from `AC([0, T])` coefficients with `L¹((0, T))` bound `B`. -/
theorem absolutelyContinuousOnInterval_tsum_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) (v : HilbertBasis ι ℂ H) {c : ι → ℝ → ℂ} {B : ℝ → ℝ}
    (hc_ac : ∀ k : ι, AbsolutelyContinuousOnInterval (c k) 0 T)
    (hc_zero : Summable fun k : ι ↦ ‖c k 0‖ ^ 2)
    (hc_sum_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Summable fun k : ι ↦ ‖deriv (c k) s‖ ^ 2)
    (hB_int : IntegrableOn B (Ioo 0 T))
    (hB : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Real.sqrt (∑' k : ι, ‖deriv (c k) s‖ ^ 2) ≤ B s) :
    let u : ℝ → H := fun t ↦ ∑' k : ι, c k t • v k
    (∀ t ∈ Icc 0 T, Summable fun k : ι ↦ ‖c k t‖ ^ 2) ∧
      AbsolutelyContinuousOnInterval u 0 T ∧ (∀ t ∈ Icc 0 T, ∀ k : ι, ⟪v k, u t⟫_ℂ = c k t) ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T), u s = ∑' k : ι, c k s • v k ∧
        deriv u s = ∑' k : ι, deriv (c k) s • v k ∧ ‖deriv u s‖ ≤ B s) := by
  classical
  intro u
  rcases eq_or_lt_of_le hT with rfl | _
  · refine ⟨fun t ht ↦ ?_, AbsolutelyContinuousOnInterval.refl u 0, fun t ht k ↦ ?_, by simp⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; exact hc_zero
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
      obtain ⟨_, hhas, hin, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hc_zero
      change ⟪v k, ∑' j, c j 0 • v j⟫_ℂ = c k 0; rw [hhas.tsum_eq, hin k]
  · have hc_ftc := fun k ↦ complex_ae_differentiableAt_and_ftc_of_ac hT (hc_ac k)
    obtain ⟨w, hw_ii, hw_props⟩ := exists_intervalIntegrable_deriv_series hT v
      (fun k ↦ (hc_ftc k).2.1) hc_sum_deriv hB_int hB
    obtain ⟨u₀, _, hu₀_in, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v hc_zero
    have hu_rep : ∀ t ∈ Icc 0 T,
        HasSum (fun k : ι ↦ c k t • v k) (u₀ + ∫ s in (0 : ℝ)..t, w s) := fun t ht ↦
      (v.hasSum_repr (u₀ + ∫ s in (0 : ℝ)..t, w s)).congr_fun fun k ↦ by
        rw [v.repr_apply_apply, inner_add_right, hu₀_in k, inner_intervalIntegral_eq_sub_of_deriv
          hT v hw_ii (fun j ↦ hw_props.mono fun _ ⟨_, hin, _⟩ ↦ hin j) (fun j ↦ (hc_ftc j).2.2)
          ht k]; simp
    have hu_eq : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, w s := fun t ht ↦
      (hu_rep t ht).tsum_eq
    have hc_sum_all : ∀ t ∈ Icc 0 T, Summable fun k : ι ↦ ‖c k t‖ ^ 2 := fun t ht ↦
      (v.summable_norm_sq_inner (u t)).congr fun k ↦ by
        rw [show ⟪v k, u t⟫_ℂ = c k t by
          rw [hu_eq t ht]; exact inner_eq_of_hasSum_hilbertBasis v (hu_rep t ht) k]
    have hinner_all : ∀ t ∈ Icc 0 T, ∀ k : ι, ⟪v k, u t⟫_ℂ = c k t := fun t ht k ↦ by
      obtain ⟨_, hhas, hin, _⟩ := hasSum_of_summable_norm_sq_hilbertBasis v (hc_sum_all t ht)
      change ⟪v k, ∑' j, c j t • v j⟫_ℂ = c k t; rw [hhas.tsum_eq, hin k]
    have hu_ac : AbsolutelyContinuousOnInterval u 0 T := by
      refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
          (m := fun r ↦ ‖w r‖ₑ) (by rw [uIoc_of_le hT]; exact hw_ii.1.2.ne) fun s hs r hr ↦ ?_
      rw [uIcc_of_le hT] at hs hr
      wlog hsr : s ≤ r generalizing s r
      · rw [edist_comm, uIoc_comm]; exact this r hr s hs (le_of_not_ge hsr)
      have hu_diff : u r - u s = ∫ τ in s..r, w τ := by
        rw [hu_eq r hr, hu_eq s hs, add_sub_add_left_eq_sub]
        exact intervalIntegral.integral_interval_sub_left
          (hw_ii.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2))
          (hw_ii.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
      rw [edist_comm, eDist_eq_eNorm_sub, hu_diff, uIoc_of_le hsr,
        intervalIntegral.integral_of_le hsr]
      exact eNorm_integral_le_lintegral_eNorm w
    have hae_hasDeriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T), HasDerivAt u (w s) s := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hw_ii.ae_hasDerivAt_integral] with s hs hs_mem
      refine ((hs (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hs_mem) 0
        (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)).const_add u₀).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hs_mem.1 hs_mem.2] with r hr; exact hu_eq r hr
    refine ⟨hc_sum_all, hu_ac, hinner_all, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_props, hae_hasDeriv]
      with s _ ⟨hhas_w, _, hnorm_w⟩ hdu
    exact ⟨rfl, hdu.deriv.trans hhas_w.tsum_eq.symm, (congrArg norm hdu.deriv).trans_le hnorm_w⟩

/-- Termwise Caputo commutation for `u t = ∑' k, c k t • v k` with `L¹((0, T))` bound `B`. -/
theorem caputoDeriv_tsum_hilbertBasis_of_bound {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) (v : HilbertBasis ι ℂ H) {c : ι → ℝ → ℂ} {B : ℝ → ℝ}
    (hc_ac : ∀ k : ι, AbsolutelyContinuousOnInterval (c k) 0 T)
    (hc_zero : Summable fun k : ι ↦ ‖c k 0‖ ^ 2)
    (hc_sum_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Summable fun k : ι ↦ ‖deriv (c k) s‖ ^ 2)
    (hB_int : IntegrableOn B (Ioo 0 T))
    (hB : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Real.sqrt (∑' k : ι, ‖deriv (c k) s‖ ^ 2) ≤ B s)
    {ρ t : ℝ} (hρ : ρ ∈ Ioo 0 1) (ht : t ∈ Icc 0 T)
    (hker_int : IntegrableOn (fun s ↦ |(t - s) ^ (-ρ) / Real.Gamma (1 - ρ)| * B s) (Ioo 0 t)) :
    let u : ℝ → H := fun s ↦ ∑' k : ι, c k s • v k
    RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t ∧
      caputoDeriv ρ 0 u t = ∑' k : ι, caputoDeriv ρ 0 (c k) t • v k := by
  intro u
  obtain ⟨_, hu_ac, hinner, hae_u⟩ :=
    absolutelyContinuousOnInterval_tsum_hilbertBasis hT v hc_ac hc_zero hc_sum_deriv hB_int hB
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hRL : RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv u) t := by
    rw [riemannLiouvilleIntegrable_iff]
    refine hker_int.mono' ((((((measurable_const.sub measurable_id).pow_const _).div_const
      _).aestronglyMeasurable)).smul (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1
      (hilbert_ae_differentiableAt_of_ac hT hu_ac v).2.1).mono_set hsub).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_u] with s hs
    rw [norm_smul, Real.norm_eq_abs, show (1 - ρ) - 1 = -ρ by ring]
    exact mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg _)
  refine ⟨hRL, (caputoDeriv_tsum_hilbertBasis_of_ac hT hu_ac v hρ ht hRL).2.trans
    (tsum_congr fun k ↦ ?_)⟩
  congr 1; rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
    riemannLiouvilleIntegral_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(complex_ae_differentiableAt_and_ftc_of_ac hT (hc_ac k)).1] with s _ hs_mem
  have heq : (fun r ↦ ⟪v k, u r⟫_ℂ) =ᶠ[𝓝 s] c k := by
    filter_upwards [Ioo_mem_nhds hs_mem.1 (hs_mem.2.trans_le ht.2)] with r hr
    exact hinner r (Ioo_subset_Icc_self hr) k
  rw [heq.deriv_eq]

end TermwiseFractional

end MeasureTheory

end

end Papers.arxiv_2505_08252
