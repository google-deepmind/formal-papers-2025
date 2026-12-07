/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.ODE.SquareRootGronwall
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2508_07206.Defs


/-!
# Spectral Transform, Volterra Operators, and Elementary Block Matrices (`arXiv:2508.07206v2`)

Formalization of Sections 2--3 of Konstantin A. Rybakov and Egor D. Shermatov,
*Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and
Chebyshev Filters* (`arXiv:2508.07206v2`), proved under standard Lean axioms.

## Main results

* `inner_cosineBasisLp`, `intervalCosineBasis_repr_apply`,
  `hasSum_spectralTransform_smul_cosineBasisLp`, `hasSum_spectralTransform_mul`,
  `tsum_spectralTransform_sq`: orthonormal cosine expansion, `HasSum` spectral reconstruction,
  and Parseval's identity on $L_2(\mathbb{T})$.
* `cosineProdFun`, `cosineProdLp`, `orthonormal_cosineProdLp`, `cosineProdBasis`,
  `inner_cosineProdLp_eq_transferMatrixEntry`: product cosine Hilbert basis of $L_2(\mathbb{T}^2)$
  and matrix representation $W_{ij} = \langle q_i \otimes q_j, K \rangle$.
* `hasSum_transferMatrixEntry_mul_spectralTransform`,
  `hasSum_ltiTransferMatrixEntry_mul_spectralTransform`: spectral matrix equation $X = W G$ for
  general and causal LTI Volterra integral operators (`TauCeti.causalConv`).
* `halfLineConv`, `laplaceTransform_halfLineConv`, `fourierResponse_eq_laplaceTransform_I_mul`,
  `laplaceTransform_iteratedDeriv_eq_of_zero_init`, `laplaceTransform_ode_eq`,
  `rationalTransferFun_eq_factored`, `spectralRationalOp_eq_factored`, `spectral_ode_op_eq`:
  Laplace convolution law, Fourier frequency response, linear ODE-to-transfer-function derivation,
  and algebraic equivalence between rational and factored forms of $H(s)$ and $W(P)$.

## Source correspondence

* `Article_arXiv_v2.tex`, Sections 2--3 (`\label{secFilters}`,
  `\label{secSpectral}`, equations (1)--(9)).
-/

public section

namespace Papers.arxiv_2508_07206

open Complex MeasureTheory Polynomial Set Filter Topology
open scoped Real

/-! ### Section 2: Cosine Hilbert basis, Parseval identity, and spectral transform -/

private lemma isFiniteMeasure_intervalMeasure (T : ℝ) :
    IsFiniteMeasure (intervalMeasure T) := by
  rw [intervalMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

private lemma integral_intervalMeasure_eq {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) :
    ∫ a : ℝ, g a ∂intervalMeasure T = ∫ t in (0 : ℝ)..T, g t := by
  rw [intervalMeasure_eq_Ioc, intervalIntegral.integral_of_le hT]

/-- Inner product of the `i`-th cosine basis vector with an `L2Signal T` element. -/
theorem inner_cosineBasisLp {T : ℝ} (hT : 0 ≤ T) (i : ℕ) (f : L2Signal T) :
    @inner ℝ (L2Signal T) _ (cosineBasisLp T i) f =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * f t :=
  (FourierSeries.inner_intervalCosineModeLp_eq_integral hT f i).trans
    (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)

/-- Expansion coordinates of `f : L2Signal T` in `intervalCosineBasis hT` equal
`spectralTransform T (⇑f)`. -/
theorem intervalCosineBasis_repr_apply {T : ℝ} (hT : 0 < T) (f : L2Signal T) (i : ℕ) :
    (intervalCosineBasis hT).repr f i = spectralTransform T (⇑f) i := by
  rw [spectralTransform_apply]
  exact (FourierSeries.intervalCosineBasis_repr_apply hT f i).trans
    (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)

/-- Spectral reconstruction series in `L2Signal T`:
$\sum_{i=0}^\infty G_i q(i, \cdot) = g$ in $L_2(\mathbb{T})$. -/
theorem hasSum_spectralTransform_smul_cosineBasisLp {T : ℝ} (hT : 0 < T) (f : L2Signal T) :
    HasSum (fun i : ℕ ↦ spectralTransform T (⇑f) i • cosineBasisLp T i) f := by
  simpa only [intervalCosineBasis_repr_apply hT f, intervalCosineBasis_apply hT] using
    (intervalCosineBasis hT).hasSum_repr f

/-- Parseval inner-product identity for the spectral transform on `L2Signal T`. -/
theorem hasSum_spectralTransform_mul {T : ℝ} (hT : 0 < T) (f g : L2Signal T) :
    HasSum (fun i : ℕ ↦ spectralTransform T (⇑f) i * spectralTransform T (⇑g) i)
      (∫ t in (0 : ℝ)..T, f t * g t) := by
  have h : HasSum (fun n ↦ (intervalCosineBasis hT).repr f n * (intervalCosineBasis hT).repr g n)
      (∫ x in (0 : ℝ)..T, f x * g x) :=
    FourierSeries.hasSum_intervalCosineBasis_repr_mul hT f g
  simpa only [intervalCosineBasis_repr_apply hT f, intervalCosineBasis_repr_apply hT g] using h

/-- Parseval norm-squared identity $\sum_{i=0}^\infty G_i^2 = \|g\|_{L_2(\mathbb{T})}^2$. -/
theorem tsum_spectralTransform_sq {T : ℝ} (hT : 0 < T) (f : L2Signal T) :
    ∑' i : ℕ, (spectralTransform T (⇑f) i) ^ 2 = ‖f‖ ^ 2 := by
  have h : HasSum (fun n ↦ (intervalCosineBasis hT).repr f n ^ 2) (∫ x in (0 : ℝ)..T, f x ^ 2) :=
    FourierSeries.hasSum_intervalCosineBasis_repr_sq hT f
  have h' : ∑' i : ℕ, (spectralTransform T (⇑f) i) ^ 2 = ∫ x in (0 : ℝ)..T, f x ^ 2 := by
    simpa only [intervalCosineBasis_repr_apply hT f] using h.tsum_eq
  rw [h', ← real_inner_self_eq_norm_sq]
  have hinner : @inner ℝ (L2Signal T) _ f f = ∫ x in (0 : ℝ)..T, f x * f x :=
    FourierSeries.inner_intervalLp_eq_integral hT.le f f
  rw [hinner]
  simp_rw [← sq]

theorem spectralTransform_zero (T : ℝ) (i : ℕ) :
    spectralTransform T 0 i = 0 := by
  simp [spectralTransform_apply]

theorem spectralTransform_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (i : ℕ) :
    spectralTransform T (f + g) i = spectralTransform T f i + spectralTransform T g i := by
  have hcont : ContinuousOn (cosineBasisFun T i) (uIcc 0 T) :=
    (continuous_cosineBasisFun T i).continuousOn
  simp only [spectralTransform_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (hf.continuousOn_mul hcont) (hg.continuousOn_mul hcont)

theorem spectralTransform_sub {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) (i : ℕ) :
    spectralTransform T (f - g) i = spectralTransform T f i - spectralTransform T g i := by
  have hcont : ContinuousOn (cosineBasisFun T i) (uIcc 0 T) :=
    (continuous_cosineBasisFun T i).continuousOn
  simp only [spectralTransform_apply, Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub (hf.continuousOn_mul hcont) (hg.continuousOn_mul hcont)

theorem spectralTransform_smul (T c : ℝ) (f : ℝ → ℝ) (i : ℕ) :
    spectralTransform T (c • f) i = c * spectralTransform T f i := by
  simp only [spectralTransform_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun t ↦ cosineBasisFun T i t * (c * f t)) =
      fun t ↦ c * (cosineBasisFun T i t * f t) := by ext t; ring
  rw [hmul, intervalIntegral.integral_const_mul]

/-- Scalar homogeneity $\mathbb{S}[c f]_i = c\,\mathbb{S}[f]_i$. -/
theorem spectralTransform_const_mul (T c : ℝ) (f : ℝ → ℝ) (i : ℕ) :
    spectralTransform T (fun t ↦ c * f t) i = c * spectralTransform T f i :=
  spectralTransform_smul T c f i

/-- $L_2(\mathbb{T})$ inner product expressed as an interval integral on $[0, T]$. -/
theorem inner_L2Signal_eq_integral {T : ℝ} (hT : 0 ≤ T) (f g : L2Signal T) :
    @inner ℝ (L2Signal T) _ f g = ∫ t in (0 : ℝ)..T, f t * g t :=
  FourierSeries.inner_intervalLp_eq_integral hT f g

/-! ### Product orthonormal cosine basis of $L_2(\mathbb{T}^2)$ -/

/-- Two-dimensional product cosine basis function $q(i, t) q(j, \tau)$. -/
noncomputable def cosineProdFun (T : ℝ) (ij : ℕ × ℕ) (p : ℝ × ℝ) : ℝ :=
  cosineBasisFun T ij.1 p.1 * cosineBasisFun T ij.2 p.2

theorem cosineProdFun_def (T : ℝ) (ij : ℕ × ℕ) (p : ℝ × ℝ) :
    cosineProdFun T ij p = cosineBasisFun T ij.1 p.1 * cosineBasisFun T ij.2 p.2 := by
  rw [cosineProdFun]

@[simp]
theorem cosineProdFun_apply (T : ℝ) (ij : ℕ × ℕ) (p : ℝ × ℝ) :
    cosineProdFun T ij p = cosineBasisFun T ij.1 p.1 * cosineBasisFun T ij.2 p.2 := by
  rw [cosineProdFun]

theorem memLp_cosineProdFun (T : ℝ) (ij : ℕ × ℕ) :
    MemLp (cosineProdFun T ij) 2 ((intervalMeasure T).prod (intervalMeasure T)) := by
  by_cases hT : 0 < T
  · have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
    have hcont : Continuous (cosineProdFun T ij) := by
      have hfun : cosineProdFun T ij =
          fun p : ℝ × ℝ ↦ cosineBasisFun T ij.1 p.1 * cosineBasisFun T ij.2 p.2 := by
        ext p; exact cosineProdFun_apply T ij p
      rw [hfun]
      exact ((continuous_cosineBasisFun T ij.1).comp continuous_fst).mul
        ((continuous_cosineBasisFun T ij.2).comp continuous_snd)
    refine MemLp.of_bound hcont.aestronglyMeasurable
      (Real.sqrt (2 / T) * Real.sqrt (2 / T)) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, cosineProdFun_apply, abs_mul]
    exact mul_le_mul (cosineBasisFun_abs_le hT ij.1 p.1)
      (cosineBasisFun_abs_le hT ij.2 p.2) (abs_nonneg _) (Real.sqrt_nonneg _)
  · have hmt : intervalMeasure T = 0 := by
      rw [intervalMeasure_eq_Ioc]
      simp [Ioc_eq_empty_of_le (not_lt.mp hT)]
    rw [hmt, Measure.zero_prod]
    exact MeasureTheory.memLp_measure_zero

/-- Each product cosine mode $q(i, t) q(j, \tau)$ viewed in `L2ProdSignal T`. -/
noncomputable def cosineProdLp (T : ℝ) (ij : ℕ × ℕ) : L2ProdSignal T :=
  (memLp_cosineProdFun T ij).toLp (cosineProdFun T ij)

theorem coeFn_cosineProdLp (T : ℝ) (ij : ℕ × ℕ) :
    ⇑(cosineProdLp T ij) =ᵐ[(intervalMeasure T).prod (intervalMeasure T)] cosineProdFun T ij :=
  MemLp.coeFn_toLp (memLp_cosineProdFun T ij)

/-- Inner product with `cosineProdLp T (i, j)` equals `transferMatrixEntry`. -/
theorem inner_cosineProdLp_eq_transferMatrixEntry (T : ℝ) (i j : ℕ) (K : L2ProdSignal T) :
    @inner ℝ (L2ProdSignal T) _ (cosineProdLp T (i, j)) K =
      transferMatrixEntry T (fun t τ ↦ K (t, τ)) i j := by
  rw [L2.inner_def, transferMatrixEntry_apply]
  have h1 : ∫ p : ℝ × ℝ,
      @inner ℝ ℝ _ ((cosineProdLp T (i, j)) p) (K p)
        ∂((intervalMeasure T).prod (intervalMeasure T)) =
      ∫ p : ℝ × ℝ, K (p.1, p.2) * cosineBasisFun T i p.1 * cosineBasisFun T j p.2
        ∂((intervalMeasure T).prod (intervalMeasure T)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cosineProdLp T (i, j)] with p hp
    rw [hp, cosineProdFun_apply]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hmeas : (intervalMeasure T).prod (intervalMeasure T) =
      volume.restrict (Ioc 0 T ×ˢ Ioc 0 T) := by
    rw [intervalMeasure_eq_Ioc, Measure.prod_restrict]; rfl
  rw [h1]
  exact congrArg (fun μ ↦ ∫ p : ℝ × ℝ,
    K (p.1, p.2) * cosineBasisFun T i p.1 * cosineBasisFun T j p.2 ∂μ) hmeas

private lemma transferMatrixEntry_fubini {T : ℝ} (hT : 0 < T) (i j : ℕ) (K : L2ProdSignal T) :
    transferMatrixEntry T (fun t τ ↦ K (t, τ)) i j =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t *
        ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * K (t, τ) := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ cosineProdFun T (i, j) p * K p)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
    have hcont : Continuous (cosineProdFun T (i, j)) := by
      have hfun : cosineProdFun T (i, j) =
          fun p : ℝ × ℝ ↦ cosineBasisFun T i p.1 * cosineBasisFun T j p.2 := by
        ext p; exact cosineProdFun_apply T (i, j) p
      rw [hfun]
      exact ((continuous_cosineBasisFun T i).comp continuous_fst).mul
        ((continuous_cosineBasisFun T j).comp continuous_snd)
    refine ((Lp.memLp K).integrable one_le_two).bdd_mul
      (c := Real.sqrt (2 / T) * Real.sqrt (2 / T)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, cosineProdFun_apply, abs_mul]
    exact mul_le_mul (cosineBasisFun_abs_le hT i p.1) (cosineBasisFun_abs_le hT j p.2)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [transferMatrixEntry_apply, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← intervalMeasure_eq_Ioc]
  have hrew : ∫ p : ℝ × ℝ, K (p.1, p.2) * cosineBasisFun T i p.1 * cosineBasisFun T j p.2
      ∂((intervalMeasure T).prod (intervalMeasure T)) =
      ∫ p : ℝ × ℝ, cosineProdFun T (i, j) p * K p
        ∂((intervalMeasure T).prod (intervalMeasure T)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [cosineProdFun_apply]; ring
  rw [hrew, integral_prod _ hprod_int, integral_intervalMeasure_eq hT.le]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  rw [integral_intervalMeasure_eq hT.le]
  simp only [cosineProdFun_apply, mul_assoc, intervalIntegral.integral_const_mul]

theorem orthonormal_cosineProdLp {T : ℝ} (hT : 0 < T) :
    Orthonormal ℝ (cosineProdLp T) := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [inner_cosineProdLp_eq_transferMatrixEntry, transferMatrixEntry_fubini hT]
  have hcongr : ∫ t in (0 : ℝ)..T, cosineBasisFun T i t *
      ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * (cosineProdLp T (i', j')) (t, τ) =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T i t *
        ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * cosineProdFun T (i', j') (t, τ) := by
    have hae := Measure.ae_ae_of_ae_prod (coeFn_cosineProdLp T (i', j'))
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hae] with t ht
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [ht] with τ hτ
    rw [hτ]
  rw [hcongr]
  have hinner_eval : ∀ t : ℝ,
      ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * cosineProdFun T (i', j') (t, τ) =
        cosineBasisFun T i' t *
          ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * cosineBasisFun T j' τ := by
    intro t
    have hfun : (fun τ ↦ cosineBasisFun T j τ * cosineProdFun T (i', j') (t, τ)) =
        fun τ ↦ cosineBasisFun T i' t *
          (cosineBasisFun T j τ * cosineBasisFun T j' τ) := by
      ext τ; rw [cosineProdFun_apply]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner_eval]
  have houter : (fun t ↦ cosineBasisFun T i t * (cosineBasisFun T i' t *
      ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * cosineBasisFun T j' τ)) =
      fun t ↦ (∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * cosineBasisFun T j' τ) *
        (cosineBasisFun T i t * cosineBasisFun T i' t) := by ext t; ring
  rw [houter, intervalIntegral.integral_const_mul]
  have hortho1 : ∀ a b : ℕ,
      ∫ t in (0 : ℝ)..T, cosineBasisFun T a t * cosineBasisFun T b t =
        if a = b then 1 else 0 := by
    intro a b
    have h := (orthonormal_iff_ite.mp (orthonormal_cosineBasisLp hT)) a b
    rw [inner_cosineBasisLp hT.le] at h
    have hc : ∫ t in (0 : ℝ)..T, cosineBasisFun T a t * (cosineBasisLp T b) t =
        ∫ t in (0 : ℝ)..T, cosineBasisFun T a t * cosineBasisFun T b t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [coeFn_cosineBasisLp T b] with t ht
      rw [ht]
    rwa [hc] at h
  rw [hortho1 j j', hortho1 i i']
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

private theorem orthogonal_cosineProdLp_eq_bot {T : ℝ} (hT : 0 < T) :
    (Submodule.span ℝ (Set.range (cosineProdLp T)))ᗮ = ⊥ := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  rw [Submodule.eq_bot_iff]
  intro K hK
  rw [Submodule.mem_orthogonal] at hK
  have hslice_zero : ∀ j : ℕ,
      (fun t ↦ ∫ τ in Ioc 0 T, cosineBasisFun T j τ * K (t, τ)) =ᵐ[intervalMeasure T] 0 := by
    intro j
    have hFj_memLp : MemLp (fun p : ℝ × ℝ ↦ cosineBasisFun T j p.2 * K p) 2
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
      have hK_mem : MemLp (fun p : ℝ × ℝ ↦ cosineBasisFun T j p.2 * K p) 2
          ((intervalMeasure T).prod (intervalMeasure T)) := by
        refine (Lp.memLp K).of_le_mul (c := Real.sqrt (2 / T))
          (((continuous_cosineBasisFun T j).comp continuous_snd).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable K))
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (cosineBasisFun_abs_le hT j p.2) (abs_nonneg _)
      convert hK_mem <;> exact (intervalMeasure_eq_Ioc T).symm
    have hmean_memLp : MemLp (fun t ↦ ∫ τ in Ioc 0 T, cosineBasisFun T j τ * K (t, τ)) 2
        (volume.restrict (Ioc 0 T)) :=
      TauCeti.memLp_integral_of_memLp_prod hFj_memLp
    suffices hzero_res : (fun t ↦ ∫ τ in Ioc 0 T, cosineBasisFun T j τ * K (t, τ)) =ᵐ[
        volume.restrict (Ioc 0 T)] 0 by
      convert hzero_res
      exact intervalMeasure_eq_Ioc T
    refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hmean_memLp fun i ↦ ?_
    have hKij := hK (cosineProdLp T (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
    rw [inner_cosineProdLp_eq_transferMatrixEntry, transferMatrixEntry_fubini hT,
      intervalIntegral.integral_of_le hT.le] at hKij
    by_cases hi : i = 0
    · subst hi
      simp only [cosineBasisFun_zero, integral_const_mul] at hKij
      have h0 := (mul_eq_zero.mp hKij).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
      simp_rw [intervalIntegral.integral_of_le hT.le] at h0
      rw [intervalIntegral.integral_of_le hT.le]
      simpa [sub_zero, mul_comm] using h0
    · simp only [cosineBasisFun_of_ne_zero hi, mul_assoc, integral_const_mul] at hKij
      have h0 := (mul_eq_zero.mp hKij).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
      simp_rw [intervalIntegral.integral_of_le hT.le] at h0
      rw [intervalIntegral.integral_of_le hT.le]
      simpa only [sub_zero, mul_comm, mul_assoc] using h0
  have hK_sq_int : Integrable (fun p : ℝ × ℝ ↦ (K p) ^ 2)
      ((intervalMeasure T).prod (intervalMeasure T)) := (Lp.memLp K).integrable_sq
  have hK_int : Integrable (⇑K) ((intervalMeasure T).prod (intervalMeasure T)) :=
    (Lp.memLp K).integrable one_le_two
  have hK_ae : ∀ᵐ t ∂intervalMeasure T, (fun τ ↦ K (t, τ)) =ᵐ[intervalMeasure T] 0 := by
    filter_upwards [ae_all_iff.mpr hslice_zero, hK_sq_int.prod_right_ae,
      hK_int.prod_right_ae] with t ht_zero ht_sq ht_int
    have hK_t_memLp : MemLp (fun τ ↦ K (t, τ)) 2 (volume.restrict (Ioc 0 T)) := by
      have htmp : MemLp (fun τ ↦ K (t, τ)) 2 (intervalMeasure T) :=
        (memLp_two_iff_integrable_sq ht_int.aestronglyMeasurable).mpr ht_sq
      convert htmp
      exact (intervalMeasure_eq_Ioc T).symm
    suffices hK_t_res : (fun τ ↦ K (t, τ)) =ᵐ[volume.restrict (Ioc 0 T)] 0 by
      rwa [← intervalMeasure_eq_Ioc] at hK_t_res
    refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hK_t_memLp fun j ↦ ?_
    have hjt := ht_zero j
    rw [Pi.zero_apply, ← intervalMeasure_eq_Ioc] at hjt
    by_cases hj : j = 0
    · subst hj
      simp only [cosineBasisFun_zero, integral_const_mul] at hjt
      have h0 := (mul_eq_zero.mp hjt).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [intervalIntegral.integral_of_le hT.le, ← intervalMeasure_eq_Ioc]
      simpa [sub_zero] using h0
    · simp only [cosineBasisFun_of_ne_zero hj, mul_assoc, integral_const_mul] at hjt
      have h0 := (mul_eq_zero.mp hjt).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [intervalIntegral.integral_of_le hT.le, ← intervalMeasure_eq_Ioc]
      have h0' : ∫ τ : ℝ, Real.cos ((j : ℝ) * Real.pi * τ / T) * K (t, τ)
          ∂intervalMeasure T = 0 := by
        simpa only [mul_assoc] using h0
      simpa only [sub_zero, mul_comm] using h0'
  have hnorm_sq : ‖K‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hrew : ∫ p : ℝ × ℝ, @inner ℝ ℝ _ (K p) (K p)
        ∂((intervalMeasure T).prod (intervalMeasure T)) =
        ∫ p : ℝ × ℝ, (K p) ^ 2 ∂((intervalMeasure T).prod (intervalMeasure T)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [sq]
    rw [hrew, integral_prod _ hK_sq_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hK_ae] with t ht
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht] with τ hτ
    simp [hτ]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- The product cosine `HilbertBasis` $\{q(i, t) q(j, \tau)\}_{i,j=0}^\infty$ of
$L_2(\mathbb{T}^2)$ for $T > 0$. -/
noncomputable def cosineProdBasis {T : ℝ} (hT : 0 < T) :
    HilbertBasis (ℕ × ℕ) ℝ (L2ProdSignal T) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cosineProdLp hT)
    (orthogonal_cosineProdLp_eq_bot hT)

/-! ### Volterra integral operator representation $X = W G$ -/

/-- Spectral matrix equation $X = W G$ (eq. (5)) for a square-integrable kernel
$k \in L_2(\mathbb{T}^2)$ acting by $x(t) = \int_0^T k(t, \tau) g(\tau)\,d\tau$. -/
theorem hasSum_transferMatrixEntry_mul_spectralTransform {T : ℝ} (hT : 0 < T)
    {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 ((intervalMeasure T).prod (intervalMeasure T)))
    (g : L2Signal T) (i : ℕ) :
    HasSum (fun j : ℕ ↦ transferMatrixEntry T k i j * spectralTransform T (⇑g) j)
      (spectralTransform T (fun t ↦ ∫ τ in (0 : ℝ)..T, k t τ * g τ) i) := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  let F : ℝ × ℝ → ℝ := fun p ↦ cosineBasisFun T i p.2 * k p.2 p.1
  have hF_memLp : MemLp F 2 ((intervalMeasure T).prod (intervalMeasure T)) := by
    have hswap := hk.comp_measurePreserving Measure.measurePreserving_swap
    refine hswap.of_le_mul (c := Real.sqrt (2 / T))
      (((continuous_cosineBasisFun T i).comp continuous_snd).aestronglyMeasurable.mul
        hswap.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (cosineBasisFun_abs_le hT i p.2) (abs_nonneg _)
  let h_fn : ℝ → ℝ := fun τ ↦ ∫ t in Ioc 0 T, cosineBasisFun T i t * k t τ
  have hh_memLp : MemLp h_fn 2 (intervalMeasure T) := by
    rw [intervalMeasure_eq_Ioc]
    exact TauCeti.memLp_integral_of_memLp_prod (by simpa [intervalMeasure_eq_Ioc] using hF_memLp)
  let h_lp : L2Signal T := hh_memLp.toLp h_fn
  have hh_coe : ⇑h_lp =ᵐ[intervalMeasure T] h_fn := MemLp.coeFn_toLp hh_memLp
  have hparseval := hasSum_spectralTransform_mul hT h_lp g
  have hcoeff : ∀ j : ℕ,
      spectralTransform T (⇑h_lp) j = transferMatrixEntry T k i j := by
    intro j
    rw [spectralTransform_apply, transferMatrixEntry_apply]
    have hcongr : ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * h_lp τ =
        ∫ τ in (0 : ℝ)..T, cosineBasisFun T j τ * h_fn τ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hh_coe] with τ hτ
      rw [hτ]
    rw [hcongr, intervalIntegral.integral_of_le hT.le, ← intervalMeasure_eq_Ioc]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ cosineBasisFun T j p.1 * F p)
        ((intervalMeasure T).prod (intervalMeasure T)) := by
      refine (hF_memLp.integrable one_le_two).bdd_mul (c := Real.sqrt (2 / T))
        ((continuous_cosineBasisFun T j).comp continuous_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]; exact cosineBasisFun_abs_le hT j p.1
    have hleft : ∫ τ : ℝ, ∫ t : ℝ, cosineBasisFun T j τ * F (τ, t)
        ∂intervalMeasure T ∂intervalMeasure T =
        ∫ τ : ℝ, cosineBasisFun T j τ * h_fn τ ∂intervalMeasure T := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp only [h_fn, F, integral_const_mul, intervalMeasure_eq_Ioc]
    rw [← hleft, ← integral_prod _ hprod_int,
      ← integral_prod_swap (fun p : ℝ × ℝ ↦ cosineBasisFun T j p.1 * F p)]
    dsimp only [Prod.swap]
    have hrew : ∫ p : ℝ × ℝ, cosineBasisFun T j p.2 * F (p.2, p.1)
        ∂((intervalMeasure T).prod (intervalMeasure T)) =
        ∫ p : ℝ × ℝ, k p.1 p.2 * cosineBasisFun T i p.1 * cosineBasisFun T j p.2
          ∂((intervalMeasure T).prod (intervalMeasure T)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [F]; ring
    rw [hrew, intervalMeasure_eq_Ioc, Measure.prod_restrict]; rfl
  have hrhs : ∫ τ in (0 : ℝ)..T, h_lp τ * g τ =
      spectralTransform T (fun t ↦ ∫ τ in (0 : ℝ)..T, k t τ * g τ) i := by
    rw [spectralTransform_apply]
    have hcongr : ∫ τ in (0 : ℝ)..T, h_lp τ * g τ = ∫ τ in (0 : ℝ)..T, h_fn τ * g τ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hh_coe] with τ hτ
      rw [hτ]
    rw [hcongr]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ F p * g p.1)
        ((intervalMeasure T).prod (intervalMeasure T)) := by
      have : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
      exact hF_memLp.integrable_mul ((Lp.memLp g).comp_fst (intervalMeasure T))
    rw [intervalIntegral.integral_of_le hT.le, ← intervalMeasure_eq_Ioc]
    have h1 : ∫ τ : ℝ, h_fn τ * g τ ∂intervalMeasure T =
        ∫ τ : ℝ, ∫ t : ℝ, F (τ, t) * g τ ∂intervalMeasure T ∂intervalMeasure T := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp only [h_fn, F, integral_mul_const, intervalMeasure_eq_Ioc]
    have hprod_int' : Integrable (fun p : ℝ × ℝ ↦ F (p.2, p.1) * g p.2)
        ((intervalMeasure T).prod (intervalMeasure T)) := hprod_int.swap
    rw [h1, ← integral_prod _ hprod_int,
      ← integral_prod_swap (fun p : ℝ × ℝ ↦ F p * g p.1)]
    dsimp only [Prod.swap]
    have h2 : ∫ p : ℝ × ℝ, F (p.2, p.1) * g p.2
        ∂((intervalMeasure T).prod (intervalMeasure T)) =
        ∫ t : ℝ, (cosineBasisFun T i t * ∫ τ in (0 : ℝ)..T, k t τ * g τ)
          ∂intervalMeasure T := by
      rw [integral_prod _ hprod_int']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [F, mul_assoc]
      rw [integral_const_mul, integral_intervalMeasure_eq hT.le]
    rw [h2, integral_intervalMeasure_eq hT.le]
  simp_rw [hcoeff] at hparseval
  rwa [hrhs] at hparseval

/-- Causal LTI Volterra integral operator representation (eq. (2) and eq. (5), $X = W G$):
for a physically realizable kernel $k(\eta) = 0$ ($\eta \le 0$), the causal convolution
`TauCeti.causalConv k (⇑g) t` ($x(t) = \int_0^t k(t - \tau) g(\tau)\,d\tau$) satisfies
$X_i = \sum_{j=0}^\infty W_{ij} G_j$. -/
theorem hasSum_ltiTransferMatrixEntry_mul_spectralTransform {T : ℝ} (hT : 0 < T)
    {k : ℝ → ℝ} (hcausal : ∀ η : ℝ, η ≤ 0 → k η = 0)
    (hk : MemLp (fun p : ℝ × ℝ ↦ k (p.1 - p.2)) 2
      ((intervalMeasure T).prod (intervalMeasure T)))
    (g : L2Signal T) (i : ℕ) :
    HasSum (fun j : ℕ ↦ ltiTransferMatrixEntry T k i j * spectralTransform T (⇑g) j)
      (spectralTransform T (TauCeti.causalConv k (⇑g)) i) := by
  have hk' : MemLp (Function.uncurry fun t τ ↦ k (t - τ)) 2
      ((intervalMeasure T).prod (intervalMeasure T)) := hk
  have h := hasSum_transferMatrixEntry_mul_spectralTransform hT hk' g i
  have hfun : ∀ t ∈ Ioc (0 : ℝ) T,
      (∫ τ in (0 : ℝ)..T, k (t - τ) * g τ) = TauCeti.causalConv k (⇑g) t := by
    intro t ht
    rw [TauCeti.causalConv_def]
    simp only [smul_eq_mul]
    have hzero_tail : ∫ τ in t..T, k (t - τ) * g τ = 0 := by
      rw [intervalIntegral.integral_of_le ht.2]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      simp [hcausal (t - τ) (sub_nonpos.mpr hτ.1.le)]
    have hint2 : IntervalIntegrable (fun τ ↦ k (t - τ) * g τ) volume t T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
      refine (integrableOn_zero (μ := volume) (s := Ioc t T)).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      simp [hcausal (t - τ) (sub_nonpos.mpr hτ.1.le)]
    by_cases hint1 : IntervalIntegrable (fun τ ↦ k (t - τ) * g τ) volume 0 t
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      linarith
    · have hint : ¬ IntervalIntegrable (fun τ ↦ k (t - τ) * g τ) volume 0 T := by
        intro hT_int
        apply hint1
        refine hT_int.mono_set ?_
        rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
        exact Icc_subset_Icc_right ht.2
      rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hint1]
  have hrhs : spectralTransform T (fun t ↦ ∫ τ in (0 : ℝ)..T, k (t - τ) * g τ) i =
      spectralTransform T (TauCeti.causalConv k (⇑g)) i := by
    simp only [spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hfun t ht]
  simp_rw [ltiTransferMatrixEntry_def]
  rwa [hrhs] at h

/-! ### Laplace transform, linear ODEs, and transfer operator equivalence -/

/-- Half-line causal convolution $(k_1 * k_2)(\eta) = \int_0^\infty k_1(u) k_2(\eta - u)\,du$. -/
noncomputable def halfLineConv (k₁ k₂ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), k₁ u * k₂ (η - u)

theorem halfLineConv_def (k₁ k₂ : ℝ → ℝ) (η : ℝ) :
    halfLineConv k₁ k₂ η = ∫ u in Ioi (0 : ℝ), k₁ u * k₂ (η - u) := by
  rw [halfLineConv]

/-- Equivalence between `LaplaceTransform.laplaceTransform` and `LaplaceTransform.complexLaplace`
on real-valued signals. -/
private lemma laplaceTransform_eq_complexLaplace (f : ℝ → ℝ) (s : ℂ) :
    LaplaceTransform.laplaceTransform f s =
      LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) s := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.complexLaplace_def]

/-- Frequency response representation
$H(i\omega) = \int_0^{+\infty} k(\eta) e^{-i\omega\eta}\,d\eta$ (Section 2, line 130). -/
theorem fourierResponse_eq_laplaceTransform_I_mul (k : ℝ → ℝ) (ω : ℝ) :
    LaplaceTransform.laplaceTransform k (Complex.I * (ω : ℂ)) =
      ∫ η in Ioi (0 : ℝ), (k η : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (η : ℂ)) := by
  rw [LaplaceTransform.laplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ ?_
  have hexp : -(Complex.I * (ω : ℂ)) * (η : ℂ) = -Complex.I * (ω : ℂ) * (η : ℂ) := by ring
  rw [hexp, mul_comm]

/-- Laplace convolution law (eq. (3), $X(s) = H(s) G(s)$) for causal integrable kernels. -/
theorem laplaceTransform_halfLineConv {k₁ k₂ : ℝ → ℝ} (hk₂ : ∀ η : ℝ, η ≤ 0 → k₂ η = 0)
    (s : ℂ)
    (hint : Integrable
      (fun p : ℝ × ℝ ↦ (k₁ p.1 : ℂ) * (k₂ (p.2 - p.1) : ℂ) * Complex.exp (-s * (p.2 : ℂ)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    LaplaceTransform.laplaceTransform (halfLineConv k₁ k₂) s =
      LaplaceTransform.laplaceTransform k₁ s * LaplaceTransform.laplaceTransform k₂ s := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
    LaplaceTransform.laplaceTransform_def]
  have hrew1 : ∫ η in Ioi (0 : ℝ), Complex.exp (-s * (η : ℂ)) * (halfLineConv k₁ k₂ η : ℂ) =
      ∫ η in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
        (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [mul_comm, halfLineConv_def, ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [ofReal_mul]
  rw [hrew1, integral_integral_swap
      (f := fun η u ↦ (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)))
      hint.swap]
  have hrhs_swap :
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (k₁ t : ℂ)) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (k₂ t : ℂ)) =
      ∫ u in Ioi (0 : ℝ), (k₁ u : ℂ) * Complex.exp (-s * (u : ℂ)) *
        ∫ v in Ioi (0 : ℝ), (k₂ v : ℂ) * Complex.exp (-s * (v : ℂ)) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hmul : (k₁ u : ℂ) * Complex.exp (-s * (u : ℂ)) =
        Complex.exp (-s * (u : ℂ)) * (k₁ u : ℂ) := mul_comm _ _
    rw [← hmul]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun v _ ↦
      mul_comm (Complex.exp (-s * (v : ℂ))) (k₂ v : ℂ)
  rw [hrhs_swap]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hint.prod_right_ae] with u hu hu_int
  have hsplit : ∫ η in Ioi (0 : ℝ),
      (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)) =
      ∫ η in Ioi u,
        (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)) := by
    rw [(Ioc_union_Ioi_eq_Ioi hu.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (Integrable.mono_measure hu_int (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
        (Integrable.mono_measure hu_int (Measure.restrict_mono (Ioi_subset_Ioi hu.le) le_rfl))]
    have hzero : ∫ η in Ioc 0 u,
        (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ by simp [hk₂ (η - u) (sub_nonpos.mpr hη.2)]
    rw [hzero, zero_add]
  rw [hsplit]
  have hshift : ∫ η in Ioi u,
      (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)) =
      ∫ v in Ioi (0 : ℝ),
        (k₁ u : ℂ) * (k₂ v : ℂ) * Complex.exp (-s * ((v + u : ℝ) : ℂ)) := by
    have hmp : MeasurePreserving (fun v : ℝ ↦ v + u)
        (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi u)) := by
      simpa [preimage_add_const_Ioi, zero_add] using
        (measurePreserving_add_right volume u).restrict_preimage (measurableSet_Ioi (a := u))
    rw [← MeasurePreserving.integral_comp hmp (measurableEmbedding_addRight u)
      (fun η ↦ (k₁ u : ℂ) * (k₂ (η - u) : ℂ) * Complex.exp (-s * (η : ℂ)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [add_sub_cancel_right]
  rw [hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  push_cast
  have hexp : Complex.exp (-s * ((v : ℂ) + (u : ℂ))) =
      Complex.exp (-s * (u : ℂ)) * Complex.exp (-s * (v : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Higher-order derivative Laplace law $\mathbb{L}[f^{(k)}](s) = s^k \mathbb{L}[f](s)$ under
zero initial conditions $f^{(j)}(0) = 0$ for all $j < k$ (Section 2, eq. (1) and eq. (3)). -/
theorem laplaceTransform_iteratedDeriv_eq_of_zero_init {f : ℝ → ℝ} {s : ℂ} (k : ℕ)
    (hcont : ∀ j < k, ContinuousOn (iteratedDeriv j f) (Ici 0))
    (hderiv : ∀ j < k, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t)
    (hint : ∀ j ≤ k, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv j f t : ℝ) : ℂ)) (Ioi 0))
    (hinit : ∀ j < k, iteratedDeriv j f 0 = 0) :
    LaplaceTransform.laplaceTransform (iteratedDeriv k f) s =
      s ^ k * LaplaceTransform.laplaceTransform f s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hcont j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hderiv j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hint j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hinit j (Nat.lt_succ_of_lt hj))
    have hcont_c : ContinuousOn (fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn (hcont k (Nat.lt_succ_self k))
    have hderiv_c : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun r : ℝ ↦ ((iteratedDeriv k f r : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) f t : ℝ) : ℂ) t := fun t ht ↦
      (hderiv k (Nat.lt_succ_self k) t ht).ofReal_comp
    have hstep := LaplaceTransform.complexLaplace_deriv_eq hcont_c hderiv_c
      (hint k (Nat.le_succ k)) (hint (k + 1) le_rfl)
    rw [laplaceTransform_eq_complexLaplace, hstep, hinit k (Nat.lt_succ_self k),
      Complex.ofReal_zero, sub_zero, ← laplaceTransform_eq_complexLaplace, ih']
    ring

/-- Derivation of the rational Laplace transfer law $\mathbb{L}[x](s) = H(s)\mathbb{L}[g](s)$
from the linear constant-coefficient ODE (eq. (1)) with zero initial conditions (eqs. (3)--(4)).
-/
theorem laplaceTransform_ode_eq {n m : ℕ} (a b : ℕ → ℝ) (x g : ℝ → ℝ) (s : ℂ)
    (hx_cont : ∀ i < n, ContinuousOn (iteratedDeriv i x) (Ici 0))
    (hx_deriv : ∀ i < n, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv i x) (iteratedDeriv (i + 1) x t) t)
    (hx_int : ∀ i ≤ n, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv i x t : ℝ) : ℂ)) (Ioi 0))
    (hx_init : ∀ i < n, iteratedDeriv i x 0 = 0)
    (hg_cont : ∀ j < m, ContinuousOn (iteratedDeriv j g) (Ici 0))
    (hg_deriv : ∀ j < m, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g t) t)
    (hg_int : ∀ j ≤ m, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv j g t : ℝ) : ℂ)) (Ioi 0))
    (hg_init : ∀ j < m, iteratedDeriv j g 0 = 0)
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      (∑ i ∈ Finset.range (n + 1), a i * iteratedDeriv i x t) =
        ∑ j ∈ Finset.range (m + 1), b j * iteratedDeriv j g t) :
    (∑ i ∈ Finset.range (n + 1), (a i : ℂ) * s ^ i) * LaplaceTransform.laplaceTransform x s =
      (∑ j ∈ Finset.range (m + 1), (b j : ℂ) * s ^ j) * LaplaceTransform.laplaceTransform g s := by
  have hL_congr :
      LaplaceTransform.complexLaplace
          (fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
            (a i : ℂ) * ((iteratedDeriv i x t : ℝ) : ℂ)) s =
        LaplaceTransform.complexLaplace
          (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            (b j : ℂ) * ((iteratedDeriv j g t : ℝ) : ℂ)) s := by
    refine LaplaceTransform.complexLaplace_congr_Ioi fun t ht ↦ ?_
    have hc := congr_arg Complex.ofReal (hode t ht)
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hc
  have hsum_x :
      LaplaceTransform.complexLaplace
          (fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
            (a i : ℂ) * ((iteratedDeriv i x t : ℝ) : ℂ)) s =
        (∑ i ∈ Finset.range (n + 1), (a i : ℂ) * s ^ i) *
          LaplaceTransform.laplaceTransform x s := by
    rw [LaplaceTransform.complexLaplace_sum (Finset.range (n + 1)) _ (fun i hi ↦ ?_)]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [LaplaceTransform.complexLaplace_const_mul, ← laplaceTransform_eq_complexLaplace,
        laplaceTransform_iteratedDeriv_eq_of_zero_init i
          (fun k hk ↦ hx_cont k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
          (fun k hk ↦ hx_deriv k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
          (fun k hk ↦ hx_int k (le_trans hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
          (fun k hk ↦ hx_init k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))),
        mul_assoc]
    · have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hrew : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
          ((a i : ℂ) * ((iteratedDeriv i x t : ℝ) : ℂ))) =
          fun t : ℝ ↦ (a i : ℂ) *
            (Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv i x t : ℝ) : ℂ)) := by
        ext t; ring
      rw [hrew]
      exact (hx_int i hi').const_mul (a i : ℂ)
  have hsum_g :
      LaplaceTransform.complexLaplace
          (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            (b j : ℂ) * ((iteratedDeriv j g t : ℝ) : ℂ)) s =
        (∑ j ∈ Finset.range (m + 1), (b j : ℂ) * s ^ j) *
          LaplaceTransform.laplaceTransform g s := by
    rw [LaplaceTransform.complexLaplace_sum (Finset.range (m + 1)) _ (fun j hj ↦ ?_)]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [LaplaceTransform.complexLaplace_const_mul, ← laplaceTransform_eq_complexLaplace,
        laplaceTransform_iteratedDeriv_eq_of_zero_init j
          (fun k hk ↦ hg_cont k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
          (fun k hk ↦ hg_deriv k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
          (fun k hk ↦ hg_int k (le_trans hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
          (fun k hk ↦ hg_init k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))),
        mul_assoc]
    · have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrew : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
          ((b j : ℂ) * ((iteratedDeriv j g t : ℝ) : ℂ))) =
          fun t : ℝ ↦ (b j : ℂ) *
            (Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv j g t : ℝ) : ℂ)) := by
        ext t; ring
      rw [hrew]
      exact (hg_int j hj').const_mul (b j : ℂ)
  rw [← hsum_x, ← hsum_g, hL_congr]

/-- Equivalence of rational and factored transfer functions (eq. (4) and eq. (8)). -/
theorem rationalTransferFun_eq_factored {R : Type*} [Field R]
    (leadNum leadDen : R) (zeros poles : List R) (s : R) :
    rationalTransferFun
      (C leadNum * (zeros.map (fun ν ↦ X - C ν)).prod)
      (C leadDen * (poles.map (fun p ↦ X - C p)).prod) s =
      factoredTransferFun leadNum leadDen zeros poles s := by
  rw [rationalTransferFun_apply, factoredTransferFun_apply]
  have heval_list : ∀ (L : List R),
      ((L.map (fun a ↦ X - C a)).prod).eval s = (L.map (fun a ↦ s - a)).prod := by
    intro L; induction L with | nil => simp | cons a as ih => simp [eval_mul, eval_sub, ih]
  simp only [eval_mul, eval_C, heval_list]
  exact mul_div_mul_comm _ _ _ _

private lemma list_prod_mul_inverse_prod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (P : A) : ∀ (L : List R), (∀ p ∈ L, IsUnit (P - algebraMap R A p)) →
      (L.map (fun p ↦ P - algebraMap R A p)).prod *
        (L.map (fun p ↦ Ring.inverse (P - algebraMap R A p))).prod = 1
  | [], _ => by simp
  | p :: ps, hL => by
    simp only [List.map_cons, List.prod_cons]
    have hp : IsUnit (P - algebraMap R A p) := hL p (List.mem_cons_self ..)
    have hps := list_prod_mul_inverse_prod P ps fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have hcomm : Commute (P - algebraMap R A p)
        ((ps.map (fun q ↦ P - algebraMap R A q)).prod) := by
      refine Commute.list_prod_right _ _ fun y hy ↦ ?_
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      have h1 : P - algebraMap R A p = aeval P (X - C p) := by simp
      have h2 : P - algebraMap R A q = aeval P (X - C q) := by simp
      rw [commute_iff_eq, h1, h2, ← map_mul, mul_comm, map_mul]
    rw [← mul_assoc, hcomm.eq, mul_assoc ((ps.map _).prod),
      Ring.mul_inverse_cancel _ hp, mul_one, hps]

/-- Equivalence of rational and factored spectral transfer operators (eq. (7) and eq. (9))
in any unital algebra `A` over a field `R`. -/
theorem spectralRationalOp_eq_factored {R A : Type*} [Field R] [Ring A] [Algebra R A]
    (leadNum leadDen : R) (zeros poles : List R) (P : A) (hden : leadDen ≠ 0)
    (hunit_den : IsUnit (aeval P (C leadDen * (poles.map (fun p ↦ X - C p)).prod)))
    (hpoles : ∀ p ∈ poles, IsUnit (P - algebraMap R A p)) :
    spectralRationalOp
      (C leadNum * (zeros.map (fun ν ↦ X - C ν)).prod)
      (C leadDen * (poles.map (fun p ↦ X - C p)).prod) P Ring.inverse =
      spectralFactoredOp leadNum leadDen zeros poles P Ring.inverse := by
  rw [spectralRationalOp_def, spectralFactoredOp_def]
  have haeval_list : ∀ (L : List R),
      aeval P ((L.map (fun a ↦ X - C a)).prod) =
        (L.map (fun a ↦ P - algebraMap R A a)).prod := by
    intro L; induction L with | nil => simp | cons a as ih => simp [map_mul, map_sub, ih]
  have hnum_eq : aeval P (C leadNum * (zeros.map (fun ν ↦ X - C ν)).prod) =
      leadNum • (zeros.map (fun ν ↦ P - algebraMap R A ν)).prod := by
    rw [map_mul, aeval_C, haeval_list, Algebra.smul_def]
  have hden_eq : aeval P (C leadDen * (poles.map (fun p ↦ X - C p)).prod) =
      leadDen • (poles.map (fun p ↦ P - algebraMap R A p)).prod := by
    rw [map_mul, aeval_C, haeval_list, Algebra.smul_def]
  have hinv_den : Ring.inverse (aeval P (C leadDen * (poles.map (fun p ↦ X - C p)).prod)) =
      leadDen⁻¹ • (poles.map (fun p ↦ Ring.inverse (P - algebraMap R A p))).prod := by
    have hmul1 : aeval P (C leadDen * (poles.map (fun p ↦ X - C p)).prod) *
        (leadDen⁻¹ • (poles.map (fun p ↦ Ring.inverse (P - algebraMap R A p))).prod) = 1 := by
      rw [hden_eq, smul_mul_smul_comm, mul_inv_cancel₀ hden,
        list_prod_mul_inverse_prod P poles hpoles, one_smul]
    rw [← mul_one (Ring.inverse _), ← hmul1, Ring.inverse_mul_cancel_left _ _ hunit_den]
  rw [hinv_den, hnum_eq, smul_mul_smul_comm, inv_mul_eq_div]

/-- Spectral ODE operator equivalence (eq. (5) and eq. (7)): if $D(P) x = N(P) g$ and $D(P)$ is
invertible, then $x = W(P) g$. -/
theorem spectral_ode_op_eq {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module A M] (num den : R[X]) (P : A)
    (hden : IsUnit (aeval P den)) (x g : M) (hode : aeval P den • x = aeval P num • g) :
    x = spectralRationalOp num den P Ring.inverse • g := by
  rw [spectralRationalOp_def, mul_smul, ← hode, ← mul_smul,
    Ring.inverse_mul_cancel _ hden, one_smul]


end Papers.arxiv_2508_07206
