module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import PaperLib.Analysis.PositiveDefinite.EuclideanBoxMercer
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2504_06364.ClassicalIntensity
public import Papers.arxiv_2504_06364.MarkedLowRankKernels

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mercer Truncation, Discrete-Grid Kernel Rank, and Softplus Deep Kernels

Formalizes Section 3.2 (Mercer's theorem Eq. (3) and finite-rank asymmetric /
indefinite kernel decomposition Eq. (4)), the Section 3.3 discrete-grid temporal kernel
rank comparison, and Section 3.4 (Softplus MLP deep kernels) of Cheng, Dong, and Xie, *Deep
Spatio-temporal Point Processes: Advances and New Directions* (`arXiv:2504.06364v2`).

## Main declarations

- `Papers.arxiv_2504_06364.finiteRankKernel`, `posSemidef_finiteRankKernel_symm`,
  `exists_mercer_finiteRank_uniform_approx`, `exists_mercer_finiteRank_uniform_approx_box`,
  `generalKernelIntensity_finiteRankKernel_nonneg_iff`,
  `finiteRankKernel_asymmetric_inhibitory_witness`.
- `Papers.arxiv_2504_06364.syntheticLagFactor`, `syntheticTemporalKernel`,
  `syntheticReparamKernel`, `syntheticCausalKernelMatrix`, `syntheticReparamKernelMatrix`,
  `sin_onePointTwo_mul_nat_ne_zero`, `syntheticReparamKernelMatrix_rank`,
  `syntheticReparamKernelMatrix_rank_200`, `syntheticCausalKernelMatrix_rank`,
  `syntheticCausalKernelMatrix_rank_200`, `syntheticCausalKernelMatrix_rank_200_ne_197`,
  `exists_causal_completion_rank_lt`.
- `Papers.arxiv_2504_06364.softplusAffineLayer`, `softplusMLPTrunk`, `deepLinearHead`,
  `deepSpatioTemporalBasisKernel`, `softplusMLPTrunk_pos`, `continuous_softplusMLPTrunk`,
  `contDiff_softplusMLPTrunk`, `continuous_deepSpatioTemporalBasisKernel`,
  `contDiff_deepSpatioTemporalBasisKernel`, `deepSpatioTemporalBasisKernel_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`): Section 3.2
  (Eqs. (3)–(4), lines 312–342), Section 3.3 (lines 374–381), and
  Section 3.4 (lines 383–412).

## Formalization Notes

- Section 3.3 (line 380 of `arXiv:2504.06364v2`) reports rank $197$ for the $200 \times 200$
  zero-filled causal grid matrix of $k(t, t')$. Over exact real arithmetic, every subdiagonal
  entry at $t = t' + 1$ ($t' = 1, \ldots, 199$) is nonzero by `irrational_pi`, giving exact rank
  $N - 1 = 199$ (`syntheticCausalKernelMatrix_rank_200`,
  `syntheticCausalKernelMatrix_rank_200_ne_197`), whereas $197$ reflects numerical singular-value
  thresholding.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2504_06364

/-! ### 1. Mercer Expansion and Asymmetric/Indefinite Finite-Rank Kernels -/

section MercerFiniteRank

/-- Finite-rank asymmetric/indefinite kernel $k(x, x') = \sum_{r=1}^R \nu_r \psi_r(x) \phi_r(x')$
(Eq. (4), Section 3.2 of `arXiv:2504.06364v2`). -/
def finiteRankKernel {X : Type*} {R : ℕ} (ν : Fin R → ℝ) (ψ φ : Fin R → X → ℝ) (x x' : X) : ℝ :=
  ∑ r : Fin R, ν r * ψ r x * φ r x'
/-- Definitional unfolding of `finiteRankKernel`. -/
theorem finiteRankKernel_def {X : Type*} {R : ℕ} (ν : Fin R → ℝ) (ψ φ : Fin R → X → ℝ) :
    finiteRankKernel ν ψ φ = fun x x' ↦ ∑ r : Fin R, ν r * ψ r x * φ r x' := by rfl
@[simp, grind =] theorem finiteRankKernel_apply {X : Type*} {R : ℕ}
    (ν : Fin R → ℝ) (ψ φ : Fin R → X → ℝ) (x x' : X) :
    finiteRankKernel ν ψ φ x x' = ∑ r : Fin R, ν r * ψ r x * φ r x' := by rfl

private lemma finiteRankKernel_eq_sum_range {X : Type*} (R : ℕ)
    (ν : ℕ → ℝ) (ψ φ : ℕ → X → ℝ) (x x' : X) :
    finiteRankKernel (R := R) (fun r ↦ ν r) (fun r ↦ ψ r) (fun r ↦ φ r) x x' =
      ∑ r ∈ Finset.range R, ν r * ψ r x * φ r x' := by
  rw [finiteRankKernel_apply]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ ν r * ψ r x * φ r x') R

/-- Every symmetric `finiteRankKernel` with `ν r ≥ 0` induces positive semidefinite Gram matrices
on all finite point configurations `pts : Fin n → X`. -/
theorem posSemidef_finiteRankKernel_symm {X : Type*} {R : ℕ}
    {ν : Fin R → ℝ} (hν : ∀ r, 0 ≤ ν r) (φ : Fin R → X → ℝ) (n : ℕ) (pts : Fin n → X) :
    (Matrix.of fun i j ↦ finiteRankKernel ν φ φ (pts i) (pts j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
    finiteRankKernel_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, fun v ↦ ?_⟩
  have hquad : star v ⬝ᵥ ((Matrix.of fun i j ↦ finiteRankKernel ν φ φ (pts i) (pts j)) *ᵥ v) =
      ∑ r : Fin R, ν r * (∑ i : Fin n, v i * φ r (pts i)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, finiteRankKernel_apply,
      Pi.star_apply, star_trivial, sq, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hν r) (sq_nonneg _)

/-- **Mercer's theorem and uniform finite-rank kernel approximation** (Eqs. (3)–(4)):
on a compact metric space `(X, μ)` with finite open-positive Borel measure, any
continuous PSD kernel `K : C(X × X, ℝ)` admits eigenvalues `ν ≥ 0` and continuous eigenfunctions
`φ` orthonormal on `{r | ν r ≠ 0}` whose symmetric `finiteRankKernel` truncations converge
uniformly to `K` on `X × X` as `R → ∞`. -/
theorem exists_mercer_finiteRank_uniform_approx {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (pts : Fin n → X), (Matrix.of fun i j ↦ K (pts i, pts j)).PosSemidef) :
    ∃ (ν : ℕ → ℝ) (φ : ℕ → C(X, ℝ)),
      (∀ r, 0 ≤ ν r) ∧ (∀ r, ν r ≠ 0 → ‖(φ r).toLp 2 μ ℝ‖ = 1) ∧
      (Pairwise fun r s ↦ ⟪(φ r).toLp 2 μ ℝ, (φ s).toLp 2 μ ℝ⟫_ℝ = 0) ∧
      (∀ r x, ∫ x', K (x, x') * φ r x' ∂μ = ν r * φ r x) ∧
      (∀ x x', Summable fun r ↦ |ν r * φ r x * φ r x'|) ∧
      (∀ x x', K (x, x') = ∑' r, ν r * φ r x * φ r x') ∧
      TendstoUniformly (fun R (p : X × X) ↦
        finiteRankKernel (R := R) (fun r ↦ ν r) (fun r x ↦ φ r x) (fun r x' ↦ φ r x') p.1 p.2)
        K atTop := by
  obtain ⟨ν, φ, hν, _, _, _, _, horth_int, hnorm_sq, heig, hhasSum, hunif⟩ :=
    MeasureTheory.exists_mercer_expansion (μ := μ) hK_psd
  have hnorm : ∀ r, ν r ≠ 0 → ‖(φ r).toLp 2 μ ℝ‖ = 1 := fun r hr ↦ by
    have hsq : ‖(φ r).toLp 2 μ ℝ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun x ↦ ⟪(φ r).toLp 2 μ ℝ x, (φ r).toLp 2 μ ℝ x⟫_ℝ) =ᵐ[μ]
          fun x ↦ (φ r x) ^ 2 := by
        filter_upwards [(φ r).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hcongr, hnorm_sq r (lt_of_le_of_ne (hν r) hr.symm)]
    nlinarith [norm_nonneg ((φ r).toLp 2 μ ℝ)]
  have horth : Pairwise fun r s ↦ ⟪(φ r).toLp 2 μ ℝ, (φ s).toLp 2 μ ℝ⟫_ℝ = 0 := by
    intro r s hrs
    rw [L2.inner_def]
    have hcongr : (fun x ↦ ⟪(φ r).toLp 2 μ ℝ x, (φ s).toLp 2 μ ℝ x⟫_ℝ) =ᵐ[μ]
        fun x ↦ φ r x * φ s x := by
      filter_upwards [(φ r).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        (φ s).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hxr hxs
      rw [hxr, hxs, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hcongr, horth_int r s hrs]
  have habs : ∀ x x', Summable fun r ↦ |ν r * φ r x * φ r x'| := fun x x' ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ ?_)
      (((hhasSum x x).summable.add (hhasSum x' x').summable).mul_left (1 / 2))
    have hsq_le : 2 * |φ r x| * |φ r x'| ≤ (φ r x) ^ 2 + (φ r x') ^ 2 := by
      have := sq_nonneg (|φ r x| - |φ r x'|)
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    calc |ν r * φ r x * φ r x'|
        = ν r * (|φ r x| * |φ r x'|) := by
            rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (hν r)]
      _ ≤ ν r * (((φ r x) ^ 2 + (φ r x') ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (hν r)
      _ = 1 / 2 * (ν r * φ r x * φ r x + ν r * φ r x' * φ r x') := by ring
  refine ⟨ν, φ, hν, hnorm, horth, heig, habs, fun x x' ↦ (hhasSum x x').tsum_eq.symm, ?_⟩
  rwa [show (fun R (p : X × X) ↦
      finiteRankKernel (R := R) (fun r ↦ ν r) (fun r x ↦ φ r x) (fun r x' ↦ φ r x') p.1 p.2) =
    fun R (p : X × X) ↦ ∑ r ∈ Finset.range R, ν r * φ r p.1 * φ r p.2 by
      ext R p
      exact finiteRankKernel_eq_sum_range R ν (fun r x ↦ φ r x) (fun r x' ↦ φ r x') p.1 p.2]

/-- Specialization of `exists_mercer_finiteRank_uniform_approx` to compact coordinate boxes
`Convex.euclideanBox a b` (`∀ i, a i < b i`) in `EuclideanSpace ℝ ι`. -/
theorem exists_mercer_finiteRank_uniform_approx_box {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i)
    {K : C(Convex.euclideanBox a b × Convex.euclideanBox a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (pts : Fin n → Convex.euclideanBox a b),
      (Matrix.of fun i j ↦ K (pts i, pts j)).PosSemidef) :
    let μ := Measure.comap
      (Subtype.val : Convex.euclideanBox a b → EuclideanSpace ℝ ι) volume
    ∃ (ν : ℕ → ℝ) (φ : ℕ → C(Convex.euclideanBox a b, ℝ)),
      (∀ r, 0 ≤ ν r) ∧ (∀ r, ν r ≠ 0 → ‖(φ r).toLp 2 μ ℝ‖ = 1) ∧
      (Pairwise fun r s ↦ ⟪(φ r).toLp 2 μ ℝ, (φ s).toLp 2 μ ℝ⟫_ℝ = 0) ∧
      (∀ r x, ∫ x', K (x, x') * φ r x' ∂μ = ν r * φ r x) ∧
      (∀ x x', Summable fun r ↦ |ν r * φ r x * φ r x'|) ∧
      (∀ x x', K (x, x') = ∑' r, ν r * φ r x * φ r x') ∧
      TendstoUniformly
        (fun R (p : Convex.euclideanBox a b × Convex.euclideanBox a b) ↦
          finiteRankKernel (R := R) (fun r ↦ ν r) (fun r x ↦ φ r x) (fun r x' ↦ φ r x') p.1 p.2)
        K atTop := by
  have := MeasureTheory.isOpenPosMeasure_comap_subtype_euclideanBox hab
  exact exists_mercer_finiteRank_uniform_approx hK_psd

/-- Exact baseline dominance condition ensuring `0 ≤ generalKernelIntensity` for an arbitrary
asymmetric/indefinite `finiteRankKernel` (Section 3.2, lines 337–338). -/
theorem generalKernelIntensity_finiteRankKernel_nonneg_iff {X : Type*} {n R : ℕ}
    (timeOf : X → ℝ) (μ : X → ℝ) (ν : Fin R → ℝ) (ψ φ : Fin R → X → ℝ)
    (events : Fin n → X) (x : X) :
    0 ≤ generalKernelIntensity timeOf μ (finiteRankKernel ν ψ φ) events x ↔
      -(∑ j ∈ Finset.univ.filter (fun j ↦ timeOf (events j) < timeOf x),
          finiteRankKernel ν ψ φ x (events j)) ≤ μ x := by
  rw [generalKernelIntensity_apply]; constructor <;> intro h <;> linarith

/-- **Asymmetric and inhibitory finite-rank kernel witness on `[0, 1]`** (lines 325–338): explicit
rank-`2` kernel (`ν ≥ 0`, `ψ ≠ φ`) exhibiting asymmetry (`k x y ≠ k y x`) and causal inhibition
(`y < x` with `k x y < 0`) while `generalKernelIntensity` stays nonnegative everywhere. -/
theorem finiteRankKernel_asymmetric_inhibitory_witness :
    ∃ (ν : Fin 2 → ℝ) (ψ φ : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ)
      (x y : Set.Icc (0 : ℝ) 1) (events : Fin 1 → Set.Icc (0 : ℝ) 1),
      (∀ r, 0 ≤ ν r) ∧ (y : ℝ) < (x : ℝ) ∧
      finiteRankKernel ν ψ φ x y ≠ finiteRankKernel ν ψ φ y x ∧
      finiteRankKernel ν ψ φ x y < 0 ∧
      (∀ z : Set.Icc (0 : ℝ) 1, 0 ≤ generalKernelIntensity Subtype.val (fun _ ↦ (1 : ℝ))
        (finiteRankKernel ν ψ φ) events z) := by
  let ν : Fin 2 → ℝ := ![1, 2]; let ψ : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ := ![Subtype.val, fun _ ↦ 1]
  let φ : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ := ![fun _ ↦ 1, fun v ↦ -(v : ℝ)]
  let x : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  have hval (u v : Set.Icc (0 : ℝ) 1) : finiteRankKernel ν ψ φ u v = (u : ℝ) - 2 * (v : ℝ) := by
    simp only [finiteRankKernel_apply, Fin.sum_univ_two, Fin.isValue, ν, ψ, φ,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨ν, ψ, φ, x, y, fun _ ↦ y, fun r ↦ by fin_cases r <;> norm_num [ν], by norm_num [x, y],
    by rw [hval, hval]; norm_num [x, y], by rw [hval]; norm_num [x, y], fun z ↦ ?_⟩
  rw [generalKernelIntensity_apply]
  by_cases hz : (y : ℝ) < (z : ℝ)
  · rw [show (Finset.univ.filter fun _ : Fin 1 ↦ (y : ℝ) < (z : ℝ)) = Finset.univ by
      ext; simp [hz], Fin.sum_univ_one, hval z y]
    change (0 : ℝ) ≤ 1 + ((z : ℝ) - 2 * (3 / 4 : ℝ))
    change (3 / 4 : ℝ) < (z : ℝ) at hz; linarith
  · rw [show (Finset.univ.filter fun _ : Fin 1 ↦ (y : ℝ) < (z : ℝ)) = ∅ by
      ext; simp [hz], Finset.sum_empty]; norm_num

end MercerFiniteRank

/-! ### 2. Discrete-Grid Rank Analysis for the Section 3.3 Synthetic Temporal Kernel -/

section SyntheticGridRank

/-- Lag factor $g(\tau) = \sin(2\tau) e^{-0.5\tau} / (1 + e^{5(\tau - 3)})$ (lines 376–379). -/
def syntheticLagFactor (τ : ℝ) : ℝ :=
  Real.sin (2 * τ) * Real.exp (-0.5 * τ) / (1 + Real.exp (5 * (τ - 3)))
/-- Definitional unfolding of `syntheticLagFactor`. -/
theorem syntheticLagFactor_def : syntheticLagFactor =
    fun τ ↦ Real.sin (2 * τ) * Real.exp (-0.5 * τ) / (1 + Real.exp (5 * (τ - 3))) := by rfl
@[simp, grind =] theorem syntheticLagFactor_apply (τ : ℝ) : syntheticLagFactor τ =
    Real.sin (2 * τ) * Real.exp (-0.5 * τ) / (1 + Real.exp (5 * (τ - 3))) := by rfl

/-- Causal synthetic temporal kernel $k(t, t') = 0.3 \sin(1.2 t') g(t - t')$ for $t' < t$,
zero-filled on $t \le t'$ (Section 3.3, lines 376–381). -/
def syntheticTemporalKernel (t t' : ℝ) : ℝ :=
  if t' < t then 0.3 * Real.sin (1.2 * t') * syntheticLagFactor (t - t') else 0
/-- Definitional unfolding of `syntheticTemporalKernel`. -/
theorem syntheticTemporalKernel_def : syntheticTemporalKernel = fun t t' ↦
    if t' < t then 0.3 * Real.sin (1.2 * t') * syntheticLagFactor (t - t') else 0 := by rfl
@[simp, grind =] theorem syntheticTemporalKernel_apply (t t' : ℝ) : syntheticTemporalKernel t t' =
    if t' < t then 0.3 * Real.sin (1.2 * t') * syntheticLagFactor (t - t') else 0 := by rfl

/-- Reparameterized synthetic temporal kernel $k_{\mathrm{reparam}}(t', \tau) =
0.3 \sin(1.2 t') g(\tau)$ (Section 3.3, line 380). -/
def syntheticReparamKernel (t' τ : ℝ) : ℝ := 0.3 * Real.sin (1.2 * t') * syntheticLagFactor τ
/-- Definitional unfolding of `syntheticReparamKernel`. -/
theorem syntheticReparamKernel_def :
    syntheticReparamKernel = fun t' τ ↦ 0.3 * Real.sin (1.2 * t') * syntheticLagFactor τ := by rfl
@[simp, grind =] theorem syntheticReparamKernel_apply (t' τ : ℝ) :
    syntheticReparamKernel t' τ = 0.3 * Real.sin (1.2 * t') * syntheticLagFactor τ := by rfl

/-- Agreement of `syntheticTemporalKernel` and `syntheticReparamKernel` when `t' < t`. -/
theorem syntheticTemporalKernel_eq_reparam_of_lt {t t' : ℝ} (ht : t' < t) :
    syntheticTemporalKernel t t' = syntheticReparamKernel t' (t - t') := by simp [ht]

/-- `syntheticReparamKernel t' (t - t')` is a rank-$(1, 1)$ `spatioTemporalLowRankKernel`. -/
theorem syntheticReparamKernel_eq_spatioTemporalLowRankKernel (t' t : ℝ) :
    syntheticReparamKernel t' (t - t') =
      spatioTemporalLowRankKernel (S := Unit) (L := 1) (R := 1) (fun _ _ ↦ 0.3)
        (fun _ u ↦ Real.sin (1.2 * u)) (fun _ ↦ syntheticLagFactor)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) t' t () () := by simp [spatioTemporalLowRankKernel_apply]

/-- `syntheticTemporalKernel` is a rank-$(1, 1)$ `causalSpatioTemporalLowRankKernel` on `Unit`. -/
theorem syntheticTemporalKernel_eq_causalSpatioTemporalLowRankKernel (t t' : ℝ) :
    syntheticTemporalKernel t t' =
      causalSpatioTemporalLowRankKernel (S := Unit) (L := 1) (R := 1) (fun _ _ ↦ 0.3)
        (fun _ u ↦ Real.sin (1.2 * u)) (fun _ ↦ syntheticLagFactor)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) t' t () () := by
  rw [causalSpatioTemporalLowRankKernel_apply,
    ← syntheticReparamKernel_eq_spatioTemporalLowRankKernel]; simp

/-- Zero-filled $N \times N$ matrix of `syntheticTemporalKernel` on $\{1, \ldots, N\}$. -/
def syntheticCausalKernelMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ syntheticTemporalKernel ((i : ℕ) + 1) ((j : ℕ) + 1)
/-- Definitional unfolding of `syntheticCausalKernelMatrix`. -/
theorem syntheticCausalKernelMatrix_def (N : ℕ) : syntheticCausalKernelMatrix N =
    Matrix.of fun i j : Fin N ↦ syntheticTemporalKernel ((i : ℕ) + 1) ((j : ℕ) + 1) := by rfl
@[simp, grind =] theorem syntheticCausalKernelMatrix_apply (N : ℕ) (i j : Fin N) :
    syntheticCausalKernelMatrix N i j =
      syntheticTemporalKernel ((i : ℕ) + 1) ((j : ℕ) + 1) := by rfl

/-- $N \times N$ matrix of `syntheticReparamKernel` on $t', \tau \in \{1, \ldots, N\}$. -/
def syntheticReparamKernelMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ syntheticReparamKernel ((i : ℕ) + 1) ((j : ℕ) + 1)
/-- Definitional unfolding of `syntheticReparamKernelMatrix`. -/
theorem syntheticReparamKernelMatrix_def (N : ℕ) : syntheticReparamKernelMatrix N =
    Matrix.of fun i j : Fin N ↦ syntheticReparamKernel ((i : ℕ) + 1) ((j : ℕ) + 1) := by rfl
@[simp, grind =] theorem syntheticReparamKernelMatrix_apply (N : ℕ) (i j : Fin N) :
    syntheticReparamKernelMatrix N i j =
      syntheticReparamKernel ((i : ℕ) + 1) ((j : ℕ) + 1) := by rfl

/-- For every integer $n \ge 1$, $\sin(1.2 n) \ne 0$ by `irrational_pi`. -/
theorem sin_onePointTwo_mul_nat_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    Real.sin (1.2 * (n : ℝ)) ≠ 0 := by
  intro hsin; obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hk_ne : k ≠ 0 := by rintro rfl; simp only [Int.cast_zero, zero_mul] at hk; linarith
  have h5k_ne : (5 * (k : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hk_ne)
  exact irrational_pi
    ⟨6 * (n : ℚ) / (5 * (k : ℚ)), by push_cast; rw [div_eq_iff h5k_ne]; linarith⟩

/-- Strict positivity of `syntheticLagFactor 1` ($\sin 2 > 0$ since $0 < 2 < \pi$). -/
theorem syntheticLagFactor_one_pos : 0 < syntheticLagFactor 1 := by
  rw [syntheticLagFactor_apply, mul_one]
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    (by linarith [Real.pi_gt_three])) (Real.exp_pos _)) (by positivity)

/-- Nonvanishing of `syntheticLagFactor 1`. -/
theorem syntheticLagFactor_one_ne_zero : syntheticLagFactor 1 ≠ 0 :=
  syntheticLagFactor_one_pos.ne'

private lemma syntheticLagFactor_two_ne_zero : syntheticLagFactor 2 ≠ 0 := by
  rw [syntheticLagFactor_apply]
  have hsub := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 Real.pi_lt_four)
    (by linarith [Real.pi_gt_three] : (4 : ℝ) - Real.pi < Real.pi)
  rw [Real.sin_sub_pi] at hsub
  have hsin4 : Real.sin (2 * 2) < 0 := by rw [show (2 : ℝ) * 2 = 4 by norm_num]; linarith
  exact div_ne_zero (mul_ne_zero hsin4.ne (Real.exp_pos _).ne') (by positivity)

private lemma one_le_rank_of_entry_ne_zero {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) (hij : A i j ≠ 0) : 1 ≤ A.rank := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix (fun _ ↦ i) (fun _ ↦ j)
  have hS : S.rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero (A := S) (by simpa [S, Matrix.det_fin_one] using hij)
  exact hS ▸ Matrix.rank_submatrix_le A (fun _ ↦ i) (fun _ ↦ j)

/-- For all $N \ge 1$, the reparameterized grid matrix `syntheticReparamKernelMatrix N` has exact
rank $1$. -/
theorem syntheticReparamKernelMatrix_rank {N : ℕ} (hN : 1 ≤ N) :
    (syntheticReparamKernelMatrix N).rank = 1 := by
  have hfac : syntheticReparamKernelMatrix N =
      Matrix.vecMulVec (fun i : Fin N ↦ 0.3 * Real.sin (1.2 * ((i : ℕ) + 1)))
        (fun j : Fin N ↦ syntheticLagFactor ((j : ℕ) + 1)) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  let i₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  have hne : syntheticReparamKernelMatrix N i₀ i₀ ≠ 0 := by
    simp only [syntheticReparamKernelMatrix_apply, syntheticReparamKernel_apply, i₀,
      Nat.cast_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (by simpa using sin_onePointTwo_mul_nat_ne_zero (le_refl 1))) syntheticLagFactor_one_ne_zero
  exact le_antisymm (hfac ▸ Matrix.rank_vecMulVec_le _ _)
    (one_le_rank_of_entry_ne_zero _ i₀ i₀ hne)

/-- On the $200 \times 200$ grid, `syntheticReparamKernelMatrix 200` has rank $1$. -/
theorem syntheticReparamKernelMatrix_rank_200 : (syntheticReparamKernelMatrix 200).rank = 1 :=
  syntheticReparamKernelMatrix_rank (by decide)

/-- Exact algebraic rank `(syntheticCausalKernelMatrix N).rank = N - 1` for every `N : ℕ`. -/
theorem syntheticCausalKernelMatrix_rank (N : ℕ) :
    (syntheticCausalKernelMatrix N).rank = N - 1 := by
  rcases N with _ | m
  · exact Nat.eq_zero_of_le_zero (Matrix.rank_le_width _)
  · simp only [Nat.add_sub_cancel]
    have hrow0 : (syntheticCausalKernelMatrix (m + 1)).row 0 = 0 := by
      ext j; simp [Matrix.row_apply, syntheticCausalKernelMatrix_apply,
        syntheticTemporalKernel_apply]
    let s₀ : Finset (Fin (m + 1)) := Finset.univ.erase 0
    have hle : (syntheticCausalKernelMatrix (m + 1)).rank ≤ m := by
      refine (Matrix.rank_le_card_of_support_subset _ s₀ fun i hi ↦ ?_).trans_eq (by simp [s₀])
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩)
      rintro rfl; exact Function.mem_support.1 hi hrow0
    let S : Matrix (Fin m) (Fin m) ℝ :=
      (syntheticCausalKernelMatrix (m + 1)).submatrix Fin.succ Fin.castSucc
    have hS_lower : S.IsLowerTriangular := fun a b hab ↦ by
      have hab' : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt (OrderDual.toDual_lt_toDual.1 hab)
      have hnotlt : ¬ (((b : ℕ) : ℝ) + 1 < (((a : ℕ) + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
      simp only [S, Matrix.submatrix_apply, syntheticCausalKernelMatrix_apply,
        syntheticTemporalKernel_apply, Fin.val_succ, Fin.val_castSucc, ite_eq_right_iff]
      exact fun hlt ↦ absurd hlt hnotlt
    have hS_diag : ∀ a : Fin m, S.diag a ≠ 0 := fun a ↦ by
      simp only [Matrix.diag_apply, S, Matrix.submatrix_apply, syntheticCausalKernelMatrix_apply,
        syntheticTemporalKernel_apply, Fin.val_succ, Fin.val_castSucc]
      rw [ite_eq_left (by push_cast; linarith),
        show (((a : ℕ) + 1 : ℕ) : ℝ) + 1 - (((a : ℕ) : ℝ) + 1) = 1 by push_cast; ring]
      have hsin : Real.sin (1.2 * (((a : ℕ) : ℝ) + 1)) ≠ 0 := by
        rw [(Nat.cast_add_one (a : ℕ)).symm]
        exact sin_onePointTwo_mul_nat_ne_zero (Nat.succ_le_succ (Nat.zero_le _))
      exact mul_ne_zero (mul_ne_zero (by norm_num) hsin) syntheticLagFactor_one_ne_zero
    have hS_rank : S.rank = m := by
      simpa using Matrix.rank_of_det_ne_zero (hS_lower.det_ne_zero_iff.2 hS_diag)
    exact le_antisymm hle
      (hS_rank.symm.trans_le (Matrix.rank_submatrix_le _ Fin.succ Fin.castSucc))

/-- On the $200 \times 200$ grid, `syntheticCausalKernelMatrix 200` has exact rank $199$. -/
theorem syntheticCausalKernelMatrix_rank_200 : (syntheticCausalKernelMatrix 200).rank = 199 :=
  syntheticCausalKernelMatrix_rank 200

/-- Over exact real arithmetic, `(syntheticCausalKernelMatrix 200).rank = 199 ≠ 197`. -/
theorem syntheticCausalKernelMatrix_rank_200_ne_197 :
    (syntheticCausalKernelMatrix 200).rank ≠ 197 := by
  rw [syntheticCausalKernelMatrix_rank_200]; decide

/-- **Causal matrix completion rank-reduction witness** (lines 380–381): on $N = 3$,
`syntheticCausalKernelMatrix 3` has rank $2$, and filling the unspecified $t \le t'$ entries
produces a rank-$1$ matrix `M` agreeing with `syntheticCausalKernelMatrix 3` on all `j < i`. -/
theorem exists_causal_completion_rank_lt :
    (syntheticCausalKernelMatrix 3).rank = 2 ∧
      ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j : Fin 3, j < i → M i j = syntheticCausalKernelMatrix 3 i j) ∧
        M.rank = 1 ∧ M.rank < (syntheticCausalKernelMatrix 3).rank := by
  have hrank3 : (syntheticCausalKernelMatrix 3).rank = 2 := syntheticCausalKernelMatrix_rank 3
  let s₀ : ℝ := 0.3 * Real.sin (1.2 * 1); let s₁ : ℝ := 0.3 * Real.sin (1.2 * 2)
  let g₁ : ℝ := syntheticLagFactor 1; let g₂ : ℝ := syntheticLagFactor 2
  let w : Fin 3 → ℝ := fun i ↦ if (i : ℕ) = 1 then g₁ else if (i : ℕ) = 2 then g₂ else 0
  let v : Fin 3 → ℝ := fun j ↦ if (j : ℕ) = 0 then s₀ else if (j : ℕ) = 1 then s₁ * g₁ / g₂ else 0
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec w v
  have hg₂ : g₂ ≠ 0 := syntheticLagFactor_two_ne_zero
  have hagree : ∀ i j : Fin 3, j < i → M i j = syntheticCausalKernelMatrix 3 i j := by
    intro i j hij; fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · simp only [M, Matrix.vecMulVec_apply, w, v, ↓reduceIte, syntheticCausalKernelMatrix_apply,
        Nat.cast_one, Nat.cast_zero, zero_add, syntheticTemporalKernel_apply]
      rw [ite_eq_left (by norm_num), show (1 : ℝ) + 1 - 1 = 1 by ring]; dsimp only [s₀, g₁]; ring
    · simp only [M, Matrix.vecMulVec_apply, w, v, OfNat.ofNat_ne_one, ↓reduceIte,
        syntheticCausalKernelMatrix_apply, Nat.cast_ofNat, Nat.cast_zero, zero_add,
        syntheticTemporalKernel_apply]
      rw [ite_eq_left (by norm_num), show (2 : ℝ) + 1 - 1 = 2 by ring]; dsimp only [s₀, g₂]; ring
    · simp only [M, Matrix.vecMulVec_apply, w, v, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte,
        syntheticCausalKernelMatrix_apply, Nat.cast_ofNat, Nat.cast_one,
        syntheticTemporalKernel_apply]
      rw [ite_eq_left (by norm_num), show (2 : ℝ) + 1 - (1 + 1) = 1 by ring,
        show (1 : ℝ) + 1 = 2 by ring]; dsimp only [s₁, g₁]; field_simp [hg₂]
  have hM10 : M 1 0 ≠ 0 := by
    rw [hagree 1 0 (by decide)]
    simp only [syntheticCausalKernelMatrix_apply, Fin.val_one, Fin.val_zero, Nat.cast_one,
      Nat.cast_zero, zero_add, syntheticTemporalKernel_apply]
    rw [ite_eq_left (by norm_num), show (1 : ℝ) + 1 - 1 = 1 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (by simpa using sin_onePointTwo_mul_nat_ne_zero (le_refl 1))) syntheticLagFactor_one_ne_zero
  have hMrank : M.rank = 1 :=
    le_antisymm (Matrix.rank_vecMulVec_le w v) (one_le_rank_of_entry_ne_zero M 1 0 hM10)
  exact ⟨hrank3, M, hagree, hMrank, by omega⟩

end SyntheticGridRank

/-! ### 3. Neural Network-Based Softplus Deep Kernels (Section 3.4) -/

section SoftplusDeepKernel

private lemma contDiff_softplus : ContDiff ℝ (⊤ : ℕ∞) Real.softplus := by
  rw [show Real.softplus = Real.rescaledSoftplus 1 from
    funext fun z ↦ (Real.rescaledSoftplus_one z).symm]
  exact Real.contDiff_rescaledSoftplus 1

/-- Single Softplus hidden layer $x \mapsto \mathrm{softplus}(W x + b)$ using `Real.softplus`. -/
def softplusAffineLayer {ι κ : Type*} [Fintype ι]
    (W : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) : κ → ℝ :=
  fun k ↦ Real.softplus ((W *ᵥ x) k + b k)
/-- Definitional unfolding of `softplusAffineLayer`. -/
theorem softplusAffineLayer_def {ι κ : Type*} [Fintype ι] (W : Matrix κ ι ℝ) (b : κ → ℝ) :
    softplusAffineLayer W b = fun x k ↦ Real.softplus ((W *ᵥ x) k + b k) := by rfl
@[simp, grind =] theorem softplusAffineLayer_apply {ι κ : Type*} [Fintype ι]
    (W : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) (k : κ) :
    softplusAffineLayer W b x k = Real.softplus ((W *ᵥ x) k + b k) := by rfl

private lemma contDiff_softplusAffineLayer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι ℝ) (b : κ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (softplusAffineLayer W b) := by
  refine contDiff_pi.2 fun k ↦ contDiff_softplus.comp ?_
  rw [show (fun x : ι → ℝ ↦ (W *ᵥ x) k + b k) = fun x ↦ (∑ j : ι, W k j * x j) + b k by
    ext x; simp [Matrix.mulVec, dotProduct]]
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j)).add contDiff_const

/-- Multi-layer Softplus MLP feature trunk mapping `(ι → ℝ)` into hidden space `(H → ℝ)` via an
input Softplus layer `(W₀, b₀)` followed by `D` hidden Softplus layers `(W, b)` (line 394). -/
def softplusMLPTrunk {ι H : Type*} [Fintype ι] [Fintype H] :
    ∀ {D : ℕ}, Matrix H ι ℝ → (H → ℝ) →
      (Fin D → Matrix H H ℝ) → (Fin D → H → ℝ) → (ι → ℝ) → (H → ℝ)
  | 0, W₀, b₀, _, _, x => softplusAffineLayer W₀ b₀ x
  | D + 1, W₀, b₀, W, b, x =>
      softplusAffineLayer (W (Fin.last D)) (b (Fin.last D))
        (softplusMLPTrunk W₀ b₀ (W ∘ Fin.castSucc) (b ∘ Fin.castSucc) x)
/-- Base-depth (`D = 0`) definitional identity for `softplusMLPTrunk`. -/
theorem softplusMLPTrunk_def {ι H : Type*} [Fintype ι] [Fintype H]
    (W₀ : Matrix H ι ℝ) (b₀ : H → ℝ) (W : Fin 0 → Matrix H H ℝ) (b : Fin 0 → H → ℝ) :
    softplusMLPTrunk W₀ b₀ W b = softplusAffineLayer W₀ b₀ := by rfl
@[simp, grind =] theorem softplusMLPTrunk_zero {ι H : Type*} [Fintype ι] [Fintype H]
    (W₀ : Matrix H ι ℝ) (b₀ : H → ℝ) (W : Fin 0 → Matrix H H ℝ) (b : Fin 0 → H → ℝ) (x : ι → ℝ) :
    softplusMLPTrunk W₀ b₀ W b x = softplusAffineLayer W₀ b₀ x := by rfl
@[simp, grind =] theorem softplusMLPTrunk_succ {ι H : Type*} [Fintype ι] [Fintype H] {D : ℕ}
    (W₀ : Matrix H ι ℝ) (b₀ : H → ℝ)
    (W : Fin (D + 1) → Matrix H H ℝ) (b : Fin (D + 1) → H → ℝ) (x : ι → ℝ) :
    softplusMLPTrunk W₀ b₀ W b x =
      softplusAffineLayer (W (Fin.last D)) (b (Fin.last D))
        (softplusMLPTrunk W₀ b₀ (W ∘ Fin.castSucc) (b ∘ Fin.castSucc) x) := by rfl

/-- Strict positivity of every hidden coordinate `h : H` of `softplusMLPTrunk`. -/
theorem softplusMLPTrunk_pos {ι H : Type*} [Fintype ι] [Fintype H] {D : ℕ}
    (W₀ : Matrix H ι ℝ) (b₀ : H → ℝ)
    (W : Fin D → Matrix H H ℝ) (b : Fin D → H → ℝ) (x : ι → ℝ) (h : H) :
    0 < softplusMLPTrunk W₀ b₀ W b x h := by cases D <;> exact Real.softplus_pos _

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `softplusMLPTrunk` via `Real.rescaledSoftplus_one` and
`Real.contDiff_rescaledSoftplus`. -/
theorem contDiff_softplusMLPTrunk {ι H : Type*} [Fintype ι] [Fintype H] {D : ℕ}
    (W₀ : Matrix H ι ℝ) (b₀ : H → ℝ) (W : Fin D → Matrix H H ℝ) (b : Fin D → H → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (softplusMLPTrunk W₀ b₀ W b) := by
  induction D with
  | zero => exact contDiff_softplusAffineLayer W₀ b₀
  | succ D ih =>
      exact (contDiff_softplusAffineLayer (W (Fin.last D)) (b (Fin.last D))).comp
        (ih (W ∘ Fin.castSucc) (b ∘ Fin.castSucc))

/-- Continuity of `softplusMLPTrunk` for any hidden depth `D`. -/
theorem continuous_softplusMLPTrunk {ι H : Type*} [Fintype ι] [Fintype H] {D : ℕ}
    (W₀ : Matrix H ι ℝ) (b₀ : H → ℝ) (W : Fin D → Matrix H H ℝ) (b : Fin D → H → ℝ) :
    Continuous (softplusMLPTrunk W₀ b₀ W b) :=
  (contDiff_softplusMLPTrunk W₀ b₀ W b).continuous

/-- Unbounded linear readout head $h \mapsto w \cdot h + c$ (Section 3.4, line 394). -/
def deepLinearHead {H : Type*} [Fintype H] (w : H → ℝ) (c : ℝ) (h : H → ℝ) : ℝ := w ⬝ᵥ h + c
/-- Definitional unfolding of `deepLinearHead`. -/
theorem deepLinearHead_def {H : Type*} [Fintype H] (w : H → ℝ) (c : ℝ) :
    deepLinearHead w c = fun h ↦ w ⬝ᵥ h + c := by rfl
@[simp, grind =] theorem deepLinearHead_apply {H : Type*} [Fintype H]
    (w : H → ℝ) (c : ℝ) (h : H → ℝ) : deepLinearHead w c h = w ⬝ᵥ h + c := by rfl

private lemma contDiff_deepLinearHead {H : Type*} [Fintype H] (w : H → ℝ) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (deepLinearHead w c) := by
  rw [show deepLinearHead w c = fun h : H → ℝ ↦ (∑ i : H, w i * h i) + c by
    ext h; simp [deepLinearHead_apply, dotProduct]]
  exact (ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : H ↦ ℝ) i)).add contDiff_const

section DeepBasisKernel

variable {d L R : ℕ} {Ht Hs : Type*} [Fintype Ht] [Fintype Hs] {Dt Ds : ℕ}
  (α : Fin L → Fin R → ℝ) (Wt₀ : Matrix Ht (Fin 1) ℝ) (bt₀ : Ht → ℝ)
  (Wt : Fin Dt → Matrix Ht Ht ℝ) (bt : Fin Dt → Ht → ℝ)
  (Ws₀ : Matrix Hs (Fin d) ℝ) (bs₀ : Hs → ℝ)
  (Ws : Fin Ds → Matrix Hs Hs ℝ) (bs : Fin Ds → Hs → ℝ)
  (wψ : Fin L → Ht → ℝ) (cψ : Fin L → ℝ) (wφ : Fin L → Ht → ℝ) (cφ : Fin L → ℝ)
  (wu : Fin R → Hs → ℝ) (cu : Fin R → ℝ) (wv : Fin R → Hs → ℝ) (cv : Fin R → ℝ)

/-- Neural network-based low-rank spatio-temporal deep kernel (Section 3.4, lines 383–397):
shared temporal and spatial multi-layer Softplus trunks feed $2(L + R)$ linear readout heads
$(\psi_l, \varphi_l)_{l < L}$ and $(u_r, v_r)_{r < R}$ via `spatioTemporalLowRankKernel`. -/
def deepSpatioTemporalBasisKernel (t' t : ℝ) (s' s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spatioTemporalLowRankKernel α
    (fun l τ ↦ deepLinearHead (wψ l) (cψ l) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]))
    (fun l τ ↦ deepLinearHead (wφ l) (cφ l) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]))
    (fun r x ↦ deepLinearHead (wu r) (cu r)
      (softplusMLPTrunk Ws₀ bs₀ Ws bs (EuclideanSpace.equiv (Fin d) ℝ x)))
    (fun r x ↦ deepLinearHead (wv r) (cv r)
      (softplusMLPTrunk Ws₀ bs₀ Ws bs (EuclideanSpace.equiv (Fin d) ℝ x))) t' t s' s
/-- Definitional unfolding of `deepSpatioTemporalBasisKernel`. -/
theorem deepSpatioTemporalBasisKernel_def :
    deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs wψ cψ wφ cφ wu cu wv cv =
      fun t' t s' s ↦ spatioTemporalLowRankKernel α
        (fun l τ ↦ deepLinearHead (wψ l) (cψ l) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]))
        (fun l τ ↦ deepLinearHead (wφ l) (cφ l) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]))
        (fun r x ↦ deepLinearHead (wu r) (cu r)
          (softplusMLPTrunk Ws₀ bs₀ Ws bs (EuclideanSpace.equiv (Fin d) ℝ x)))
        (fun r x ↦ deepLinearHead (wv r) (cv r)
          (softplusMLPTrunk Ws₀ bs₀ Ws bs (EuclideanSpace.equiv (Fin d) ℝ x))) t' t s' s := by rfl
@[simp, grind =] theorem deepSpatioTemporalBasisKernel_apply
    (t' t : ℝ) (s' s : EuclideanSpace ℝ (Fin d)) :
    deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs wψ cψ wφ cφ wu cu wv cv
        t' t s' s =
      spatioTemporalLowRankKernel α
        (fun l τ ↦ deepLinearHead (wψ l) (cψ l) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]))
        (fun l τ ↦ deepLinearHead (wφ l) (cφ l) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]))
        (fun r x ↦ deepLinearHead (wu r) (cu r)
          (softplusMLPTrunk Ws₀ bs₀ Ws bs (EuclideanSpace.equiv (Fin d) ℝ x)))
        (fun r x ↦ deepLinearHead (wv r) (cv r)
          (softplusMLPTrunk Ws₀ bs₀ Ws bs (EuclideanSpace.equiv (Fin d) ℝ x))) t' t s' s := by rfl

/-- Joint $C^\infty$ smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `deepSpatioTemporalBasisKernel`. -/
theorem contDiff_deepSpatioTemporalBasisKernel :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs wψ cψ wφ cφ wu cu wv cv
          p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := ℝ × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  have h1d : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (![z] : Fin 1 → ℝ)) :=
    contDiff_pi.2 fun i ↦ by fin_cases i; exact contDiff_id
  have ht' : ContDiff ℝ (⊤ : ℕ∞) (fun p : Dom ↦ p.1) := contDiff_fst
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : Dom ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (fun p : Dom ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : Dom ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have htr_t := contDiff_softplusMLPTrunk Wt₀ bt₀ Wt bt
  have htr_s := (contDiff_softplusMLPTrunk Ws₀ bs₀ Ws bs).comp
    (EuclideanSpace.equiv (Fin d) ℝ).contDiff
  simp only [deepSpatioTemporalBasisKernel_apply, spatioTemporalLowRankKernel_apply]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun l _ ↦
    ((((contDiff_const.mul ((contDiff_deepLinearHead (wψ l) (cψ l)).comp
      (htr_t.comp (h1d.comp ht')))).mul
      ((contDiff_deepLinearHead (wu r) (cu r)).comp (htr_s.comp hs'))).mul
      ((contDiff_deepLinearHead (wφ l) (cφ l)).comp
        (htr_t.comp (h1d.comp (ht.sub ht'))))).mul
      ((contDiff_deepLinearHead (wv r) (cv r)).comp (htr_s.comp (hs.sub hs'))))

/-- Joint continuity of `deepSpatioTemporalBasisKernel`. -/
theorem continuous_deepSpatioTemporalBasisKernel :
    Continuous
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs wψ cψ wφ cφ wu cu wv cv
          p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (contDiff_deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs
    wψ cψ wφ cφ wu cu wv cv).continuous

end DeepBasisKernel

/-- **Multi-layer Softplus deep kernel witness on `EuclideanSpace ℝ (Fin 2)`** (Textbox "Deep
kernel: Main idea" and Section 3.4, lines 383–397): a depth-`2` (`Dt = 1, Ds = 1`) Softplus MLP
with rank `L = 2, R = 2` and linear output heads produces strictly positive hidden features,
non-constant and non-orthogonal temporal basis functions on `[0, 1]`, strictly negative inhibitory
causal values (`k < 0` at `0 < 1`), and strictly positive excitatory causal values (`0 < k` at
`0 < 3`). -/
theorem deepSpatioTemporalBasisKernel_witness :
    ∃ (α : Fin 2 → Fin 2 → ℝ) (Wt₀ : Matrix (Fin 2) (Fin 1) ℝ) (bt₀ : Fin 2 → ℝ)
      (Wt : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (bt : Fin 1 → Fin 2 → ℝ)
      (Ws₀ : Matrix (Fin 2) (Fin 2) ℝ) (bs₀ : Fin 2 → ℝ)
      (Ws : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (bs : Fin 1 → Fin 2 → ℝ)
      (wψ wφ wu wv : Fin 2 → Fin 2 → ℝ) (cψ cφ cu cv : Fin 2 → ℝ)
      (s' s : EuclideanSpace ℝ (Fin 2)),
      s' ≠ s ∧ (∀ τ : ℝ, ∀ h : Fin 2, 0 < softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ] h) ∧
      (let ψ₀ := fun τ ↦ deepLinearHead (wψ 0) (cψ 0) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ])
       let ψ₁ := fun τ ↦ deepLinearHead (wψ 1) (cψ 1) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ])
       ψ₀ 0 ≠ ψ₀ 1 ∧ ∫ τ in (0 : ℝ)..1, ψ₀ τ * ψ₁ τ ≠ 0) ∧
      deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs wψ cψ wφ cφ wu cu wv cv
        0 1 s' s < 0 ∧
      0 < deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt Ws₀ bs₀ Ws bs wψ cψ wφ cφ wu cu wv cv
        0 3 s' s := by
  let α : Fin 2 → Fin 2 → ℝ := fun l r ↦ if l = 0 ∧ r = 0 then 1 else 0
  let Wt₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let bt₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 2
  let Wt : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1; let bt : Fin 1 → Fin 2 → ℝ := 0
  let wψ : Fin 2 → Fin 2 → ℝ := fun l h ↦ if l = h then 1 else 0; let cψ : Fin 2 → ℝ := fun _ ↦ 1
  let wφ : Fin 2 → Fin 2 → ℝ := fun l h ↦ if l = 0 then (if h = 0 then 1 else -1) else 0
  let s' : EuclideanSpace ℝ (Fin 2) := 0
  let s : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hs_ne : s' ≠ s := fun h ↦ by
    have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0; simp [s', s] at h0
  have htr (τ : ℝ) : softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ] 0 =
        Real.softplus (Real.softplus (τ - 2)) ∧
      softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ] 1 = Real.softplus (Real.softplus (2 - τ)) := by
    have hstep : softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ] =
        fun k ↦ Real.softplus (softplusAffineLayer Wt₀ bt₀ ![τ] k) := by
      ext k; simp [softplusMLPTrunk_succ, softplusMLPTrunk_zero, Wt, bt, Matrix.one_mulVec]
    rw [hstep]; constructor <;>
      simp only [softplusAffineLayer_apply, Wt₀, bt₀, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Fin.isValue, Matrix.of_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero] <;>
      exact congrArg (fun z ↦ Real.softplus (Real.softplus z)) (by ring)
  have hmono : StrictMono (fun z : ℝ ↦ Real.softplus (Real.softplus z)) :=
    Real.strictMono_softplus.comp Real.strictMono_softplus
  let ψ₀ : ℝ → ℝ := fun τ ↦ deepLinearHead (wψ 0) (cψ 0) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ])
  let ψ₁ : ℝ → ℝ := fun τ ↦ deepLinearHead (wψ 1) (cψ 1) (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ])
  have hψ₀ (τ : ℝ) : ψ₀ τ = Real.softplus (Real.softplus (τ - 2)) + 1 := by
    change deepLinearHead (wψ 0) (cψ 0) _ = _
    simp only [deepLinearHead_apply, dotProduct, Fin.sum_univ_two, Fin.isValue, wψ, cψ,
      ↓reduceIte, zero_ne_one, one_mul, zero_mul, add_zero, (htr τ).1]
  have hψ₁ (τ : ℝ) : ψ₁ τ = Real.softplus (Real.softplus (2 - τ)) + 1 := by
    change deepLinearHead (wψ 1) (cψ 1) _ = _
    simp only [deepLinearHead_apply, dotProduct, Fin.sum_univ_two, Fin.isValue, wψ, cψ,
      one_ne_zero, ↓reduceIte, zero_mul, one_mul, zero_add, (htr τ).2]
  have hψ_nonorth : ∫ τ in (0 : ℝ)..1, ψ₀ τ * ψ₁ τ ≠ 0 := by
    have h1d : Continuous (fun τ : ℝ ↦ (![τ] : Fin 1 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i; exact continuous_id
    have hc0 : Continuous ψ₀ := (contDiff_deepLinearHead (wψ 0) (cψ 0)).continuous.comp
      ((continuous_softplusMLPTrunk Wt₀ bt₀ Wt bt).comp h1d)
    have hc1 : Continuous ψ₁ := (contDiff_deepLinearHead (wψ 1) (cψ 1)).continuous.comp
      ((continuous_softplusMLPTrunk Wt₀ bt₀ Wt bt).comp h1d)
    have hint : ∫ _ in (0 : ℝ)..1, (1 : ℝ) ≤ ∫ τ in (0 : ℝ)..1, ψ₀ τ * ψ₁ τ :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((hc0.mul hc1).intervalIntegrable 0 1) fun τ _ ↦ by
          rw [hψ₀ τ, hψ₁ τ]; nlinarith [Real.softplus_pos (Real.softplus (τ - 2)),
            Real.softplus_pos (Real.softplus (2 - τ))]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint; linarith
  have hker (τ : ℝ) :
      deepSpatioTemporalBasisKernel α Wt₀ bt₀ Wt bt 1 0 Wt bt wψ cψ wφ 0 wψ 0 wψ 0 0 τ s' s =
        ψ₀ 0 * deepLinearHead (wψ 0) 0 (softplusMLPTrunk 1 0 Wt bt
          (EuclideanSpace.equiv (Fin 2) ℝ s')) *
          (Real.softplus (Real.softplus (τ - 2)) - Real.softplus (Real.softplus (2 - τ))) *
          deepLinearHead (wψ 0) 0 (softplusMLPTrunk 1 0 Wt bt
            (EuclideanSpace.equiv (Fin 2) ℝ (s - s'))) := by
    simp only [deepSpatioTemporalBasisKernel_apply, spatioTemporalLowRankKernel_apply,
      Fin.sum_univ_two, Fin.isValue, α, and_self, ↓reduceIte, one_ne_zero, and_false, false_and,
      zero_mul, add_zero, sub_zero, one_mul, Pi.zero_apply]
    have hφ0 : deepLinearHead (wφ 0) 0 (softplusMLPTrunk Wt₀ bt₀ Wt bt ![τ]) =
        Real.softplus (Real.softplus (τ - 2)) - Real.softplus (Real.softplus (2 - τ)) := by
      change (wφ 0) ⬝ᵥ _ + 0 = _
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, wφ, ↓reduceIte, one_ne_zero,
        (htr τ).1, (htr τ).2]; ring
    rw [hφ0]
  have hpos_ψ0 : 0 < ψ₀ 0 := by
    rw [hψ₀ 0]; linarith [Real.softplus_pos (Real.softplus ((0 : ℝ) - 2))]
  have hpos_sp (x : EuclideanSpace ℝ (Fin 2)) : 0 < deepLinearHead (wψ 0) 0
      (softplusMLPTrunk 1 0 Wt bt (EuclideanSpace.equiv (Fin 2) ℝ x)) := by
    simp only [deepLinearHead_apply, dotProduct, Fin.sum_univ_two, Fin.isValue, wψ, ↓reduceIte,
      zero_ne_one, one_mul, zero_mul, add_zero]
    exact softplusMLPTrunk_pos 1 0 Wt bt _ 0
  refine ⟨α, Wt₀, bt₀, Wt, bt, 1, 0, Wt, bt, wψ, wφ, wψ, wψ, cψ, 0, 0, 0, s', s, hs_ne,
    fun τ h ↦ softplusMLPTrunk_pos Wt₀ bt₀ Wt bt ![τ] h, ⟨?_, hψ_nonorth⟩, ?_, ?_⟩
  · change ψ₀ 0 ≠ ψ₀ 1
    rw [hψ₀ 0, hψ₀ 1]; linarith [hmono (show (0 : ℝ) - 2 < 1 - 2 by norm_num)]
  · rw [hker 1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hpos_ψ0 (hpos_sp s'))
      (sub_neg.2 (hmono (by norm_num)))) (hpos_sp (s - s'))
  · rw [hker 3]
    exact mul_pos (mul_pos (mul_pos hpos_ψ0 (hpos_sp s'))
      (sub_pos.2 (hmono (by norm_num)))) (hpos_sp (s - s'))

end SoftplusDeepKernel

end Papers.arxiv_2504_06364
