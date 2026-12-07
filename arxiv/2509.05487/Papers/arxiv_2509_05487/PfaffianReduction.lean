module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05487.MainTheorem
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.JacobiComplementary
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Pfaffian Point Process Reduction for `β = 4` Ensembles

Formalizes Section 4.1 (`\label{subsec:pfaffian_point}`, lines 630–984) of Christopher D. Sinclair
and Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer*
(`arXiv:2509.05487v2`).

## Main declarations & source correspondence (`arXiv:2509.05487v2`, Section 4.1)

* **Skew inner product & partition Pfaffian (L633–708)**: `skewInnerPoly`, `realSkewInnerPoly`,
  `gramMatrix`, `realGramMatrix`, `gramVector_two_eq_matrixBivectorVec`,
  `unifiedPartitionFn_two_eq_pfaffian`, `betaPartitionFn_two_eq_pfaffian_of_isBetaGauge`,
  `betaPartitionFn_two_eq_pfaffian_real`.
* **Corollary 4.2 (L710–737)**: `corrGramMatrix`, `realCorrGramMatrix`,
  `correlationGramVector_two_eq_matrixBivectorVec`, `unifiedCorrelationFn_two_eq_pfaffian`,
  `betaCorrelationFn_two_eq_pfaffian_of_isBetaGauge`,
  `betaCorrelationFn_two_eq_norm_mul_pfaffian_of_isBetaGauge`,
  `betaCorrelationFn_two_eq_pfaffian_real`.
* **Jet space & kernel (L741–778, L931–968)**: `coeffUpperMatrix`, `basisOfIsCompleteMonicFamily`,
  `span_isCompleteMonicFamily_eq_degreeLT`, `jetEvalMap`, `jetEvalTwoVec`, `mem_ker_jetEvalMap_iff`,
  `mem_ker_jetEvalTwoVec_iff`, `kerEquivNodesProd`, `kerBasisOfIsCompleteMonicFamily`,
  `finrank_ker_jetEvalMap`, `ker_jetEvalMap_coalescent_witness`.
* **Jacobi minor reduction, kernel, skew-orthogonality & witness (L780–930)**: `adaptedBasisPoly`,
  `adaptedBasisMatrix`, `det_adaptedBasisMatrix`, `jetBlockMatrix`, `jetMatrix`,
  `confluentJetBlockMatrix`, `det_confluentJetBlockMatrix`,
  `prod_sub_mul_pfaffian_corrGramMatrix_div_gramMatrix`, `scalarPrekernel`,
  `hasDerivAt_scalarPrekernel_right`, `hasDerivAt_scalarPrekernel_left`,
  `hasDerivAt_deriv_scalarPrekernel`, `pfaffianKernelMatrix`, `pfaffianPointProcessMatrix`,
  `realPfaffianKernelMatrix`, `realPfaffianPointProcessMatrix`,
  `unifiedCorrelationFn_two_eq_pfaffian_kernel`, `betaCorrelationFn_two_eq_pfaffian_kernel_real`,
  `IsSkewOrthogonal`, `IsRealSkewOrthogonal`, `inv_blockDiagSkew2`,
  `gramMatrix_eq_blockDiagSkew2`, `scalarPrekernel_of_isSkewOrthogonal`,
  `unitInterval_two_four_witness`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Matrix
open scoped BigOperators

namespace Papers.arxiv_2509_05487

/-! ### 1. Skew-Symmetric Inner Product and Gram Matrix (`β = 4`, `L = 2`) -/

section SkewInnerAndGram
variable {W : Type*} [MeasurableSpace W]
private lemma natDegree_lt_of_mem_degreeLT {R : Type*} [CommRing R] {N : ℕ} {f : R[X]}
    (hf : f ∈ degreeLT R N) (hf0 : f ≠ 0) : f.natDegree < N := by
  have h := mem_degreeLT.mp hf; rw [degree_eq_natDegree hf0] at h; exact WithBot.coe_lt_coe.mp h
private lemma mem_degreeLT_of_natDegree_lt {R : Type*} [CommRing R] {N : ℕ} {f : R[X]}
    (hf : f = 0 ∨ f.natDegree < N) : f ∈ degreeLT R N :=
  hf.elim (· ▸ Submodule.zero_mem _) fun h ↦
    mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h))
private def skewInnerPolyRCLike {𝕜 : Type*} [RCLike 𝕜] (μ : Measure W) (coord : W → 𝕜)
    (u : W → 𝕜) (f g : 𝕜[X]) : 𝕜 :=
  ∫ x : W, (f.eval (coord x) * g.derivative.eval (coord x) -
    f.derivative.eval (coord x) * g.eval (coord x)) * u x ∂μ
private lemma skewInnerPolyRCLike_eq_integral_wronskianEval {𝕜 : Type*} [RCLike 𝕜] (μ : Measure W)
    (coord : W → 𝕜) (u : W → 𝕜) (f g : 𝕜[X]) :
    skewInnerPolyRCLike μ coord u f g = ∫ x : W, wronskianEval ![f, g] (coord x) * u x ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [wronskianEval_two]; rfl)
private lemma hasseWronskian_two_eq {R : Type*} [CommRing R] (f g : R[X]) :
    hasseWronskian ![f, g] = f * g.derivative - f.derivative * g := by
  rw [hasseWronskian_fin_two, wronskian]; simp
private lemma natDegree_hasseWronskian_X_pow_le {R : Type*} [CommRing R] {M : ℕ} (hM : 1 ≤ M)
    (i j : Fin (2 * M)) :
    (hasseWronskian ![(X : R[X]) ^ i.val, X ^ j.val]).natDegree ≤ 4 * (M - 1) := by
  rw [hasseWronskian_two_eq]; by_cases hij : i = j
  · subst hij; simp [mul_comm (derivative _)]
  · have ht (a b : Fin (2 * M)) (hne : a ≠ b) :
        ((X : R[X]) ^ a.val * (X ^ b.val).derivative).natDegree ≤ 4 * (M - 1) := by
      rcases Nat.eq_zero_or_pos b.val with hb0 | _; · simp [hb0]
      refine natDegree_mul_le.trans ?_; rw [derivative_X_pow]
      have := natDegree_X_pow_le (R := R) a.val; have := a.isLt; have := b.isLt
      have := natDegree_C_mul_X_pow_le (b.val : R) (b.val - 1); have := Fin.val_ne_of_ne hne; omega
    exact (natDegree_sub_le _ _).trans
      (max_le (ht i j hij) (by rw [mul_comm]; exact ht j i (Ne.symm hij)))
private lemma poly_eq_sum_fin_of_mem_degreeLT {R : Type*} [CommRing R] {N : ℕ} {f : R[X]}
    (hf : f ∈ degreeLT R N) : f = ∑ i : Fin N, C (f.coeff i.val) * X ^ i.val := by
  by_cases hf0 : f = 0; · subst hf0; simp
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (f.coeff i) * X ^ i) N]
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range' f N (natDegree_lt_of_mem_degreeLT hf hf0)
/-- Degree bound `\deg \mathrm{Wr}(f, g) \le 4(M - 1)` for `f, g \in degreeLT R (2 * M)`. -/
theorem natDegree_hasseWronskian_two_le_of_mem_degreeLT {R : Type*} [CommRing R] {M : ℕ}
    {f g : R[X]} (hf : f ∈ degreeLT R (2 * M)) (hg : g ∈ degreeLT R (2 * M)) :
    (hasseWronskian ![f, g]).natDegree ≤ 4 * (M - 1) := by
  rcases M with _ | M'
  · have hf0 : f = 0 := by_contra fun h ↦ by simpa [degree_eq_natDegree h] using mem_degreeLT.mp hf
    subst hf0; rw [hasseWronskian_two_eq]; simp
  · have hexp : hasseWronskian ![f, g] = ∑ i : Fin (2 * (M' + 1)), ∑ j : Fin (2 * (M' + 1)),
        C (f.coeff i.val * g.coeff j.val) * hasseWronskian ![(X : R[X]) ^ i.val, X ^ j.val] := by
      conv_lhs => rw [hasseWronskian_two_eq, poly_eq_sum_fin_of_mem_degreeLT hf,
        poly_eq_sum_fin_of_mem_degreeLT hg]
      simp_rw [map_sum, derivative_C_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hasseWronskian_two_eq, map_mul]; ring
    rw [hexp]; exact (natDegree_sum_le _ _).trans ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _,
      fun i _ ↦ (natDegree_sum_le _ _).trans ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun j _ ↦
        (natDegree_C_mul_le _ _).trans (natDegree_hasseWronskian_X_pow_le M'.succ_pos i j)⟩)⟩)
private lemma integrable_wronskianEval_two_of_moments_rclike {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure W} {coord : W → 𝕜} {M : ℕ} {u : W → 𝕜}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ) {f g : 𝕜[X]}
    (hf : f ∈ degreeLT 𝕜 (2 * M)) (hg : g ∈ degreeLT 𝕜 (2 * M)) :
    Integrable (fun x : W ↦ wronskianEval ![f, g] (coord x) * u x) μ := by
  simp_rw [wronskianEval_def]; let P := hasseWronskian ![f, g]
  rw [show (fun x : W ↦ P.eval (coord x) * u x) = fun x : W ↦ ∑ k ∈ Finset.range
      (P.natDegree + 1), P.coeff k * (coord x ^ k * u x) from funext fun x ↦ by
    rw [eval_eq_sum_range, Finset.sum_mul]; simp_rw [mul_assoc]]
  exact integrable_finsetSum _ fun k hk ↦ (hmom k ((Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hk)).trans
    (natDegree_hasseWronskian_two_le_of_mem_degreeLT hf hg))).const_mul _
/-- Complex skew-symmetric polynomial inner product
`\la f, g \ra_u = \int_W (f(x) g'(x) - f'(x) g(x)) u(x)\,d\mu(x)`. -/
def skewInnerPoly (μ : Measure W) (coord : W → ℂ) (u : W → ℂ) (f g : ℂ[X]) : ℂ :=
  skewInnerPolyRCLike μ coord u f g
theorem skewInnerPoly_def (μ : Measure W) (coord : W → ℂ) (u : W → ℂ) (f g : ℂ[X]) :
    skewInnerPoly μ coord u f g = ∫ x : W, (f.eval (coord x) * g.derivative.eval (coord x) -
      f.derivative.eval (coord x) * g.eval (coord x)) * u x ∂μ := by rfl
/-- Real skew-symmetric polynomial inner product
`\la f, g \ra_w = \int_W (f(x) g'(x) - f'(x) g(x)) w(x)\,d\mu(x)`. -/
def realSkewInnerPoly (μ : Measure W) (coord : W → ℝ) (w : W → ℝ) (f g : ℝ[X]) : ℝ :=
  skewInnerPolyRCLike μ coord w f g
theorem realSkewInnerPoly_def (μ : Measure W) (coord : W → ℝ) (w : W → ℝ) (f g : ℝ[X]) :
    realSkewInnerPoly μ coord w f g = ∫ x : W, (f.eval (coord x) * g.derivative.eval (coord x) -
      f.derivative.eval (coord x) * g.eval (coord x)) * w x ∂μ := by rfl
theorem skewInnerPoly_eq_integral_wronskianEval (μ : Measure W) (coord : W → ℂ) (u : W → ℂ)
    (f g : ℂ[X]) : skewInnerPoly μ coord u f g =
      ∫ x : W, wronskianEval ![f, g] (coord x) * u x ∂μ :=
  skewInnerPolyRCLike_eq_integral_wronskianEval μ coord u f g
theorem realSkewInnerPoly_eq_integral_wronskianEval (μ : Measure W) (coord : W → ℝ) (w : W → ℝ)
    (f g : ℝ[X]) : realSkewInnerPoly μ coord w f g =
      ∫ x : W, wronskianEval ![f, g] (coord x) * w x ∂μ :=
  skewInnerPolyRCLike_eq_integral_wronskianEval μ coord w f g
theorem ofReal_realSkewInnerPoly (μ : Measure W) (coord : W → ℝ) (w : W → ℝ) (f g : ℝ[X]) :
    (realSkewInnerPoly μ coord w f g : ℂ) = skewInnerPoly μ (fun x ↦ (coord x : ℂ))
      (fun x ↦ (w x : ℂ)) (f.map (algebraMap ℝ ℂ)) (g.map (algebraMap ℝ ℂ)) := by
  have hev (q : ℝ[X]) (x : W) :
      ((q.eval (coord x) : ℝ) : ℂ) = q.eval₂ (algebraMap ℝ ℂ) (coord x : ℂ) := by
    change algebraMap ℝ ℂ (q.eval₂ (RingHom.id ℝ) (coord x)) = _
    rw [hom_eval₂, RingHom.comp_id, Complex.coe_algebraMap]
  rw [realSkewInnerPoly_def, skewInnerPoly_def]
  refine (integral_ofReal (𝕜 := ℂ)).symm.trans (integral_congr_ae (Filter.Eventually.of_forall
    fun x ↦ ?_))
  dsimp only; simp only [derivative_map, eval_map, ← hev]; push_cast; rfl
theorem integrable_wronskianEval_two_of_moments {μ : Measure W} {coord : W → ℂ} {M : ℕ} {u : W → ℂ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ) {f g : ℂ[X]}
    (hf : f ∈ degreeLT ℂ (2 * M)) (hg : g ∈ degreeLT ℂ (2 * M)) :
    Integrable (fun x : W ↦ wronskianEval ![f, g] (coord x) * u x) μ :=
  integrable_wronskianEval_two_of_moments_rclike hmom hf hg
theorem integrable_realWronskianEval_two_of_moments {μ : Measure W} {coord : W → ℝ} {M : ℕ}
    {w : W → ℝ} (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ)
    {f g : ℝ[X]} (hf : f ∈ degreeLT ℝ (2 * M)) (hg : g ∈ degreeLT ℝ (2 * M)) :
    Integrable (fun x : W ↦ wronskianEval ![f, g] (coord x) * w x) μ :=
  integrable_wronskianEval_two_of_moments_rclike hmom hf hg
section
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma skewInnerPolyRCLike_swap (μ : Measure W) (coord : W → 𝕜) (u : W → 𝕜) (f g : 𝕜[X]) :
    skewInnerPolyRCLike μ coord u f g = -skewInnerPolyRCLike μ coord u g f := by
  rw [skewInnerPolyRCLike, skewInnerPolyRCLike, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
private lemma skewInnerPolyRCLike_C_mul_left (μ : Measure W) (coord : W → 𝕜) (u : W → 𝕜)
    (c : 𝕜) (f g : 𝕜[X]) :
    skewInnerPolyRCLike μ coord u (C c * f) g = c * skewInnerPolyRCLike μ coord u f g := by
  rw [skewInnerPolyRCLike, skewInnerPolyRCLike, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; simp only [derivative_C_mul, eval_mul, eval_C]; ring)
private lemma skewInnerPolyRCLike_C_mul_right (μ : Measure W) (coord : W → 𝕜) (u : W → 𝕜)
    (c : 𝕜) (f g : 𝕜[X]) :
    skewInnerPolyRCLike μ coord u f (C c * g) = c * skewInnerPolyRCLike μ coord u f g := by
  rw [skewInnerPolyRCLike_swap μ coord u f, skewInnerPolyRCLike_C_mul_left,
    skewInnerPolyRCLike_swap μ coord u g f]; ring
private lemma skewInnerPolyRCLike_sum_left {ι : Type*} {μ : Measure W} {coord : W → 𝕜}
    {u : W → 𝕜} (s : Finset ι) (f : ι → 𝕜[X]) (g : 𝕜[X])
    (h : ∀ i ∈ s, Integrable (fun x : W ↦ wronskianEval ![f i, g] (coord x) * u x) μ) :
    skewInnerPolyRCLike μ coord u (∑ i ∈ s, f i) g =
      ∑ i ∈ s, skewInnerPolyRCLike μ coord u (f i) g := by
  simp_rw [skewInnerPolyRCLike_eq_integral_wronskianEval]; rw [← integral_finsetSum s h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; simp only [wronskianEval_two, cons_val_zero, cons_val_one, derivative_sum,
      eval_finsetSum, Finset.sum_mul, ← Finset.sum_sub_distrib])
private lemma skewInnerPolyRCLike_sum_right {ι : Type*} {μ : Measure W} {coord : W → 𝕜}
    {u : W → 𝕜} (s : Finset ι) (f : 𝕜[X]) (g : ι → 𝕜[X])
    (h : ∀ i ∈ s, Integrable (fun x : W ↦ wronskianEval ![g i, f] (coord x) * u x) μ) :
    skewInnerPolyRCLike μ coord u f (∑ i ∈ s, g i) =
      ∑ i ∈ s, skewInnerPolyRCLike μ coord u f (g i) := by
  rw [skewInnerPolyRCLike_swap μ coord u f, skewInnerPolyRCLike_sum_left s g f h,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (skewInnerPolyRCLike_swap μ coord u f (g i)).symm
end
section
variable (μ : Measure W) (coord : W → ℂ) (u : W → ℂ)
@[simp, grind =] theorem skewInnerPoly_self (f : ℂ[X]) : skewInnerPoly μ coord u f f = 0 := by
  simp [skewInnerPoly, skewInnerPolyRCLike, mul_comm]
theorem skewInnerPoly_swap (f g : ℂ[X]) :
    skewInnerPoly μ coord u f g = -skewInnerPoly μ coord u g f := skewInnerPolyRCLike_swap _ _ _ _ _
@[simp, grind =] theorem skewInnerPoly_C_mul_left (c : ℂ) (f g : ℂ[X]) :
    skewInnerPoly μ coord u (C c * f) g = c * skewInnerPoly μ coord u f g :=
  skewInnerPolyRCLike_C_mul_left _ _ _ _ _ _
@[simp, grind =] theorem skewInnerPoly_smul_left (c : ℂ) (f g : ℂ[X]) :
    skewInnerPoly μ coord u (c • f) g = c * skewInnerPoly μ coord u f g := by
  rw [smul_eq_C_mul, skewInnerPoly_C_mul_left]
@[simp, grind =] theorem skewInnerPoly_C_mul_right (c : ℂ) (f g : ℂ[X]) :
    skewInnerPoly μ coord u f (C c * g) = c * skewInnerPoly μ coord u f g :=
  skewInnerPolyRCLike_C_mul_right _ _ _ _ _ _
@[simp, grind =] theorem skewInnerPoly_smul_right (c : ℂ) (f g : ℂ[X]) :
    skewInnerPoly μ coord u f (c • g) = c * skewInnerPoly μ coord u f g := by
  rw [smul_eq_C_mul, skewInnerPoly_C_mul_right]
end
section
variable (μ : Measure W) (coord : W → ℝ) (w : W → ℝ)
@[simp, grind =] theorem realSkewInnerPoly_self (f : ℝ[X]) :
    realSkewInnerPoly μ coord w f f = 0 := by
  simp [realSkewInnerPoly, skewInnerPolyRCLike, mul_comm]
theorem realSkewInnerPoly_swap (f g : ℝ[X]) :
    realSkewInnerPoly μ coord w f g = -realSkewInnerPoly μ coord w g f :=
  skewInnerPolyRCLike_swap _ _ _ _ _
@[simp, grind =] theorem realSkewInnerPoly_C_mul_left (c : ℝ) (f g : ℝ[X]) :
    realSkewInnerPoly μ coord w (C c * f) g = c * realSkewInnerPoly μ coord w f g :=
  skewInnerPolyRCLike_C_mul_left _ _ _ _ _ _
@[simp, grind =] theorem realSkewInnerPoly_C_mul_right (c : ℝ) (f g : ℝ[X]) :
    realSkewInnerPoly μ coord w f (C c * g) = c * realSkewInnerPoly μ coord w f g :=
  skewInnerPolyRCLike_C_mul_right _ _ _ _ _ _
end
section
variable {μ : Measure W} {coord : W → ℂ} {M : ℕ} {u : W → ℂ}
  (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
include hmom
theorem skewInnerPoly_add_left {f₁ f₂ g : ℂ[X]} (hf₁ : f₁ ∈ degreeLT ℂ (2 * M))
    (hf₂ : f₂ ∈ degreeLT ℂ (2 * M)) (hg : g ∈ degreeLT ℂ (2 * M)) :
    skewInnerPoly μ coord u (f₁ + f₂) g =
      skewInnerPoly μ coord u f₁ g + skewInnerPoly μ coord u f₂ g := by
  unfold skewInnerPoly
  simpa [Fin.sum_univ_two] using skewInnerPolyRCLike_sum_left Finset.univ ![f₁, f₂] g
    fun i _ ↦ by fin_cases i; exacts [integrable_wronskianEval_two_of_moments hmom hf₁ hg,
      integrable_wronskianEval_two_of_moments hmom hf₂ hg]
theorem skewInnerPoly_add_right {f g₁ g₂ : ℂ[X]} (hf : f ∈ degreeLT ℂ (2 * M))
    (hg₁ : g₁ ∈ degreeLT ℂ (2 * M)) (hg₂ : g₂ ∈ degreeLT ℂ (2 * M)) :
    skewInnerPoly μ coord u f (g₁ + g₂) =
      skewInnerPoly μ coord u f g₁ + skewInnerPoly μ coord u f g₂ := by
  rw [skewInnerPoly_swap μ coord u f, skewInnerPoly_add_left hmom hg₁ hg₂ hf,
    skewInnerPoly_swap μ coord u g₁ f, skewInnerPoly_swap μ coord u g₂ f]; ring
end
section
variable {ι : Type*} {μ : Measure W} {coord : W → ℂ} {M : ℕ} {u : W → ℂ}
  (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ) (s : Finset ι)
include hmom
theorem skewInnerPoly_sum_left (f : ι → ℂ[X]) (g : ℂ[X]) (hf : ∀ i ∈ s, f i ∈ degreeLT ℂ (2 * M))
    (hg : g ∈ degreeLT ℂ (2 * M)) : skewInnerPoly μ coord u (∑ i ∈ s, f i) g =
      ∑ i ∈ s, skewInnerPoly μ coord u (f i) g := skewInnerPolyRCLike_sum_left s f g fun i hi ↦
  integrable_wronskianEval_two_of_moments hmom (hf i hi) hg
theorem skewInnerPoly_sum_right (f : ℂ[X]) (g : ι → ℂ[X]) (hf : f ∈ degreeLT ℂ (2 * M))
    (hg : ∀ i ∈ s, g i ∈ degreeLT ℂ (2 * M)) : skewInnerPoly μ coord u f (∑ i ∈ s, g i) =
      ∑ i ∈ s, skewInnerPoly μ coord u f (g i) := skewInnerPolyRCLike_sum_right s f g fun i hi ↦
  integrable_wronskianEval_two_of_moments hmom (hg i hi) hf
end
section
variable {ι : Type*} {μ : Measure W} {coord : W → ℝ} {M : ℕ} {w : W → ℝ}
  (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ) (s : Finset ι)
include hmom
theorem realSkewInnerPoly_sum_left (f : ι → ℝ[X]) (g : ℝ[X])
    (hf : ∀ i ∈ s, f i ∈ degreeLT ℝ (2 * M)) (hg : g ∈ degreeLT ℝ (2 * M)) :
    realSkewInnerPoly μ coord w (∑ i ∈ s, f i) g = ∑ i ∈ s, realSkewInnerPoly μ coord w (f i) g :=
  skewInnerPolyRCLike_sum_left s f g fun i hi ↦
    integrable_realWronskianEval_two_of_moments hmom (hf i hi) hg
theorem realSkewInnerPoly_sum_right (f : ℝ[X]) (g : ι → ℝ[X]) (hf : f ∈ degreeLT ℝ (2 * M))
    (hg : ∀ i ∈ s, g i ∈ degreeLT ℝ (2 * M)) :
    realSkewInnerPoly μ coord w f (∑ i ∈ s, g i) = ∑ i ∈ s, realSkewInnerPoly μ coord w f (g i) :=
  skewInnerPolyRCLike_sum_right s f g fun i hi ↦
    integrable_realWronskianEval_two_of_moments hmom (hg i hi) hf
end
section
variable (μ : Measure W) (coord : W → ℂ) (M : ℕ) (p : Fin (2 * M) → ℂ[X]) (u : W → ℂ)
/-- Complex `2M × 2M` alternating Gram matrix `\mathbf{G}_{j, k} = \la p_j, p_k \ra_u`. -/
def gramMatrix : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  Matrix.of fun j k ↦ skewInnerPoly μ coord u (p j) (p k)
theorem gramMatrix_def :
    gramMatrix μ coord M p u = Matrix.of fun j k ↦ skewInnerPoly μ coord u (p j) (p k) := by rfl
@[simp, grind =] theorem gramMatrix_apply (j k : Fin (2 * M)) :
    gramMatrix μ coord M p u j k = skewInnerPoly μ coord u (p j) (p k) := by rfl
theorem transpose_gramMatrix : (gramMatrix μ coord M p u)ᵀ = -gramMatrix μ coord M p u := by
  ext j k; simp [skewInnerPoly_swap μ coord u (p k) (p j)]
theorem diag_gramMatrix (i : Fin (2 * M)) : gramMatrix μ coord M p u i i = 0 := by simp
theorem isAlternating_gramMatrix : (gramMatrix μ coord M p u).IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨transpose_gramMatrix _ _ _ _ _, diag_gramMatrix _ _ _ _ _⟩
/-- Identification `\gamma = \sum_{j < k} \la p_j, p_k \ra_u \mathbf{e}_j \wedge \mathbf{e}_k`. -/
theorem gramVector_two_eq_matrixBivectorVec :
    gramVector μ coord 2 M p u = matrixBivectorVec (gramMatrix μ coord M p u) := by
  apply ((Pi.basisFun ℂ (Fin (2 * M))).exteriorPower 2).repr.injective; ext s
  rw [repr_gramVector, matrixBivectorVec_def, exteriorPower.repr_bivectorOfMatrix, gramMatrix_apply,
    skewInnerPoly_eq_integral_wronskianEval]
  congr 1; ext x; congr 2; funext k; fin_cases k <;> rfl
end
section
variable (μ : Measure W) (coord : W → ℝ) (M : ℕ) (p : Fin (2 * M) → ℝ[X]) (w : W → ℝ)
/-- Real `2M × 2M` alternating Gram matrix `\mathbf{G}_{j, k} = \la p_j, p_k \ra_w`. -/
def realGramMatrix : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun j k ↦ realSkewInnerPoly μ coord w (p j) (p k)
theorem realGramMatrix_def : realGramMatrix μ coord M p w =
    Matrix.of fun j k ↦ realSkewInnerPoly μ coord w (p j) (p k) := by rfl
@[simp, grind =] theorem realGramMatrix_apply (j k : Fin (2 * M)) :
    realGramMatrix μ coord M p w j k = realSkewInnerPoly μ coord w (p j) (p k) := by rfl
theorem transpose_realGramMatrix :
    (realGramMatrix μ coord M p w)ᵀ = -realGramMatrix μ coord M p w := by
  ext j k; simp [realSkewInnerPoly_swap μ coord w (p k) (p j)]
theorem diag_realGramMatrix (i : Fin (2 * M)) : realGramMatrix μ coord M p w i i = 0 := by simp
theorem isAlternating_realGramMatrix : (realGramMatrix μ coord M p w).IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨transpose_realGramMatrix _ _ _ _ _, diag_realGramMatrix _ _ _ _ _⟩
theorem map_ofReal_realGramMatrix : (realGramMatrix μ coord M p w).map (algebraMap ℝ ℂ) =
    gramMatrix μ (fun x ↦ (coord x : ℂ)) M (fun n ↦ (p n).map (algebraMap ℝ ℂ))
      (fun x ↦ (w x : ℂ)) := by ext j k; simp [ofReal_realSkewInnerPoly]
/-- Real identification between `realGramVector` and `matrixBivectorVec (realGramMatrix ...)`. -/
theorem realGramVector_two_eq_matrixBivectorVec :
    realGramVector μ coord 2 M p w = matrixBivectorVec (realGramMatrix μ coord M p w) := by
  apply ((Pi.basisFun ℝ (Fin (2 * M))).exteriorPower 2).repr.injective; ext s
  rw [repr_realGramVector, matrixBivectorVec_def, exteriorPower.repr_bivectorOfMatrix,
    realGramMatrix_apply, realSkewInnerPoly_eq_integral_wronskianEval]
  congr 1; ext x; congr 2; funext k; fin_cases k <;> rfl
end
/-- **Pfaffian partition function formula (`β = 4`, unified complex form, L704):**
`Z = \mathrm{Pf}(\mathbf{G})`. -/
theorem unifiedPartitionFn_two_eq_pfaffian (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {M : ℕ}
    {p : Fin (2 * M) → ℂ[X]} (hp : IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ) :
    unifiedPartitionFn μ coord M 4 u = (gramMatrix μ coord M p u).pfaffian := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, unifiedPartitionFn_eq_hyperpfaffianVec μ coord
    (by decide : Even 2) (by decide : 0 < 2) hp (fun k hk ↦ hmom k (by simpa using hk)),
    gramVector_two_eq_matrixBivectorVec, hyperpfaffianVec_two_matrixBivectorVec]
/-- **Pfaffian partition function formula (`β = 4`, gauged ensembles).** -/
theorem betaPartitionFn_two_eq_pfaffian_of_isBetaGauge (μ : Measure W) [SigmaFinite μ]
    {coord c : W → ℂ} (hc : IsBetaGauge coord c) {M : ℕ} {p : Fin (2 * M) → ℂ[X]}
    (hp : IsCompleteMonicFamily p) {w : W → ℝ} (hmom : ∀ k ≤ 4 * (M - 1),
      Integrable (fun x : W ↦ coord x ^ k * complexEnsembleWeight c M 4 w x) μ) :
    (betaPartitionFn μ coord M 4 w : ℂ) =
      (gramMatrix μ coord M p (complexEnsembleWeight c M 4 w)).pfaffian := by
  rw [ofReal_betaPartitionFn_eq_unifiedPartitionFn μ hc M (by decide : Even 4) w]
  exact unifiedPartitionFn_two_eq_pfaffian μ coord hp hmom
/-- **Pfaffian partition function formula (`β = 4`, real ensemble form, L704).** -/
theorem betaPartitionFn_two_eq_pfaffian_real (μ : Measure W) [SigmaFinite μ] (coord : W → ℝ)
    {M : ℕ} {p : Fin (2 * M) → ℝ[X]} (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ) :
    betaPartitionFn μ (fun x ↦ (coord x : ℂ)) M 4 w = (realGramMatrix μ coord M p w).pfaffian := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, betaPartitionFn_eq_hyperpfaffianVec_real μ coord
    (by decide : Even 2) (by decide : 0 < 2) hp (fun k hk ↦ hmom k (by simpa using hk)),
    realGramVector_two_eq_matrixBivectorVec, hyperpfaffianVec_two_matrixBivectorVec]

/-! ### 2. Corollary 4.2: Gram-Pfaffian Correlation Formula (`L = 2`) -/

private lemma skewInnerPolyRCLike_nodesProd_mul {𝕜 : Type*} [RCLike 𝕜] (μ : Measure W)
    (coord : W → 𝕜) {m : ℕ} (u : W → 𝕜) (y : Fin m → W) (f g : 𝕜[X]) :
    skewInnerPolyRCLike μ coord u (nodesProdPoly 2 (coord ∘ y) * f)
        (nodesProdPoly 2 (coord ∘ y) * g) = skewInnerPolyRCLike μ coord
      (fun x ↦ (∏ j : Fin m, (coord x - coord (y j)) ^ 4) * u x) f g := by
  rw [skewInnerPolyRCLike_eq_integral_wronskianEval, skewInnerPolyRCLike_eq_integral_wronskianEval]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [show ![nodesProdPoly 2 (coord ∘ y) * f, nodesProdPoly 2 (coord ∘ y) * g] =
      (fun a : Fin 2 ↦ nodesProdPoly 2 (coord ∘ y) * ![f, g] a) from funext fun a ↦ by
    fin_cases a <;> rfl, wronskianEval_mul_scalar, eval_nodesProdPoly_pow_eq]
  simp only [Function.comp_apply, show (2 : ℕ) ^ 2 = 4 from rfl]; ring
section
variable (μ : Measure W) (coord : W → ℂ) (M' : ℕ) {m : ℕ} (p : Fin (2 * M') → ℂ[X])
  (u : W → ℂ) (y : Fin m → W)
/-- Complex `2M' × 2M'` modified Gram matrix
`(\mathbf{G}_{\mathbf{y}})_{j, k} = \la s_{\mathbf{y}} p_j, s_{\mathbf{y}} p_k \ra_u`. -/
def corrGramMatrix : Matrix (Fin (2 * M')) (Fin (2 * M')) ℂ := Matrix.of fun j k ↦
  skewInnerPoly μ coord u (nodesProdPoly 2 (coord ∘ y) * p j) (nodesProdPoly 2 (coord ∘ y) * p k)
theorem corrGramMatrix_def : corrGramMatrix μ coord M' p u y = Matrix.of fun j k ↦
    skewInnerPoly μ coord u (nodesProdPoly 2 (coord ∘ y) * p j)
      (nodesProdPoly 2 (coord ∘ y) * p k) := by rfl
@[simp, grind =] theorem corrGramMatrix_apply (j k : Fin (2 * M')) :
    corrGramMatrix μ coord M' p u y j k = skewInnerPoly μ coord u
      (nodesProdPoly 2 (coord ∘ y) * p j) (nodesProdPoly 2 (coord ∘ y) * p k) := by rfl
theorem corrGramMatrix_eq_gramMatrix : corrGramMatrix μ coord M' p u y =
    gramMatrix μ coord M' p (fun x ↦ (∏ j : Fin m, (coord x - coord (y j)) ^ 4) * u x) := by
  ext j k; exact skewInnerPolyRCLike_nodesProd_mul μ coord u y (p j) (p k)
theorem transpose_corrGramMatrix :
    (corrGramMatrix μ coord M' p u y)ᵀ = -corrGramMatrix μ coord M' p u y := by
  rw [corrGramMatrix_eq_gramMatrix]; exact transpose_gramMatrix _ _ _ _ _
theorem diag_corrGramMatrix (i : Fin (2 * M')) : corrGramMatrix μ coord M' p u y i i = 0 := by
  rw [corrGramMatrix_eq_gramMatrix]; exact diag_gramMatrix _ _ _ _ _ i
theorem isAlternating_corrGramMatrix : (corrGramMatrix μ coord M' p u y).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨transpose_corrGramMatrix _ _ _ _ _ _, diag_corrGramMatrix _ _ _ _ _ _⟩
theorem correlationGramVector_two_eq_matrixBivectorVec :
    correlationGramVector μ coord 2 M' p u y =
      matrixBivectorVec (corrGramMatrix μ coord M' p u y) := by
  rw [correlationGramVector_eq_gramVector, corrGramMatrix_eq_gramMatrix,
    gramVector_two_eq_matrixBivectorVec]; rfl
end
section
variable (μ : Measure W) (coord : W → ℝ) (M' : ℕ) {m : ℕ} (p : Fin (2 * M') → ℝ[X])
  (w : W → ℝ) (y : Fin m → W)
/-- Real `2M' × 2M'` modified Gram matrix
`(\mathbf{G}_{\mathbf{y}})_{j, k} = \la s_{\mathbf{y}} p_j, s_{\mathbf{y}} p_k \ra_w`. -/
def realCorrGramMatrix : Matrix (Fin (2 * M')) (Fin (2 * M')) ℝ := Matrix.of fun j k ↦
  realSkewInnerPoly μ coord w (nodesProdPoly 2 (coord ∘ y) * p j)
    (nodesProdPoly 2 (coord ∘ y) * p k)
theorem realCorrGramMatrix_def : realCorrGramMatrix μ coord M' p w y = Matrix.of fun j k ↦
    realSkewInnerPoly μ coord w (nodesProdPoly 2 (coord ∘ y) * p j)
      (nodesProdPoly 2 (coord ∘ y) * p k) := by rfl
@[simp, grind =] theorem realCorrGramMatrix_apply (j k : Fin (2 * M')) :
    realCorrGramMatrix μ coord M' p w y j k = realSkewInnerPoly μ coord w
      (nodesProdPoly 2 (coord ∘ y) * p j) (nodesProdPoly 2 (coord ∘ y) * p k) := by rfl
theorem realCorrGramMatrix_eq_realGramMatrix : realCorrGramMatrix μ coord M' p w y =
    realGramMatrix μ coord M' p (fun x ↦ (∏ j : Fin m, (coord x - coord (y j)) ^ 4) * w x) := by
  ext j k; exact skewInnerPolyRCLike_nodesProd_mul μ coord w y (p j) (p k)
theorem transpose_realCorrGramMatrix :
    (realCorrGramMatrix μ coord M' p w y)ᵀ = -realCorrGramMatrix μ coord M' p w y := by
  rw [realCorrGramMatrix_eq_realGramMatrix]; exact transpose_realGramMatrix _ _ _ _ _
theorem diag_realCorrGramMatrix (i : Fin (2 * M')) :
    realCorrGramMatrix μ coord M' p w y i i = 0 := by
  rw [realCorrGramMatrix_eq_realGramMatrix]; exact diag_realGramMatrix _ _ _ _ _ i
theorem isAlternating_realCorrGramMatrix :
    (realCorrGramMatrix μ coord M' p w y).IsAlternating := Matrix.isAlternating_iff.mpr
  ⟨transpose_realCorrGramMatrix _ _ _ _ _ _, diag_realCorrGramMatrix _ _ _ _ _ _⟩
theorem realCorrelationGramVector_two_eq_matrixBivectorVec :
    realCorrelationGramVector μ coord 2 M' p w y =
      matrixBivectorVec (realCorrGramMatrix μ coord M' p w y) := by
  rw [realCorrelationGramVector_eq_realGramVector, realCorrGramMatrix_eq_realGramMatrix,
    realGramVector_two_eq_matrixBivectorVec]; rfl
end
/-- **Corollary 4.2 (`β = 4`, unified complex form, L718–737):**
`R_m(\mathbf{y}) = Z⁻¹ \prod_{j < k} (y_k - y_j)^4`
`\prod_n u(y_n) \mathrm{Pf}(\mathbf{G}_{\mathbf{y}})`. -/
theorem unifiedCorrelationFn_two_eq_pfaffian (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ)
    {M m : ℕ} (hm : m ≤ M) {p : Fin (2 * (M - m)) → ℂ[X]} (hp : IsCompleteMonicFamily p)
    {u : W → ℂ} (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (y : Fin m → W) : unifiedCorrelationFn μ coord hm 4 u y = (unifiedPartitionFn μ coord M 4 u)⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ 4) *
      (∏ j : Fin m, u (y j)) * (corrGramMatrix μ coord (M - m) p u y).pfaffian := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, unifiedCorrelationFn_eq_hyperpfaffian μ coord hm
    (by decide : Even 2) (by decide : 0 < 2) hp (fun k hk ↦ hmom k (by simpa using hk)) y,
    correlationGramVector_two_eq_matrixBivectorVec, hyperpfaffianVec_two_matrixBivectorVec]
/-- **Corollary 4.2 (`β = 4`, gauged ensemble form).** -/
theorem betaCorrelationFn_two_eq_pfaffian_of_isBetaGauge (μ : Measure W) [SigmaFinite μ]
    {coord c : W → ℂ} (hc : IsBetaGauge coord c) {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * (M - m)) → ℂ[X]} (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1),
      Integrable (fun x : W ↦ coord x ^ k * complexEnsembleWeight c M 4 w x) μ) (y : Fin m → W) :
    (betaCorrelationFn μ coord hm 4 w y : ℂ) = (betaPartitionFn μ coord M 4 w : ℂ)⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ 4) *
      (∏ j : Fin m, complexEnsembleWeight c M 4 w (y j)) *
      (corrGramMatrix μ coord (M - m) p (complexEnsembleWeight c M 4 w) y).pfaffian := by
  rw [ofReal_betaCorrelationFn_eq_unifiedCorrelationFn μ hc hm (by decide : Even 4) w y,
    ofReal_betaPartitionFn_eq_unifiedPartitionFn μ hc M (by decide : Even 4) w]
  exact unifiedCorrelationFn_two_eq_pfaffian μ coord hm hp hmom y
/-- **Corollary 4.2 (`β = 4`, norm-Vandermonde gauged form, matching `|y_k - y_j|^4` in L724).** -/
theorem betaCorrelationFn_two_eq_norm_mul_pfaffian_of_isBetaGauge (μ : Measure W) [SigmaFinite μ]
    {coord c : W → ℂ} (hc : IsBetaGauge coord c) {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * (M - m)) → ℂ[X]} (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1),
      Integrable (fun x : W ↦ coord x ^ k * complexEnsembleWeight c M 4 w x) μ) (y : Fin m → W) :
    (betaCorrelationFn μ coord hm 4 w y : ℂ) = (betaPartitionFn μ coord M 4 w : ℂ)⁻¹ *
      ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ‖coord (y k) - coord (y j)‖ ^ 4 : ℝ) : ℂ) *
      (∏ j : Fin m, c (y j) ^ (2 * (M - m)) * (w (y j) : ℂ)) *
      (corrGramMatrix μ coord (M - m) p (complexEnsembleWeight c M 4 w) y).pfaffian := by
  have h := betaCorrelationFn_eq_norm_mul_hyperpfaffian_of_isBetaGauge μ hc hm
    (by decide : Even 2) (by decide : 0 < 2) hp (fun k hk ↦ hmom k (by simpa using hk)) y
  rw [correlationGramVector_two_eq_matrixBivectorVec, hyperpfaffianVec_two_matrixBivectorVec] at h
  simpa only [show (2 : ℕ) ^ 2 = 4 from rfl, show (4 : ℕ) / 2 = 2 from rfl,
    mul_comm (M - m) 2] using h
/-- **Corollary 4.2 (`β = 4`, real ensemble form, L718–737).** -/
theorem betaCorrelationFn_two_eq_pfaffian_real (μ : Measure W) [SigmaFinite μ] (coord : W → ℝ)
    {M m : ℕ} (hm : m ≤ M) {p : Fin (2 * (M - m)) → ℝ[X]} (hp : IsCompleteMonicFamily p)
    {w : W → ℝ} (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ)
    (y : Fin m → W) : betaCorrelationFn μ (fun x ↦ (coord x : ℂ)) hm 4 w y =
      (betaPartitionFn μ (fun x ↦ (coord x : ℂ)) M 4 w)⁻¹ *
        (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ 4) *
        (∏ j : Fin m, w (y j)) * (realCorrGramMatrix μ coord (M - m) p w y).pfaffian := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, betaCorrelationFn_eq_hyperpfaffian_real μ coord hm
    (by decide : Even 2) (by decide : 0 < 2) hp (fun k hk ↦ hmom k (by simpa using hk)) y,
    realCorrelationGramVector_two_eq_matrixBivectorVec, hyperpfaffianVec_two_matrixBivectorVec]
end SkewInnerAndGram

/-! ### 3. Jet Space `V_M^{(L)}`, Confluent Jet Map `J_y^{(L)}`, and Kernel Characterization -/

private lemma finProdFinEquiv_two_val (m : ℕ) (j : Fin m) (ℓ : Fin 2) :
    ((finProdFinEquiv (j, ℓ) : Fin (m * 2)) : ℕ) = ℓ.val + 2 * j.val := by simp [finProdFinEquiv]
section
variable {R : Type*} [CommRing R]
private lemma mem_degreeLT_of_isCompleteMonicFamily {N : ℕ} {p : Fin N → R[X]}
    (hp : IsCompleteMonicFamily p) (n : Fin N) : p n ∈ degreeLT R N :=
  mem_degreeLT_of_natDegree_lt (Or.inr (((isCompleteMonicFamily_iff p).mp hp n).2 ▸ n.isLt))
private lemma dvd_nodesProdPoly {m : ℕ} (L : ℕ) (y : Fin m → R) (j : Fin m) :
    (X - C (y j)) ^ L ∣ nodesProdPoly L y := by
  rw [nodesProdPoly_def]; simp_rw [nodeFactorPoly_def]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
/-- Upper-triangular coefficient matrix `(p n).coeff k` of `p : Fin N → R[X]`. -/
def coeffUpperMatrix {N : ℕ} (p : Fin N → R[X]) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun k n ↦ (p n).coeff k.val
theorem coeffUpperMatrix_def {N : ℕ} (p : Fin N → R[X]) :
    coeffUpperMatrix p = Matrix.of fun k n ↦ (p n).coeff k.val := by rfl
@[simp, grind =] theorem coeffUpperMatrix_apply {N : ℕ} (p : Fin N → R[X]) (k n : Fin N) :
    coeffUpperMatrix p k n = (p n).coeff k.val := by rfl
private lemma det_coeffUpperMatrix_of_isCompleteMonicFamily {N : ℕ} {p : Fin N → R[X]}
    (hp : IsCompleteMonicFamily p) : (coeffUpperMatrix p).det = 1 := by
  have hp' := (isCompleteMonicFamily_iff p).mp hp
  rw [det_of_isUpperTriangular (M := coeffUpperMatrix p) fun k n hnk ↦ by
    rw [coeffUpperMatrix_apply]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp' n).2.le hnk)]
  exact Finset.prod_eq_one fun n _ ↦ by
    rw [coeffUpperMatrix_apply, ← (hp' n).2]; exact (hp' n).1.leadingCoeff
/-- Basis of `Polynomial.degreeLT R N` formed by a complete monic family `p : Fin N → R[X]`. -/
def basisOfIsCompleteMonicFamily {N : ℕ} {p : Fin N → R[X]} (hp : IsCompleteMonicFamily p) :
    Module.Basis (Fin N) R (degreeLT R N) :=
  let b₀ := degreeLT.basis R N; let U := coeffUpperMatrix p
  have hu : IsUnit U.det := det_coeffUpperMatrix_of_isCompleteMonicFamily hp ▸ isUnit_one
  have hc (v : Fin N → R) : b₀.equivFun
      (∑ n : Fin N, v n • ⟨p n, mem_degreeLT_of_isCompleteMonicFamily hp n⟩) = U *ᵥ v := by
    ext k; simp [b₀, degreeLT.basis_repr, mulVec, dotProduct, U, mul_comm]
  (Pi.basisFun R (Fin N)).map
    { toFun := fun v ↦ ∑ n : Fin N, v n • ⟨p n, mem_degreeLT_of_isCompleteMonicFamily hp n⟩
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_eq_mul, Finset.smul_sum, smul_smul]
      invFun := fun g ↦ U⁻¹ *ᵥ b₀.equivFun g
      left_inv := fun v ↦ by dsimp only; rw [hc, mulVec_mulVec, nonsing_inv_mul U hu, one_mulVec]
      right_inv := fun g ↦ b₀.equivFun.injective <| by
        dsimp only; rw [hc, mulVec_mulVec, mul_nonsing_inv U hu, one_mulVec] }
@[simp, grind =] theorem coe_basisOfIsCompleteMonicFamily {N : ℕ} {p : Fin N → R[X]}
    (hp : IsCompleteMonicFamily p) (n : Fin N) :
    ((basisOfIsCompleteMonicFamily hp n : degreeLT R N) : R[X]) = p n := by
  simp only [basisOfIsCompleteMonicFamily, Module.Basis.map_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply]
  rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm]) (by simp)]; simp
/-- `V_M^{(L)} = \mathrm{span}\{p_0, \ldots, p_{N-1}\} = degreeLT R N`. -/
theorem span_isCompleteMonicFamily_eq_degreeLT {N : ℕ} {p : Fin N → R[X]}
    (hp : IsCompleteMonicFamily p) : Submodule.span R (Set.range p) = degreeLT R N := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦
      hn ▸ mem_degreeLT_of_isCompleteMonicFamily hp n) fun q hq ↦ ?_
  have hq' := congrArg Subtype.val ((basisOfIsCompleteMonicFamily hp).sum_repr ⟨q, hq⟩).symm
  dsimp only at hq'; rw [hq', Submodule.coe_sum]
  exact Submodule.sum_mem _ fun n _ ↦ by
    rw [SetLike.val_smul]; exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨n, (coe_basisOfIsCompleteMonicFamily hp n).symm⟩)
section
variable (L M m : ℕ) (y : Fin m → R)
/-- General-`L` confluent jet evaluation map
`J_y^{(L)} : degreeLT R (L * M) →ₗ[R] (Fin m × Fin L → R)`. -/
def jetEvalMap : degreeLT R (L * M) →ₗ[R] (Fin m × Fin L → R) where
  toFun f jl := (hasseDeriv jl.2.val (f : R[X])).eval (y jl.1)
  map_add' _ _ := funext fun _ ↦ by simp [Submodule.coe_add]
  map_smul' _ _ := funext fun _ ↦ by
    rw [SetLike.val_smul, LinearMap.map_smul, smul_eq_C_mul, eval_mul, eval_C]; rfl
theorem jetEvalMap_def (f : degreeLT R (L * M)) :
    jetEvalMap L M m y f = fun jl ↦ (hasseDeriv jl.2.val (f : R[X])).eval (y jl.1) := by rfl
@[simp, grind =] theorem jetEvalMap_apply (f : degreeLT R (L * M)) (jl : Fin m × Fin L) :
    jetEvalMap L M m y f jl = (hasseDeriv jl.2.val (f : R[X])).eval (y jl.1) := by rfl
end
section
variable (M m : ℕ) (y : Fin m → R)
/-- Ordered `L = 2` confluent jet evaluation map
`J_y(f) = (f(y_0), f'(y_0), \ldots, f(y_{m-1}), f'(y_{m-1})) \in R^{2m}`. -/
def jetEvalTwoVec : degreeLT R (2 * M) →ₗ[R] (Fin (2 * m) → R) where
  toFun f k := jetEvalMap 2 M m y f (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k))
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp
theorem jetEvalTwoVec_def (f : degreeLT R (2 * M)) : jetEvalTwoVec M m y f =
    fun k ↦ jetEvalMap 2 M m y f (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k)) := by rfl
@[simp, grind =] theorem jetEvalTwoVec_apply (f : degreeLT R (2 * M)) (k : Fin (2 * m)) :
    jetEvalTwoVec M m y f k =
      jetEvalMap 2 M m y f (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) k)) := by rfl
/-- Even-indexed coordinates of `jetEvalTwoVec` evaluate `f` at `y j`. -/
theorem jetEvalTwoVec_apply_two_mul (f : degreeLT R (2 * M)) (j : Fin m) :
    jetEvalTwoVec M m y f ⟨2 * j.val, by omega⟩ = (f : R[X]).eval (y j) := by
  have hc : Fin.cast (Nat.mul_comm 2 m) ⟨2 * j.val, by omega⟩ = finProdFinEquiv (j, 0) :=
    Fin.ext (by rw [Fin.val_cast, finProdFinEquiv_two_val]; simp)
  rw [jetEvalTwoVec_apply, hc, Equiv.symm_apply_apply, jetEvalMap_apply]; simp
/-- Odd-indexed coordinates of `jetEvalTwoVec` evaluate `f'` at `y j`. -/
theorem jetEvalTwoVec_apply_two_mul_add_one (f : degreeLT R (2 * M)) (j : Fin m) :
    jetEvalTwoVec M m y f ⟨2 * j.val + 1, by omega⟩ = (f : R[X]).derivative.eval (y j) := by
  have hc : Fin.cast (Nat.mul_comm 2 m) ⟨2 * j.val + 1, by omega⟩ = finProdFinEquiv (j, 1) :=
    Fin.ext (by rw [Fin.val_cast, finProdFinEquiv_two_val]; simp; omega)
  rw [jetEvalTwoVec_apply, hc, Equiv.symm_apply_apply, jetEvalMap_apply]; simp [hasseDeriv_one]
/-- Equality of kernels `\ker J_y = \ker J_y^{(2)}`. -/
theorem ker_jetEvalTwoVec_eq_ker_jetEvalMap :
    LinearMap.ker (jetEvalTwoVec M m y) = LinearMap.ker (jetEvalMap 2 M m y) := by
  ext f; simp only [LinearMap.mem_ker]
  exact ⟨fun h ↦ funext fun ⟨j, ℓ⟩ ↦ by
      simpa [jetEvalTwoVec_apply] using
        congrFun h (Fin.cast (Nat.mul_comm m 2) (finProdFinEquiv (j, ℓ))),
    fun h ↦ funext fun k ↦ by rw [jetEvalTwoVec_apply, h]; rfl⟩
end
end
/-- **General-`L` kernel characterization (L759–770, L956–965):** for pairwise distinct nodes
`y : Fin m → K` with `m ≤ M` over a field `K`,
`\ker J_y^{(L)} = \{ s_{\mathbf{y}} q : q \in degreeLT K (L * (M - m)) \}`. -/
theorem mem_ker_jetEvalMap_iff {K : Type*} [Field K] {L M m : ℕ} (hm : m ≤ M)
    {y : Fin m → K} (hy : Pairwise fun i j ↦ y i ≠ y j) (f : degreeLT K (L * M)) :
    f ∈ LinearMap.ker (jetEvalMap L M m y) ↔
      ∃ q : degreeLT K (L * (M - m)), (f : K[X]) = nodesProdPoly L y * (q : K[X]) := by
  refine ⟨fun hf ↦ ?_, fun ⟨q, hfq⟩ ↦ LinearMap.mem_ker.mpr (funext fun ⟨j, ℓ⟩ ↦ ?_)⟩
  · rw [LinearMap.mem_ker] at hf
    have hdvd : ∀ j : Fin m, nodeFactorPoly L (y j) ∣ (f : K[X]) := fun j ↦ by
      rw [nodeFactorPoly_def, X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
      exact fun i hi ↦ congrFun hf (j, ⟨i, hi⟩)
    have hcop : Pairwise fun i j : Fin m ↦
        IsCoprime (nodeFactorPoly L (y i)) (nodeFactorPoly L (y j)) := fun i j hij ↦ by
      simp only [nodeFactorPoly_def]
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hy hij)))).pow
    obtain ⟨q₀, hq₀⟩ : nodesProdPoly L y ∣ (f : K[X]) :=
      nodesProdPoly_def L y ▸ Fintype.prod_dvd_of_coprime hcop hdvd
    refine ⟨⟨q₀, ?_⟩, hq₀⟩; by_cases hq0 : q₀ = 0
    · subst hq0; exact Submodule.zero_mem _
    · have hmon := monic_nodesProdPoly L y
      have := natDegree_lt_of_mem_degreeLT f.2 (hq₀ ▸ mul_ne_zero hmon.ne_zero hq0)
      rw [hq₀, hmon.natDegree_mul' hq0, natDegree_nodesProdPoly,
        show L * M = L * m + L * (M - m) by rw [← Nat.mul_add, Nat.add_sub_of_le hm]] at this
      exact mem_degreeLT_of_natDegree_lt (Or.inr (by omega))
  · exact X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero.mp
      (hfq ▸ dvd_mul_of_dvd_left (dvd_nodesProdPoly L y j) (q : K[X])) ℓ.val ℓ.isLt
/-- Specialization of `mem_ker_jetEvalMap_iff` to `L = 2` and `jetEvalTwoVec`. -/
theorem mem_ker_jetEvalTwoVec_iff {K : Type*} [Field K] {M m : ℕ} (hm : m ≤ M)
    {y : Fin m → K} (hy : Pairwise fun i j ↦ y i ≠ y j) (f : degreeLT K (2 * M)) :
    f ∈ LinearMap.ker (jetEvalTwoVec M m y) ↔
      ∃ q : degreeLT K (2 * (M - m)), (f : K[X]) = nodesProdPoly 2 y * (q : K[X]) := by
  rw [ker_jetEvalTwoVec_eq_ker_jetEvalMap]; exact mem_ker_jetEvalMap_iff hm hy f
private lemma nodesProdPoly_mul_mem_degreeLT {R : Type*} [CommRing R] (L : ℕ) {M m : ℕ}
    (hm : m ≤ M) (y : Fin m → R) (q : degreeLT R (L * (M - m))) :
    nodesProdPoly L y * (q : R[X]) ∈ degreeLT R (L * M) := by
  by_cases hq0 : (q : R[X]) = 0; · rw [hq0, mul_zero]; exact Submodule.zero_mem _
  · rcases subsingleton_or_nontrivial R with _ | _
    · rw [Subsingleton.elim (nodesProdPoly L y * (q : R[X])) 0]; exact Submodule.zero_mem _
    · have := natDegree_lt_of_mem_degreeLT q.2 hq0
      have := natDegree_mul_le.trans (by rw [natDegree_nodesProdPoly] :
        (nodesProdPoly L y).natDegree + (q : R[X]).natDegree ≤ L * m + (q : R[X]).natDegree)
      have : L * m + L * (M - m) = L * M := by rw [← Nat.mul_add, Nat.add_sub_of_le hm]
      exact mem_degreeLT_of_natDegree_lt (Or.inr (by omega))
section
variable {K : Type*} [Field K] {L M m : ℕ} (hm : m ≤ M) {y : Fin m → K}
  (hy : Pairwise fun i j ↦ y i ≠ y j)
/-- Linear isomorphism `degreeLT K (L * (M - m)) ≃ₗ[K] \ker J_y^{(L)}`. -/
def kerEquivNodesProd : degreeLT K (L * (M - m)) ≃ₗ[K] LinearMap.ker (jetEvalMap L M m y) :=
  LinearEquiv.ofBijective
    ({ toFun := fun q ↦ ⟨⟨nodesProdPoly L y * (q : K[X]), nodesProdPoly_mul_mem_degreeLT L hm y q⟩,
        (mem_ker_jetEvalMap_iff hm hy _).mpr ⟨q, rfl⟩⟩
       map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (mul_add _ _ _))
       map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by
         simp only [SetLike.val_smul, smul_eq_C_mul, RingHom.id_apply]; ring)) } :
      degreeLT K (L * (M - m)) →ₗ[K] LinearMap.ker (jetEvalMap L M m y))
    ⟨fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ (monic_nodesProdPoly L y).ne_zero (congrArg
      (fun x : LinearMap.ker (jetEvalMap L M m y) ↦ ((x : degreeLT K (L * M)) : K[X])) h)),
     fun ⟨f, hf⟩ ↦ let ⟨q, hfq⟩ := (mem_ker_jetEvalMap_iff hm hy f).mp hf
      ⟨q, Subtype.ext (Subtype.ext hfq.symm)⟩⟩
@[simp, grind =] theorem coe_kerEquivNodesProd (q : degreeLT K (L * (M - m))) :
    ((kerEquivNodesProd hm hy q : LinearMap.ker (jetEvalMap L M m y)) : K[X]) =
      nodesProdPoly L y * (q : K[X]) := by rfl
/-- Ordered basis `\{s_{\mathbf{y}} p_0, \ldots, s_{\mathbf{y}} p_{L(M-m)-1}\}` of
`\ker J_y^{(L)}`. -/
def kerBasisOfIsCompleteMonicFamily {p : Fin (L * (M - m)) → K[X]}
    (hp : IsCompleteMonicFamily p) :
    Module.Basis (Fin (L * (M - m))) K (LinearMap.ker (jetEvalMap L M m y)) :=
  (basisOfIsCompleteMonicFamily hp).map (kerEquivNodesProd hm hy)
@[simp, grind =] theorem coe_kerBasisOfIsCompleteMonicFamily {p : Fin (L * (M - m)) → K[X]}
    (hp : IsCompleteMonicFamily p) (k : Fin (L * (M - m))) :
    ((kerBasisOfIsCompleteMonicFamily hm hy hp k : LinearMap.ker (jetEvalMap L M m y)) : K[X]) =
      nodesProdPoly L y * p k := by simp [kerBasisOfIsCompleteMonicFamily]
include hm hy
/-- Dimension `\dim_K \ker J_y^{(L)} = L (M - m)` when `y` has pairwise distinct nodes. -/
theorem finrank_ker_jetEvalMap :
    Module.finrank K (LinearMap.ker (jetEvalMap L M m y)) = L * (M - m) := by
  rw [← (kerEquivNodesProd hm hy).finrank_eq, Module.finrank_eq_card_basis
    (basisOfIsCompleteMonicFamily (isCompleteMonicFamily_monomialFamily K (L * (M - m)))),
    Fintype.card_fin]
end
/-- **Necessity of distinct nodes (`Pairwise (y i ≠ y j)`):** when `y = ![0, 0]` over `ℚ`,
`X^2 ∈ \ker J_y^{(2)}` even though `2 * (2 - 2) = 0`. -/
theorem ker_jetEvalMap_coalescent_witness :
    let X2 : degreeLT ℚ (2 * 2) := ⟨X ^ 2, mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by rw [natDegree_X_pow]; decide)))⟩
    X2 ∈ LinearMap.ker (jetEvalMap 2 2 2 (![0, 0] : Fin 2 → ℚ)) ∧ (X2 : ℚ[X]) ≠ 0 ∧
      Module.finrank ℚ (LinearMap.ker (jetEvalMap 2 2 2 (![0, 0] : Fin 2 → ℚ))) ≠
        2 * (2 - 2) := by
  intro X2
  have hmem : X2 ∈ LinearMap.ker (jetEvalMap 2 2 2 (![0, 0] : Fin 2 → ℚ)) :=
    LinearMap.mem_ker.mpr <| funext fun ⟨j, ℓ⟩ ↦ by
      fin_cases j <;> fin_cases ℓ <;> rw [jetEvalMap_apply] <;> simp [X2, hasseDeriv_one]
  have : Module.Finite ℚ (degreeLT ℚ (2 * 2)) := Module.Finite.of_basis (degreeLT.basis ℚ (2 * 2))
  refine ⟨hmem, by simp [X2], fun h0 ↦ ?_⟩
  have h0' : LinearMap.ker (jetEvalMap 2 2 2 (![0, 0] : Fin 2 → ℚ)) = ⊥ := by simpa using h0
  simp [h0', X2] at hmem

/-! ### 4. Jacobi Complementary Minor Reduction, Matrix Kernel `\mathbb{K}_M`, and Witnesses -/

section
variable {R : Type*} [CommRing R] {M m : ℕ} (p : Fin (2 * M) → R[X]) (y : Fin m → R)
/-- Adapted polynomial family `(s_{\mathbf{y}} p_0, \ldots, s_{\mathbf{y}} p_{2(M-m)-1},
p_0, \ldots, p_{2m-1})` of `V_M` (L781–785). -/
def adaptedBasisPoly (j : Fin (2 * M)) : R[X] :=
  if _ : (j : ℕ) < 2 * (M - m) then nodesProdPoly 2 y * p ⟨j.val, by omega⟩
  else p ⟨j.val - 2 * (M - m), by omega⟩
theorem adaptedBasisPoly_def (j : Fin (2 * M)) : adaptedBasisPoly p y j =
    if _ : (j : ℕ) < 2 * (M - m) then nodesProdPoly 2 y * p ⟨j.val, by omega⟩
    else p ⟨j.val - 2 * (M - m), by omega⟩ := by rfl
theorem adaptedBasisPoly_lt {j : Fin (2 * M)} (hj : (j : ℕ) < 2 * (M - m)) :
    adaptedBasisPoly p y j = nodesProdPoly 2 y * p ⟨j.val, by omega⟩ := by
  rw [adaptedBasisPoly_def, dite_eq_left hj]
theorem adaptedBasisPoly_ge {j : Fin (2 * M)} (hj : 2 * (M - m) ≤ (j : ℕ)) :
    adaptedBasisPoly p y j = p ⟨j.val - 2 * (M - m), by omega⟩ := by
  rw [adaptedBasisPoly_def, dite_eq_right (not_lt.mpr hj)]
/-- Change-of-basis matrix `P` expressing `adaptedBasisPoly` in terms of `p`. -/
def adaptedBasisMatrix : Matrix (Fin (2 * M)) (Fin (2 * M)) R :=
  (coeffUpperMatrix p)⁻¹ * coeffUpperMatrix (adaptedBasisPoly p y)
theorem adaptedBasisMatrix_def : adaptedBasisMatrix p y =
    (coeffUpperMatrix p)⁻¹ * coeffUpperMatrix (adaptedBasisPoly p y) := by rfl
end
private lemma adaptedBasisPoly_mem_degreeLT {R : Type*} [CommRing R] {M m : ℕ}
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → R) (j : Fin (2 * M)) :
    adaptedBasisPoly p y j ∈ degreeLT R (2 * M) := by
  by_cases hj : (j : ℕ) < 2 * (M - m)
  · rw [adaptedBasisPoly_lt p y hj]; rcases subsingleton_or_nontrivial R with _ | _
    · rw [Subsingleton.elim (nodesProdPoly 2 y * _) 0]; exact Submodule.zero_mem _
    · exact mem_degreeLT_of_natDegree_lt (Or.inr (lt_of_le_of_lt natDegree_mul_le (by
        rw [natDegree_nodesProdPoly, ((isCompleteMonicFamily_iff p).mp hp _).2]; dsimp; omega)))
  · rw [adaptedBasisPoly_ge p y (not_lt.mp hj)]; exact mem_degreeLT_of_isCompleteMonicFamily hp _
/-- Basis expansion `∑ i, C (P i j) * p i = adaptedBasisPoly p y j`. -/
theorem sum_adaptedBasisMatrix_mul_eq {R : Type*} [CommRing R] {M m : ℕ} {p : Fin (2 * M) → R[X]}
    (hp : IsCompleteMonicFamily p) (y : Fin m → R) (j : Fin (2 * M)) :
    ∑ i : Fin (2 * M), C (adaptedBasisMatrix p y i j) * p i = adaptedBasisPoly p y j := by
  have hmul : coeffUpperMatrix p * adaptedBasisMatrix p y =
      coeffUpperMatrix (adaptedBasisPoly p y) := by
    rw [adaptedBasisMatrix_def, ← mul_assoc, mul_nonsing_inv _
      (det_coeffUpperMatrix_of_isCompleteMonicFamily hp ▸ isUnit_one), one_mul]
  have hlhs : (∑ i : Fin (2 * M), C (adaptedBasisMatrix p y i j) * p i) ∈ degreeLT R (2 * M) :=
    Submodule.sum_mem _ fun i _ ↦ by
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (mem_degreeLT_of_isCompleteMonicFamily hp i)
  rw [poly_eq_sum_fin_of_mem_degreeLT hlhs,
    poly_eq_sum_fin_of_mem_degreeLT (adaptedBasisPoly_mem_degreeLT hp y j)]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * X ^ k.val) (congrArg C ?_)
  have hcoeff : (∑ i : Fin (2 * M), C (adaptedBasisMatrix p y i j) * p i).coeff k.val =
      (coeffUpperMatrix p * adaptedBasisMatrix p y) k j := by
    rw [← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_C_mul, Matrix.mul_apply,
      coeffUpperMatrix_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcoeff, hmul]; rfl
private lemma finRotate_pow_val {N : ℕ} :
    ∀ (c : ℕ) (k : Fin N), (((finRotate N) ^ c) k : ℕ) = (k.val + c) % N
  | 0, k => (Nat.mod_eq_of_lt k.isLt).symm
  | c + 1, k => by
    rcases N with _ | N'; · exact Fin.elim0 k
    · rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one' (N' + 1),
        finRotate_pow_val c k, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
/-- **Unimodularity of the adapted change-of-basis matrix (L786–788):** `\det P = 1`. -/
theorem det_adaptedBasisMatrix {R : Type*} [CommRing R] {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → R) :
    (adaptedBasisMatrix p y).det = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _; · exact Subsingleton.elim _ _
  rcases M with _ | M'
  · have : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Nat.not_lt_zero _ i.isLt⟩; exact det_isEmpty
  · let σ : Equiv.Perm (Fin (2 * (M' + 1))) := (finRotate (2 * (M' + 1))) ^ (2 * (M' + 1 - m))
    have hsign : Equiv.Perm.sign σ = 1 := by
      rw [map_pow, sign_finRotate, ← pow_mul, Even.neg_one_pow (Even.mul_left (even_two_mul _) _)]
    have hσ (k : Fin (2 * (M' + 1))) :
        (σ k).val = (k.val + 2 * (M' + 1 - m)) % (2 * (M' + 1)) := finRotate_pow_val _ k
    let q : Fin (2 * (M' + 1)) → R[X] := adaptedBasisPoly p y ∘ σ
    have hp' := (isCompleteMonicFamily_iff p).mp hp
    have hq : IsCompleteMonicFamily q := (isCompleteMonicFamily_iff q).mpr fun k ↦ by
      dsimp only [q, Function.comp_apply]; by_cases hk : k.val < 2 * m
      · have : (σ k).val = k.val + 2 * (M' + 1 - m) := hσ k ▸ Nat.mod_eq_of_lt (by omega)
        rw [adaptedBasisPoly_ge p y (by omega), show (⟨(σ k).val - 2 * (M' + 1 - m), by omega⟩ :
          Fin (2 * (M' + 1))) = k from Fin.ext (by dsimp; omega)]
        exact hp' k
      · have : (σ k).val = k.val - 2 * m := by
          rw [hσ, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [adaptedBasisPoly_lt p y (by omega)]
        exact ⟨(monic_nodesProdPoly 2 y).mul (hp' (σ k)).1, by
          rw [(monic_nodesProdPoly 2 y).natDegree_mul (hp' (σ k)).1, natDegree_nodesProdPoly,
            (hp' (σ k)).2]; omega⟩
    have hdet := congrArg Matrix.det (show (adaptedBasisMatrix p y).submatrix id σ =
        (coeffUpperMatrix p)⁻¹ * coeffUpperMatrix q from by
      ext i k; simp [adaptedBasisMatrix_def, Matrix.mul_apply, q])
    rwa [det_permute', hsign, Units.val_one, Int.cast_one, one_mul, det_mul, det_nonsing_inv,
      det_coeffUpperMatrix_of_isCompleteMonicFamily hp,
      det_coeffUpperMatrix_of_isCompleteMonicFamily hq, Ring.inverse_one, mul_one] at hdet
section
variable {R : Type*} [CommRing R] {M : ℕ} (p : Fin (2 * M) → R[X]) (x : R)
/-- `2 × 2M` single-point jet matrix `\mathcal{J}(x)` (L834–840). -/
def jetBlockMatrix : Matrix (Fin 2) (Fin (2 * M)) R :=
  Matrix.of fun ℓ n ↦ (hasseDeriv ℓ.val (p n)).eval x
theorem jetBlockMatrix_def :
    jetBlockMatrix p x = Matrix.of fun ℓ n ↦ (hasseDeriv ℓ.val (p n)).eval x := by rfl
@[simp, grind =] theorem jetBlockMatrix_apply (ℓ : Fin 2) (n : Fin (2 * M)) :
    jetBlockMatrix p x ℓ n = (hasseDeriv ℓ.val (p n)).eval x := by rfl
/-- Row `0` of `jetBlockMatrix p x` gives polynomial evaluations `(p n).eval x`. -/
theorem jetBlockMatrix_zero_row (n : Fin (2 * M)) :
    jetBlockMatrix p x 0 n = (p n).eval x := by simp
/-- Row `1` of `jetBlockMatrix p x` gives derivative evaluations `(p n).derivative.eval x`. -/
theorem jetBlockMatrix_one_row (n : Fin (2 * M)) :
    jetBlockMatrix p x 1 n = (p n).derivative.eval x := by simp [hasseDeriv_one]
end
section
variable {R : Type*} [CommRing R] (M : ℕ) (p : Fin (2 * M) → R[X]) {m : ℕ} (y : Fin m → R)
/-- `2m × 2M` confluent jet matrix `J_{\mathbf{y}}` stacking `\mathcal{J}(y_i)`. -/
def jetMatrix : Matrix (Fin (2 * m)) (Fin (2 * M)) R := Matrix.of fun r n ↦
  jetBlockMatrix p (y ⟨r.val / 2, by omega⟩) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ n
theorem jetMatrix_def : jetMatrix M p y = Matrix.of fun r n ↦
    jetBlockMatrix p (y ⟨r.val / 2, by omega⟩) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ n := by rfl
@[simp, grind =] theorem jetMatrix_apply (r : Fin (2 * m)) (n : Fin (2 * M)) :
    jetMatrix M p y r n = (hasseDeriv (r.val % 2) (p n)).eval (y ⟨r.val / 2, by omega⟩) := by rfl
end
section
variable {R : Type*} [CommRing R] {M m : ℕ} (hm : m ≤ M) (p : Fin (2 * M) → R[X]) (y : Fin m → R)
/-- `2m × 2m` confluent evaluation block `\mathbf{H}_{\mathbf{y}}` (L792–798). -/
def confluentJetBlockMatrix : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun r k ↦ jetMatrix M p y r ⟨k.val, by omega⟩
theorem confluentJetBlockMatrix_def : confluentJetBlockMatrix hm p y =
    Matrix.of fun r k ↦ jetMatrix M p y r ⟨k.val, by omega⟩ := by rfl
@[simp, grind =] theorem confluentJetBlockMatrix_apply (r k : Fin (2 * m)) :
    confluentJetBlockMatrix hm p y r k = jetMatrix M p y r ⟨k.val, by omega⟩ := by rfl
end
private lemma jetMatrix_mul_adaptedBasisMatrix_apply {R : Type*} [CommRing R] {M m : ℕ}
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → R) (r : Fin (2 * m))
    (j : Fin (2 * M)) : (jetMatrix M p y * adaptedBasisMatrix p y) r j =
      (hasseDeriv (r.val % 2) (adaptedBasisPoly p y j)).eval (y ⟨r.val / 2, by omega⟩) := by
  rw [Matrix.mul_apply, ← sum_adaptedBasisMatrix_mul_eq hp y j, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jetMatrix_apply, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, eval_mul, eval_C]; ring
/-- Vanishing of the prefix `2(M - m)` columns of `J_{\mathbf{y}} P` (L789–798). -/
theorem jetMatrix_mul_adaptedBasisMatrix_left {R : Type*} [CommRing R] {M m : ℕ}
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → R)
    (r : Fin (2 * m)) (j : Fin (2 * (M - m))) :
    (jetMatrix M p y * adaptedBasisMatrix p y) r ⟨j.val, by omega⟩ = 0 := by
  rw [jetMatrix_mul_adaptedBasisMatrix_apply hp y r ⟨j.val, by omega⟩,
    adaptedBasisPoly_lt p y j.isLt]
  exact X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero.mp
    (dvd_mul_of_dvd_left (dvd_nodesProdPoly 2 y ⟨r.val / 2, by omega⟩) _)
    (r.val % 2) (Nat.mod_lt _ (by decide))
/-- Identification of the trailing `2m` columns of `J_{\mathbf{y}} P` with
`\mathbf{H}_{\mathbf{y}}` (L789–798). -/
theorem jetMatrix_mul_adaptedBasisMatrix_right {R : Type*} [CommRing R] {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → R) (r k : Fin (2 * m)) :
    (jetMatrix M p y * adaptedBasisMatrix p y) r ⟨2 * (M - m) + k.val, by omega⟩ =
      confluentJetBlockMatrix hm p y r k := by
  rw [jetMatrix_mul_adaptedBasisMatrix_apply hp y r ⟨2 * (M - m) + k.val, by omega⟩,
    adaptedBasisPoly_ge p y (Nat.le_add_right _ _), confluentJetBlockMatrix_apply, jetMatrix_apply]
  exact congrArg (fun idx ↦ (hasseDeriv (r.val % 2) (p idx)).eval (y ⟨r.val / 2, by omega⟩))
    (Fin.ext (by simp))
/-- **Confluent Vandermonde determinant of `\mathbf{H}_{\mathbf{y}}` (L804–806):**
`\det \mathbf{H}_{\mathbf{y}} = \prod_{i < j} (y_j - y_i)^4`. -/
theorem det_confluentJetBlockMatrix {R : Type*} [CommRing R] {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → R) :
    (confluentJetBlockMatrix hm p y).det = ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ 4 := by
  let pSub : Fin (m * 2) → R[X] := fun k ↦ p ⟨k.val, by omega⟩
  have hpSub : IsCompleteMonicFamily pSub := (isCompleteMonicFamily_iff pSub).mpr fun k ↦
    (isCompleteMonicFamily_iff p).mp hp ⟨k.val, by omega⟩
  let e : Fin (2 * m) ≃ Fin (m * 2) := finCongr (Nat.mul_comm 2 m)
  have hmat : confluentJetBlockMatrix hm p y =
      ((hasseConfluentVandermonde pSub y)ᵀ).submatrix e e := by
    ext r k; simp only [confluentJetBlockMatrix_apply, jetMatrix_apply, submatrix_apply,
      transpose_apply, hasseConfluentVandermonde_apply, pSub]
    let ab := finProdFinEquiv.symm (e r); have := ab.2.isLt
    have h1 : ab.2.val + 2 * ab.1.val = r.val := (finProdFinEquiv_two_val ..).symm.trans
      (congrArg Fin.val (finProdFinEquiv.apply_symm_apply (e r)))
    rw [show (⟨r.val / 2, by omega⟩ : Fin m) = ab.1 from Fin.ext (by dsimp; omega),
      show r.val % 2 = ab.2.val by omega]; rfl
  rw [hmat, det_submatrix_equiv_self, det_transpose, det_hasseConfluentVandermonde hpSub y]; rfl
private lemma transpose_adaptedBasisMatrix_mul_gramRCLike_mul {𝕜 W : Type*} [RCLike 𝕜]
    [MeasurableSpace W] (μ : Measure W) (coord : W → 𝕜) {M m : ℕ} {p : Fin (2 * M) → 𝕜[X]}
    (hp : IsCompleteMonicFamily p) {u : W → 𝕜}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (y : Fin m → W) (i j : Fin (2 * (M - m))) :
    ((adaptedBasisMatrix p (coord ∘ y))ᵀ *
        (Matrix.of fun a b ↦ skewInnerPolyRCLike μ coord u (p a) (p b)) *
        adaptedBasisMatrix p (coord ∘ y)) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      skewInnerPolyRCLike μ coord u (nodesProdPoly 2 (coord ∘ y) * p ⟨i.val, by omega⟩)
        (nodesProdPoly 2 (coord ∘ y) * p ⟨j.val, by omega⟩) := by
  let P := adaptedBasisMatrix p (coord ∘ y)
  have hmem_c (c : 𝕜) (a : Fin (2 * M)) : C c * p a ∈ degreeLT 𝕜 (2 * M) := by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ c (mem_degreeLT_of_isCompleteMonicFamily hp a)
  have hsum_eq (r : Fin (2 * M)) := sum_adaptedBasisMatrix_mul_eq hp (coord ∘ y) r
  rw [← adaptedBasisPoly_lt p (coord ∘ y) (j := ⟨i.val, by omega⟩) i.isLt,
    ← adaptedBasisPoly_lt p (coord ∘ y) (j := ⟨j.val, by omega⟩) j.isLt,
    ← hsum_eq ⟨i.val, by omega⟩, ← hsum_eq ⟨j.val, by omega⟩,
    skewInnerPolyRCLike_sum_left Finset.univ _ _ fun a _ ↦
      integrable_wronskianEval_two_of_moments_rclike hmom (hmem_c _ a)
        (hsum_eq _ ▸ adaptedBasisPoly_mem_degreeLT hp (coord ∘ y) _)]
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [skewInnerPolyRCLike_sum_right Finset.univ _ _ fun b _ ↦
    integrable_wronskianEval_two_of_moments_rclike hmom (hmem_c _ b) (hmem_c _ a)]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [skewInnerPolyRCLike_C_mul_left, skewInnerPolyRCLike_C_mul_right]; ring
/-- Congruence identity `(Pᵀ \mathbf{G} P)_{[2(M-m)), [2(M-m))} = \mathbf{G}_{\mathbf{y}}`. -/
theorem transpose_adaptedBasisMatrix_mul_gramMatrix_mul {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (coord : W → ℂ) {M m : ℕ} {p : Fin (2 * M) → ℂ[X]}
    (hp : IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ) (y : Fin m → W) :
    ((adaptedBasisMatrix p (coord ∘ y))ᵀ * gramMatrix μ coord M p u *
        adaptedBasisMatrix p (coord ∘ y)).submatrix
        (fun i : Fin (2 * (M - m)) ↦ ⟨i.val, by omega⟩)
        (fun j : Fin (2 * (M - m)) ↦ ⟨j.val, by omega⟩) =
      corrGramMatrix μ coord (M - m) (fun k ↦ p ⟨k.val, by omega⟩) u y := by
  ext i j; exact transpose_adaptedBasisMatrix_mul_gramRCLike_mul μ coord hp hmom y i j
/-- Real congruence identity `(Pᵀ \mathbf{G} P)_{[2(M-m)), [2(M-m))} = \mathbf{G}_{\mathbf{y}}`. -/
theorem transpose_adaptedBasisMatrix_mul_realGramMatrix_mul {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (coord : W → ℝ) {M m : ℕ} {p : Fin (2 * M) → ℝ[X]}
    (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ) (y : Fin m → W) :
    ((adaptedBasisMatrix p (coord ∘ y))ᵀ * realGramMatrix μ coord M p w *
        adaptedBasisMatrix p (coord ∘ y)).submatrix
        (fun i : Fin (2 * (M - m)) ↦ ⟨i.val, by omega⟩)
        (fun j : Fin (2 * (M - m)) ↦ ⟨j.val, by omega⟩) =
      realCorrGramMatrix μ coord (M - m) (fun k ↦ p ⟨k.val, by omega⟩) w y := by
  ext i j; exact transpose_adaptedBasisMatrix_mul_gramRCLike_mul μ coord hp hmom y i j
private lemma pfaffian_submatrix_finCongr {R : Type*} [CommRing R] {a : ℕ} :
    ∀ {b : ℕ} (h : a = b) (A : Matrix (Fin (2 * b)) (Fin (2 * b)) R),
      (A.submatrix (finCongr (congrArg (2 * ·) h))
        (finCongr (congrArg (2 * ·) h))).pfaffian = A.pfaffian
  | _, rfl, A => by simp [submatrix_id_id]
private lemma jacobi_jet_reduction_field {K : Type*} [Field K] {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → K[X]} (hp : IsCompleteMonicFamily p) (y : Fin m → K)
    {G : Matrix (Fin (2 * M)) (Fin (2 * M)) K} (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0)
    (hZ : G.pfaffian ≠ 0) :
    (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ 4) *
        (((adaptedBasisMatrix p y)ᵀ * G * adaptedBasisMatrix p y).submatrix
          (fun i : Fin (2 * (M - m)) ↦ ⟨i.val, by omega⟩)
          (fun j : Fin (2 * (M - m)) ↦ ⟨j.val, by omega⟩)).pfaffian / G.pfaffian =
      (-(jetMatrix M p y * G⁻¹ * (jetMatrix M p y)ᵀ)).pfaffian := by
  have hsum : M - m + m = M := Nat.sub_add_cancel hm
  let e : Fin (2 * (M - m + m)) ≃ Fin (2 * M) := finCongr (congrArg (2 * ·) hsum)
  let G' := G.submatrix e e; let P := adaptedBasisMatrix p y; let P' := P.submatrix e e
  let J := jetMatrix M p y; let J' := J.submatrix id e
  have hG'_tr : G'ᵀ = -G' := by ext i j; simpa [G'] using congrFun (congrFun hG (e i)) (e j)
  have hG'_pf : G'.pfaffian = G.pfaffian := pfaffian_submatrix_finCongr hsum G
  have hJ'_mul : J' * P' = (J * P).submatrix id e := submatrix_mul_equiv J P id e e
  have hjac := det_mul_pfaffian_submatrix_congr_div_pfaffian_of_det_eq_one hG'_tr (fun i ↦ hd (e i))
    ((pfaffian_ne_zero_iff_det_ne_zero hG'_tr (fun i ↦ hd (e i))).mp (hG'_pf ▸ hZ))
    ((det_submatrix_equiv_self e P).trans (det_adaptedBasisMatrix hm hp y)) J'
    (confluentJetBlockMatrix hm p y)
    (fun i j ↦ by
      rw [hJ'_mul, submatrix_apply, id_eq]; exact jetMatrix_mul_adaptedBasisMatrix_left hp y i j)
    (fun i j ↦ by
      rw [hJ'_mul, submatrix_apply, id_eq]
      exact jetMatrix_mul_adaptedBasisMatrix_right hm hp y i j)
  have hPGP : P'ᵀ * G' * P' = (Pᵀ * G * P).submatrix e e := by
    rw [transpose_submatrix, submatrix_mul_equiv Pᵀ G _ e _, submatrix_mul_equiv (Pᵀ * G) P _ e _]
  have hG'_inv : G'⁻¹ = G⁻¹.submatrix e e := inv_eq_right_inv <| by
    rw [submatrix_mul_equiv G G⁻¹ _ e _, mul_nonsing_inv G
      ((pfaffian_ne_zero_iff_det_ne_zero hG hd).mp hZ).isUnit, submatrix_one_equiv]
  have hJGJ : J' * G'⁻¹ * J'ᵀ = J * G⁻¹ * Jᵀ := by
    rw [hG'_inv, submatrix_mul_equiv J G⁻¹ id e e, transpose_submatrix,
      submatrix_mul_equiv (J * G⁻¹) Jᵀ id e id, submatrix_id_id]
  rw [det_confluentJetBlockMatrix hm hp y, hPGP, hG'_pf, hJGJ] at hjac; exact hjac
/-- **Jacobi complementary minor reduction (L815–820, complex form).** -/
theorem prod_sub_mul_pfaffian_corrGramMatrix_div_gramMatrix {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (coord : W → ℂ) {M m : ℕ} (hm : m ≤ M) {p : Fin (2 * M) → ℂ[X]}
    (hp : IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (hZ : (gramMatrix μ coord M p u).pfaffian ≠ 0) (y : Fin m → W) :
    (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ 4) *
        (corrGramMatrix μ coord (M - m) (fun k ↦ p ⟨k.val, by omega⟩) u y).pfaffian /
        (gramMatrix μ coord M p u).pfaffian =
      (-(jetMatrix M p (coord ∘ y) * (gramMatrix μ coord M p u)⁻¹ *
        (jetMatrix M p (coord ∘ y))ᵀ)).pfaffian := by
  rw [← transpose_adaptedBasisMatrix_mul_gramMatrix_mul μ coord hp hmom y]
  exact jacobi_jet_reduction_field hm hp (coord ∘ y)
    (transpose_gramMatrix μ coord M p u) (diag_gramMatrix μ coord M p u) hZ
/-- **Jacobi complementary minor reduction (L815–820, real form).** -/
theorem prod_sub_mul_pfaffian_realCorrGramMatrix_div_realGramMatrix {W : Type*}
    [MeasurableSpace W] (μ : Measure W) (coord : W → ℝ) {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → ℝ[X]} (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ)
    (hZ : (realGramMatrix μ coord M p w).pfaffian ≠ 0) (y : Fin m → W) :
    (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ 4) *
        (realCorrGramMatrix μ coord (M - m) (fun k ↦ p ⟨k.val, by omega⟩) w y).pfaffian /
        (realGramMatrix μ coord M p w).pfaffian =
      (-(jetMatrix M p (coord ∘ y) * (realGramMatrix μ coord M p w)⁻¹ *
        (jetMatrix M p (coord ∘ y))ᵀ)).pfaffian := by
  rw [← transpose_adaptedBasisMatrix_mul_realGramMatrix_mul μ coord hp hmom y]
  exact jacobi_jet_reduction_field hm hp (coord ∘ y)
    (transpose_realGramMatrix μ coord M p w) (diag_realGramMatrix μ coord M p w) hZ
section
variable {M : ℕ} {R : Type*} [CommRing R] (G : Matrix (Fin (2 * M)) (Fin (2 * M)) R)
  (p : Fin (2 * M) → R[X]) (x y : R)
/-- Scalar prekernel `\kappa_M(x, y) = -\mathbf{p}(x)^{\mathsf T} \mathbf{G}^{-1} \mathbf{p}(y)`
(L873–876). -/
def scalarPrekernel : R := -(Matrix.vecMul (fun n ↦ (p n).eval x) G⁻¹ ⬝ᵥ fun n ↦ (p n).eval y)
theorem scalarPrekernel_def : scalarPrekernel G p x y =
    -(Matrix.vecMul (fun n ↦ (p n).eval x) G⁻¹ ⬝ᵥ fun n ↦ (p n).eval y) := by rfl
private lemma neg_jetBlockMatrix_mul_inv_mul_transpose_apply (a b : Fin 2) :
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) a b =
      -(Matrix.vecMul (fun n ↦ (hasseDeriv a.val (p n)).eval x) G⁻¹ ⬝ᵥ
        fun n ↦ (hasseDeriv b.val (p n)).eval y) := by
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, jetBlockMatrix_apply]; rfl
theorem neg_jetBlockMatrix_mul_inv_mul_transpose_apply_zero_zero :
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 0 0 = scalarPrekernel G p x y := by
  rw [neg_jetBlockMatrix_mul_inv_mul_transpose_apply, scalarPrekernel_def]; simp
theorem neg_jetBlockMatrix_mul_inv_mul_transpose_apply_zero_one :
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 0 1 =
      -(Matrix.vecMul (fun n ↦ (p n).eval x) G⁻¹ ⬝ᵥ fun n ↦ (p n).derivative.eval y) := by
  rw [neg_jetBlockMatrix_mul_inv_mul_transpose_apply]; simp [hasseDeriv_one]
theorem neg_jetBlockMatrix_mul_inv_mul_transpose_apply_one_zero :
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 1 0 =
      -(Matrix.vecMul (fun n ↦ (p n).derivative.eval x) G⁻¹ ⬝ᵥ fun n ↦ (p n).eval y) := by
  rw [neg_jetBlockMatrix_mul_inv_mul_transpose_apply]; simp [hasseDeriv_one]
theorem neg_jetBlockMatrix_mul_inv_mul_transpose_apply_one_one :
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 1 1 =
      -(Matrix.vecMul (fun n ↦ (p n).derivative.eval x) G⁻¹ ⬝ᵥ
        fun n ↦ (p n).derivative.eval y) := by
  rw [neg_jetBlockMatrix_mul_inv_mul_transpose_apply]; simp [hasseDeriv_one]
end
private lemma hasDerivAt_neg_vecMul_dot_eval {M : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (G : Matrix (Fin (2 * M)) (Fin (2 * M)) 𝕜) (p : Fin (2 * M) → 𝕜[X])
    (v : Fin (2 * M) → 𝕜) (y : 𝕜) :
    HasDerivAt (fun z ↦ -(Matrix.vecMul v G⁻¹ ⬝ᵥ fun n ↦ (p n).eval z))
      (-(Matrix.vecMul v G⁻¹ ⬝ᵥ fun n ↦ (p n).derivative.eval y)) y := by
  simp_rw [dotProduct]
  exact (HasDerivAt.fun_sum fun n _ ↦ ((p n).hasDerivAt y).const_mul _).fun_neg
private lemma hasDerivAt_neg_eval_vecMul_dot {M : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (G : Matrix (Fin (2 * M)) (Fin (2 * M)) 𝕜) (p : Fin (2 * M) → 𝕜[X])
    (w : Fin (2 * M) → 𝕜) (x : 𝕜) :
    HasDerivAt (fun z ↦ -(Matrix.vecMul (fun n ↦ (p n).eval z) G⁻¹ ⬝ᵥ w))
      (-(Matrix.vecMul (fun n ↦ (p n).derivative.eval x) G⁻¹ ⬝ᵥ w)) x := by
  simp_rw [← Matrix.dotProduct_mulVec, dotProduct]
  exact (HasDerivAt.fun_sum fun n _ ↦ ((p n).hasDerivAt x).mul_const _).fun_neg
section
variable {M : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  (G : Matrix (Fin (2 * M)) (Fin (2 * M)) 𝕜) (p : Fin (2 * M) → 𝕜[X]) (x y : 𝕜)
theorem hasDerivAt_scalarPrekernel_right : HasDerivAt (fun y' ↦ scalarPrekernel G p x y')
    ((-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 0 1) y :=
  (neg_jetBlockMatrix_mul_inv_mul_transpose_apply_zero_one G p x y).symm ▸
    hasDerivAt_neg_vecMul_dot_eval G p _ y
theorem deriv_scalarPrekernel_right : deriv (fun y' ↦ scalarPrekernel G p x y') y =
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 0 1 :=
  (hasDerivAt_scalarPrekernel_right G p x y).deriv
theorem hasDerivAt_scalarPrekernel_left : HasDerivAt (fun x' ↦ scalarPrekernel G p x' y)
    ((-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 1 0) x :=
  (neg_jetBlockMatrix_mul_inv_mul_transpose_apply_one_zero G p x y).symm ▸
    hasDerivAt_neg_eval_vecMul_dot G p _ x
theorem deriv_scalarPrekernel_left : deriv (fun x' ↦ scalarPrekernel G p x' y) x =
    (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 1 0 :=
  (hasDerivAt_scalarPrekernel_left G p x y).deriv
theorem hasDerivAt_deriv_scalarPrekernel :
    HasDerivAt (fun x' ↦ deriv (fun y' ↦ scalarPrekernel G p x' y') y)
      ((-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 1 1) x := by
  simp_rw [deriv_scalarPrekernel_right, neg_jetBlockMatrix_mul_inv_mul_transpose_apply_zero_one,
    neg_jetBlockMatrix_mul_inv_mul_transpose_apply_one_one]
  exact hasDerivAt_neg_eval_vecMul_dot G p _ x
theorem deriv_deriv_scalarPrekernel :
    deriv (fun x' ↦ deriv (fun y' ↦ scalarPrekernel G p x' y') y) x =
      (-(jetBlockMatrix p x * G⁻¹ * (jetBlockMatrix p y)ᵀ)) 1 1 :=
  (hasDerivAt_deriv_scalarPrekernel G p x y).deriv
end
private lemma neg_jetBlockMatrix_eq_deriv_matrix {M : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (G : Matrix (Fin (2 * M)) (Fin (2 * M)) 𝕜) (p : Fin (2 * M) → 𝕜[X]) (x₁ x₂ : 𝕜) :
    -(jetBlockMatrix p x₁ * G⁻¹ * (jetBlockMatrix p x₂)ᵀ) = Matrix.of (fun i j : Fin 2 ↦
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then scalarPrekernel G p x₁ x₂
        else deriv (fun y' ↦ scalarPrekernel G p x₁ y') x₂)
      else (if (j : ℕ) = 0 then deriv (fun x' ↦ scalarPrekernel G p x' x₂) x₁
        else deriv (fun x' ↦ deriv (fun y' ↦ scalarPrekernel G p x' y') x₂) x₁)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Nat.one_ne_zero, Matrix.of_apply]
  exacts [neg_jetBlockMatrix_mul_inv_mul_transpose_apply_zero_zero G p x₁ x₂,
    (deriv_scalarPrekernel_right G p x₁ x₂).symm,
    (deriv_scalarPrekernel_left G p x₁ x₂).symm, (deriv_deriv_scalarPrekernel G p x₁ x₂).symm]
section
variable {W : Type*} (coord : W → ℂ) {M : ℕ} (G : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
  (p : Fin (2 * M) → ℂ[X]) (s : W → ℂ)
/-- Complex `2 × 2` Pfaffian matrix kernel `\mathbb{K}_M(x_1, x_2)` (L861–866). -/
def pfaffianKernelMatrix (x₁ x₂ : W) : Matrix (Fin 2) (Fin 2) ℂ :=
  (s x₁ * s x₂) • (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ))
theorem pfaffianKernelMatrix_def (x₁ x₂ : W) : pfaffianKernelMatrix coord G p s x₁ x₂ =
    (s x₁ * s x₂) • (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ)) := by
  rfl
@[simp, grind =] theorem pfaffianKernelMatrix_apply (x₁ x₂ : W) (a b : Fin 2) :
    pfaffianKernelMatrix coord G p s x₁ x₂ a b = (s x₁ * s x₂) *
      (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ)) a b := by rfl
theorem pfaffianKernelMatrix_eq_scalarPrekernel_deriv (x₁ x₂ : W) :
    pfaffianKernelMatrix coord G p s x₁ x₂ = (s x₁ * s x₂) • Matrix.of
      (fun i j : Fin 2 ↦ if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then scalarPrekernel G p (coord x₁) (coord x₂)
          else deriv (fun y' ↦ scalarPrekernel G p (coord x₁) y') (coord x₂))
        else (if (j : ℕ) = 0 then deriv (fun x' ↦ scalarPrekernel G p x' (coord x₂)) (coord x₁)
          else deriv (fun x' ↦ deriv (fun y' ↦ scalarPrekernel G p x' y') (coord x₂))
            (coord x₁))) := by rw [pfaffianKernelMatrix_def, neg_jetBlockMatrix_eq_deriv_matrix]
/-- Complex `2m × 2m` Pfaffian point-process matrix `[\mathbb{K}_M(y_i, y_j)]_{i,j < m}`. -/
def pfaffianPointProcessMatrix {m : ℕ} (y : Fin m → W) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun r c ↦ pfaffianKernelMatrix coord G p s
    (y ⟨r.val / 2, by omega⟩) (y ⟨c.val / 2, by omega⟩)
    ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
theorem pfaffianPointProcessMatrix_def {m : ℕ} (y : Fin m → W) :
    pfaffianPointProcessMatrix coord G p s y = Matrix.of fun r c ↦ pfaffianKernelMatrix coord G p s
      (y ⟨r.val / 2, by omega⟩) (y ⟨c.val / 2, by omega⟩)
      ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by rfl
@[simp, grind =] theorem pfaffianPointProcessMatrix_apply {m : ℕ} (y : Fin m → W)
    (r c : Fin (2 * m)) : pfaffianPointProcessMatrix coord G p s y r c =
      pfaffianKernelMatrix coord G p s (y ⟨r.val / 2, by omega⟩) (y ⟨c.val / 2, by omega⟩)
        ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by rfl
end
section
variable {W : Type*} (coord : W → ℝ) {M : ℕ} (G : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
  (p : Fin (2 * M) → ℝ[X]) (w : W → ℝ)
/-- Real `2 × 2` Pfaffian matrix kernel `\mathbb{K}_M(x_1, x_2)` for nonnegative weights. -/
def realPfaffianKernelMatrix (x₁ x₂ : W) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (w x₁) * Real.sqrt (w x₂)) •
    (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ))
theorem realPfaffianKernelMatrix_def (x₁ x₂ : W) : realPfaffianKernelMatrix coord G p w x₁ x₂ =
    (Real.sqrt (w x₁) * Real.sqrt (w x₂)) •
      (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ)) := by rfl
@[simp, grind =] theorem realPfaffianKernelMatrix_apply (x₁ x₂ : W) (a b : Fin 2) :
    realPfaffianKernelMatrix coord G p w x₁ x₂ a b = (Real.sqrt (w x₁) * Real.sqrt (w x₂)) *
      (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ)) a b := by rfl
theorem realPfaffianKernelMatrix_eq_scalarPrekernel_deriv (x₁ x₂ : W) :
    realPfaffianKernelMatrix coord G p w x₁ x₂ = (Real.sqrt (w x₁) * Real.sqrt (w x₂)) • Matrix.of
      (fun i j : Fin 2 ↦ if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then scalarPrekernel G p (coord x₁) (coord x₂)
          else deriv (fun y' ↦ scalarPrekernel G p (coord x₁) y') (coord x₂))
        else (if (j : ℕ) = 0 then deriv (fun x' ↦ scalarPrekernel G p x' (coord x₂)) (coord x₁)
          else deriv (fun x' ↦ deriv (fun y' ↦ scalarPrekernel G p x' y') (coord x₂))
            (coord x₁))) := by rw [realPfaffianKernelMatrix_def, neg_jetBlockMatrix_eq_deriv_matrix]
theorem realPfaffianKernelMatrix_eq_sqrt_mul {x₁ x₂ : W} (hw₁ : 0 ≤ w x₁) (_ : 0 ≤ w x₂) :
    realPfaffianKernelMatrix coord G p w x₁ x₂ = Real.sqrt (w x₁ * w x₂) •
      (-(jetBlockMatrix p (coord x₁) * G⁻¹ * (jetBlockMatrix p (coord x₂))ᵀ)) := by
  rw [realPfaffianKernelMatrix_def, Real.sqrt_mul hw₁]
/-- Real `2m × 2m` Pfaffian point-process matrix `[\mathbb{K}_M(y_i, y_j)]_{i,j < m}`. -/
def realPfaffianPointProcessMatrix {m : ℕ} (y : Fin m → W) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun r c ↦ realPfaffianKernelMatrix coord G p w
    (y ⟨r.val / 2, by omega⟩) (y ⟨c.val / 2, by omega⟩)
    ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
theorem realPfaffianPointProcessMatrix_def {m : ℕ} (y : Fin m → W) :
    realPfaffianPointProcessMatrix coord G p w y = Matrix.of fun r c ↦
      realPfaffianKernelMatrix coord G p w (y ⟨r.val / 2, by omega⟩) (y ⟨c.val / 2, by omega⟩)
        ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by rfl
@[simp, grind =] theorem realPfaffianPointProcessMatrix_apply {m : ℕ} (y : Fin m → W)
    (r c : Fin (2 * m)) : realPfaffianPointProcessMatrix coord G p w y r c =
      realPfaffianKernelMatrix coord G p w (y ⟨r.val / 2, by omega⟩) (y ⟨c.val / 2, by omega⟩)
        ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by rfl
end

private lemma pfaffian_diag_mul_neg_jet_mul_inv_mul_transpose {K : Type*} [Field K] {M m : ℕ}
    {p : Fin (2 * M) → K[X]} (y : Fin m → K) {G : Matrix (Fin (2 * M)) (Fin (2 * M)) K}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hZ : G.pfaffian ≠ 0) (d : Fin m → K) :
    (Matrix.of fun r c : Fin (2 * m) ↦ (d ⟨r.val / 2, by omega⟩ * d ⟨c.val / 2, by omega⟩) *
        (-(jetBlockMatrix p (y ⟨r.val / 2, by omega⟩) * G⁻¹ *
          (jetBlockMatrix p (y ⟨c.val / 2, by omega⟩))ᵀ))
          ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩).pfaffian =
      (∏ j : Fin m, d j ^ 2) * (-(jetMatrix M p y * G⁻¹ * (jetMatrix M p y)ᵀ)).pfaffian := by
  let J := jetMatrix M p y; let A := -(J * G⁻¹ * Jᵀ)
  let D : Fin (2 * m) → K := fun r ↦ d ⟨r.val / 2, by omega⟩
  have hu : IsUnit G.det := ((pfaffian_ne_zero_iff_det_ne_zero hG hd).mp hZ).isUnit
  have hA_tr : Aᵀ = -A := by simp only [A, transpose_neg, transpose_mul, transpose_transpose,
    transpose_inv_of_isAlt hG hu, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hA_diag (r : Fin (2 * m)) : A r r = 0 := by
    have halt := isAlt_toBilin'_of_isAlt (transpose_inv_of_isAlt hG hu) (diag_inv_of_isAlt hG hd hu)
    have hbil : (J * G⁻¹ * Jᵀ) r r = Matrix.toBilin' G⁻¹ (J r) (J r) := by
      simp only [Matrix.toBilin'_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    simp only [A, Matrix.neg_apply, hbil, halt (J r), neg_zero]
  refine (congrArg Matrix.pfaffian
    (?_ : _ = (Matrix.diagonal D)ᵀ * A * Matrix.diagonal D)).trans ?_
  · ext r c; rw [diagonal_transpose, mul_diagonal, diagonal_mul]
    simp only [Matrix.of_apply, A, J, D, Matrix.neg_apply, Matrix.mul_apply, transpose_apply,
      jetMatrix_apply, jetBlockMatrix_apply]; ring
  rw [pfaffian_transpose_mul_mul hA_tr hA_diag (Matrix.diagonal D), det_diagonal]
  congr 1; let e := finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  rw [← Equiv.prod_comp e]; simp only [Fintype.prod_prod_type, Fin.prod_univ_two]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have he (ℓ : Fin 2) : (e (j, ℓ) : ℕ) / 2 = j.val := by
    change ((finProdFinEquiv (j, ℓ) : Fin (m * 2)) : ℕ) / 2 = _
    rw [finProdFinEquiv_two_val]; omega
  simp only [D, Fin.eta, sq, he 0, he 1]
private lemma pfaffian_kernel_step {K : Type*} [Field K] {M m : ℕ} {p : Fin (2 * M) → K[X]}
    (y : Fin m → K) {G : Matrix (Fin (2 * M)) (Fin (2 * M)) K} (hG : Gᵀ = -G)
    (hd : ∀ i, G i i = 0) (hZ : G.pfaffian ≠ 0) {d c : Fin m → K} (hd2 : ∀ j, d j ^ 2 = c j)
    {q : K} (hq : (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ 4) * q / G.pfaffian =
      (-(jetMatrix M p y * G⁻¹ * (jetMatrix M p y)ᵀ)).pfaffian) :
    G.pfaffian⁻¹ * (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ 4) *
        (∏ j : Fin m, c j) * q = (Matrix.of fun r a : Fin (2 * m) ↦
          (d ⟨r.val / 2, by omega⟩ * d ⟨a.val / 2, by omega⟩) *
            (-(jetBlockMatrix p (y ⟨r.val / 2, by omega⟩) * G⁻¹ *
              (jetBlockMatrix p (y ⟨a.val / 2, by omega⟩))ᵀ))
              ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩
              ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩).pfaffian := by
  rw [show G.pfaffian⁻¹ * (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ 4) *
      (∏ j : Fin m, c j) * q = (∏ j : Fin m, c j) *
      ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ 4) * q / G.pfaffian) by ring,
    hq, Finset.prod_congr rfl fun j _ ↦ (hd2 j).symm]
  exact (pfaffian_diag_mul_neg_jet_mul_inv_mul_transpose y hG hd hZ d).symm
private lemma isCompleteMonicFamily_take {R : Type*} [CommRing R] {M m : ℕ}
    {p : Fin (2 * M) → R[X]} (hp : IsCompleteMonicFamily p) :
    IsCompleteMonicFamily (fun k : Fin (2 * (M - m)) ↦ p ⟨k.val, by omega⟩) :=
  (isCompleteMonicFamily_iff _).mpr fun k ↦ (isCompleteMonicFamily_iff p).mp hp ⟨k.val, by omega⟩
/-- **Pfaffian point-process kernel formula (`β = 4`, unified complex form, L853–866):**
`R_m(\mathbf{y}) = \mathrm{Pf}[\mathbb{K}_M(y_i, y_j)]_{i,j < m}`. -/
theorem unifiedCorrelationFn_two_eq_pfaffian_kernel {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → ℂ[X]} (hp : IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (hZ : unifiedPartitionFn μ coord M 4 u ≠ 0) {s : W → ℂ} (y : Fin m → W)
    (hs : ∀ j : Fin m, s (y j) ^ 2 = u (y j)) :
    unifiedCorrelationFn μ coord hm 4 u y =
      (pfaffianPointProcessMatrix coord (gramMatrix μ coord M p u) p s y).pfaffian := by
  have hGpf : (gramMatrix μ coord M p u).pfaffian ≠ 0 := by
    rwa [← unifiedPartitionFn_two_eq_pfaffian μ coord hp hmom]
  rw [unifiedCorrelationFn_two_eq_pfaffian μ coord hm (isCompleteMonicFamily_take hp) hmom y,
    unifiedPartitionFn_two_eq_pfaffian μ coord hp hmom]
  exact pfaffian_kernel_step (coord ∘ y) (transpose_gramMatrix μ coord M p u)
    (diag_gramMatrix μ coord M p u) hGpf hs
    (prod_sub_mul_pfaffian_corrGramMatrix_div_gramMatrix μ coord hm hp hmom hGpf y)
/-- **Pfaffian point-process kernel formula (`β = 4`, gauged ensemble form).** -/
theorem betaCorrelationFn_two_eq_pfaffian_kernel_of_isBetaGauge {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] {coord c : W → ℂ} (hc : IsBetaGauge coord c) {M m : ℕ}
    (hm : m ≤ M) {p : Fin (2 * M) → ℂ[X]} (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1),
      Integrable (fun x : W ↦ coord x ^ k * complexEnsembleWeight c M 4 w x) μ)
    (hZ : betaPartitionFn μ coord M 4 w ≠ 0) {s : W → ℂ} (y : Fin m → W)
    (hs : ∀ j : Fin m, s (y j) ^ 2 = complexEnsembleWeight c M 4 w (y j)) :
    (betaCorrelationFn μ coord hm 4 w y : ℂ) =
      (pfaffianPointProcessMatrix coord
        (gramMatrix μ coord M p (complexEnsembleWeight c M 4 w)) p s y).pfaffian := by
  have hZu : unifiedPartitionFn μ coord M 4 (complexEnsembleWeight c M 4 w) ≠ 0 :=
    (ofReal_betaPartitionFn_eq_unifiedPartitionFn μ hc M (by decide : Even 4) w) ▸
      Complex.ofReal_ne_zero.mpr hZ
  rw [ofReal_betaCorrelationFn_eq_unifiedCorrelationFn μ hc hm (by decide : Even 4) w y]
  exact unifiedCorrelationFn_two_eq_pfaffian_kernel μ coord hm hp hmom hZu y hs
/-- **Pfaffian point-process kernel formula (`β = 4`, real ensemble form, L853–866).** -/
theorem betaCorrelationFn_two_eq_pfaffian_kernel_real {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℝ) {M m : ℕ} (hm : m ≤ M)
    {p : Fin (2 * M) → ℝ[X]} (hp : IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ 4 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ)
    (hZ : betaPartitionFn μ (fun x ↦ (coord x : ℂ)) M 4 w ≠ 0) (y : Fin m → W)
    (hw : ∀ j : Fin m, 0 ≤ w (y j)) :
    betaCorrelationFn μ (fun x ↦ (coord x : ℂ)) hm 4 w y =
      (realPfaffianPointProcessMatrix coord (realGramMatrix μ coord M p w) p w y).pfaffian := by
  have hGpf : (realGramMatrix μ coord M p w).pfaffian ≠ 0 := by
    rwa [← betaPartitionFn_two_eq_pfaffian_real μ coord hp hmom]
  rw [betaCorrelationFn_two_eq_pfaffian_real μ coord hm (isCompleteMonicFamily_take hp) hmom y,
    betaPartitionFn_two_eq_pfaffian_real μ coord hp hmom]
  exact pfaffian_kernel_step (coord ∘ y) (transpose_realGramMatrix μ coord M p w)
    (diag_realGramMatrix μ coord M p w) hGpf (fun j ↦ Real.sq_sqrt (hw j))
    (prod_sub_mul_pfaffian_realCorrGramMatrix_div_realGramMatrix μ coord hm hp hmom hGpf y)
section
variable {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ) {M : ℕ}
  (p : Fin (2 * M) → ℂ[X]) (u : W → ℂ) (t : Fin M → ℂ)
/-- Skew-orthogonality of `p : Fin (2 * M) → ℂ[X]` with normalizations `t : Fin M → ℂ`
(L896–905). -/
def IsSkewOrthogonal : Prop :=
  (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val, by omega⟩) (p ⟨2 * s.val + 1, by omega⟩) =
    if r = s then t r else 0) ∧
  (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val, by omega⟩) (p ⟨2 * s.val, by omega⟩) = 0) ∧
  (∀ r s : Fin M,
    skewInnerPoly μ coord u (p ⟨2 * r.val + 1, by omega⟩) (p ⟨2 * s.val + 1, by omega⟩) = 0)
theorem isSkewOrthogonal_def : IsSkewOrthogonal μ coord p u t =
    ((∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = if r = s then t r else 0) ∧
      (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val, by omega⟩) = 0) ∧
      (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val + 1, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = 0)) := by rfl
@[simp, grind =] theorem isSkewOrthogonal_iff : IsSkewOrthogonal μ coord p u t ↔
    (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = if r = s then t r else 0) ∧
      (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val, by omega⟩) = 0) ∧
      (∀ r s : Fin M, skewInnerPoly μ coord u (p ⟨2 * r.val + 1, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = 0) := by rfl
end
section
variable {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℝ) {M : ℕ}
  (p : Fin (2 * M) → ℝ[X]) (w : W → ℝ) (t : Fin M → ℝ)
/-- Real skew-orthogonality of `p : Fin (2 * M) → ℝ[X]` with normalizations `t : Fin M → ℝ`
(L896–905). -/
def IsRealSkewOrthogonal : Prop :=
  (∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val, by omega⟩)
      (p ⟨2 * s.val + 1, by omega⟩) = if r = s then t r else 0) ∧
  (∀ r s : Fin M,
    realSkewInnerPoly μ coord w (p ⟨2 * r.val, by omega⟩) (p ⟨2 * s.val, by omega⟩) = 0) ∧
  (∀ r s : Fin M,
    realSkewInnerPoly μ coord w (p ⟨2 * r.val + 1, by omega⟩) (p ⟨2 * s.val + 1, by omega⟩) = 0)
theorem isRealSkewOrthogonal_def : IsRealSkewOrthogonal μ coord p w t =
    ((∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = if r = s then t r else 0) ∧
      (∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val, by omega⟩) = 0) ∧
      (∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val + 1, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = 0)) := by rfl
@[simp, grind =] theorem isRealSkewOrthogonal_iff : IsRealSkewOrthogonal μ coord p w t ↔
    (∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = if r = s then t r else 0) ∧
      (∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val, by omega⟩)
        (p ⟨2 * s.val, by omega⟩) = 0) ∧
      (∀ r s : Fin M, realSkewInnerPoly μ coord w (p ⟨2 * r.val + 1, by omega⟩)
        (p ⟨2 * s.val + 1, by omega⟩) = 0) := by rfl
end
/-- Inverse of a nonsingular `2 × 2` block-diagonal skew matrix. -/
theorem inv_blockDiagSkew2 {m : ℕ} {K : Type*} [Field K] {t : Fin m → K} (ht : ∀ r, t r ≠ 0) :
    (Matrix.blockDiagSkew2 t)⁻¹ = Matrix.blockDiagSkew2 fun r ↦ -(t r)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have := i.isLt; have := j.isLt
  let k₀ : Fin (2 * m) := ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀)]
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.blockDiagSkew2_apply, show (k₀ : ℕ) / 2 =
        (i : ℕ) / 2 by dsimp [k₀]; omega, show (k₀ : ℕ) % 2 = 1 - (i : ℕ) % 2 by
        dsimp [k₀]; omega]
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h | h <;> simp [h, mul_inv_cancel₀ (ht _)]
    · have : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      rw [ite_eq_right hij, show Matrix.blockDiagSkew2 (fun r ↦ -(t r)⁻¹) k₀ j = 0 by
        rw [Matrix.blockDiagSkew2_apply]; dsimp [k₀]; split_ifs <;> first | rfl | omega, mul_zero]
  · intro k _ hk; have := k.isLt; have : (k : ℕ) ≠ (k₀ : ℕ) := Fin.val_ne_of_ne hk
    rw [show Matrix.blockDiagSkew2 t i k = 0 by
      rw [Matrix.blockDiagSkew2_apply]; dsimp [k₀] at *; split_ifs <;> first | rfl | omega,
      zero_mul]
private lemma gramRCLike_eq_blockDiagSkew2 {𝕜 W : Type*} [RCLike 𝕜] [MeasurableSpace W]
    (μ : Measure W) (coord : W → 𝕜) {M : ℕ} (p : Fin (2 * M) → 𝕜[X]) (u : W → 𝕜) (t : Fin M → 𝕜)
    (h1 : ∀ r s : Fin M, skewInnerPolyRCLike μ coord u
        (p ⟨2 * r.val, by omega⟩) (p ⟨2 * s.val + 1, by omega⟩) = if r = s then t r else 0)
    (h2 : ∀ r s : Fin M, skewInnerPolyRCLike μ coord u
      (p ⟨2 * r.val, by omega⟩) (p ⟨2 * s.val, by omega⟩) = 0)
    (h3 : ∀ r s : Fin M, skewInnerPolyRCLike μ coord u
      (p ⟨2 * r.val + 1, by omega⟩) (p ⟨2 * s.val + 1, by omega⟩) = 0) :
    (Matrix.of fun j k ↦ skewInnerPolyRCLike μ coord u (p j) (p k)) = Matrix.blockDiagSkew2 t := by
  ext i j; simp only [Matrix.of_apply, Matrix.blockDiagSkew2_apply]
  let ir : Fin M := ⟨(i : ℕ) / 2, by omega⟩; let jr : Fin M := ⟨(j : ℕ) / 2, by omega⟩
  have hpe {a : Fin (2 * M)} (_ : (a : ℕ) % 2 = 0) :
      p a = p ⟨2 * ((a : ℕ) / 2), by omega⟩ := congrArg p (Fin.ext (by dsimp; omega))
  have hpo {a : Fin (2 * M)} (_ : (a : ℕ) % 2 = 1) :
      p a = p ⟨2 * ((a : ℕ) / 2) + 1, by omega⟩ := congrArg p (Fin.ext (by dsimp; omega))
  have hdiv : ir = jr ↔ (i : ℕ) / 2 = (j : ℕ) / 2 := Fin.ext_iff
  have hdiv' : jr = ir ↔ (i : ℕ) / 2 = (j : ℕ) / 2 := Fin.ext_iff.trans eq_comm
  rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hj | hj
  · rw [hpe hi, hpe hj, h2 ir jr]; simp [hi, hj]
  · rw [hpe hi, hpo hj, h1 ir jr]; simp [hi, hj, hdiv]; rfl
  · rw [hpo hi, hpe hj, skewInnerPolyRCLike_swap, h1 jr ir]
    by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2 <;> simp [hi, hj, h, hdiv']
    rfl
  · rw [hpo hi, hpo hj, h3 ir jr]; simp [hi, hj]
theorem gramMatrix_eq_blockDiagSkew2 {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) {M : ℕ} {p : Fin (2 * M) → ℂ[X]} {u : W → ℂ} {t : Fin M → ℂ}
    (hso : IsSkewOrthogonal μ coord p u t) : gramMatrix μ coord M p u = Matrix.blockDiagSkew2 t :=
  gramRCLike_eq_blockDiagSkew2 μ coord p u t hso.1 hso.2.1 hso.2.2
theorem realGramMatrix_eq_blockDiagSkew2 {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℝ) {M : ℕ} {p : Fin (2 * M) → ℝ[X]} {w : W → ℝ} {t : Fin M → ℝ}
    (hso : IsRealSkewOrthogonal μ coord p w t) :
    realGramMatrix μ coord M p w = Matrix.blockDiagSkew2 t :=
  gramRCLike_eq_blockDiagSkew2 μ coord p w t hso.1 hso.2.1 hso.2.2
private lemma scalarPrekernel_blockDiagSkew2 {M : ℕ} {K : Type*} [Field K] {t : Fin M → K}
    (ht : ∀ r, t r ≠ 0) (p : Fin (2 * M) → K[X]) (x y : K) :
    scalarPrekernel (Matrix.blockDiagSkew2 t) p x y = ∑ r : Fin M,
      ((p ⟨2 * r.val, by omega⟩).eval x * (p ⟨2 * r.val + 1, by omega⟩).eval y -
        (p ⟨2 * r.val + 1, by omega⟩).eval x * (p ⟨2 * r.val, by omega⟩).eval y) / t r := by
  rw [scalarPrekernel_def, inv_blockDiagSkew2 ht, dotProduct]
  let e : (Fin M × Fin 2) ≃ Fin (2 * M) := finProdFinEquiv.trans (finCongr (Nat.mul_comm M 2))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; have := r.isLt
  have he (ℓ : Fin 2) : (e (r, ℓ) : ℕ) = 2 * r.val + ℓ.val := by
    change ((finProdFinEquiv (r, ℓ) : Fin (M * 2)) : ℕ) = _; rw [finProdFinEquiv_two_val]; omega
  have hcol (k k' : Fin (2 * M)) (hdiv : (k' : ℕ) / 2 = (k : ℕ) / 2)
      (hmod : (k' : ℕ) % 2 = 1 - (k : ℕ) % 2) :
      (Matrix.vecMul (fun i ↦ (p i).eval x) (Matrix.blockDiagSkew2 fun m ↦ -(t m)⁻¹)) k =
        (p k').eval x * Matrix.blockDiagSkew2 (fun m ↦ -(t m)⁻¹) k' k :=
    Finset.sum_eq_single_of_mem k' (Finset.mem_univ _) fun i _ hi ↦ by
      have := i.isLt; have := k.isLt; have := k'.isLt; have := Fin.val_ne_of_ne hi
      dsimp only; rw [show Matrix.blockDiagSkew2 (fun m ↦ -(t m)⁻¹) i k = 0 by
        rw [Matrix.blockDiagSkew2_apply]; split_ifs <;> first | rfl | omega, mul_zero]
  rw [Fin.sum_univ_two, show e (r, 0) = ⟨2 * r.val, by omega⟩ from Fin.ext (by simpa using he 0),
    show e (r, 1) = ⟨2 * r.val + 1, by omega⟩ from Fin.ext (by simpa using he 1),
    hcol ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
    hcol ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega),
    Matrix.blockDiagSkew2_apply, Matrix.blockDiagSkew2_apply]
  simp [show (2 * r.val + 1) / 2 = r.val by omega, show (2 * r.val) / 2 = r.val by omega,
    show (2 * r.val + 1) % 2 = 1 by omega, show (2 * r.val) % 2 = 0 by omega, div_eq_mul_inv]; ring
/-- **Skew-orthogonal expansion of `\kappa_M` (L908–916, complex form).** -/
theorem scalarPrekernel_of_isSkewOrthogonal {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) {M : ℕ} {p : Fin (2 * M) → ℂ[X]} {u : W → ℂ} {t : Fin M → ℂ}
    (hso : IsSkewOrthogonal μ coord p u t) (ht : ∀ r, t r ≠ 0) (x y : ℂ) :
    scalarPrekernel (gramMatrix μ coord M p u) p x y = ∑ r : Fin M,
      ((p ⟨2 * r.val, by omega⟩).eval x * (p ⟨2 * r.val + 1, by omega⟩).eval y -
        (p ⟨2 * r.val + 1, by omega⟩).eval x * (p ⟨2 * r.val, by omega⟩).eval y) / t r := by
  rw [gramMatrix_eq_blockDiagSkew2 μ coord hso]; exact scalarPrekernel_blockDiagSkew2 ht p x y
/-- **Skew-orthogonal expansion of `\kappa_M` (L908–916, real form).** -/
theorem scalarPrekernel_of_isRealSkewOrthogonal {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℝ) {M : ℕ} {p : Fin (2 * M) → ℝ[X]} {w : W → ℝ} {t : Fin M → ℝ}
    (hso : IsRealSkewOrthogonal μ coord p w t) (ht : ∀ r, t r ≠ 0) (x y : ℝ) :
    scalarPrekernel (realGramMatrix μ coord M p w) p x y = ∑ r : Fin M,
      ((p ⟨2 * r.val, by omega⟩).eval x * (p ⟨2 * r.val + 1, by omega⟩).eval y -
        (p ⟨2 * r.val + 1, by omega⟩).eval x * (p ⟨2 * r.val, by omega⟩).eval y) / t r := by
  rw [realGramMatrix_eq_blockDiagSkew2 μ coord hso]; exact scalarPrekernel_blockDiagSkew2 ht p x y
/-- **Concrete non-vacuity witness (`W = ℝ`, `μ = volume|_{[0,1]}`, `w = 1`, `M = 2`, `m = 1`):**
verifies the `4 × 4` monomial Gram matrix entries, `G.pfaffian = 1/30`, `G.det ≠ 0`,
`Z = 1/30`, and `R_1(0) = Pf(K_2(0, 0)) = 6`. -/
theorem unitInterval_two_four_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let p := monomialFamily ℝ 4
    let G := realGramMatrix μ id 2 p (fun _ ↦ 1)
    (G 0 1 = 1 ∧ G 0 2 = 1 ∧ G 0 3 = 1 ∧ G 1 2 = 1 / 3 ∧ G 1 3 = 1 / 2 ∧ G 2 3 = 1 / 5) ∧
      G.pfaffian = 1 / 30 ∧ G.det ≠ 0 ∧
      betaPartitionFn μ (fun x : ℝ ↦ (x : ℂ)) 2 4 (fun _ ↦ 1) = 1 / 30 ∧
      betaCorrelationFn μ (fun x : ℝ ↦ (x : ℂ)) (by decide : 1 ≤ 2) 4 (fun _ ↦ 1) ![0] = 6 ∧
      (realPfaffianPointProcessMatrix id G p (fun _ ↦ 1) ![0]).pfaffian = 6 := by
  intro μ p G
  have hint_pow (k : ℕ) : ∫ x : ℝ, x ^ k ∂μ = ((k : ℝ) + 1)⁻¹ := by
    change ∫ x in Set.Icc (0 : ℝ) 1, x ^ k = _
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num [one_div]
  have hv (a b : Fin 4) (c : ℝ) (k : ℕ) (h : ∀ x : ℝ, x ^ a.val * ((b : ℝ) * x ^ (b.val - 1))
      - (a : ℝ) * x ^ (a.val - 1) * x ^ b.val = c * x ^ k) : G a b = c * ((k : ℝ) + 1)⁻¹ := by
    change realSkewInnerPoly μ id (fun _ ↦ 1) (p a) (p b) = _
    rw [realSkewInnerPoly_def]; trans ∫ x : ℝ, c * x ^ k ∂μ
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simpa [p, monomialFamily_apply, derivative_X_pow] using h x)
    · rw [integral_const_mul, hint_pow]
  have ⟨h01, h02, h03, h12, h13, h23⟩ : G 0 1 = 1 ∧ G 0 2 = 1 ∧ G 0 3 = 1 ∧
      G 1 2 = 1 / 3 ∧ G 1 3 = 1 / 2 ∧ G 2 3 = 1 / 5 :=
    ⟨(hv 0 1 1 0 fun _ ↦ by simp).trans (by norm_num),
     (hv 0 2 2 1 fun _ ↦ by simp).trans (by norm_num),
     (hv 0 3 3 2 fun _ ↦ by simp).trans (by norm_num),
     (hv 1 2 1 2 fun _ ↦ by simp; ring).trans (by norm_num),
     (hv 1 3 2 3 fun _ ↦ by simp; ring).trans (by norm_num),
     (hv 2 3 1 4 fun _ ↦ by simp; ring).trans (by norm_num)⟩
  have hpf : G.pfaffian = 1 / 30 := by
    rw [Matrix.pfaffian_fin_four, h01, h02, h03, h12, h13, h23]; norm_num
  have hdet : G.det ≠ 0 := (pfaffian_ne_zero_iff_det_ne_zero (transpose_realGramMatrix μ id 2 p _)
    (diag_realGramMatrix μ id 2 p _)).mp (by rw [hpf]; norm_num)
  have hmom : ∀ k ≤ 4 * (2 - 1), Integrable (fun x : ℝ ↦ id x ^ k * (1 : ℝ)) μ := fun k _ ↦
    ((continuous_id.pow k).mul continuous_const).integrableOn_Icc
  have hZ : betaPartitionFn μ (fun x : ℝ ↦ (x : ℂ)) 2 4 (fun _ ↦ 1) = 1 / 30 :=
    (betaPartitionFn_two_eq_pfaffian_real μ id (isCompleteMonicFamily_monomialFamily ℝ 4)
      hmom).trans hpf
  have hR1 :
      betaCorrelationFn μ (fun x : ℝ ↦ (x : ℂ)) (by decide : 1 ≤ 2) 4 (fun _ ↦ 1) ![0] = 6 := by
    rw [betaCorrelationFn_eq_inv_mul_integral, hZ, show (fun x : Fin (2 - 1) → ℝ ↦
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, ‖((concatConfig (by decide : 1 ≤ 2) ![0] x k : ℝ) : ℂ) -
          ((concatConfig (by decide : 1 ≤ 2) ![0] x j : ℝ) : ℂ)‖ ^ 4) *
        (∏ l : Fin 2, (1 : ℝ))) = fun x : Fin (2 - 1) → ℝ ↦ (x 0) ^ 4 from funext fun x ↦ by
      have hc0 : concatConfig (by decide : 1 ≤ 2) ![0] x (0 : Fin 2) = 0 :=
        (concatConfig_lt (by decide : 1 ≤ 2) ![0] x (0 : Fin 2) (by decide)).trans rfl
      have hc1 : concatConfig (by decide : 1 ≤ 2) ![0] x (1 : Fin 2) = x 0 :=
        (concatConfig_ge (by decide : 1 ≤ 2) ![0] x (1 : Fin 2) (by decide)).trans rfl
      simp only [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} from by decide,
        show Finset.Ioi (1 : Fin 2) = ∅ from by decide, Finset.prod_singleton, Finset.prod_empty,
        mul_one, hc0, hc1, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
    have hmp := (MeasureTheory.measurePreserving_funUnique μ (Fin 1)).integral_comp' (· ^ 4)
    simp only [MeasurableEquiv.funUnique_apply, show (default : Fin 1) = 0 from rfl] at hmp
    rw [show ∫ x : Fin (2 - 1) → ℝ, (x 0) ^ 4 ∂(Measure.pi fun _ ↦ μ) = 1 / 5 from
      hmp.trans (by rw [hint_pow 4]; norm_num)]; norm_num
  have hK : (realPfaffianPointProcessMatrix id G p (fun _ ↦ 1) ![0]).pfaffian = 6 :=
    (betaCorrelationFn_two_eq_pfaffian_kernel_real μ id (by decide : 1 ≤ 2)
      (isCompleteMonicFamily_monomialFamily ℝ 4) hmom (by dsimp; rw [hZ]; norm_num) ![0]
      fun _ ↦ zero_le_one).symm.trans hR1
  exact ⟨⟨h01, h02, h03, h12, h13, h23⟩, hpf, hdet, hZ, hR1, hK⟩

end Papers.arxiv_2509_05487

end
