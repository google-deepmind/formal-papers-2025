module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.BadSets
public import Papers.arxiv_2509_16787.GroupVelocity
public import Papers.arxiv_2509_16787.HeisenbergEvolution

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Quantitative Ballistic Estimate for Periodic Approximants

Section 4 of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for limit-periodic Jacobi
Matrices* (`arXiv:2509.16787v1`), proved under standard Lean axioms:
- The fiberwise matrix Schrödinger propagator $e^{-is\mathfrak{J}_q(\theta)}$, time-averaged
  momentum matrix $t^{-1} \int_0^t e^{is\mathfrak{J}_q(\theta)} A_q(\theta)
  e^{-is\mathfrak{J}_q(\theta)}\,ds$, and remainder matrix $Y_{q,t}(\theta) = Q_q(\theta) -
  t^{-1} \int_0^t e^{is\mathfrak{J}_q(\theta)} A_q(\theta) e^{-is\mathfrak{J}_q(\theta)}\,ds$.
- Exact Floquet intertwining of $e^{-is\mathfrak{J}}$, $t^{-1}\int_0^t e^{is\mathfrak{J}} A
  e^{-is\mathfrak{J}}\,ds$, and $Q_q - t^{-1}\int_0^t e^{is\mathfrak{J}} A
  e^{-is\mathfrak{J}}\,ds$ with their fiberwise matrix families.
- Diagonal vanishing, off-diagonal denominator estimate, and fiberwise operator-norm bounds on
  good and bad sets.
- Theorem 4.1 (lines 595–609, Estimate I and Estimate II) and Corollary 4.2.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 4: `floquetPropagatorMatrix`, `avgMomentumMatrix`, `ballisticRemainderMatrix`,
  `norm_groupVelocityOp_sub_avg_sq_le_estimateI`,
  `norm_groupVelocityOp_sub_avg_sq_le_estimateII` under standard Lean axioms.
- Section 4: `norm_groupVelocityOp_sub_heisenbergPosition_le` under standard
  Lean axioms.
-/

public section

noncomputable section

open Filter Topology Complex MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Exponential Series, Continuity, and Fiberwise Propagator -/

private lemma norm_exp_sub_partial_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) {B : 𝔸} {K : ℝ} (hB : ‖B‖ ≤ K) (N : ℕ) :
    ‖NormedSpace.exp B - ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • B ^ n‖ ≤
      ∑' n : ℕ, ((n + N).factorial : ℝ)⁻¹ * K ^ (n + N) := by
  have hK : 0 ≤ K := (norm_nonneg B).trans hB
  have hterm (n : ℕ) : ‖(n.factorial : ℂ)⁻¹ • B ^ n‖ ≤ (n.factorial : ℝ)⁻¹ * K ^ n := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases n with _ | n
    · simpa using h1
    · exact (norm_pow_le' B (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg B) hB _)
  have hsr : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * K ^ n) :=
    (Real.summable_pow_div_factorial K).congr fun n ↦ by rw [div_eq_inv_mul]
  have hs : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • B ^ n) := .of_norm_bounded hsr hterm
  have hdiff : NormedSpace.exp B - ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • B ^ n =
      ∑' n : ℕ, ((n + N).factorial : ℂ)⁻¹ • B ^ (n + N) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (eq_sub_of_add_eq' (hs.sum_add_tsum_nat_add N)).symm
  have hss := (summable_nat_add_iff N).mpr hsr
  have hssc : Summable (fun n : ℕ ↦ ‖((n + N).factorial : ℂ)⁻¹ • B ^ (n + N)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm (n + N)) hss
  rw [hdiff]
  exact (norm_tsum_le_tsum_norm hssc).trans (hssc.tsum_le_tsum (fun n ↦ hterm (n + N)) hss)

private lemma tendsto_exp_tail_zero {K : ℝ} :
    Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ((n + N).factorial : ℝ)⁻¹ * K ^ (n + N)) atTop (𝓝 0) := by
  have hsumm : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * K ^ n) :=
    (Real.summable_pow_div_factorial K).congr fun n ↦ by rw [div_eq_inv_mul]
  have heq : (fun N : ℕ ↦ ∑' n : ℕ, ((n + N).factorial : ℝ)⁻¹ * K ^ (n + N)) = fun N : ℕ ↦
      (∑' n : ℕ, (n.factorial : ℝ)⁻¹ * K ^ n) -
        ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * K ^ n :=
    funext fun N ↦ eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add N)
  rw [heq]
  simpa using (tendsto_const_nhds (x := ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * K ^ n)).sub
    hsumm.hasSum.tendsto_sum_nat

/-- Fiberwise $q \times q$ unitary matrix Schrödinger propagator
$e^{-is\mathfrak{J}_q(\theta)}$. -/
@[nolint defsWithUnderscore]
def floquetPropagatorMatrix (q : ℕ) (a b : LInftyReal) (s θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  NormedSpace.exp (-(Complex.I * (s : ℂ)) • floquetMatrix q a b θ)

lemma floquetPropagatorMatrix_def (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    floquetPropagatorMatrix q a b s θ =
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • floquetMatrix q a b θ) := by rfl

private lemma toEuclideanCLM_mul {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q)) (A * B) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q)) A *
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q)) B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q)) A B

private lemma toEuclideanCLM_exp {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) M) := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q)
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • (e M) ^ n) atTop
      (𝓝 (e (NormedSpace.exp M))) := by
    have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • (e M) ^ n) =
        fun N : ℕ ↦ e (∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • M ^ n) := by
      ext N; simp [map_sum, map_smul, map_pow]
    rw [heq]
    refine Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by
          rw [norm_sub_rev]; exact norm_exp_sub_partial_le Matrix.l2_opNorm_one_le le_rfl N)
        (tendsto_exp_tail_zero (K := ‖M‖)))
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • (e M) ^ n) atTop
      (𝓝 (NormedSpace.exp (e M))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by
        rw [norm_sub_rev]
        exact norm_exp_sub_partial_le
          (ContinuousLinearMap.norm_id_le (E := EuclideanSpace ℂ (Fin q))) le_rfl N)
      (tendsto_exp_tail_zero (K := ‖e M‖))
  exact tendsto_nhds_unique ht1 ht2

private lemma toEuclideanCLM_floquetPropagatorMatrix (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (floquetPropagatorMatrix q a b s θ) =
      NormedSpace.exp (-(Complex.I * (s : ℂ)) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (floquetMatrix q a b θ)) := by
  rw [floquetPropagatorMatrix_def, toEuclideanCLM_exp, map_smul]

@[simp]
lemma floquetPropagatorMatrix_zero (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    floquetPropagatorMatrix q a b 0 θ = 1 := by
  rw [floquetPropagatorMatrix_def]; simp [NormedSpace.exp_zero]

lemma floquetPropagatorMatrix_add (q : ℕ) (a b : LInftyReal) (s₁ s₂ θ : ℝ) :
    floquetPropagatorMatrix q a b (s₁ + s₂) θ =
      floquetPropagatorMatrix q a b s₁ θ * floquetPropagatorMatrix q a b s₂ θ := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q))
  rw [toEuclideanCLM_mul, toEuclideanCLM_floquetPropagatorMatrix,
    toEuclideanCLM_floquetPropagatorMatrix, toEuclideanCLM_floquetPropagatorMatrix]
  let T := -(Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (floquetMatrix q a b θ))
  have hsmul (u : ℝ) : -(Complex.I * (u : ℂ)) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (floquetMatrix q a b θ) = (u : ℂ) • T := by
    dsimp only [T]; rw [smul_neg, smul_smul, ← neg_smul, mul_comm]
  rw [hsmul (s₁ + s₂), hsmul s₁, hsmul s₂, Complex.ofReal_add, ContinuousLinearMap.exp_add_smul]
  rfl

@[simp]
lemma floquetPropagatorMatrix_neg_mul (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    floquetPropagatorMatrix q a b (-s) θ * floquetPropagatorMatrix q a b s θ = 1 := by
  rw [← floquetPropagatorMatrix_add, neg_add_cancel, floquetPropagatorMatrix_zero]

@[simp]
lemma floquetPropagatorMatrix_mul_neg (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    floquetPropagatorMatrix q a b s θ * floquetPropagatorMatrix q a b (-s) θ = 1 := by
  rw [← floquetPropagatorMatrix_add, add_neg_cancel, floquetPropagatorMatrix_zero]

lemma conjTranspose_floquetPropagatorMatrix (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    (floquetPropagatorMatrix q a b s θ)ᴴ = floquetPropagatorMatrix q a b (-s) θ := by
  rw [floquetPropagatorMatrix_def, floquetPropagatorMatrix_def, ← Matrix.star_eq_conjTranspose,
    NormedSpace.star_exp, star_smul, Matrix.star_eq_conjTranspose,
    (isHermitian_floquetMatrix q a b θ).eq]
  congr 2; simp [RCLike.star_def]

/-- The fiberwise propagator $e^{-is\mathfrak{J}_q(\theta)}$ is unitary and has operator norm
at most $1$. -/
theorem norm_floquetPropagatorMatrix_le (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    ‖floquetPropagatorMatrix q a b s θ‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, Matrix.toEuclideanCLM_apply]
  have hinner : ⟪(floquetPropagatorMatrix q a b s θ).toEuclideanLin v,
      (floquetPropagatorMatrix q a b s θ).toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.adjoint_toEuclideanCLM, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← toEuclideanCLM_mul, conjTranspose_floquetPropagatorMatrix,
      floquetPropagatorMatrix_neg_mul, map_one, one_apply_eq_self]
  have hsq : ‖(floquetPropagatorMatrix q a b s θ).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

lemma periodic_floquetPropagatorMatrix (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    floquetPropagatorMatrix q a b s (θ + 1) = floquetPropagatorMatrix q a b s θ := by
  simp only [floquetPropagatorMatrix_def, periodic_floquetMatrix]

private lemma continuous_floquetPhase_local : Continuous floquetPhase := by
  rw [show floquetPhase = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) from
    funext floquetPhase_def]
  exact Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

private lemma continuous_floquetMatrix (q : ℕ) (a b : LInftyReal) :
    Continuous (floquetMatrix q a b) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun θ : ℝ ↦ floquetMatrix q a b θ i j) = fun θ : ℝ ↦
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
      (if (i.1 + 1) % q = j.1 then
        if i.1 + 1 = q then (a (i.1 : ℤ) : ℂ) * floquetPhase θ else (a (i.1 : ℤ) : ℂ) else 0) +
      (if (j.1 + 1) % q = i.1 then
        if j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) else (a (j.1 : ℤ) : ℂ)
      else 0) := by ext θ; simp only [floquetMatrix_apply]; split_ifs <;> simp
  rw [heq]
  refine (continuous_const.add ?_).add ?_ <;> split_ifs
  all_goals first | exact continuous_const |
    exact continuous_const.mul continuous_floquetPhase_local |
    exact continuous_const.mul (continuous_floquetPhase_local.comp continuous_neg)

private lemma continuous_floquetPropagatorMatrix (q : ℕ) (a b : LInftyReal) :
    Continuous (fun p : ℝ × ℝ ↦ floquetPropagatorMatrix q a b p.1 p.2) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin q) (Fin q) ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp <|
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg.smul
      ((continuous_floquetMatrix q a b).comp continuous_snd)

lemma measurable_floquetPropagatorMatrix (q : ℕ) (a b : LInftyReal) (s : ℝ)
    (i j : Fin q) :
    Measurable fun θ : ℝ ↦ floquetPropagatorMatrix q a b s θ i j :=
  ((continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_floquetPropagatorMatrix q a b).comp
      (continuous_const.prodMk continuous_id)))).measurable

private lemma continuous_momentumMatrix (q : ℕ) (a : LInftyReal) :
    Continuous (momentumMatrix q a) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun θ : ℝ ↦ momentumMatrix q a θ i j) = fun θ : ℝ ↦
      (if (i.1 + 1) % q = j.1 then
        if i.1 + 1 = q then Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ
        else Complex.I * (a (i.1 : ℤ) : ℂ) else 0) +
      (if (j.1 + 1) % q = i.1 then
        if j.1 + 1 = q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) * floquetPhase (-θ)
        else -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) := by
    ext θ; simp only [momentumMatrix_apply]; split_ifs <;> simp
  rw [heq]
  refine Continuous.add ?_ ?_ <;> split_ifs
  all_goals first | exact continuous_const |
    exact continuous_const.mul continuous_floquetPhase_local |
    exact continuous_const.mul (continuous_floquetPhase_local.comp continuous_neg)

private def heisenbergFiberMatrix (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  floquetPropagatorMatrix q a b (-s) θ * momentumMatrix q a θ * floquetPropagatorMatrix q a b s θ

private lemma continuous_heisenbergFiberMatrix_entry (q : ℕ) (a b : LInftyReal) (i j : Fin q) :
    Continuous (fun p : ℝ × ℝ ↦ heisenbergFiberMatrix q a b p.1 p.2 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp <|
    (((continuous_floquetPropagatorMatrix q a b).comp
      (continuous_fst.neg.prodMk continuous_snd)).mul
      ((continuous_momentumMatrix q a).comp continuous_snd)).mul
      (continuous_floquetPropagatorMatrix q a b))

private lemma norm_heisenbergFiberMatrix_le (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    ‖heisenbergFiberMatrix q a b s θ‖ ≤ 2 * ‖a‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul (norm_floquetPropagatorMatrix_le q a b (-s) θ) (norm_momentumMatrix_le q a θ)
      (norm_nonneg _) zero_le_one))
    (norm_floquetPropagatorMatrix_le q a b s θ) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

/-- Fiberwise time-averaged momentum matrix
$t^{-1} \int_0^t e^{is\mathfrak{J}_q(\theta)} A_q(\theta) e^{-is\mathfrak{J}_q(\theta)}\,ds$
(`Section 4`, line 644). -/
@[nolint defsWithUnderscore]
def avgMomentumMatrix (q : ℕ) (a b : LInftyReal) (t θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    ((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, heisenbergFiberMatrix q a b s θ i j

lemma avgMomentumMatrix_def (q : ℕ) (a b : LInftyReal) (t θ : ℝ) :
    avgMomentumMatrix q a b t θ =
      Matrix.of fun i j ↦
        ((t⁻¹ : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..t,
            (floquetPropagatorMatrix q a b (-s) θ * momentumMatrix q a θ *
              floquetPropagatorMatrix q a b s θ) i j := by rfl

@[simp]
lemma avgMomentumMatrix_apply (q : ℕ) (a b : LInftyReal) (t θ : ℝ) (i j : Fin q) :
    avgMomentumMatrix q a b t θ i j =
      ((t⁻¹ : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t,
          (floquetPropagatorMatrix q a b (-s) θ * momentumMatrix q a θ *
            floquetPropagatorMatrix q a b s θ) i j := by rfl

lemma periodic_avgMomentumMatrix (q : ℕ) (a b : LInftyReal) (t θ : ℝ) :
    avgMomentumMatrix q a b t (θ + 1) = avgMomentumMatrix q a b t θ := by
  ext i j; simp only [avgMomentumMatrix_apply]; congr 2; ext s
  rw [periodic_floquetPropagatorMatrix, periodic_momentumMatrix, periodic_floquetPropagatorMatrix]

lemma measurable_avgMomentumMatrix (q : ℕ) (a b : LInftyReal) (t : ℝ) (i j : Fin q) :
    Measurable fun θ : ℝ ↦ avgMomentumMatrix q a b t θ i j := by
  have heq : (Function.uncurry fun θ s ↦ heisenbergFiberMatrix q a b s θ i j) =
      (fun p : ℝ × ℝ ↦ heisenbergFiberMatrix q a b p.1 p.2 i j) ∘
        fun p : ℝ × ℝ ↦ (p.2, p.1) := rfl
  have hcont_unc :
      Continuous (Function.uncurry fun θ s ↦ heisenbergFiberMatrix q a b s θ i j) := by
    rw [heq]
    exact (continuous_heisenbergFiberMatrix_entry q a b i j).comp
      (continuous_snd.prodMk continuous_fst)
  exact (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_unc 0 t)).measurable

private lemma intervalIntegrable_finset_sum_be {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {a₀ b₀ : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a₀ b₀) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a₀ b₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_be {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {a₀ b₀ : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a₀ b₀) :
    ∫ x in a₀..b₀, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a₀..b₀, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum_be s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inner_matrix_toEuclideanLin_eq_sum {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (u v : EuclideanSpace ℂ (Fin q)) :
    ⟪u, M.toEuclideanLin v⟫_ℂ = ∑ i : Fin q, ∑ j : Fin q, star (u.ofLp i) * v.ofLp j * M i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (M *ᵥ v.ofLp) ⬝ᵥ star u.ofLp = _
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_avgMomentumMatrix (q : ℕ) (a b : LInftyReal) (t θ : ℝ)
    (u v : EuclideanSpace ℂ (Fin q)) :
    ⟪u, (avgMomentumMatrix q a b t θ).toEuclideanLin v⟫_ℂ =
      ((t⁻¹ : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, ⟪u, (heisenbergFiberMatrix q a b s θ).toEuclideanLin v⟫_ℂ := by
  have hint_prod (i j : Fin q) :
      IntervalIntegrable (fun s : ℝ ↦
        star (u.ofLp i) * v.ofLp j * heisenbergFiberMatrix q a b s θ i j) volume 0 t := by
    have heq : (fun s : ℝ ↦ heisenbergFiberMatrix q a b s θ i j) =
        (fun p : ℝ × ℝ ↦ heisenbergFiberMatrix q a b p.1 p.2 i j) ∘ fun s ↦ (s, θ) := rfl
    have hc : Continuous (fun s : ℝ ↦ heisenbergFiberMatrix q a b s θ i j) := by
      rw [heq]
      exact (continuous_heisenbergFiberMatrix_entry q a b i j).comp
        (continuous_id.prodMk continuous_const)
    exact (hc.intervalIntegrable 0 t).const_mul _
  simp_rw [inner_matrix_toEuclideanLin_eq_sum]
  change ∑ i, ∑ j, star (u.ofLp i) * v.ofLp j *
      (((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, heisenbergFiberMatrix q a b s θ i j) = _
  calc ∑ i : Fin q, ∑ j : Fin q, star (u.ofLp i) * v.ofLp j *
          (((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, heisenbergFiberMatrix q a b s θ i j)
      = ((t⁻¹ : ℝ) : ℂ) * ∑ i : Fin q, ∑ j : Fin q,
          ∫ s in (0 : ℝ)..t, star (u.ofLp i) * v.ofLp j * heisenbergFiberMatrix q a b s θ i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring
    _ = ((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t,
          ∑ i : Fin q, ∑ j : Fin q,
            star (u.ofLp i) * v.ofLp j * heisenbergFiberMatrix q a b s θ i j := by
        congr 1
        simp_rw [← intervalIntegral_finset_sum_be Finset.univ _ fun j _ ↦ hint_prod _ j]
        exact (intervalIntegral_finset_sum_be Finset.univ _ fun i _ ↦
          intervalIntegrable_finset_sum_be Finset.univ _ fun j _ ↦ hint_prod i j).symm

/-- Uniform operator-norm bound `‖avgMomentumMatrix q a b t θ‖ ≤ 2 * ‖a‖` for all `t, θ : ℝ`. -/
theorem norm_avgMomentumMatrix_le (q : ℕ) (a b : LInftyReal) (t θ : ℝ) :
    ‖avgMomentumMatrix q a b t θ‖ ≤ 2 * ‖a‖ := by
  by_cases ht : t = 0
  · subst ht; rw [show avgMomentumMatrix q a b 0 θ = 0 by ext i j; simp, norm_zero]; positivity
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let w : EuclideanSpace ℂ (Fin q) := (avgMomentumMatrix q a b t θ).toEuclideanLin v
    by_cases hw0 : ‖w‖ = 0
    · change ‖w‖ ≤ 2 * ‖a‖ * ‖v‖; rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hle_norm : ‖w‖ ^ 2 ≤ ‖⟪w, w⟫_ℂ‖ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ) w]; exact Complex.re_le_norm _
      have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖⟪w, (heisenbergFiberMatrix q a b s θ).toEuclideanLin v⟫_ℂ‖ ≤
            ‖w‖ * (2 * ‖a‖ * ‖v‖) := fun s _ ↦ by
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg w))
        have hop := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (heisenbergFiberMatrix q a b s θ)) v
        rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
        exact hop.trans (mul_le_mul_of_nonneg_right (norm_heisenbergFiberMatrix_le q a b s θ)
          (norm_nonneg v))
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero] at hint_bd
      have hnorm_in : ‖⟪w, w⟫_ℂ‖ ≤ ‖w‖ * (2 * ‖a‖ * ‖v‖) := by
        rw [inner_avgMomentumMatrix, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        calc |t|⁻¹ * ‖∫ s in (0 : ℝ)..t,
                ⟪w, (heisenbergFiberMatrix q a b s θ).toEuclideanLin v⟫_ℂ‖
            ≤ |t|⁻¹ * ((‖w‖ * (2 * ‖a‖ * ‖v‖)) * |t|) :=
              mul_le_mul_of_nonneg_left hint_bd (by positivity)
          _ = ‖w‖ * (2 * ‖a‖ * ‖v‖) := by
              rw [← mul_assoc, mul_comm |t|⁻¹, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht),
                mul_one]
      exact le_of_mul_le_mul_left (by simpa [sq] using hle_norm.trans hnorm_in) hw_pos

/-- Fiberwise ballistic remainder matrix
$Y_{q,t}(\theta) = Q_q(\theta) - t^{-1} \int_0^t e^{is\mathfrak{J}_q(\theta)} A_q(\theta)
e^{-is\mathfrak{J}_q(\theta)}\,ds$ (`Section 4`, line 644). -/
@[nolint defsWithUnderscore]
def ballisticRemainderMatrix (q : ℕ) (a b : LInftyReal) (t θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  groupVelocityMatrix q a b θ - avgMomentumMatrix q a b t θ

lemma ballisticRemainderMatrix_def (q : ℕ) (a b : LInftyReal) (t θ : ℝ) :
    ballisticRemainderMatrix q a b t θ =
      groupVelocityMatrix q a b θ - avgMomentumMatrix q a b t θ := by rfl

lemma periodic_ballisticRemainderMatrix (q : ℕ) (a b : LInftyReal) (t θ : ℝ) :
    ballisticRemainderMatrix q a b t (θ + 1) = ballisticRemainderMatrix q a b t θ := by
  simp only [ballisticRemainderMatrix_def, periodic_groupVelocityMatrix, periodic_avgMomentumMatrix]

lemma measurable_ballisticRemainderMatrix {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) (t : ℝ) (i j : Fin q) :
    Measurable fun θ : ℝ ↦ ballisticRemainderMatrix q a b t θ i j :=
  (measurable_groupVelocityMatrix hq ha i j).sub (measurable_avgMomentumMatrix q a b t i j)

/-- Global operator-norm bound `‖ballisticRemainderMatrix q a b t θ‖ ≤ 4 * ‖a‖`
(`[Fil2017, Eq. (2.13)]`, line 661). -/
theorem norm_ballisticRemainderMatrix_le {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) (t θ : ℝ) :
    ‖ballisticRemainderMatrix q a b t θ‖ ≤ 4 * ‖a‖ := by
  rw [ballisticRemainderMatrix_def]
  calc ‖groupVelocityMatrix q a b θ - avgMomentumMatrix q a b t θ‖
      ≤ ‖groupVelocityMatrix q a b θ‖ + ‖avgMomentumMatrix q a b t θ‖ := norm_sub_le _ _
    _ ≤ 2 * ‖a‖ + 2 * ‖a‖ :=
        add_le_add (norm_groupVelocityMatrix_le hq ha θ) (norm_avgMomentumMatrix_le q a b t θ)
    _ = 4 * ‖a‖ := by ring

/-- Global operator-norm bound `‖ballisticRemainderMatrix q a b t θ‖ ≤ 4 * R` for
$\mathfrak{J}_{a,b} \in \mathcal{J}_q(R)$. -/
theorem norm_ballisticRemainderMatrix_le_four_mul_R {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) (t θ : ℝ) :
    ‖ballisticRemainderMatrix q a b t θ‖ ≤ 4 * R := by
  have ha_norm : ‖a‖ ≤ R := lp.norm_le_of_forall_le hR.1.1.le fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (pos_of_isRBounded hR.1 n)]; exact (hR.1.2 n).2.1
  exact (norm_ballisticRemainderMatrix_le hR.2.1 (pos_of_isRBounded hR.1) t θ).trans (by linarith)

/-! ### Floquet Intertwining of Heisenberg Momentum Integral and $Y_{q,t}(\theta)$ -/

private lemma measurable_heisenbergFiberMatrix_entry (q : ℕ) (a b : LInftyReal) (s : ℝ)
    (i j : Fin q) :
    Measurable fun θ : ℝ ↦ heisenbergFiberMatrix q a b s θ i j :=
  ((continuous_heisenbergFiberMatrix_entry q a b i j).comp
    (continuous_const.prodMk continuous_id)).measurable

private lemma periodic_heisenbergFiberMatrix (q : ℕ) (a b : LInftyReal) (s θ : ℝ) :
    heisenbergFiberMatrix q a b s (θ + 1) = heisenbergFiberMatrix q a b s θ := by
  simp only [heisenbergFiberMatrix, periodic_floquetPropagatorMatrix, periodic_momentumMatrix]

private lemma integrable_finset_sum_be {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torus_be {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → AddCircle (1 : ℝ) → E)
    (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    ∫ τ, ∑ i ∈ s, f i τ ∂torusHaar = ∑ i ∈ s, ∫ τ, f i τ ∂torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_be s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma floquetConjugate_congr_local {q : ℕ} (hq : 0 < q)
    (M₁ M₂ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ)
    {C₁ C₂ : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂) (heq : ∀ θ, M₁ θ = M₂ θ) :
    floquetConjugate hq M₁ hm1 hp1 hC1 hb1 = floquetConjugate hq M₂ hm2 hp2 hC2 hb2 := by
  ext ϕ : 1; simp only [floquetConjugate_apply]; congr 1
  refine PiLp.ext fun i ↦ ?_; ext1
  filter_upwards [fiberwiseOp_apply_ae M₁ hm1 hp1 hC1 hb1 (floquetTransform hq ϕ) i,
    fiberwiseOp_apply_ae M₂ hm2 hp2 hC2 hb2 (floquetTransform hq ϕ) i] with t h1 h2
  rw [h1, h2]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Function.Periodic.lift_coe, heq θ]

private lemma floquetConjugate_mul_eq {q : ℕ} (hq : 0 < q)
    (M₁ M₂ M₃ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hm3 : ∀ i j, Measurable fun θ ↦ M₃ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ) (hp3 : ∀ θ, M₃ (θ + 1) = M₃ θ)
    {C₁ C₂ C₃ : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂) (hb3 : ∀ θ, ‖M₃ θ‖ ≤ C₃)
    (heq : ∀ θ, M₁ θ * M₂ θ = M₃ θ) :
    floquetConjugate hq M₁ hm1 hp1 hC1 hb1 ∘L floquetConjugate hq M₂ hm2 hp2 hC2 hb2 =
      floquetConjugate hq M₃ hm3 hp3 hC3 hb3 :=
  (floquetConjugate_mul hq M₁ M₂ hm1 hm2 hp1 hp2 hC1 hC2 hb1 hb2).symm.trans
    (floquetConjugate_congr_local hq _ M₃ _ hm3 _ hp3 _ hC3 _ hb3 heq)

private lemma norm_floquetConjugate_sub_le {q : ℕ} (hq : 0 < q)
    (M₁ M₂ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ)
    {C₁ C₂ D : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hD : 0 ≤ D)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂) (hdiff : ∀ θ, ‖M₁ θ - M₂ θ‖ ≤ D) :
    ‖floquetConjugate hq M₁ hm1 hp1 hC1 hb1 - floquetConjugate hq M₂ hm2 hp2 hC2 hb2‖ ≤ D := by
  have h1 : floquetConjugate hq M₁ hm1 hp1 hC1 hb1 - floquetConjugate hq M₂ hm2 hp2 hC2 hb2 =
      floquetConjugate hq (fun θ ↦ M₁ θ - M₂ θ)
        (fun i j ↦ (hm1 i j).sub (hm2 i j)) (fun θ ↦ by simp [hp1 θ, hp2 θ]) hD hdiff := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (floquetConjugate hq M₂ hm2 hp2 hC2 hb2),
      ← floquetConjugate_smul, ← floquetConjugate_add]
    exact floquetConjugate_congr_local hq _ _ _ _ _ _ _ _ _ _ fun θ ↦ by simp [sub_eq_add_neg]
  rw [h1]; exact norm_floquetConjugate_le hq _ _ _ hD hdiff

private lemma measurable_floquetMatrix_smul_pow {q : ℕ} (a b : LInftyReal) (c : ℂ) :
    ∀ n : ℕ, ∀ i j : Fin q, Measurable fun θ : ℝ ↦ ((c • floquetMatrix q a b θ) ^ n) i j
  | 0, _, _ => measurable_const
  | n + 1, i, j => by
    simp_rw [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_floquetMatrix_smul_pow a b c n i k).mul
        ((measurable_floquetMatrix q a b k j).const_mul c)

private lemma norm_floquetMatrix_smul_pow_le {q : ℕ} (a b : LInftyReal) (c : ℂ) (n : ℕ)
    (θ : ℝ) :
    ‖(c • floquetMatrix q a b θ) ^ n‖ ≤ (‖c‖ * (2 * ‖a‖ + ‖b‖)) ^ n := by
  induction n with
  | zero => simp [Matrix.l2_opNorm_one_le]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h1 : ‖c • floquetMatrix q a b θ‖ ≤ ‖c‖ * (2 * ‖a‖ + ‖b‖) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_floquetMatrix_le q a b θ) (norm_nonneg c)
    exact (norm_mul_le _ _).trans (mul_le_mul ih h1 (norm_nonneg _) (by positivity))

private lemma pow_smul_jacobi_eq_floquetConjugate {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (hp : isPeriodic q a b) (c : ℂ) (n : ℕ) :
    (c • JacobiOperator.jacobiOperator a b) ^ n =
      floquetConjugate hq (fun θ ↦ (c • floquetMatrix q a b θ) ^ n)
        (measurable_floquetMatrix_smul_pow a b c n)
        (fun θ ↦ by simp only [periodic_floquetMatrix])
        (pow_nonneg (show 0 ≤ ‖c‖ * (2 * ‖a‖ + ‖b‖) by positivity) n)
        (norm_floquetMatrix_smul_pow_le a b c n) := by
  induction n with
  | zero =>
    change (1 : L2Z →L[ℂ] L2Z) = _
    ext ϕ : 1; simp only [one_apply_eq_self, floquetConjugate_apply]
    symm; rw [LinearIsometryEquiv.symm_apply_eq]
    refine PiLp.ext fun i ↦ ?_; ext1
    filter_upwards [fiberwiseOp_apply_ae (fun θ ↦ (c • floquetMatrix q a b θ) ^ 0) _ _ _ _
      (floquetTransform hq ϕ) i] with t ht
    rw [ht]; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    simp [Function.Periodic.lift_coe, Matrix.one_apply]
  | succ n ih =>
    change ((c • JacobiOperator.jacobiOperator a b) ^ n) ∘L
        (c • JacobiOperator.jacobiOperator a b) = _
    have h1 : c • JacobiOperator.jacobiOperator a b =
        floquetConjugate hq (fun θ ↦ c • floquetMatrix q a b θ)
          (fun i j ↦ (measurable_floquetMatrix q a b i j).const_mul c)
          (fun θ ↦ by simp [periodic_floquetMatrix])
          (show 0 ≤ ‖c‖ * (2 * ‖a‖ + ‖b‖) by positivity)
          (fun θ ↦ by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (norm_floquetMatrix_le q a b θ) (norm_nonneg c)) := by
      rw [jacobiOperator_eq_floquetConjugate hq hp, floquetConjugate_smul]
    rw [ih, h1]
    exact floquetConjugate_mul_eq hq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun θ ↦ (pow_succ _ n).symm

private lemma partialExpOp_eq_floquetConjugate {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (hp : isPeriodic q a b) (c : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • (c • JacobiOperator.jacobiOperator a b) ^ n) =
      floquetConjugate hq
        (fun θ ↦ ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • (c • floquetMatrix q a b θ) ^ n)
        (fun i j ↦ by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Finset.measurable_sum (Finset.range N) fun n _ ↦
            (measurable_floquetMatrix_smul_pow a b c n i j).const_mul _)
        (fun θ ↦ by simp only [periodic_floquetMatrix])
        (show 0 ≤ ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (‖c‖ * (2 * ‖a‖ + ‖b‖)) ^ n from
          Finset.sum_nonneg fun _ _ ↦ by positivity)
        (fun θ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [norm_smul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_floquetMatrix_smul_pow_le a b c n θ)
            (by positivity))) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact (norm_le_zero_iff.mp (norm_floquetConjugate_le hq _ _ _ (by simp) fun _ ↦ by simp)).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_smul_jacobi_eq_floquetConjugate hq a b hp c N,
      ← floquetConjugate_smul, ← floquetConjugate_add]
    exact floquetConjugate_congr_local hq _ _ _ _ _ _ _ _ _ _ fun θ ↦ by
      simp [Finset.sum_range_succ]

/-- Floquet intertwining of the Schrödinger propagator of a $q$-periodic Jacobi operator:
$e^{-is\mathfrak{J}_{a,b}} = \mathcal{F}_q^{-1}
(\int^\oplus_{[0,1)} e^{-is\mathfrak{J}_q(\theta)}\,d\theta) \mathcal{F}_q$. -/
theorem schrodingerPropagator_jacobi_eq_floquetConjugate {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (hp : isPeriodic q a b) (s : ℝ) :
    schrodingerPropagator (JacobiOperator.jacobiOperator a b) s =
      floquetConjugate hq (fun θ ↦ floquetPropagatorMatrix q a b s θ)
        (measurable_floquetPropagatorMatrix q a b s)
        (periodic_floquetPropagatorMatrix q a b s) zero_le_one
        (norm_floquetPropagatorMatrix_le q a b s) := by
  let J := JacobiOperator.jacobiOperator a b
  let c : ℂ := -(Complex.I * (s : ℂ))
  let C : ℝ := ‖c‖ * (2 * ‖a‖ + ‖b‖)
  let partialOp (N : ℕ) : L2Z →L[ℂ] L2Z :=
    ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • (c • J) ^ n
  have hcJ : ‖c • J‖ ≤ C := by
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    calc ‖J‖ = ‖floquetConjugate hq (floquetMatrix q a b) (measurable_floquetMatrix q a b)
          (periodic_floquetMatrix q a b) (by positivity) (norm_floquetMatrix_le q a b)‖ := by
          dsimp only [J]; rw [jacobiOperator_eq_floquetConjugate hq hp]
      _ ≤ 2 * ‖a‖ + ‖b‖ := norm_floquetConjugate_le hq _ _ _ _ _
  have hlim1 : Tendsto partialOp atTop (𝓝 (schrodingerPropagator J s)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by
        rw [norm_sub_rev, schrodingerPropagator_def]
        exact norm_exp_sub_partial_le (ContinuousLinearMap.norm_id_le (E := L2Z)) hcJ N)
      (tendsto_exp_tail_zero (K := C))
  have hlim2 : Tendsto partialOp atTop
      (𝓝 (floquetConjugate hq (fun θ ↦ floquetPropagatorMatrix q a b s θ)
        (measurable_floquetPropagatorMatrix q a b s)
        (periodic_floquetPropagatorMatrix q a b s) zero_le_one
        (norm_floquetPropagatorMatrix_le q a b s))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (tendsto_exp_tail_zero (K := C))
    dsimp only [partialOp, J]
    rw [partialExpOp_eq_floquetConjugate hq a b hp c N, norm_sub_rev]
    refine norm_floquetConjugate_sub_le hq _ _ _ _ _ _ _ _ (tsum_nonneg fun _ ↦ by positivity)
      _ _ fun θ ↦ ?_
    have hcM : ‖c • floquetMatrix q a b θ‖ ≤ C := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_floquetMatrix_le q a b θ) (norm_nonneg c)
    simpa only [floquetPropagatorMatrix_def, c] using
      norm_exp_sub_partial_le Matrix.l2_opNorm_one_le hcM N
  exact tendsto_nhds_unique hlim1 hlim2

private lemma inner_floquetConjugate_eq_integral {q : ℕ} (hq : 0 < q)
    (M : ℝ → Matrix (Fin q) (Fin q) ℂ) (hm : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hp : ∀ θ, M (θ + 1) = M θ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ θ, ‖M θ‖ ≤ C) (ψ ϕ : L2Z) :
    let θOf : AddCircle (1 : ℝ) → ℝ := fun τ ↦ ((AddCircle.equivIoc 1 0 τ).1 : ℝ)
    ⟪ψ, floquetConjugate hq M hm hp hC hb ϕ⟫_ℂ =
      ∫ τ : AddCircle (1 : ℝ),
        ∑ i : Fin q, ∑ j : Fin q,
          star ((floquetTransform hq ψ).ofLp i τ) * M (θOf τ) i j *
            (floquetTransform hq ϕ).ofLp j τ ∂torusHaar := by
  intro θOf
  let fψ := floquetTransform hq ψ; let fϕ := floquetTransform hq ϕ
  let F := fiberwiseOp M hm hp hC hb fϕ
  have heq1 : ⟪ψ, floquetConjugate hq M hm hp hC hb ϕ⟫_ℂ = ⟪fψ, F⟫_ℂ := by
    rw [floquetConjugate_apply, ← (floquetTransform hq).inner_map_map ψ
      ((floquetTransform hq).symm F), (floquetTransform hq).apply_symm_apply]
  have heq2 : ⟪fψ, F⟫_ℂ = ∑ i : Fin q, ∫ τ, ⟪fψ.ofLp i τ, F.ofLp i τ⟫_ℂ ∂torusHaar := by
    simp only [PiLp.inner_apply, L2.inner_def]
  rw [heq1, heq2, ← integral_finset_sum_torus_be Finset.univ _ fun i _ ↦
    L2.integrable_inner (fψ.ofLp i) (F.ofLp i)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ fiberwiseOp_apply_ae M hm hp hC hb fϕ i] with τ hτ
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, hτ i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoe : ((θOf τ : ℝ) : AddCircle (1 : ℝ)) = τ := AddCircle.coe_equivIoc
  have hl : (by intro θ; exact congrFun (congrFun (hp θ) i) j :
      Function.Periodic (fun θ ↦ M θ i j) 1).lift τ = M (θOf τ) i j := by
    conv_lhs => rw [← hcoe]
    exact Function.Periodic.lift_coe _ (θOf τ)
  rw [hl]; simp only [starRingEnd_apply]; ring

private lemma heisenbergFiberOp_eq_floquetConjugate {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (hp : isPeriodic q a b) (s : ℝ) :
    schrodingerPropagator (JacobiOperator.jacobiOperator a b) (-s) ∘L
        (momentumOperator a ∘L schrodingerPropagator (JacobiOperator.jacobiOperator a b) s) =
      floquetConjugate hq (heisenbergFiberMatrix q a b s)
        (measurable_heisenbergFiberMatrix_entry q a b s)
        (periodic_heisenbergFiberMatrix q a b s) (by positivity)
        (norm_heisenbergFiberMatrix_le q a b s) := by
  have ha_per : isPeriodic q a a := ⟨hp.1, fun n ↦ ⟨(hp.2 n).1, (hp.2 n).1⟩⟩
  rw [schrodingerPropagator_jacobi_eq_floquetConjugate hq hp (-s),
    momentumOperator_eq_floquetConjugate hq ha_per,
    schrodingerPropagator_jacobi_eq_floquetConjugate hq hp s]
  have hmid := floquetConjugate_mul_eq hq (momentumMatrix q a)
    (fun θ ↦ floquetPropagatorMatrix q a b s θ)
    (fun θ ↦ momentumMatrix q a θ * floquetPropagatorMatrix q a b s θ)
    (measurable_momentumMatrix q a) (measurable_floquetPropagatorMatrix q a b s)
    (fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_momentumMatrix q a i k).mul (measurable_floquetPropagatorMatrix q a b s k j))
    (periodic_momentumMatrix q a) (periodic_floquetPropagatorMatrix q a b s)
    (fun θ ↦ by simp [periodic_momentumMatrix, periodic_floquetPropagatorMatrix])
    (by positivity) zero_le_one (by positivity)
    (norm_momentumMatrix_le q a) (norm_floquetPropagatorMatrix_le q a b s)
    (fun θ ↦ (norm_mul_le _ _).trans
      (mul_le_mul (norm_momentumMatrix_le q a θ) (norm_floquetPropagatorMatrix_le q a b s θ)
        (norm_nonneg _) (by positivity)))
    (fun _ ↦ rfl)
  rw [hmid]
  exact floquetConjugate_mul_eq hq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun θ ↦
    (mul_assoc (floquetPropagatorMatrix q a b (-s) θ) (momentumMatrix q a θ)
      (floquetPropagatorMatrix q a b s θ)).symm

/-- Exact Floquet intertwining of the time-averaged Heisenberg momentum integral
(`Section 4`, Theorem 4.1). -/
theorem avgMomentumOp_eq_floquetConjugate {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (hp : isPeriodic q a b) (t : ℝ) :
    (t⁻¹ : ℝ) • heisenbergMomentumIntegral a b t =
      floquetConjugate hq (avgMomentumMatrix q a b t)
        (measurable_avgMomentumMatrix q a b t) (periodic_avgMomentumMatrix q a b t)
        (by positivity) (norm_avgMomentumMatrix_le q a b t) := by
  let J := JacobiOperator.jacobiOperator a b
  ext ϕ : 1; refine ext_inner_left ℂ fun ψ ↦ ?_
  let fψ := floquetTransform hq ψ; let fϕ := floquetTransform hq ϕ
  let θOf : AddCircle (1 : ℝ) → ℝ := fun τ ↦ ((AddCircle.equivIoc 1 0 τ).1 : ℝ)
  have hcont_schrod : Continuous (schrodingerPropagator J) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_schrodingerPropagator J s).continuousAt
  have hcont_integrand : Continuous (fun s : ℝ ↦
      schrodingerPropagator J (-s) (momentumOperator a (schrodingerPropagator J s ϕ))) :=
    (hcont_schrod.comp continuous_neg).clm_apply
      ((momentumOperator a).continuous.comp (hcont_schrod.clm_apply continuous_const))
  have hlhs_inner : ⟪ψ, ((t⁻¹ : ℝ) • heisenbergMomentumIntegral a b t) ϕ⟫_ℂ =
      ((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, ⟪ψ, schrodingerPropagator J (-s)
        (momentumOperator a (schrodingerPropagator J s ϕ))⟫_ℂ := by
    have hsmul : ((t⁻¹ : ℝ) • heisenbergMomentumIntegral a b t) ϕ =
        ((t⁻¹ : ℝ) : ℂ) • heisenbergMomentumIntegral a b t ϕ := by
      rw [smul_apply]; exact (Complex.coe_smul _ _).symm
    rw [hsmul, inner_smul_right, heisenbergMomentumIntegral_apply]
    change ((t⁻¹ : ℝ) : ℂ) * (innerSL ℂ ψ (∫ s in (0 : ℝ)..t, _)) = _
    congr 1
    exact (((innerSL ℂ ψ).restrictScalars ℝ).intervalIntegral_comp_comm
      (hcont_integrand.intervalIntegrable 0 t)).symm
  have hstep_inner (s : ℝ) :
      ⟪ψ, schrodingerPropagator J (-s) (momentumOperator a (schrodingerPropagator J s ϕ))⟫_ℂ =
        ∫ τ : AddCircle (1 : ℝ), ∑ i : Fin q, ∑ j : Fin q,
          star (fψ.ofLp i τ) * heisenbergFiberMatrix q a b s (θOf τ) i j * fϕ.ofLp j τ
          ∂torusHaar := by
    change ⟪ψ, (schrodingerPropagator J (-s) ∘L (momentumOperator a ∘L
      schrodingerPropagator J s)) ϕ⟫_ℂ = _
    rw [heisenbergFiberOp_eq_floquetConjugate hq hp s]
    exact inner_floquetConjugate_eq_integral hq _ _ _ _ _ ψ ϕ
  let Φ : ℝ → AddCircle (1 : ℝ) → ℂ := fun s τ ↦
    ∑ i : Fin q, ∑ j : Fin q,
      star (fψ.ofLp i τ) * heisenbergFiberMatrix q a b s (θOf τ) i j * fϕ.ofLp j τ
  have hθOf : Measurable θOf :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  have hΦ_int : Integrable (Function.uncurry Φ)
      ((volume.restrict (Set.uIoc 0 t)).prod torusHaar) := by
    refine integrable_finset_sum_be Finset.univ _ fun i _ ↦
      integrable_finset_sum_be Finset.univ _ fun j _ ↦ ?_
    have heq_m : (fun p : ℝ × AddCircle (1 : ℝ) ↦ heisenbergFiberMatrix q a b p.1 (θOf p.2) i j) =
        (fun p : ℝ × ℝ ↦ heisenbergFiberMatrix q a b p.1 p.2 i j) ∘ fun p ↦ (p.1, θOf p.2) := rfl
    have hm_ker : AEStronglyMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
        heisenbergFiberMatrix q a b p.1 (θOf p.2) i j)
        ((volume.restrict (Set.uIoc 0 t)).prod torusHaar) := by
      rw [heq_m]
      exact ((continuous_heisenbergFiberMatrix_entry q a b i j).measurable.comp
        (measurable_fst.prodMk (hθOf.comp measurable_snd))).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
        star (fψ.ofLp i p.2) * heisenbergFiberMatrix q a b p.1 (θOf p.2) i j *
          fϕ.ofLp j p.2) ((volume.restrict (Set.uIoc 0 t)).prod torusHaar) :=
      ((Lp.aestronglyMeasurable (fψ.ofLp i)).star.comp_snd.mul hm_ker).mul
        (Lp.aestronglyMeasurable (fϕ.ofLp j)).comp_snd
    have hdom_t : Integrable (fun τ : AddCircle (1 : ℝ) ↦
        (2 * ‖a‖) * (‖fψ.ofLp i τ‖ * ‖fϕ.ofLp j τ‖)) torusHaar :=
      ((L2.integrable_inner (𝕜 := ℂ) (fψ.ofLp i) (fϕ.ofLp j)).norm.congr (ae_of_all _ fun τ ↦
        by simp [RCLike.inner_apply, mul_comm])).const_mul (2 * ‖a‖)
    refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mul_prod
        hdom_t).mono' hmeas (ae_of_all _ fun ⟨s, τ⟩ ↦ ?_)
    rw [one_mul, norm_mul, norm_mul, norm_star]
    have hker : ‖heisenbergFiberMatrix q a b s (θOf τ) i j‖ ≤ 2 * ‖a‖ :=
      (matrix_entry_norm_le_opNorm _ i j).trans (norm_heisenbergFiberMatrix_le q a b s (θOf τ))
    calc ‖fψ.ofLp i τ‖ * ‖heisenbergFiberMatrix q a b s (θOf τ) i j‖ * ‖fϕ.ofLp j τ‖
        ≤ ‖fψ.ofLp i τ‖ * (2 * ‖a‖) * ‖fϕ.ofLp j τ‖ := by gcongr
      _ = 2 * ‖a‖ * (‖fψ.ofLp i τ‖ * ‖fϕ.ofLp j τ‖) := by ring
  have hswap := MeasureTheory.intervalIntegral_integral_swap hΦ_int
  have hrhs_inner := inner_floquetConjugate_eq_integral hq (avgMomentumMatrix q a b t)
    (measurable_avgMomentumMatrix q a b t) (periodic_avgMomentumMatrix q a b t)
    (by positivity) (norm_avgMomentumMatrix_le q a b t) ψ ϕ
  change ⟪ψ, ((t⁻¹ : ℝ) • heisenbergMomentumIntegral a b t) ϕ⟫_ℂ =
    ⟪ψ, floquetConjugate hq (avgMomentumMatrix q a b t) _ _ _ _ ϕ⟫_ℂ
  rw [hlhs_inner]
  simp_rw [hstep_inner]
  change ((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, ∫ τ : AddCircle (1 : ℝ), Φ s τ ∂torusHaar = _
  rw [hswap, hrhs_inner, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only [Φ]
  have hint_ij (i j : Fin q) : IntervalIntegrable (fun s : ℝ ↦
      star (fψ.ofLp i τ) * heisenbergFiberMatrix q a b s (θOf τ) i j * fϕ.ofLp j τ)
      volume 0 t := by
    have heq_s : (fun s : ℝ ↦ heisenbergFiberMatrix q a b s (θOf τ) i j) =
        (fun p : ℝ × ℝ ↦ heisenbergFiberMatrix q a b p.1 p.2 i j) ∘ fun s ↦ (s, θOf τ) := rfl
    have hc : Continuous (fun s : ℝ ↦ heisenbergFiberMatrix q a b s (θOf τ) i j) := by
      rw [heq_s]
      exact (continuous_heisenbergFiberMatrix_entry q a b i j).comp
        (continuous_id.prodMk continuous_const)
    exact ((continuous_const.mul hc).mul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral_finset_sum_be Finset.univ _ (fun i _ ↦
      intervalIntegrable_finset_sum_be Finset.univ _ fun j _ ↦ hint_ij i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum_be Finset.univ _ (fun j _ ↦ hint_ij i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun s : ℝ ↦
      star (fψ.ofLp i τ) * heisenbergFiberMatrix q a b s (θOf τ) i j * fϕ.ofLp j τ) =
      fun s : ℝ ↦ (star (fψ.ofLp i τ) * fϕ.ofLp j τ) *
        heisenbergFiberMatrix q a b s (θOf τ) i j := funext fun s ↦ by ring
  rw [heq, intervalIntegral.integral_const_mul]
  change ((t⁻¹ : ℝ) : ℂ) * (star (fψ.ofLp i τ) * fϕ.ofLp j τ *
      ∫ s in (0 : ℝ)..t, heisenbergFiberMatrix q a b s (θOf τ) i j) =
    star (fψ.ofLp i τ) * avgMomentumMatrix q a b t (θOf τ) i j * fϕ.ofLp j τ
  rw [avgMomentumMatrix_apply]; dsimp only [heisenbergFiberMatrix]; ring

/-- Exact Floquet intertwining of the remainder operator
$Q_q - t^{-1} \int_0^t e^{is\mathfrak{J}_{a,b}} A_a e^{-is\mathfrak{J}_{a,b}}\,ds$ with
`ballisticRemainderMatrix q a b t` (`Section 4`). -/
theorem groupVelocityOp_sub_avg_eq_floquetConjugate {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (hp : isPeriodic q a b) (ha : ∀ n : ℤ, 0 < a n) (t : ℝ) :
    groupVelocityOp hq a b ha - (t⁻¹ : ℝ) • heisenbergMomentumIntegral a b t =
      floquetConjugate hq (ballisticRemainderMatrix q a b t)
        (measurable_ballisticRemainderMatrix hq ha t)
        (periodic_ballisticRemainderMatrix q a b t) (by positivity)
        (norm_ballisticRemainderMatrix_le hq ha t) := by
  rw [groupVelocityOp_def, avgMomentumOp_eq_floquetConjugate hq hp t, sub_eq_add_neg,
    ← neg_one_smul ℂ (floquetConjugate _ _ _ _ _ _), ← floquetConjugate_smul,
    ← floquetConjugate_add]
  exact floquetConjugate_congr_local hq _ _ _ _ _ _ _ _ _ _ fun θ ↦ by
    simp [ballisticRemainderMatrix_def, sub_eq_add_neg]

/-! ### Eigenbasis Matrix Elements and Operator-Norm Bounds on Good/Bad Sets -/

private lemma toEuclideanLin_mul_be {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ)
    (v : EuclideanSpace ℂ (Fin q)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]

private lemma floquetPropagatorMatrix_apply_of_mem_eigenspace {q : ℕ} (a b : LInftyReal)
    (s θ : ℝ) {k : Fin q} {v : EuclideanSpace ℂ (Fin q)}
    (hv : v ∈ floquetEigenspace q a b θ k) :
    (floquetPropagatorMatrix q a b s θ).toEuclideanLin v =
      Complex.exp (-(Complex.I * (s : ℂ)) * (floquetEigenvalue q a b θ k : ℂ)) • v := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_floquetPropagatorMatrix, Complex.exp_eq_exp_ℂ]
  refine ContinuousLinearMap.exp_apply_of_apply_eq_smul _ ?_
  rw [smul_apply, Matrix.toEuclideanCLM_apply,
    (mem_floquetEigenspace_iff q a b θ k v).mp hv, smul_smul]

private lemma inner_heisenbergFiberMatrix_of_mem_eigenspace {q : ℕ} (a b : LInftyReal)
    (s θ : ℝ) {j k : Fin q} {u v : EuclideanSpace ℂ (Fin q)}
    (hu : u ∈ floquetEigenspace q a b θ j) (hv : v ∈ floquetEigenspace q a b θ k) :
    ⟪u, (heisenbergFiberMatrix q a b s θ).toEuclideanLin v⟫_ℂ =
      Complex.exp (Complex.I *
          ((floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k : ℝ) : ℂ) * (s : ℂ)) *
        ⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ := by
  rw [heisenbergFiberMatrix, toEuclideanLin_mul_be, toEuclideanLin_mul_be]
  have hadj : ⟪u, (floquetPropagatorMatrix q a b (-s) θ).toEuclideanLin
        ((momentumMatrix q a θ).toEuclideanLin
          ((floquetPropagatorMatrix q a b s θ).toEuclideanLin v))⟫_ℂ =
      ⟪(floquetPropagatorMatrix q a b s θ).toEuclideanLin u,
        (momentumMatrix q a θ).toEuclideanLin
          ((floquetPropagatorMatrix q a b s θ).toEuclideanLin v)⟫_ℂ := by
    rw [← conjTranspose_floquetPropagatorMatrix q a b s θ, ← Matrix.toEuclideanCLM_apply,
      ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right,
      Matrix.toEuclideanCLM_apply]
  rw [hadj, floquetPropagatorMatrix_apply_of_mem_eigenspace a b s θ hu,
    floquetPropagatorMatrix_apply_of_mem_eigenspace a b s θ hv, map_smul, inner_smul_left,
    inner_smul_right, starRingEnd_apply, RCLike.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-(Complex.I * (s : ℂ)) * (floquetEigenvalue q a b θ j : ℂ)) =
      Complex.I * (s : ℂ) * (floquetEigenvalue q a b θ j : ℂ) := by simp
  rw [hconj, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma inner_avgMomentumMatrix_of_mem_eigenspace {q : ℕ} (a b : LInftyReal) (t θ : ℝ)
    {j k : Fin q} {u v : EuclideanSpace ℂ (Fin q)}
    (hu : u ∈ floquetEigenspace q a b θ j) (hv : v ∈ floquetEigenspace q a b θ k) :
    ⟪u, (avgMomentumMatrix q a b t θ).toEuclideanLin v⟫_ℂ =
      ((t⁻¹ : ℝ) : ℂ) * (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I *
          ((floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k : ℝ) : ℂ) * (s : ℂ))) *
        ⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ := by
  rw [inner_avgMomentumMatrix]
  simp_rw [inner_heisenbergFiberMatrix_of_mem_eigenspace a b _ θ hu hv,
    intervalIntegral.integral_mul_const]
  ring

private lemma eigenspace_ortho_ne_be {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    {j k : Fin q} (hjk : j ≠ k) {u v : EuclideanSpace ℂ (Fin q)}
    (hu : u ∈ floquetEigenspace q a b θ j) (hv : v ∈ floquetEigenspace q a b θ k) :
    ⟪u, v⟫_ℂ = 0 := by
  have hsymm := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)) u v
  rw [(mem_floquetEigenspace_iff q a b θ j u).mp hu,
    (mem_floquetEigenspace_iff q a b θ k v).mp hv, inner_smul_left, inner_smul_right,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] at hsymm
  have hsub : ((floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ k : ℂ)) *
      ⟪u, v⟫_ℂ = 0 := by linear_combination hsymm
  have hne : (floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
    exact (floquetEigenvalue_strictMono hq ha hθ).injective.ne hjk
  exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma floquetSpectralProj_apply_of_mem_eigenspace_ne {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    {m k : Fin q} (hmk : m ≠ k) {v : EuclideanSpace ℂ (Fin q)}
    (hv : v ∈ floquetEigenspace q a b θ k) :
    (floquetSpectralProj q a b θ m).toEuclideanLin v = 0 := by
  rw [toEuclideanLin_floquetSpectralProj, Submodule.starProjection_apply_eq_zero_iff]
  exact fun w hw ↦ eigenspace_ortho_ne_be hq ha hθ hmk hw hv

private lemma inner_groupVelocityMatrix_pinch_sum {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    (u v : EuclideanSpace ℂ (Fin q)) :
    ⟪u, (groupVelocityMatrix q a b θ).toEuclideanLin v⟫_ℂ =
      ∑ m : Fin q,
        ⟪(floquetSpectralProj q a b θ m).toEuclideanLin u,
          (momentumMatrix q a θ).toEuclideanLin
            ((floquetSpectralProj q a b θ m).toEuclideanLin v)⟫_ℂ := by
  rw [groupVelocityMatrix_eq_sum_pinch hq ha hθ, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [toEuclideanLin_mul_be, toEuclideanLin_mul_be, ← Matrix.toEuclideanCLM_apply,
    ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
    Matrix.toEuclideanCLM_apply, (isHermitian_floquetSpectralProj q a b θ m).eq]

/-- Diagonal vanishing (Eq. (51), line 617): for any $\theta$ with
$\sin(2\pi\theta) \neq 0$, $t \neq 0$, and $v \in E_k(\theta)$,
$\langle v, Y_{q,t}(\theta) v \rangle = 0$. -/
theorem inner_ballisticRemainderMatrix_self_eq_zero {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {t θ : ℝ} (ht : t ≠ 0) (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    {k : Fin q} {v : EuclideanSpace ℂ (Fin q)} (hv : v ∈ floquetEigenspace q a b θ k) :
    ⟪v, (ballisticRemainderMatrix q a b t θ).toEuclideanLin v⟫_ℂ = 0 := by
  rw [ballisticRemainderMatrix_def, map_sub, LinearMap.sub_apply, inner_sub_right]
  have hQ : ⟪v, (groupVelocityMatrix q a b θ).toEuclideanLin v⟫_ℂ =
      ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ := by
    rw [inner_groupVelocityMatrix_pinch_sum hq ha hθ v v, Finset.sum_eq_single k]
    · rw [toEuclideanLin_floquetSpectralProj, Submodule.starProjection_eq_self_iff.mpr hv]
    · intro m _ hm
      rw [floquetSpectralProj_apply_of_mem_eigenspace_ne hq ha hθ hm hv, inner_zero_left]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have havg : ⟪v, (avgMomentumMatrix q a b t θ).toEuclideanLin v⟫_ℂ =
      ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ := by
    rw [inner_avgMomentumMatrix_of_mem_eigenspace a b t θ hv hv]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one, one_mul]
  rw [hQ, havg, sub_self]

/-- Off-diagonal vanishing of $Q_q(\theta)$ (line 628): for $j \neq k$ and
$\sin(2\pi\theta) \neq 0$, $\langle u, Q_q(\theta) v \rangle = 0$ for
$u \in E_j(\theta)$, $v \in E_k(\theta)$. -/
theorem inner_groupVelocityMatrix_of_ne_eq_zero {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    {j k : Fin q} (hjk : j ≠ k) {u v : EuclideanSpace ℂ (Fin q)}
    (hu : u ∈ floquetEigenspace q a b θ j) (hv : v ∈ floquetEigenspace q a b θ k) :
    ⟪u, (groupVelocityMatrix q a b θ).toEuclideanLin v⟫_ℂ = 0 := by
  rw [inner_groupVelocityMatrix_pinch_sum hq ha hθ u v]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmj : m = j
  · subst hmj
    rw [floquetSpectralProj_apply_of_mem_eigenspace_ne hq ha hθ hjk hv, map_zero, inner_zero_right]
  · rw [floquetSpectralProj_apply_of_mem_eigenspace_ne hq ha hθ hmj hu, inner_zero_left]

/-- Exact off-diagonal formula for $\langle u, Y_{q,t}(\theta) v \rangle$ (`j ≠ k`). -/
theorem inner_ballisticRemainderMatrix_of_ne {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) (t : ℝ) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    {j k : Fin q} (hjk : j ≠ k) {u v : EuclideanSpace ℂ (Fin q)}
    (hu : u ∈ floquetEigenspace q a b θ j) (hv : v ∈ floquetEigenspace q a b θ k) :
    ⟪u, (ballisticRemainderMatrix q a b t θ).toEuclideanLin v⟫_ℂ =
      -(((t⁻¹ : ℝ) : ℂ) *
        (∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I *
            ((floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k : ℝ) : ℂ) * (s : ℂ))) *
        ⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ) := by
  rw [ballisticRemainderMatrix_def, map_sub, LinearMap.sub_apply, inner_sub_right,
    inner_groupVelocityMatrix_of_ne_eq_zero hq ha hθ hjk hu hv, zero_sub,
    inner_avgMomentumMatrix_of_mem_eigenspace a b t θ hu hv]

/-- Sharp off-diagonal entry estimate in terms of $\langle u, A_q(\theta) v \rangle$. -/
theorem norm_inner_ballisticRemainderMatrix_of_ne_le {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {t θ : ℝ} (ht : t ≠ 0) (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    {j k : Fin q} (hjk : j ≠ k) {u v : EuclideanSpace ℂ (Fin q)}
    (hu : u ∈ floquetEigenspace q a b θ j) (hv : v ∈ floquetEigenspace q a b θ k) :
    ‖⟪u, (ballisticRemainderMatrix q a b t θ).toEuclideanLin v⟫_ℂ‖ ≤
      (2 / (|t| * |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|)) *
        ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖ := by
  rw [inner_ballisticRemainderMatrix_of_ne hq ha t hθ hjk hu hv, norm_neg, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_inv]
  let Δ : ℝ := floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr ((floquetEigenvalue_strictMono hq ha hθ).injective.ne hjk)
  let c : ℂ := Complex.I * (Δ : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΔ)
  have hint_eq : (∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (Δ : ℂ) * (s : ℂ))) =
      (Complex.exp (c * (t : ℂ)) - 1) / c := by
    rw [show (fun s : ℝ ↦ Complex.exp (Complex.I * (Δ : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) by ext s; simp [c],
      integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hnorm_exp : ‖Complex.exp (c * (t : ℂ))‖ = 1 := by
    rw [show c * (t : ℂ) = ((Δ * t : ℝ) : ℂ) * Complex.I by dsimp only [c]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_int : ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (Δ : ℂ) * (s : ℂ))‖ ≤ 2 / |Δ| := by
    rw [hint_eq, norm_div, show ‖c‖ = |Δ| by simp [c]]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans_eq (by rw [hnorm_exp, norm_one]; norm_num)) (abs_nonneg Δ)
  calc |t|⁻¹ * ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (Δ : ℂ) * (s : ℂ))‖ *
          ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖
      ≤ (|t|⁻¹ * (2 / |Δ|)) * ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖ := by gcongr
    _ = (2 / (|t| * |Δ|)) * ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring

/-- Off-diagonal denominator inequality (Eq. (57), line 638). -/
theorem norm_inner_ballisticRemainderMatrix_of_ne_le_four_mul_R {q : ℕ} {R : ℝ}
    {a b : LInftyReal} (hR : isPeriodicRBounded q R a b) {t θ : ℝ} (ht : t ≠ 0)
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) {j k : Fin q} (hjk : j ≠ k)
    {u v : EuclideanSpace ℂ (Fin q)} (hu : u ∈ floquetEigenspace q a b θ j)
    (hv : v ∈ floquetEigenspace q a b θ k) (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) :
    ‖⟪u, (ballisticRemainderMatrix q a b t θ).toEuclideanLin v⟫_ℂ‖ ≤
      4 * R / (|t| * |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|) := by
  have ha_norm : ‖a‖ ≤ R := lp.norm_le_of_forall_le hR.1.1.le fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (pos_of_isRBounded hR.1 n)]; exact (hR.1.2 n).2.1
  have hA_le : ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖ ≤ 2 * R := by
    have hop := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (momentumMatrix q a θ)) v
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
    calc ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖
        ≤ ‖u‖ * ‖(momentumMatrix q a θ).toEuclideanLin v‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (2 * ‖a‖ * 1) := mul_le_mul hu1 (hop.trans (mul_le_mul (norm_momentumMatrix_le q a θ)
          hv1 (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one
      _ ≤ 2 * R := by linarith
  calc ‖⟪u, (ballisticRemainderMatrix q a b t θ).toEuclideanLin v⟫_ℂ‖
      ≤ (2 / (|t| * |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|)) *
          ‖⟪u, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ‖ :=
        norm_inner_ballisticRemainderMatrix_of_ne_le hR.2.1 (pos_of_isRBounded hR.1) ht hθ hjk hu hv
    _ ≤ (2 / (|t| * |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|)) * (2 * R) :=
        mul_le_mul_of_nonneg_left hA_le (by positivity)
    _ = 4 * R / (|t| * |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|) := by ring

private noncomputable def floquetEigBasis (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)) :=
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
  let e : Fin q ≃ Fin (Fintype.card (Fin q)) :=
    (Fin.castOrderIso (Fintype.card_fin q).symm).toEquiv.trans Fin.revPerm
  (hT.eigenvectorBasis finrank_euclideanSpace).reindex e.symm

private lemma floquetEigBasis_mem_eigenspace (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetEigBasis q a b θ k ∈ floquetEigenspace q a b θ k := by
  rw [mem_floquetEigenspace_iff]
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
  let e : Fin q ≃ Fin (Fintype.card (Fin q)) :=
    (Fin.castOrderIso (Fintype.card_fin q).symm).toEquiv.trans Fin.revPerm
  have h := hT.apply_eigenvectorBasis finrank_euclideanSpace (e k)
  have hμ : (hT.eigenvalues finrank_euclideanSpace (e k) : ℝ) = floquetEigenvalue q a b θ k := by
    simp [e, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvalues₀]
  rw [hμ] at h
  simpa [floquetEigBasis, hT, e, OrthonormalBasis.reindex_apply] using h

private lemma opNorm_sq_le_sum_inner_sq {q : ℕ}
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q))) (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖M‖ ^ 2 ≤ ∑ j : Fin q, ∑ k : Fin q, ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ ^ 2 := by
  let S : ℝ := ∑ j : Fin q, ∑ k : Fin q, ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖M‖ ≤ Real.sqrt S := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hS_nn, ← b.sum_sq_norm_inner_right (M.toEuclideanLin x), mul_comm]
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hx : x = ∑ k : Fin q, ⟪b k, x⟫_ℂ • b k := (b.sum_repr' x).symm
    conv_lhs => rw [hx, map_sum, inner_sum]
    simp_rw [map_smul, inner_smul_right]
    have htri : ‖∑ k : Fin q, ⟪b k, x⟫_ℂ * ⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ ≤
        ∑ k : Fin q, ‖⟪b k, x⟫_ℂ‖ * ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ ‖⟪b k, x⟫_ℂ‖) (fun k ↦ ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖)).trans_eq ?_)
    rw [b.sum_sq_norm_inner_right x]
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hS_nn)

private lemma sum_sq_norm_inner_eigBasis {q : ℕ}
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q))) (M : Matrix (Fin q) (Fin q) ℂ) :
    ∑ j : Fin q, ∑ k : Fin q, ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ ^ 2 = frobeniusNormSq M := by
  let std := EuclideanSpace.basisFun (Fin q) ℂ
  have h1 (k : Fin q) : ∑ j : Fin q, ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ ^ 2 =
      ∑ r : Fin q, ‖⟪Mᴴ.toEuclideanLin (std r), b k⟫_ℂ‖ ^ 2 := by
    rw [b.sum_sq_norm_inner_right, ← std.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left,
      Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
  rw [Finset.sum_comm]; simp_rw [h1]; rw [Finset.sum_comm, frobeniusNormSq_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [b.sum_sq_norm_inner_left, ← std.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hent : ⟪std c, Mᴴ.toEuclideanLin (std r)⟫_ℂ = star (M r c) := by
    rw [← std.repr_apply_apply _ c, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single,
      Matrix.conjTranspose_apply]
  rw [hent, norm_star]

private lemma frobeniusNormSq_momentumMatrix_le_two_mul {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) (hq3 : 3 ≤ q) (θ : ℝ) :
    frobeniusNormSq (momentumMatrix q a θ) ≤ 2 * (q : ℝ) * R ^ 2 := by
  have hq : 0 < q := by omega
  have ha_le (n : ℤ) : |a n| ≤ R := by
    rw [abs_of_pos (pos_of_isRBounded hR.1 n)]; exact (hR.1.2 n).2.1
  have hmod_ne2 (u : ℕ) (hu : u < q) : (u + 2) % q ≠ u := by
    intro h; rcases lt_or_ge (u + 2) q with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hrow (i : Fin q) : ∑ j : Fin q, ‖momentumMatrix q a θ i j‖ ^ 2 ≤ 2 * R ^ 2 := by
    let j₁ : Fin q := ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩
    let j₂ : Fin q := ⟨(i.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
    have hj₁_c2 : (j₁.1 + 1) % q ≠ i.1 := by
      dsimp only [j₁]; rw [Nat.mod_add_mod]; exact hmod_ne2 i.1 i.2
    have hj₁₂ : j₁ ≠ j₂ := by
      intro h
      have h2 := congrArg (fun x : Fin q ↦ (x.1 + 1) % q) h
      dsimp only [j₁, j₂] at h2
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + (q - 1) + 1 = i.1 + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2] at h2
      exact hmod_ne2 i.1 i.2 h2
    have hj₂_c1 : (i.1 + 1) % q ≠ j₂.1 := fun h ↦ hj₁₂ (Fin.ext h)
    have hj₂_c2 : (j₂.1 + 1) % q = i.1 := by
      dsimp only [j₂]
      rw [Nat.mod_add_mod, show i.1 + (q - 1) + 1 = i.1 + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
    have hout : ∀ j ∈ (Finset.univ : Finset (Fin q)), j ∉ ({j₁, j₂} : Finset (Fin q)) →
        ‖momentumMatrix q a θ i j‖ ^ 2 = 0 := by
      intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hc1 : (i.1 + 1) % q ≠ j.1 := fun h ↦ hj.1 (Fin.ext h.symm)
      have hc2 : (j.1 + 1) % q ≠ i.1 := fun h ↦ hj.2 <| Fin.ext <| by
        calc j.1 = (j.1 + q) % q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
          _ = (j.1 + 1 + (q - 1)) % q := by congr 1; omega
          _ = ((j.1 + 1) % q + (q - 1)) % q := (Nat.mod_add_mod _ _ _).symm
          _ = (i.1 + (q - 1)) % q := by rw [h]
      simp [momentumMatrix_apply, hc1, hc2]
    have hb1 : ‖momentumMatrix q a θ i j₁‖ ^ 2 ≤ R ^ 2 := by
      rw [momentumMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj₁_c2, add_zero]
      rw [show ‖Complex.I * (a (i.1 : ℤ) : ℂ) *
          (if i.1 + 1 = q then floquetPhase θ else 1)‖ = |a (i.1 : ℤ)| by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        split_ifs <;> simp]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hR.1.1.le]; exact ha_le _)
    have hb2 : ‖momentumMatrix q a θ i j₂‖ ^ 2 ≤ R ^ 2 := by
      rw [momentumMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj₂_c1,
        ite_eq_left_iff.mpr fun h ↦ absurd hj₂_c2 h, zero_add]
      rw [show ‖-(Complex.I * (a (j₂.1 : ℤ) : ℂ)) *
          (if j₂.1 + 1 = q then floquetPhase (-θ) else 1)‖ = |a (j₂.1 : ℤ)| by
        rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        split_ifs <;> simp]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hR.1.1.le]; exact ha_le _)
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin q))) hout,
      Finset.sum_pair hj₁₂]
    linarith
  rw [frobeniusNormSq_def]
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring)

private lemma opNorm_sq_le_of_fin_two_zero_diag
    (b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ k : Fin 2, ⟪b k, M.toEuclideanLin (b k)⟫_ℂ = 0)
    (hoff : ∀ j k : Fin 2, j ≠ k → ‖⟪b j, M.toEuclideanLin (b k)⟫_ℂ‖ ≤ C) :
    ‖M‖ ^ 2 ≤ C ^ 2 := by
  have hop : ‖M‖ ≤ C := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← b.sum_sq_norm_inner_right (M.toEuclideanLin x), Fin.sum_univ_two]
    have hx : x = ⟪b 0, x⟫_ℂ • b 0 + ⟪b 1, x⟫_ℂ • b 1 := by
      simpa [Fin.sum_univ_two] using (b.sum_repr' x).symm
    have h0 : ⟪b 0, M.toEuclideanLin x⟫_ℂ = ⟪b 1, x⟫_ℂ * ⟪b 0, M.toEuclideanLin (b 1)⟫_ℂ := by
      conv_lhs => rw [hx, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
        inner_smul_right, hdiag 0, mul_zero, zero_add]
    have h1 : ⟪b 1, M.toEuclideanLin x⟫_ℂ = ⟪b 0, x⟫_ℂ * ⟪b 1, M.toEuclideanLin (b 0)⟫_ℂ := by
      conv_lhs => rw [hx, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
        inner_smul_right, hdiag 1, mul_zero, add_zero]
    have hb0 : ‖⟪b 0, M.toEuclideanLin (b 1)⟫_ℂ‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hoff 0 1 (by decide)) 2
    have hb1 : ‖⟪b 1, M.toEuclideanLin (b 0)⟫_ℂ‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hoff 1 0 (by decide)) 2
    have hxnorm : ‖x‖ ^ 2 = ‖⟪b 0, x⟫_ℂ‖ ^ 2 + ‖⟪b 1, x⟫_ℂ‖ ^ 2 := by
      simpa [Fin.sum_univ_two] using (b.sum_sq_norm_inner_right x).symm
    rw [h0, h1, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, hxnorm]
    nlinarith [sq_nonneg ‖⟪b 0, x⟫_ℂ‖, sq_nonneg ‖⟪b 1, x⟫_ℂ‖]
  exact pow_le_pow_left₀ (norm_nonneg _) hop 2

/-- Sharp good-set operator-norm bound on $\mathcal{G}_{q,\varepsilon} \setminus \{0, 1/2\}$:
$\|Y_{q,t}(\theta)\|^2 \le \frac{4 R^2 q^2}{t^2 \varepsilon^2}$ for all $q \ge 1$. -/
theorem norm_ballisticRemainderMatrix_sq_le_of_not_mem_badSet {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) {t ε θ : ℝ} (ht : t ≠ 0) (hε : 0 < ε)
    (hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1) (hθ_good : θ ∉ badSet q a b ε)
    (hsin : Real.sin (2 * Real.pi * θ) ≠ 0) :
    ‖ballisticRemainderMatrix q a b t θ‖ ^ 2 ≤ 4 * R ^ 2 * (q : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) := by
  have ha : ∀ n : ℤ, 0 < a n := pos_of_isRBounded hR.1
  have hgap : ∀ j k : Fin q, j ≠ k →
      ε < |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k| := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · by_contra hle
      exact hθ_good ((mem_badSet_iff q a b ε θ).mpr ⟨hθ_mem, j, k, hlt, not_lt.mp hle⟩)
    · by_contra hle; rw [abs_sub_comm] at hle
      exact hθ_good ((mem_badSet_iff q a b ε θ).mpr ⟨hθ_mem, k, j, hlt, not_lt.mp hle⟩)
  let Y := ballisticRemainderMatrix q a b t θ
  let b_eig := floquetEigBasis q a b θ
  have hdiag (k : Fin q) : ⟪b_eig k, Y.toEuclideanLin (b_eig k)⟫_ℂ = 0 :=
    inner_ballisticRemainderMatrix_self_eq_zero hR.2.1 ha ht hsin
      (floquetEigBasis_mem_eigenspace q a b θ k)
  rcases Nat.lt_trichotomy q 2 with hq_lt2 | rfl | hq_ge3
  · have hq1 : q = 1 := by have := hR.2.1; omega
    subst hq1
    have hsum0 : ∑ j : Fin 1, ∑ k : Fin 1, ‖⟪b_eig j, Y.toEuclideanLin (b_eig k)⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [Subsingleton.elim k j, hdiag j, norm_zero, sq, zero_mul]
    exact (opNorm_sq_le_sum_inner_sq b_eig Y).trans (by rw [hsum0]; positivity)
  · have hoff : ∀ j k : Fin 2, j ≠ k →
        ‖⟪b_eig j, Y.toEuclideanLin (b_eig k)⟫_ℂ‖ ≤ 4 * R / (|t| * ε) := fun j k hjk ↦
      (norm_inner_ballisticRemainderMatrix_of_ne_le_four_mul_R hR ht hsin hjk
        (floquetEigBasis_mem_eigenspace 2 a b θ j) (floquetEigBasis_mem_eigenspace 2 a b θ k)
        (b_eig.orthonormal.norm_eq_one j).le (b_eig.orthonormal.norm_eq_one k).le).trans
        (by gcongr; exacts [mul_nonneg (by norm_num) hR.1.1.le, (hgap j k hjk).le])
    refine (opNorm_sq_le_of_fin_two_zero_diag b_eig Y
      (div_nonneg (mul_nonneg (by norm_num) hR.1.1.le) (by positivity)) hdiag hoff).trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, sq_abs]; norm_num; ring
  · have hterm (j k : Fin q) :
        ‖⟪b_eig j, Y.toEuclideanLin (b_eig k)⟫_ℂ‖ ^ 2 ≤
          (4 / (t ^ 2 * ε ^ 2)) *
            ‖⟪b_eig j, (momentumMatrix q a θ).toEuclideanLin (b_eig k)⟫_ℂ‖ ^ 2 := by
      by_cases hjk : j = k
      · subst hjk; rw [hdiag j, norm_zero, sq, zero_mul]; positivity
      · have h1 := norm_inner_ballisticRemainderMatrix_of_ne_le hR.2.1 ha ht hsin hjk
          (floquetEigBasis_mem_eigenspace q a b θ j) (floquetEigBasis_mem_eigenspace q a b θ k)
        have h3 := h1.trans (mul_le_mul_of_nonneg_right
          (show 2 / (|t| * |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|) ≤
            2 / (|t| * ε) by gcongr; exact (hgap j k hjk).le) (norm_nonneg _))
        refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
        rw [mul_pow, div_pow, mul_pow, sq_abs]; ring
    have hsum_le : ∑ j : Fin q, ∑ k : Fin q, ‖⟪b_eig j, Y.toEuclideanLin (b_eig k)⟫_ℂ‖ ^ 2 ≤
        (4 / (t ^ 2 * ε ^ 2)) * frobeniusNormSq (momentumMatrix q a θ) := by
      refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k).trans_eq ?_
      simp_rw [← Finset.mul_sum]; rw [sum_sq_norm_inner_eigBasis]
    have h2q : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
      have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      nlinarith
    calc ‖Y‖ ^ 2
        ≤ ∑ j : Fin q, ∑ k : Fin q, ‖⟪b_eig j, Y.toEuclideanLin (b_eig k)⟫_ℂ‖ ^ 2 :=
          opNorm_sq_le_sum_inner_sq b_eig Y
      _ ≤ (4 / (t ^ 2 * ε ^ 2)) * frobeniusNormSq (momentumMatrix q a θ) := hsum_le
      _ ≤ (4 / (t ^ 2 * ε ^ 2)) * (2 * (q : ℝ) * R ^ 2) :=
          mul_le_mul_of_nonneg_left (frobeniusNormSq_momentumMatrix_le_two_mul hR hq_ge3 θ)
            (by positivity)
      _ ≤ (4 / (t ^ 2 * ε ^ 2)) * ((q : ℝ) ^ 2 * R ^ 2) := by gcongr
      _ = 4 * R ^ 2 * (q : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) := by ring

/-! ### Integral Splitting, Theorem 4.1, and Corollary 4.2
-/

private lemma ae_sin_two_pi_ne_zero_Ico :
    ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.Ico (0 : ℝ) 1 → Real.sin (2 * Real.pi * θ) ≠ 0 := by
  have hsub : {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) 1 ∧ Real.sin (2 * Real.pi * θ) = 0} ⊆
      ({(0 : ℝ), 1 / 2} : Set ℝ) := by
    rintro θ ⟨⟨h0, h1⟩, hsin⟩
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have h2θ : 2 * θ = (n : ℝ) := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
    have hn_lo : (0 : ℤ) ≤ n := by
      by_contra hlt
      have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      linarith
    have hn_hi : n ≤ 1 := by
      by_contra hgt
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (not_le.mp hgt)
      linarith
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · left; push_cast at h2θ; linarith
    · right; simp only [Set.mem_singleton_iff]; push_cast at h2θ; linarith
  have hnull : volume ({(0 : ℝ), 1 / 2} : Set ℝ) = 0 := by
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
  refine ae_iff.mpr (measure_mono_null (fun θ hθ ↦ hsub ?_) hnull)
  simpa only [Set.mem_ofPred_eq, not_imp, not_not] using hθ

/-- Master integral bound on $\int_0^1 \|Y_{q,t}(\theta)\|^2\,d\theta$ by splitting into good
and bad sets (`Section 4`, line 657). -/
theorem integral_norm_ballisticRemainderMatrix_sq_le {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) {t ε : ℝ} (ht : t ≠ 0) (hε : 0 < ε) :
    ∫ θ in (0 : ℝ)..1, ‖ballisticRemainderMatrix q a b t θ‖ ^ 2 ≤
      4 * R ^ 2 * (q : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) + 16 * R ^ 2 * badSetMeasure q a b ε := by
  let f : ℝ → ℝ := fun θ ↦ ‖ballisticRemainderMatrix q a b t θ‖ ^ 2
  have hmeas_f : Measurable f :=
    (measurable_opNorm_of_entry
      (measurable_ballisticRemainderMatrix hR.2.1 (pos_of_isRBounded hR.1) t)).pow_const 2
  have hbd_f_val (θ : ℝ) : f θ ≤ 16 * R ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_ballisticRemainderMatrix_le_four_mul_R hR t θ) 2).trans_eq (by ring)
  have hIco_lt : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_lt_top
  have hint_Ico : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound hIco_lt hmeas_f.aestronglyMeasurable (16 * R ^ 2)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd_f_val θ)
  let B : Set ℝ := badSet q a b ε
  let G : Set ℝ := Set.Ico (0 : ℝ) 1 \ B
  have hB_sub : B ⊆ Set.Ico (0 : ℝ) 1 := badSet_subset_Ico q a b ε
  have hB_meas : MeasurableSet B := measurableSet_badSet q a b ε
  have hint_G : IntegrableOn f G volume := hint_Ico.mono_set Set.sdiff_subset
  have hint_B : IntegrableOn f B volume := hint_Ico.mono_set hB_sub
  have hint_split : ∫ θ in (0 : ℝ)..1, f θ = (∫ θ in G, f θ) + ∫ θ in B, f θ := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Ico_eq_integral_Ioc (f := f) (x := (0 : ℝ)) (y := 1),
      ← Set.sdiff_union_of_subset hB_sub,
      MeasureTheory.setIntegral_union Set.disjoint_sdiff_left hB_meas hint_G hint_B]
  let C_G : ℝ := 4 * R ^ 2 * (q : ℝ) ^ 2 / (t ^ 2 * ε ^ 2)
  have hG_int : ∫ θ in G, f θ ≤ C_G := by
    have hae_G : ∀ᵐ θ ∂(volume.restrict G), f θ ≤ C_G := by
      filter_upwards [ae_restrict_mem (measurableSet_Ico.diff hB_meas),
        ae_restrict_of_ae ae_sin_two_pi_ne_zero_Ico] with θ hθG hsin
      exact norm_ballisticRemainderMatrix_sq_le_of_not_mem_badSet hR ht hε hθG.1 hθG.2 (hsin hθG.1)
    have hmono := setIntegral_mono_ae_restrict hint_G
      (integrableOn_const (hs := ((measure_mono Set.sdiff_subset).trans_lt hIco_lt).ne)) hae_G
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol_G : volume.real G ≤ 1 := by
      have h1 : volume G ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono Set.sdiff_subset
      rw [Real.volume_Ico, sub_zero] at h1
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one h1
    exact hmono.trans (mul_le_of_le_one_left (by positivity) hvol_G)
  have hB_int : ∫ θ in B, f θ ≤ 16 * R ^ 2 * badSetMeasure q a b ε := by
    have hmono := setIntegral_mono_ae_restrict hint_B
      (integrableOn_const (hs := ((measure_mono hB_sub).trans_lt hIco_lt).ne))
      (ae_of_all _ hbd_f_val)
    rwa [setIntegral_const, smul_eq_mul, Measure.real_def, ← badSetMeasure_def, mul_comm] at hmono
  linarith

/-- Theorem 4.1, Estimate I integral bound. -/
theorem integral_norm_ballisticRemainderMatrix_sq_le_estimateI {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) {t ε : ℝ} (ht : t ≠ 0) (hε : 0 < ε) :
    ∫ θ in (0 : ℝ)..1, ‖ballisticRemainderMatrix q a b t θ‖ ^ 2 ≤
      4 * R ^ 2 * (q : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
        64 * R ^ 2 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε := by
  have h1 := integral_norm_ballisticRemainderMatrix_sq_le hR ht hε
  have h2 := mul_le_mul_of_nonneg_left (badSetMeasure_le_last hR hε)
    (show 0 ≤ 16 * R ^ 2 by positivity)
  linarith

/-- Theorem 4.1, Estimate I on $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$:
for any $q$-periodic $\mathfrak{J}_q \in \mathcal{J}_q(R)$, $t \neq 0$, $\varepsilon > 0$,
and $\phi \in \ell^1(\mathbb{Z})$,
$\|(Q_q - t^{-1}\int_0^t e^{is\mathfrak{J}_q} A_q e^{-is\mathfrak{J}_q}\,ds)\phi\|_{\ell^2}^2
\le \|\phi\|_{\ell^1}^2 \left(\frac{4 R^2 q^2}{t^2 \varepsilon^2}
+ 64 R^2 e^{c_1(R) q / 2} \sqrt{\varepsilon}\right)$. -/
theorem norm_groupVelocityOp_sub_avg_sq_le_estimateI {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) {t ε : ℝ} (ht : t ≠ 0) (hε : 0 < ε)
    (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖(groupVelocityOp hR.2.1 a b (pos_of_isRBounded hR.1) -
        (t⁻¹ : ℝ) • heisenbergMomentumIntegral a b t) ϕ‖ ^ 2 ≤
      ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2 *
        (4 * R ^ 2 * (q : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
          64 * R ^ 2 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε) := by
  rw [groupVelocityOp_sub_avg_eq_floquetConjugate hR.2.1 hR.2 (pos_of_isRBounded hR.1) t]
  exact (floquetConjugate_opNorm_sq_le hR.2.1 (ballisticRemainderMatrix q a b t)
    (measurable_ballisticRemainderMatrix hR.2.1 (pos_of_isRBounded hR.1) t)
    (periodic_ballisticRemainderMatrix q a b t) (by positivity)
    (norm_ballisticRemainderMatrix_le hR.2.1 (pos_of_isRBounded hR.1) t) ϕ hϕ1).trans
    (mul_le_mul_of_nonneg_left (integral_norm_ballisticRemainderMatrix_sq_le_estimateI hR ht hε)
      (sq_nonneg _))

/-- Theorem 4.1, Estimate II integral bound. -/
theorem integral_norm_ballisticRemainderMatrix_sq_le_estimateII {q₁ q₂ : ℕ} {R γ ε t : ℝ}
    {a₁ b₁ a₂ b₂ : LInftyReal} (hR₁ : isPeriodicRBounded q₁ R a₁ b₁)
    (hR₂ : isPeriodicRBounded q₂ R a₂ b₂) (hdvd : q₁ ∣ q₂) (hne : q₁ ≠ q₂)
    (hdist : ‖JacobiOperator.jacobiOperator a₂ b₂ - JacobiOperator.jacobiOperator a₁ b₁‖ ≤ γ)
    (hγ0 : 0 ≤ γ) (hγε : γ < ε) (ht : t ≠ 0) :
    ∫ θ in (0 : ℝ)..1, ‖ballisticRemainderMatrix q₂ a₂ b₂ t θ‖ ^ 2 ≤
      4 * R ^ 2 * (q₂ : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
        16 * R ^ 2 * (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by
  have h1 := integral_norm_ballisticRemainderMatrix_sq_le hR₂ ht (lt_of_le_of_lt hγ0 hγε)
  have h2 := mul_le_mul_of_nonneg_left
    (badSetMeasure_le_improved hR₁ hR₂.2 hdvd hne hdist hγ0 hγε)
    (show 0 ≤ 16 * R ^ 2 by positivity)
  linarith

/-- Theorem 4.1, Estimate II on $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$:
when $q_1 \mid q_2$, $q_1 \neq q_2$, $\|\mathfrak{J}_{q_2} - \mathfrak{J}_{q_1}\| \le \gamma$,
$0 \le \gamma < \varepsilon$, and $t \neq 0$,
$\|(Q_{q_2} - t^{-1}\int_0^t e^{is\mathfrak{J}_{q_2}} A_{q_2}
e^{-is\mathfrak{J}_{q_2}}\,ds)\phi\|_{\ell^2}^2 \le \|\phi\|_{\ell^1}^2
\left(\frac{4 R^2 q_2^2}{t^2 \varepsilon^2}
+ 16 R^2 q_2 e^{c_1(R) q_1 / 2} \sqrt{\varepsilon}\right)$. -/
theorem norm_groupVelocityOp_sub_avg_sq_le_estimateII {q₁ q₂ : ℕ} {R γ ε t : ℝ}
    {a₁ b₁ a₂ b₂ : LInftyReal} (hR₁ : isPeriodicRBounded q₁ R a₁ b₁)
    (hR₂ : isPeriodicRBounded q₂ R a₂ b₂) (hdvd : q₁ ∣ q₂) (hne : q₁ ≠ q₂)
    (hdist : ‖JacobiOperator.jacobiOperator a₂ b₂ - JacobiOperator.jacobiOperator a₁ b₁‖ ≤ γ)
    (hγ0 : 0 ≤ γ) (hγε : γ < ε) (ht : t ≠ 0) (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖(groupVelocityOp hR₂.2.1 a₂ b₂ (pos_of_isRBounded hR₂.1) -
        (t⁻¹ : ℝ) • heisenbergMomentumIntegral a₂ b₂ t) ϕ‖ ^ 2 ≤
      ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2 *
        (4 * R ^ 2 * (q₂ : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
          16 * R ^ 2 * (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) := by
  rw [groupVelocityOp_sub_avg_eq_floquetConjugate hR₂.2.1 hR₂.2 (pos_of_isRBounded hR₂.1) t]
  exact (floquetConjugate_opNorm_sq_le hR₂.2.1 (ballisticRemainderMatrix q₂ a₂ b₂ t)
    (measurable_ballisticRemainderMatrix hR₂.2.1 (pos_of_isRBounded hR₂.1) t)
    (periodic_ballisticRemainderMatrix q₂ a₂ b₂ t) (by positivity)
    (norm_ballisticRemainderMatrix_le hR₂.2.1 (pos_of_isRBounded hR₂.1) t) ϕ hϕ1).trans
    (mul_le_mul_of_nonneg_left
      (integral_norm_ballisticRemainderMatrix_sq_le_estimateII hR₁ hR₂ hdvd hne hdist hγ0 hγε ht)
      (sq_nonneg _))

/-- Asymptotic form of Theorem 4.1 (lines 595–609, Estimate II) along exponential-class
approximants: eventually for all `n`, all `ε > γ_{n+1}`, and all `t ≠ 0`. -/
theorem eventually_norm_groupVelocityOp_sub_avg_sq_le_estimateII {η R : ℝ} {a b : LInftyReal}
    {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal} (hη : 0 < η)
    (hq : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hR : ∀ᶠ n : ℕ in atTop, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hlim : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖)
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (ha : ∀ k : ℤ, 0 < aPer (n + 1) k) {t ε : ℝ}, t ≠ 0 → gammaSeq η q n < ε →
        ∀ (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1),
          ‖(groupVelocityOp (hq (n + 1)).1.1 (aPer (n + 1)) (bPer (n + 1)) ha -
              (t⁻¹ : ℝ) • heisenbergMomentumIntegral (aPer (n + 1)) (bPer (n + 1)) t) ϕ‖ ^ 2 ≤
            ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2 *
              (4 * R ^ 2 * (q (n + 1) : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
                16 * R ^ 2 * (q (n + 1) : ℝ) *
                  Real.exp (c1Last R * (q n : ℝ) / 2) * Real.sqrt ε) := by
  have hR_succ : ∀ᶠ n : ℕ in atTop,
      isPeriodicRBounded (q (n + 1)) R (aPer (n + 1)) (bPer (n + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hR
  filter_upwards [hR, hR_succ, norm_telescopingJacobiTerm_le hη hq hlim] with
    n hnR hn1R hdist _ha t ε ht hγε ϕ hϕ1
  rw [telescopingJacobiTerm_succ, ← gammaSeq_def] at hdist
  exact norm_groupVelocityOp_sub_avg_sq_le_estimateII hnR hn1R (hq n).2.1 (hq n).2.2 hdist
    (gammaSeq_pos η q n (hq (n + 1)).1.1).le hγε ht ϕ hϕ1

/-- Corollary 4.2 (lines 676–696): for any $\phi \in \mathfrak{D}(X)$ and
$\varepsilon > \gamma$, $t > 0$,
$\|Q_{q_2}\phi - t^{-1} X_{\mathfrak{J}_{q_2}}(t)\phi\|_{\ell^2} \le t^{-1}\|X\phi\|_{\ell^2} +
\|\phi\|_{\ell^1}\left(\frac{4 R^2 q_2^2}{t^2 \varepsilon^2}
+ 16 R^2 q_2 e^{c_1(R) q_1 / 2}\sqrt{\varepsilon}\right)^{1/2}$. -/
theorem norm_groupVelocityOp_sub_heisenbergPosition_le {q₁ q₂ : ℕ} {R γ ε t : ℝ}
    {a₁ b₁ a₂ b₂ : LInftyReal} (hR₁ : isPeriodicRBounded q₁ R a₁ b₁)
    (hR₂ : isPeriodicRBounded q₂ R a₂ b₂) (hdvd : q₁ ∣ q₂) (hne : q₁ ≠ q₂)
    (hdist : ‖JacobiOperator.jacobiOperator a₂ b₂ - JacobiOperator.jacobiOperator a₁ b₁‖ ≤ γ)
    (hγ0 : 0 ≤ γ) (hγε : γ < ε) (ht : 0 < t) {ϕ : L2Z} (hϕ : inPositionDomain ϕ) :
    ‖groupVelocityOp hR₂.2.1 a₂ b₂ (pos_of_isRBounded hR₂.1) ϕ -
        (t⁻¹ : ℝ) • heisenbergPosition a₂ b₂ t ϕ hϕ‖ ≤
      t⁻¹ * ‖positionOp ϕ hϕ‖ +
        ‖toL1OfPositionDomain ϕ hϕ‖ *
          Real.sqrt (4 * R ^ 2 * (q₂ : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
            16 * R ^ 2 * (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) := by
  have hdecomp : groupVelocityOp hR₂.2.1 a₂ b₂ (pos_of_isRBounded hR₂.1) ϕ -
      (t⁻¹ : ℝ) • heisenbergPosition a₂ b₂ t ϕ hϕ =
      (groupVelocityOp hR₂.2.1 a₂ b₂ (pos_of_isRBounded hR₂.1) -
        (t⁻¹ : ℝ) • heisenbergMomentumIntegral a₂ b₂ t) ϕ -
        (t⁻¹ : ℝ) • positionOp ϕ hϕ := by
    rw [heisenbergPosition_eq_add_integral a₂ b₂ t hϕ, smul_add, sub_apply, smul_apply]; abel
  have hpos_term : ‖(t⁻¹ : ℝ) • positionOp ϕ hϕ‖ = t⁻¹ * ‖positionOp ϕ hϕ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have havg_sq := norm_groupVelocityOp_sub_avg_sq_le_estimateII hR₁ hR₂ hdvd hne hdist hγ0 hγε
    ht.ne' ϕ (memℓp_one_of_inPositionDomain hϕ)
  rw [show (⟨(ϕ : ℤ → ℂ), memℓp_one_of_inPositionDomain hϕ⟩ : L1Z) = toL1OfPositionDomain ϕ hϕ by
    ext n; simp [toL1OfPositionDomain_apply]] at havg_sq
  have havg_norm := Real.le_sqrt_of_sq_le havg_sq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at havg_norm
  rw [hdecomp]
  refine (norm_sub_le _ _).trans ?_
  rw [hpos_term, add_comm]
  gcongr

end Papers.arxiv_2509_16787
