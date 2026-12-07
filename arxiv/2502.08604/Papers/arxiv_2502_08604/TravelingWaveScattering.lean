module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.LaxPair
public import Papers.arxiv_2502_08604.SobolevBridges
public import Papers.arxiv_2502_08604.SobolevScattering
public import Papers.arxiv_2502_08604.TravelingWaves

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Transfer from Infinite Time for Traveling Rational HWM Solutions

Formalization under standard Lean axioms of Section 1.2 (`thm:scatterTrav`) and Section 5.3 of
Gaspard Ohlmann, "Scattering of Rational Solutions to the Half-Wave Maps Equation"
(`arXiv:2502.08604`):
1. Matrix-convergence backward transfer (`theorem_coeffScatterTrav`): if `L(t) → v I_N`, then
   the solution is completely traveling at velocity `v`.
2. Spectral resolvent-block limit (`resolvent_sq_tendsto_block`) and Fourier `\dot{H}^{1/2}`
   Cauchy–Schwarz pairing (`tendsto_sum_sq_inv_pauliC_of_homSobolev`).
3. Main non-scattering theorem (`theorem_scatterTrav_of_profile`, `theorem_scatterTrav`) via
   polynomial root counting on the traveling eigenspace and Blaschke witness
   (`isCompletelyTraveling_blaschke`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open MeasureTheory Filter Topology Finset FourierTransform
open scoped Matrix ComplexConjugate

section TransferFromInfty

variable {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}

private lemma mul_inv_conj {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℂ} (hP : IsUnit P) : P * (P⁻¹ * M * P) * P⁻¹ = M := by
  have hPd := (Matrix.isUnit_iff_isUnit_det P).mp hP
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hPd, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hPd, Matrix.one_mul]

private lemma inv_mul_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℂ} (hP : IsUnit P) : P⁻¹ * (P * M * P⁻¹) * P = M := by
  have hPd := (Matrix.isUnit_iff_isUnit_det P).mp hP
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hPd, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hPd, Matrix.one_mul]

private lemma isUnit_conj {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℂ} (hP : IsUnit P) (hM : IsUnit M) : IsUnit (P⁻¹ * M * P) := by
  have hPd := (Matrix.isUnit_iff_isUnit_det P).mp hP
  exact (((Matrix.isUnit_iff_isUnit_det P⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv]; exact hPd.ringInverse)).mul hM).mul hP

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (u : Finset ι) {l : Filter α} {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ u, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ u, f i t) l (𝓝 (∑ i ∈ u, a i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert y u hy ih =>
    simpa only [sum_insert hy] using
      (hf y (mem_insert_self y u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Backward transfer from `t = +∞` when the Lax matrix converges: if `L(t) → v I_N` as
`t → +∞`, then the solution is completely traveling at velocity `v` for all `t : ℝ`. -/
theorem theorem_coeffScatterTrav (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ)
    (hL : Tendsto (laxL hsol) atTop (𝓝 ((v : ℂ) • 1))) :
    IsCompletelyTraveling hsol v ∧
      ∀ t : ℝ, laxL hsol t = (v : ℂ) • 1 ∧ laxB hsol t = 0 ∧ laxS hsol t = 0 ∧
        Matrix.HasEntryDerivAt (laxX x) ((v : ℂ) • 1) t ∧ ∀ j : Fin N, s t j = s 0 j := by
  have hchi : (laxL hsol 0).charpoly = (Polynomial.X - Polynomial.C (v : ℂ)) ^ N := by
    apply Polynomial.funext; intro μ
    have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.charpoly.eval μ) := by
      simp_rw [Matrix.eval_charpoly]
      exact Continuous.matrix_det (continuous_const.sub continuous_id)
    have h1 := hcont.continuousAt.tendsto.comp hL
    have h2 : Tendsto (fun t : ℝ ↦ (laxL hsol t).charpoly.eval μ) atTop
        (𝓝 ((laxL hsol 0).charpoly.eval μ)) :=
      (tendsto_const_nhds (x := (laxL hsol 0).charpoly.eval μ)).congr
        fun t ↦ by rw [charpoly_laxL_eq hsol t]
    rw [tendsto_nhds_unique h2 h1,
      show (v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun _ ↦ (v : ℂ)) by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]
  obtain ⟨hall, hCT⟩ := lemma_LCT_forward hsol (laxL_eq_smul_one_of_charpoly hsol hchi)
  exact ⟨hCT, hall⟩

private lemma fourier_ratSolNegLp_sub (s₁ s₂ : Fin N → Fin 3 → ℂ)
    (x₁ x₂ : Fin N → ℂ) (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im) :
    (𝓕 (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂) :
        Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ WithLp.toLp 2
        ((∑ j : Fin N, cauchyFourier (x₁ j) ξ • s₁ j) -
         ∑ j : Fin N, cauchyFourier (x₂ j) ξ • s₂ j) := by
  rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg, ← sub_eq_add_neg]
  filter_upwards [Lp.coeFn_sub (𝓕 (ratSolNegLp s₁ x₁ hx₁)) (𝓕 (ratSolNegLp s₂ x₂ hx₂)),
    fourier_ratSolNegLp s₁ x₁ hx₁, fourier_ratSolNegLp s₂ x₂ hx₂] with ξ hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, ← WithLp.toLp_sub]

private lemma homSobolevNorm_ratSolPerturb_sub_sq {r : ℝ} (hr : 0 ≤ r)
    (s₁ s₂ : Fin N → Fin 3 → ℂ) (x₁ x₂ : Fin N → ℂ)
    (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im) :
    MeasureTheory.Lp.homSobolevNorm r
        (ratSolPerturbLp s₁ x₁ hx₁ - ratSolPerturbLp s₂ x₂ hx₂) ^ 2 =
      2 * MeasureTheory.Lp.homSobolevNorm r
        (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂) ^ 2 := by
  let f := ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂
  have hf := (memHomSobolev_ratSolNegLp hr s₁ x₁ hx₁).sub (memHomSobolev_ratSolNegLp hr s₂ x₂ hx₂)
  have hfc := (memHomSobolev_conjLinear conjVecCLM conjVecCLM_smul conjVecCLM_norm r f).2 hf
  have hpd : ratSolPerturbLp s₁ x₁ hx₁ - ratSolPerturbLp s₂ x₂ hx₂ = f + conjVecCLM.compLp f := by
    rw [ratSolPerturbLp_eq_add_conjVecL2, ratSolPerturbLp_eq_add_conjVecL2]
    have hsub : conjVecCLM.compLp (ratSolNegLp s₁ x₁ hx₁) -
        conjVecCLM.compLp (ratSolNegLp s₂ x₂ hx₂) = conjVecCLM.compLp f :=
      ((conjVecCLM.compLpL 2 (volume : Measure ℝ)).map_sub _ _).symm
    change _ + _ - (_ + _) = _; rw [add_sub_add_comm, hsub]
  let w : ℝ → ℝ := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
    ‖(𝓕 f : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ‖ ^ 2
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (fourier_ratSolNegLp_sub s₁ s₂ x₁ x₂ hx₁ hx₂)
  have hae : (fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
      ‖(𝓕 (f + conjVecCLM.compLp f) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ w ξ + w (-ξ) := by
    rw [FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 f) (𝓕 (conjVecCLM.compLp f)),
      fourier_ratSolNegLp_sub s₁ s₂ x₁ x₂ hx₁ hx₂,
      fourier_conjLinear_compLp conjVecCLM conjVecCLM_smul f, hneg] with ξ hadd h1 h2 h1n
    dsimp only [Function.comp_def] at h1n; rw [hadd, Pi.add_apply, h2]; dsimp only [w]
    rcases lt_or_ge ξ 0 with hlt | hge
    · have hc0 : (𝓕 f : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) (-ξ) = 0 := by
        have h0 : ¬ (-ξ < 0) := by linarith
        rw [h1n]; simp [cauchyFourier_def, h0]
      simp [hc0]
    · have hc0 : (𝓕 f : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0 := by
        have h0 : ¬ (ξ < 0) := by linarith
        rw [h1]; simp [cauchyFourier_def, h0]
      simp [hc0, conjVecCLM_norm]
  rw [hpd, MeasureTheory.Lp.homSobolevNorm_sq_eq_integral (hf.add hfc),
    MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hf, integral_congr_ae hae,
    integral_add (MeasureTheory.Lp.memHomSobolev_iff.1 hf)
      (MeasureTheory.Lp.memHomSobolev_iff.1 hf).comp_neg,
    MeasureTheory.integral_neg_eq_self w volume]
  change (∫ a : ℝ, w a) + (∫ x : ℝ, w x) = 2 * ∫ ξ : ℝ, w ξ
  ring

private lemma homSobolevNorm_ratSolNegLp_sub_shift {r : ℝ} (hr : 0 ≤ r)
    (s₁ s₂ : Fin N → Fin 3 → ℂ) (x₁ x₂ : Fin N → ℂ)
    (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im) (c : ℝ) :
    MeasureTheory.Lp.homSobolevNorm r
        (ratSolNegLp s₁ (fun j ↦ x₁ j + (c : ℂ)) (fun j ↦ by simpa using hx₁ j) -
         ratSolNegLp s₂ (fun j ↦ x₂ j + (c : ℂ)) (fun j ↦ by simpa using hx₂ j)) =
      MeasureTheory.Lp.homSobolevNorm r (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂) := by
  have hcau : ∀ (a : ℂ) (ξ : ℝ), cauchyFourier (a + (c : ℂ)) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) * cauchyFourier a ξ := fun a ξ ↦ by
    simp only [cauchyFourier_def]; split_ifs
    · have hexp : -(2 * Real.pi * Complex.I * (a + (c : ℂ)) * (ξ : ℂ)) =
          -(2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ)) +
          -(2 * Real.pi * Complex.I * a * (ξ : ℂ)) := by ring
      simp only [neg_mul] at hexp ⊢
      rw [hexp, Complex.exp_add]; ring
    · ring
  have hm1 := (memHomSobolev_ratSolNegLp hr s₁ (fun j ↦ x₁ j + (c : ℂ))
    (fun j ↦ by simpa using hx₁ j)).sub (memHomSobolev_ratSolNegLp hr s₂
      (fun j ↦ x₂ j + (c : ℂ)) (fun j ↦ by simpa using hx₂ j))
  have hm2 := (memHomSobolev_ratSolNegLp hr s₁ x₁ hx₁).sub (memHomSobolev_ratSolNegLp hr s₂ x₂ hx₂)
  have hsq : MeasureTheory.Lp.homSobolevNorm r
      (ratSolNegLp s₁ (fun j ↦ x₁ j + (c : ℂ)) (fun j ↦ by simpa using hx₁ j) -
       ratSolNegLp s₂ (fun j ↦ x₂ j + (c : ℂ)) (fun j ↦ by simpa using hx₂ j)) ^ 2 =
      MeasureTheory.Lp.homSobolevNorm r (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂) ^ 2 := by
    rw [MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hm1,
      MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hm2]
    refine integral_congr_ae ?_
    filter_upwards [fourier_ratSolNegLp_sub s₁ s₂ (fun j ↦ x₁ j + (c : ℂ))
        (fun j ↦ x₂ j + (c : ℂ)) (fun j ↦ by simpa using hx₁ j) (fun j ↦ by simpa using hx₂ j),
      fourier_ratSolNegLp_sub s₁ s₂ x₁ x₂ hx₁ hx₂] with ξ h1 h2
    rw [h1, h2]
    let u : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (ξ : ℂ))
    have hu_norm : ‖u‖ = 1 := by rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hvec : (∑ j : Fin N, cauchyFourier (x₁ j + (c : ℂ)) ξ • s₁ j) -
        ∑ j : Fin N, cauchyFourier (x₂ j + (c : ℂ)) ξ • s₂ j =
        u • ((∑ j : Fin N, cauchyFourier (x₁ j) ξ • s₁ j) -
          ∑ j : Fin N, cauchyFourier (x₂ j) ξ • s₂ j) := by
      simp_rw [hcau _ ξ, ← smul_smul, ← smul_sum, ← smul_sub]; dsimp only [u]
    rw [hvec, WithLp.toLp_smul, norm_smul, hu_norm, one_mul]
  nlinarith [MeasureTheory.Lp.homSobolevNorm_nonneg r
    (ratSolNegLp s₁ (fun j ↦ x₁ j + (c : ℂ)) (fun j ↦ by simpa using hx₁ j) -
     ratSolNegLp s₂ (fun j ↦ x₂ j + (c : ℂ)) (fun j ↦ by simpa using hx₂ j)),
    MeasureTheory.Lp.homSobolevNorm_nonneg r (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂)]

private def cauchyHalfWeight (a : ℂ) (ξ : ℝ) : ℂ :=
  (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cauchyFourier a ξ

private lemma cauchyHalfWeight_sq (ξ : ℝ) :
    (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi * |ξ| : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by positivity)]

private lemma memLp_cauchyHalfWeight {a : ℂ} (ha : 0 < a.im) :
    MemLp (cauchyHalfWeight a) 2 (volume : Measure ℝ) := by
  have hma : AEStronglyMeasurable (cauchyHalfWeight a) volume :=
    ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_abs).rpow_const
      fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable).mul
      (memLp_cauchyFourier ha).aestronglyMeasurable
  refine ((memLp_bessel_mul_cauchyFourier (1 / 2) ha).norm.const_mul
    ((2 * Real.pi) ^ (1 / 2 : ℝ))).mono' hma (.of_forall fun ξ ↦ ?_)
  have hle : |ξ| ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hpow : (2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) ≤
      (2 * Real.pi) ^ (1 / 2 : ℝ) * (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (abs_nonneg ξ),
      show (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) = ((1 + ξ ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_mul (by positivity)]; ring_nf]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity))
      (by positivity)
  rw [cauchyHalfWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

private lemma tendsto_sum_sq_inv_pauliC_of_homSobolev (s : ℝ → Fin N → Fin 3 → ℂ)
    (x' : ℝ → Fin N → ℂ) (hx' : ∀ t j, 0 < (x' t j).im)
    (c : Fin N → Fin 3 → ℂ) (y : Fin N → ℂ) (hy : ∀ j, 0 < (y j).im)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x' t) (hx' t) - ratSolNegLp c y hy)) atTop (𝓝 0))
    {w : ℂ} (hw : w.im < 0) :
    ∀ a b : Fin 2, Tendsto (fun t : ℝ ↦ (∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ • pauliC (s t j)) a b)
      atTop (𝓝 ((∑ j : Fin N, ((w - y j) ^ 2)⁻¹ • pauliC (c j)) a b)) := by
  let z₀ : ℂ := conj w
  have hz₀ : 0 < z₀.im := by simp [z₀]; linarith
  let hu := memLp_cauchyHalfWeight hz₀
  let uLp : Lp ℂ 2 (volume : Measure ℝ) := hu.toLp (cauchyHalfWeight z₀)
  have hcomp : ∀ r : Fin 3, Tendsto (fun t : ℝ ↦
      ∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ * s t j r) atTop
      (𝓝 (∑ j : Fin N, ((w - y j) ^ 2)⁻¹ * c j r)) := fun r ↦ by
    let g t := ratSolNegLp (s t) (x' t) (hx' t) - ratSolNegLp c y hy
    have hI_tendsto : Tendsto (fun t : ℝ ↦ ∫ ξ : ℝ, ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
        (star (cauchyFourier z₀ ξ) *
          (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r))
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ ↦ ‖uLp‖ * MeasureTheory.Lp.homSobolevNorm (1 / 2) (g t))
          atTop (𝓝 0) := by simpa only [mul_zero] using hsob.const_mul ‖uLp‖
      refine squeeze_zero_norm (fun t ↦ ?_) hlim
      have hg := (memHomSobolev_ratSolNegLp (r := 1 / 2) (by norm_num) (s t) (x' t) (hx' t)).sub
        (memHomSobolev_ratSolNegLp (r := 1 / 2) (by norm_num) c y hy)
      have hg' := (MeasureTheory.Lp.memHomSobolev_def (1 / 2) (g t)).1 hg
      let v_fn : ℝ → ℂ := fun ξ ↦ (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r
      have hv_ma : AEStronglyMeasurable v_fn volume :=
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_abs).rpow_const
          fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) r).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (𝓕 (g t))))
      have hv_bd : ∀ ξ : ℝ, ‖v_fn ξ‖ ≤ ‖(((2 * Real.pi * ‖ξ‖) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ‖ := fun ξ ↦ by
        rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ r) (by positivity)
      have hv : MemLp v_fn 2 (volume : Measure ℝ) := hg'.norm.mono' hv_ma (.of_forall hv_bd)
      have hv_norm : ‖hv.toLp v_fn‖ ≤ MeasureTheory.Lp.homSobolevNorm (1 / 2) (g t) := by
        rw [Lp.norm_toLp, MeasureTheory.Lp.homSobolevNorm_def]
        exact ENNReal.toReal_mono hg'.eLpNorm_ne_top (eLpNorm_mono hv_ma hv_bd)
      have h_eq : inner ℂ uLp (hv.toLp v_fn) = ∫ ξ : ℝ, ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
          (star (cauchyFourier z₀ ξ) *
            (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply, cauchyHalfWeight, map_mul, Complex.conj_ofReal,
          ← Complex.star_def]
        dsimp only [v_fn]
        calc (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r *
              ((((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * star (cauchyFourier z₀ ξ))
            = ((((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                (star (cauchyFourier z₀ ξ) *
                  (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r) := by ring
          _ = ((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier z₀ ξ) *
                (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r) := by
              rw [cauchyHalfWeight_sq]
      rw [← h_eq]
      exact (norm_inner_le_norm uLp _).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg uLp))
    have h_int : ∀ {a : ℂ}, 0 < a.im → Integrable (fun ξ : ℝ ↦
        ((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier z₀ ξ) * cauchyFourier a ξ)) :=
      fun {a} ha ↦ ((memLp_cauchyHalfWeight hz₀).star.integrable_mul
        (memLp_cauchyHalfWeight ha)).congr (.of_forall fun ξ ↦ by
          simp only [Pi.mul_apply, Pi.star_apply, cauchyHalfWeight, star_mul',
            Complex.star_def, Complex.conj_ofReal]
          calc (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                star (cauchyFourier z₀ ξ) *
                ((((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cauchyFourier a ξ)
              = ((((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                  (((2 * Real.pi * |ξ|) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                  (star (cauchyFourier z₀ ξ) * cauchyFourier a ξ) := by ring
            _ = ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
                  (star (cauchyFourier z₀ ξ) * cauchyFourier a ξ) := by
                rw [cauchyHalfWeight_sq])
    have hI_eval : ∀ t : ℝ, ∫ ξ : ℝ, ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
        (star (cauchyFourier z₀ ξ) *
          (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r) =
        (-2 * Real.pi : ℂ) * (∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ * s t j r -
          ∑ j : Fin N, ((w - y j) ^ 2)⁻¹ * c j r) := fun t ↦ by
      have hpt : (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier z₀ ξ) *
          (𝓕 (g t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ r)) =ᵐ[volume]
          fun ξ : ℝ ↦ (∑ j : Fin N, ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
            (star (cauchyFourier z₀ ξ) * cauchyFourier (x' t j) ξ) * s t j r) -
          (∑ j : Fin N, ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
            (star (cauchyFourier z₀ ξ) * cauchyFourier (y j) ξ) * c j r) := by
        filter_upwards [fourier_ratSolNegLp_sub (s t) c (x' t) y (hx' t) hy] with ξ hξ
        rw [hξ]; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_sub, mul_sum, mul_sum, mul_sub, mul_sum, mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [integral_congr_ae hpt,
        integral_sub (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (h_int (hx' t j)).mul_const _)
          (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (h_int (hy j)).mul_const _),
        MeasureTheory.integral_finsetSum _ fun j _ ↦ (h_int (hx' t j)).mul_const _,
        MeasureTheory.integral_finsetSum _ fun j _ ↦ (h_int (hy j)).mul_const _]
      simp_rw [integral_mul_const, integral_two_mul_pi_abs_mul_conj_cauchyFourier (hx' t _) hz₀,
        integral_two_mul_pi_abs_mul_conj_cauchyFourier (hy _) hz₀, z₀, Complex.conj_conj,
        show ∀ a : ℂ, (a - w) ^ 2 = (w - a) ^ 2 from fun a ↦ by ring, div_eq_mul_inv,
        mul_assoc, ← mul_sum, ← mul_sub]
    have hpi : (-2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_pos.ne']
    have hdiff : Tendsto (fun t : ℝ ↦ ∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ * s t j r -
        ∑ j : Fin N, ((w - y j) ^ 2)⁻¹ * c j r) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((hI_tendsto.congr hI_eval).const_mul (-2 * (Real.pi : ℂ))⁻¹).congr fun t ↦ by
          rw [inv_mul_cancel_left₀ hpi]
    have hadd := hdiff.add (tendsto_const_nhds (x := ∑ j : Fin N, ((w - y j) ^ 2)⁻¹ * c j r))
    rw [zero_add] at hadd
    exact hadd.congr fun _ ↦ sub_add_cancel _ _
  intro a b
  have hmat : ∀ (s' : Fin N → Fin 3 → ℂ) (p : Fin N → ℂ),
      (∑ j : Fin N, ((w - p j) ^ 2)⁻¹ • pauliC (s' j)) a b =
        pauliC (∑ j : Fin N, ((w - p j) ^ 2)⁻¹ • s' j) a b := fun s' p ↦ by
    rw [map_sum]; simp_rw [map_smul]
  simp_rw [hmat]
  have hsum : ∀ (r : Fin 3), Tendsto (fun t : ℝ ↦ (∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ • s t j) r)
      atTop (𝓝 ((∑ j : Fin N, ((w - y j) ^ 2)⁻¹ • c j) r)) := fun r ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcomp r
  fin_cases a <;> fin_cases b <;> simp only [pauliC_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.isValue]
  · exact hsum 2
  · exact (hsum 0).sub ((tendsto_const_nhds (x := Complex.I)).mul (hsum 1))
  · exact (hsum 0).add ((tendsto_const_nhds (x := Complex.I)).mul (hsum 1))
  · exact (hsum 2).neg

private lemma hasDerivAt_smul_one_sub_inv (M : Matrix (Fin N) (Fin N) ℂ) {w : ℂ}
    (hw : IsUnit (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M)) (r c : Fin N) :
    HasDerivAt (fun z : ℂ ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ r c)
      (-(((w • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ *
        (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹) r c)) w := by
  have hA : Continuous (fun z : ℂ ↦ z • (1 : Matrix (Fin N) (Fin N) ℂ) - M) :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hdet_cont : Continuous (fun z : ℂ ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det) :=
    Continuous.matrix_det hA
  have hdet_w : (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hw).ne_zero
  have hcont_inv : ∀ a b : Fin N,
      ContinuousAt (fun z : ℂ ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ a b) w := fun a b ↦ by
    have heq : (fun z : ℂ ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ a b) =
        fun z ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det⁻¹ *
          (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M).adjugate a b := funext fun z ↦ by
      rw [Matrix.inv_def]; simp [Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact (hdet_cont.continuousAt.inv₀ hdet_w).mul
      ((Continuous.matrix_elem (Continuous.matrix_adjugate hA) a b).continuousAt)
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ z in 𝓝[≠] w,
      slope (fun z : ℂ ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ r c) w z =
        -(((z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ * (w • 1 - M)⁻¹) r c) := by
    have hne0 : ∀ᶠ z in 𝓝 w, (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det ≠ 0 :=
      hdet_cont.continuousAt.eventually_ne hdet_w
    filter_upwards [nhdsWithin_le_nhds hne0, self_mem_nhdsWithin] with z hz hzw
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzw)
    have hdz := (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hz))
    have hdw := (Matrix.isUnit_iff_isUnit_det _).mp hw
    have hdiff : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ - (w • 1 - M)⁻¹ =
        -(z - w) • ((z • 1 - M)⁻¹ * (w • 1 - M)⁻¹) := by
      calc (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ - (w • 1 - M)⁻¹
          = (z • 1 - M)⁻¹ * 1 - 1 * (w • 1 - M)⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
        _ = (z • 1 - M)⁻¹ * ((w • 1 - M) * (w • 1 - M)⁻¹) -
              ((z • 1 - M)⁻¹ * (z • 1 - M)) * (w • 1 - M)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdw, Matrix.nonsing_inv_mul _ hdz]
        _ = (z • 1 - M)⁻¹ * ((w • 1 - M) - (z • 1 - M)) * (w • 1 - M)⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(z - w) • ((z • 1 - M)⁻¹ * (w • 1 - M)⁻¹) := by
            rw [show (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M) - (z • 1 - M) = -(z - w) • 1 by
                ext a b; by_cases hab : a = b <;> simp [hab],
              Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [slope_def_field, show (z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ r c - (w • 1 - M)⁻¹ r c =
        ((z • 1 - M)⁻¹ - (w • 1 - M)⁻¹) r c from rfl, hdiff, Matrix.smul_apply, smul_eq_mul,
      neg_mul, neg_div, mul_div_cancel_left₀ _ hzw']
  have hprod : Tendsto (fun z : ℂ ↦
      -(((z • (1 : Matrix (Fin N) (Fin N) ℂ) - M)⁻¹ * (w • 1 - M)⁻¹) r c))
      (𝓝[≠] w) (𝓝 (-(((w • 1 - M)⁻¹ * (w • 1 - M)⁻¹) r c))) := by
    simp_rw [Matrix.mul_apply]
    exact (tendsto_finset_sum' Finset.univ fun k _ ↦
      (tendsto_nhdsWithin_of_tendsto_nhds (hcont_inv r k).tendsto).mul_const _).neg
  exact hprod.congr' (hev.mono fun _ h ↦ h.symm)

section ResolventBlockLimit

open scoped Matrix.Norms.Operator

private lemma norm_matrix_le_sum_norm_entries {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ‖A‖ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ := by
  have h : Finset.univ.sup (fun i ↦ ∑ j, ‖A i j‖₊) ≤ ∑ i : m, ∑ j : n, ‖A i j‖₊ :=
    Finset.sup_le fun i _ ↦
      Finset.single_le_sum (f := fun i' ↦ ∑ j, ‖A i' j‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  rw [Matrix.linfty_opNorm_def]
  simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr h

private lemma norm_entry_le_matrix_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A i j‖₊ ≤ Finset.univ.sup fun i' ↦ ∑ j', ‖A i' j'‖₊ :=
    (Finset.single_le_sum (f := fun j' ↦ ‖A i j'‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i' ↦ ∑ j', ‖A i' j'‖₊) (Finset.mem_univ i))
  rw [Matrix.linfty_opNorm_def]; exact_mod_cast h

private lemma resolvent_sq_tendsto_block {N : ℕ} (lam : Fin N → ℝ) (v : ℝ)
    (K : Matrix (Fin N) (Fin N) ℂ) (w : ℂ)
    (hw : 1 + ∑ i : Fin N, ∑ j : Fin N, ‖K i j‖ < ‖w‖) :
    let V := { j : Fin N // lam j = v }
    let K_V : Matrix V V ℂ := Matrix.of fun a b ↦ K a.1 b.1
    IsUnit (w • (1 : Matrix V V ℂ) - K_V) ∧
    ∀ i j : Fin N, Tendsto (fun t : ℝ ↦
      (w • (1 : Matrix (Fin N) (Fin N) ℂ) - K -
        (t : ℂ) • Matrix.diagonal (fun k ↦ ((lam k - v : ℝ) : ℂ)))⁻¹ i j)
      atTop (𝓝 (if h : lam i = v ∧ lam j = v then
        (w • (1 : Matrix V V ℂ) - K_V)⁻¹ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)) := by
  classical
  intro V K_V
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hw)
  have hw1_unit : IsUnit (w • (1 : Matrix V V ℂ)) := isUnit_iff_exists.mpr
    ⟨w⁻¹ • (1 : Matrix V V ℂ), by rw [smul_mul_smul_comm, mul_inv_cancel₀ hw0, mul_one, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hw0, mul_one, one_smul]⟩
  have hw1_inv : (w • (1 : Matrix V V ℂ))⁻¹ = Matrix.diagonal (fun _ : V ↦ w⁻¹) :=
    Matrix.inv_eq_right_inv (by ext a b; by_cases hab : a = b <;> simp [hab, hw0, Matrix.one_apply])
  have hnorm_inv : ‖(w • (1 : Matrix V V ℂ))⁻¹‖ ≤ ‖w‖⁻¹ := by
    rw [hw1_inv, Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro _; simp
  have hnorm_K : ‖-K_V‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖K i j‖ := by
    rw [norm_neg]
    refine (norm_matrix_le_sum_norm_entries K_V).trans ?_
    have hsub : ∀ (f : Fin N → ℝ), (∀ i, 0 ≤ f i) → ∑ a : V, f a.1 ≤ ∑ i : Fin N, f i :=
      fun f hf ↦ by
        have h := Fintype.sum_subtype_add_sum_subtype (fun k : Fin N ↦ lam k = v) f
        have h2 : 0 ≤ ∑ k : {k : Fin N // ¬ lam k = v}, f k.1 :=
          Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hf k.1
        linarith
    exact (hsub (fun i ↦ ∑ b : V, ‖K i b.1‖) fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _).trans (Finset.sum_le_sum fun i _ ↦ hsub (fun j ↦ ‖K i j‖)
        fun _ ↦ norm_nonneg _)
  have hlt1 : ‖(w • (1 : Matrix V V ℂ))⁻¹‖ * ‖-K_V‖ < 1 :=
    (mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (hnorm_K.trans_lt (by linarith))
        (inv_pos.mpr (norm_pos_iff.mpr hw0))).trans_eq (inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne'))
  obtain ⟨hV_unit, -⟩ := Matrix.isUnit_add_and_linfty_opNorm_inv_le hw1_unit hlt1
  have hV_unit' : IsUnit (w • (1 : Matrix V V ℂ) - K_V) := by simpa [sub_eq_add_neg] using hV_unit
  refine ⟨hV_unit', ?_⟩
  let R_V : Matrix V V ℂ := (w • (1 : Matrix V V ℂ) - K_V)⁻¹
  have hVRV : (w • (1 : Matrix V V ℂ) - K_V) * R_V = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit')
  let B_inf : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    if lam j = v then (if i = j then w else 0) - K i j
    else if i = j then -((lam j - v : ℝ) : ℂ) else 0
  let B_inv : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    if hj : lam j = v then
      if hi : lam i = v then R_V ⟨i, hi⟩ ⟨j, hj⟩
      else -((lam i - v : ℝ) : ℂ)⁻¹ * ∑ k : V, K i k.1 * R_V k ⟨j, hj⟩
    else if i = j then -((lam j - v : ℝ) : ℂ)⁻¹ else 0
  have hB_mul : B_inf * B_inv = 1 := by
    ext i j; rw [Matrix.mul_apply]
    by_cases hj : lam j = v
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin N ↦ lam k = v)
        (fun k ↦ B_inf i k * B_inv k j)]
      by_cases hi : lam i = v
      · have h1 : ∑ k : V, B_inf i k.1 * B_inv k.1 j =
            ∑ k : V, (w • (1 : Matrix V V ℂ) - K_V) ⟨i, hi⟩ k * R_V k ⟨j, hj⟩ :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [B_inf, B_inv, K_V]
            simp [k.2, hj, Matrix.one_apply, Subtype.ext_iff]
        have h2 : ∑ k : {k : Fin N // ¬ lam k = v}, B_inf i k.1 * B_inv k.1 j = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hik : i ≠ k.1 := fun h ↦ k.2 (h ▸ hi)
            dsimp only [B_inf]; simp [k.2, hik]
        rw [h1, h2, add_zero, ← Matrix.mul_apply, hVRV]
        simp [Matrix.one_apply, Subtype.ext_iff]
      · have hiv : ((lam i - v : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hi)
        have h1 : ∑ k : V, B_inf i k.1 * B_inv k.1 j = -∑ k : V, K i k.1 * R_V k ⟨j, hj⟩ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hik : i ≠ k.1 := fun h ↦ hi (h ▸ k.2)
          dsimp only [B_inf, B_inv]; simp [k.2, hj, hik]
        have h2 : ∑ k : {k : Fin N // ¬ lam k = v}, B_inf i k.1 * B_inv k.1 j =
            ∑ k : V, K i k.1 * R_V k ⟨j, hj⟩ := by
          rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hki ↦ by
            have hik : i ≠ k.1 := fun h ↦ hki (Subtype.ext h.symm)
            dsimp only [B_inf]; simp [k.2, hik]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
          dsimp only [B_inf, B_inv]
          simp only [Matrix.of_apply, hi, hj, ↓reduceIte, dite_true, dite_false]
          rw [← mul_assoc, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hiv, one_mul]
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [h1, h2, neg_add_cancel, Matrix.one_apply_ne hij]
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by dsimp only [B_inv]; simp [hj, hkj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hij : i = j
      · subst hij
        have hiv : ((lam i - v : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hj)
        dsimp only [B_inf, B_inv]
        simp only [Matrix.of_apply, hj, ↓reduceIte, dite_false, Matrix.one_apply]
        rw [mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ hiv]
      · dsimp only [B_inf, B_inv]; simp [hj, hij]
  have hB_unit : IsUnit B_inf := isUnit_iff_exists.mpr ⟨B_inv, hB_mul, mul_eq_one_comm.mp hB_mul⟩
  have hB_inv : B_inf⁻¹ = B_inv := Matrix.inv_eq_right_inv hB_mul
  let S : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦
    Matrix.diagonal (fun j ↦ if lam j = v then (1 : ℂ) else (t : ℂ)⁻¹)
  let E : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Matrix.of fun i j ↦
    if lam j = v then 0 else ((if i = j then w else 0) - K i j) * (t : ℂ)⁻¹
  let A : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦
    w • (1 : Matrix (Fin N) (Fin N) ℂ) - K -
      (t : ℂ) • Matrix.diagonal (fun k ↦ ((lam k - v : ℝ) : ℂ))
  have hAS : ∀ t : ℝ, t ≠ 0 → A t * S t = B_inf + E t := fun t ht ↦ by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    ext i j; simp only [A, S, B_inf, E, Matrix.mul_diagonal, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hlv : lam j = v <;> by_cases hij : i = j <;> simp [hlv, hij]
    field_simp [htc]; ring
  let C_E : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(if i = j then w else 0) - K i j‖
  have hE_bd : ∀ t : ℝ, 0 < t → ‖E t‖ ≤ C_E * t⁻¹ := fun t ht ↦ by
    refine (norm_matrix_le_sum_norm_entries (E t)).trans ?_
    dsimp only [C_E]; simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hlv : lam j = v
    · simp [E, hlv, mul_nonneg (norm_nonneg _) (inv_nonneg.mpr ht.le)]
    · simp [E, hlv, Real.norm_of_nonneg ht.le]
  have hE_tendsto : Tendsto (fun t : ℝ ↦ ‖E t‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono hE_bd)
      (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C_E)
  have hinv_tendsto : Tendsto (fun t : ℝ ↦ ‖(B_inf + E t)⁻¹ - B_inv‖) atTop (𝓝 0) := by
    have hhalf : ∀ᶠ t : ℝ in atTop, ‖B_inf⁻¹‖ * ‖E t‖ < 1 / 2 :=
      ((tendsto_const_nhds (x := ‖B_inf⁻¹‖)).mul hE_tendsto).eventually
        (Iio_mem_nhds (by norm_num : ‖B_inf⁻¹‖ * 0 < 1 / 2))
    have hbd : ∀ᶠ t : ℝ in atTop, ‖(B_inf + E t)⁻¹ - B_inv‖ ≤ 2 * ‖B_inf⁻¹‖ ^ 2 * ‖E t‖ := by
      filter_upwards [hhalf] with t ht
      have hlt : ‖B_inf⁻¹‖ * ‖E t‖ < 1 := lt_trans ht (by norm_num)
      obtain ⟨hBE_unit, hBE_le⟩ := Matrix.isUnit_add_and_linfty_opNorm_inv_le hB_unit hlt
      have hBE_le2 : ‖(B_inf + E t)⁻¹‖ ≤ 2 * ‖B_inf⁻¹‖ := hBE_le.trans <| by
        rw [div_le_iff₀ (sub_pos.mpr hlt)]; nlinarith [norm_nonneg B_inf⁻¹]
      have hid : (B_inf + E t)⁻¹ - B_inv = -((B_inf + E t)⁻¹ * E t * B_inf⁻¹) := by
        rw [← hB_inv]
        have hdBE := (Matrix.isUnit_iff_isUnit_det _).mp hBE_unit
        have hdB := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
        calc (B_inf + E t)⁻¹ - B_inf⁻¹
            = (B_inf + E t)⁻¹ * 1 - 1 * B_inf⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
          _ = (B_inf + E t)⁻¹ * (B_inf * B_inf⁻¹) -
                ((B_inf + E t)⁻¹ * (B_inf + E t)) * B_inf⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hdB, Matrix.nonsing_inv_mul _ hdBE]
          _ = (B_inf + E t)⁻¹ * (B_inf - (B_inf + E t)) * B_inf⁻¹ := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = -((B_inf + E t)⁻¹ * E t * B_inf⁻¹) := by
              rw [sub_add_cancel_left, Matrix.mul_neg, Matrix.neg_mul]
      rw [hid, norm_neg]
      calc ‖(B_inf + E t)⁻¹ * E t * B_inf⁻¹‖
          ≤ ‖(B_inf + E t)⁻¹‖ * ‖E t‖ * ‖B_inf⁻¹‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (2 * ‖B_inf⁻¹‖) * ‖E t‖ * ‖B_inf⁻¹‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBE_le2 (norm_nonneg _))
              (norm_nonneg _)
        _ = 2 * ‖B_inf⁻¹‖ ^ 2 * ‖E t‖ := by ring
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [mul_zero] using hE_tendsto.const_mul (2 * ‖B_inf⁻¹‖ ^ 2))
  intro i j
  have hB_entry : Tendsto (fun t : ℝ ↦ (B_inf + E t)⁻¹ i j) atTop (𝓝 (B_inv i j)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_entry_le_matrix_norm ((B_inf + E t)⁻¹ - B_inv) i j) hinv_tendsto
  have hA_inv : ∀ᶠ t : ℝ in atTop, (A t)⁻¹ = S t * (B_inf + E t)⁻¹ := by
    have hlt1' : ∀ᶠ t : ℝ in atTop, ‖B_inf⁻¹‖ * ‖E t‖ < 1 :=
      ((tendsto_const_nhds (x := ‖B_inf⁻¹‖)).mul hE_tendsto).eventually
        (Iio_mem_nhds (by norm_num : ‖B_inf⁻¹‖ * 0 < 1))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlt1'] with t ht0 hlt
    have hBE_unit := (Matrix.isUnit_add_and_linfty_opNorm_inv_le hB_unit hlt).1
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_assoc, hAS t ht0.ne',
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBE_unit)]
  have hS_lim : Tendsto (fun t : ℝ ↦ (S t * (B_inf + E t)⁻¹) i j) atTop
      (𝓝 (if h : lam i = v ∧ lam j = v then R_V ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)) := by
    have hrow : ∀ t : ℝ, (S t * (B_inf + E t)⁻¹) i j =
        (if lam i = v then (1 : ℂ) else (t : ℂ)⁻¹) * (B_inf + E t)⁻¹ i j := fun t ↦ by
      simp [S, Matrix.diagonal_mul]
    simp_rw [hrow]
    by_cases hi : lam i = v
    · have hlim : B_inv i j =
          if h : lam i = v ∧ lam j = v then R_V ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
        by_cases hj : lam j = v
        · simp [B_inv, hi, hj]
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [B_inv, hi, hj, hij]
      simpa [hi, hlim] using hB_entry
    · simpa [hi] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).mul hB_entry
  exact hS_lim.congr' (hA_inv.mono fun t ht ↦ congr_fun (congr_fun ht.symm i) j)

end ResolventBlockLimit

/-- Backward transfer from `t = +∞` when a rational solution converges in `\dot{H}^{1/2}` to a
profile `c`, `y` traveling at speed `v`: the solution is completely traveling at velocity `v` for
all `t : ℝ`. -/
theorem theorem_scatterTrav_of_profile (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ)
    (c : Fin N → Fin 3 → ℂ) (y : Fin N → ℂ)
    (hy_im : ∀ j, 0 < (y j).im) (hy_inj : Function.Injective y) (hc_ne : ∀ j, c j ≠ 0)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) -
       ratSolPerturbLp c (fun j ↦ y j + ((v * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    (∀ t : ℝ, laxL hsol t = (v : ℂ) • 1 ∧ laxB hsol t = 0 ∧ laxS hsol t = 0 ∧
      Matrix.HasEntryDerivAt (laxX x) ((v : ℂ) • 1) t ∧ ∀ j : Fin N, s t j = s 0 j) ∧
      IsCompletelyTraveling hsol v := by
  classical
  let x' : ℝ → Fin N → ℂ := fun t j ↦ x t j - ((v * t : ℝ) : ℂ)
  have hx' : ∀ t j, 0 < (x' t j).im := fun t j ↦ by
    simpa [x'] using (hsol.constraints t trivial).2.1 j
  have hsob_neg : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x' t) (hx' t) - ratSolNegLp c y hy_im)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦
        (MeasureTheory.Lp.homSobolevNorm (1 / 2)
          (ratSolNegLp (s t) (x' t) (hx' t) - ratSolNegLp c y hy_im)) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (MeasureTheory.Lp.homSobolevNorm (1 / 2)
          (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t trivial).2.1 j) -
           ratSolPerturbLp c (fun j ↦ y j + ((v * t : ℝ) : ℂ))
             (fun j ↦ by simpa using hy_im j))) ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_pow two_ne_zero] using (hsob.pow 2).const_mul (2 : ℝ)⁻¹
      refine h0.congr fun t ↦ ?_
      rw [homSobolevNorm_ratSolPerturb_sub_sq (by norm_num)]
      have hsh := homSobolevNorm_ratSolNegLp_sub_shift (r := 1 / 2) (by norm_num)
        (s t) c (x' t) y (hx' t) hy_im (v * t)
      have hxeq : (fun j : Fin N ↦ x' t j + ((v * t : ℝ) : ℂ)) = x t := funext fun j ↦ by
        simp [x']
      simp only [hxeq] at hsh
      rw [hsh]; ring
    simpa only [Real.sqrt_zero] using
      hsq.sqrt.congr fun t ↦ Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _)
  obtain ⟨lam, P, hP, hL₀⟩ := exists_real_diag_laxL hsol 0
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let K : Matrix (Fin N) (Fin N) ℂ := P⁻¹ * laxX x 0 * P
  let Et : Matrix (Fin 2) (Fin N) ℂ := halfSpinMatE hsol 0 * P
  let Xit : Matrix (Fin N) (Fin 2) ℂ := P⁻¹ * halfSpinMatXi hsol 0
  let R_bd : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin N, ‖K i j‖
  let V := { j : Fin N // lam j = v }
  let K_V : Matrix V V ℂ := Matrix.of fun a b ↦ K a.1 b.1
  let J : Matrix (Fin N) V ℂ := Matrix.of fun i k ↦ if i = k.1 then 1 else 0
  let E_V : Matrix (Fin 2) V ℂ := Et * J
  let Xi_V : Matrix V (Fin 2) ℂ := Jᵀ * Xit
  have hJJ : Jᵀ * J = (1 : Matrix V V ℂ) := by
    ext a b; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a.1 (fun i _ hia ↦ by simp [J, hia])
      (fun h ↦ (h (Finset.mem_univ a.1)).elim)]
    simp only [Matrix.transpose_apply, J, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_ite,
      mul_one, mul_zero]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (a : Fin N) ≠ (b : Fin N) := Subtype.coe_injective.ne hab
      simp [hab, hne]
  have h_ident : ∀ w : ℂ, w.im < 0 → R_bd < ‖w‖ →
      IsUnit (w • (1 : Matrix V V ℂ) - K_V) ∧ ∀ a b : Fin 2,
        (E_V * ((w • (1 : Matrix V V ℂ) - K_V)⁻¹ * (w • (1 : Matrix V V ℂ) - K_V)⁻¹) *
          Xi_V) a b = (∑ j : Fin N, ((w - y j) ^ 2)⁻¹ • pauliC (c j)) a b := by
    intro w hw_im hw_norm
    obtain ⟨hV_unit, hA_lim⟩ := resolvent_sq_tendsto_block lam v K w hw_norm
    refine ⟨hV_unit, fun a b ↦ ?_⟩
    have hRHS_lim := tendsto_sum_sq_inv_pauliC_of_homSobolev s x' hx' c y hy_im hsob_neg hw_im a b
    let M : ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun t ↦ laxX x 0 + (t : ℂ) • (laxL hsol 0 - (v : ℂ) • 1)
    have hM_unit : ∀ t : ℝ, ∀ ζ : ℂ, ζ.im < 0 →
        IsUnit (ζ • (1 : Matrix (Fin N) (Fin N) ℂ) - M t) := fun t ζ hζ ↦ by
      have hconj : ζ • (1 : Matrix (Fin N) (Fin N) ℂ) - M t =
          (laxU hsol t)⁻¹ * ((ζ + ((v * t : ℝ) : ℂ)) • 1 - laxX x t) * laxU hsol t := by
        rw [laxX_eq_conj hsol t, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
        have hUt := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_laxU hsol t)
        rw [Matrix.nonsing_inv_mul _ hUt, inv_mul_conj_mul (isUnit_laxU hsol t)]
        ext i j; by_cases hij : i = j <;> simp [M, hij]; ring
      have hdiag :
          IsUnit ((ζ + ((v * t : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) - laxX x t) := by
        rw [show (ζ + ((v * t : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) - laxX x t =
            Matrix.diagonal (fun j ↦ ζ - x' t j) by
          ext i j; by_cases hij : i = j <;> simp [laxX_def, x', hij]; ring]
        exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦
          Ne.isUnit (sub_ne_zero.mpr fun h ↦ by
            have := congr_arg Complex.im h; linarith [hx' t j]))
      exact hconj ▸ isUnit_conj (isUnit_laxU hsol t) hdiag
    have hderiv_id : ∀ t : ℝ,
        (∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ • pauliC (s t j)) a b =
          (halfSpinMatE hsol 0 * ((w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹ *
            (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹) * halfSpinMatXi hsol 0) a b :=
      fun t ↦ by
      let f₁ : ℂ → ℂ := fun ζ ↦ (∑ j : Fin N, (ζ - x' t j)⁻¹ • pauliC (s t j)) a b
      let f₂ : ℂ → ℂ := fun ζ ↦
        (halfSpinMatE hsol 0 * (ζ • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹ *
          halfSpinMatXi hsol 0) a b
      have heq_neg : ∀ ζ : ℂ, ζ.im < 0 → f₁ ζ = f₂ ζ := fun ζ hζ ↦ by
        have hne : ∀ j : Fin N, ζ + ((v * t : ℝ) : ℂ) ≠ x t j := fun j h ↦ by
          have := congr_arg Complex.im h; simp at this
          linarith [(hsol.constraints t trivial).2.1 j]
        have hr := congr_fun (congr_fun (ratSolMatrixNeg_eq_halfSpin_inv hsol t hne) a) b
        simpa only [f₁, f₂, ratSolMatrixNeg_def, x', show ∀ j, ζ + ((v * t : ℝ) : ℂ) - x t j =
            ζ - (x t j - ((v * t : ℝ) : ℂ)) from fun _ ↦ by ring,
          show (ζ + ((v * t : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) -
            (laxX x 0 + (t : ℂ) • laxL hsol 0) = ζ • 1 - M t by
            dsimp only [M]; ext i j; by_cases hij : i = j <;> simp [hij]; ring] using hr
      have hd1 : HasDerivAt f₁
          (-((∑ j : Fin N, ((w - x' t j) ^ 2)⁻¹ • pauliC (s t j)) a b)) w := by
        have hsum : f₁ = fun ζ ↦ ∑ j : Fin N, (ζ - x' t j)⁻¹ * pauliC (s t j) a b :=
          funext fun ζ ↦ by simp [f₁, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hd_term : ∀ j : Fin N,
            HasDerivAt (fun ζ ↦ (ζ - x' t j)⁻¹ * pauliC (s t j) a b)
              (-(((w - x' t j) ^ 2)⁻¹ * pauliC (s t j) a b)) w := fun j ↦ by
          have hne : w - x' t j ≠ 0 := sub_ne_zero.mpr fun h ↦ by
            have := congr_arg Complex.im h; linarith [hx' t j]
          simpa [neg_div, div_eq_mul_inv, neg_mul] using
            (((hasDerivAt_id w).sub_const (x' t j)).inv hne).mul_const (pauliC (s t j) a b)
        rw [hsum]
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hd_term j).congr_deriv ?_
        simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_neg_distrib]
      have hd2 : HasDerivAt f₂
          (-((halfSpinMatE hsol 0 * ((w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹ *
            (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹) * halfSpinMatXi hsol 0) a b)) w := by
        have hsum : f₂ = fun ζ ↦ ∑ r : Fin N, ∑ c' : Fin N,
            halfSpinMatE hsol 0 a r * (ζ • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹ r c' *
              halfSpinMatXi hsol 0 c' b := funext fun ζ ↦ by
          simp only [f₂, Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum]
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun c' _ ↦
            ((hasDerivAt_smul_one_sub_inv (M t) (hM_unit t w hw_im) r c').const_mul _).mul_const
              _).congr_deriv ?_
        simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
        apply congr_arg Neg.neg
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hev_eq : f₂ =ᶠ[𝓝 w] f₁ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨{ζ : ℂ | ζ.im < 0},
          (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw_im,
          fun ζ hζ ↦ (heq_neg ζ hζ).symm⟩
      exact neg_inj.mp ((hd1.congr_of_eventuallyEq hev_eq).unique hd2)
    let A : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦
      w • (1 : Matrix (Fin N) (Fin N) ℂ) - K -
        (t : ℂ) • Matrix.diagonal (fun k ↦ ((lam k - v : ℝ) : ℂ))
    have hconj_t : ∀ t : ℝ, (halfSpinMatE hsol 0 *
        ((w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹ *
          (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹) * halfSpinMatXi hsol 0) a b =
        (Et * ((A t)⁻¹ * (A t)⁻¹) * Xit) a b := fun t ↦ by
      have hMA : w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t = P * A t * P⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hPd,
          mul_inv_conj hP, Matrix.mul_smul, Matrix.smul_mul,
          show P * Matrix.diagonal (fun k ↦ ((lam k - v : ℝ) : ℂ)) * P⁻¹ =
            laxL hsol 0 - (v : ℂ) • 1 by
            rw [show Matrix.diagonal (fun k ↦ ((lam k - v : ℝ) : ℂ)) =
              Matrix.diagonal (fun k ↦ (lam k : ℂ)) - (v : ℂ) • 1 by
              ext i j; by_cases hij : i = j <;> simp [hij],
              Matrix.mul_sub, Matrix.sub_mul, ← hL₀, Matrix.mul_smul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_nonsing_inv _ hPd]]
        dsimp only [M]; abel
      have hA_unit : IsUnit (A t) := by
        have hMA' : A t = P⁻¹ * (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t) * P := by
          rw [hMA, inv_mul_conj_mul hP]
        exact hMA' ▸ isUnit_conj hP (hM_unit t w hw_im)
      have hinv : (w • (1 : Matrix (Fin N) (Fin N) ℂ) - M t)⁻¹ = P * (A t)⁻¹ * P⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hMA]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hPd, Matrix.one_mul,
          ← Matrix.mul_assoc (A t),
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit),
          Matrix.one_mul, Matrix.mul_nonsing_inv _ hPd]
      rw [hinv]
      calc (halfSpinMatE hsol 0 * ((P * (A t)⁻¹ * P⁻¹) * (P * (A t)⁻¹ * P⁻¹)) *
            halfSpinMatXi hsol 0) a b
          = ((halfSpinMatE hsol 0 * P) * ((A t)⁻¹ * (P⁻¹ * P) * (A t)⁻¹) *
              (P⁻¹ * halfSpinMatXi hsol 0)) a b := by simp only [Matrix.mul_assoc]
        _ = (Et * ((A t)⁻¹ * (A t)⁻¹) * Xit) a b := by
            rw [Matrix.nonsing_inv_mul _ hPd, Matrix.mul_one]
    let R_V : Matrix V V ℂ := (w • (1 : Matrix V V ℂ) - K_V)⁻¹
    let R_inf : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
      if h : lam i = v ∧ lam j = v then R_V ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
    have hR_eq : R_inf = J * R_V * Jᵀ := by
      ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.transpose_apply, J,
        Matrix.of_apply, R_inf]
      by_cases hi : lam i = v
      · have hL : ∑ k : V, (∑ l : V, (if i = l.1 then (1 : ℂ) else 0) * R_V l k) *
            (if j = k.1 then 1 else 0) =
            ∑ k : V, R_V ⟨i, hi⟩ k * (if j = k.1 then 1 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_eq_single ⟨i, hi⟩ (fun l _ hli ↦ by
              simp [show i ≠ l.1 from fun h ↦ hli (Subtype.ext h.symm)])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp
        by_cases hj : lam j = v
        · rw [hL, Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hkj ↦ by
            simp [show j ≠ k.1 from fun h ↦ hkj (Subtype.ext h.symm)])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [hi, hj]
        · simp only [hi, hj, and_false, dite_false]
          exact (Finset.sum_eq_zero fun (k : V) _ ↦ by
            simp [show j ≠ k.1 from fun h ↦ hj (h ▸ k.2)]).symm
      · simp only [hi, false_and, dite_false]
        exact (Finset.sum_eq_zero fun (k : V) _ ↦ by
          rw [Finset.sum_eq_zero (fun (l : V) _ ↦ by
            simp [show i ≠ l.1 from fun h ↦ hi (h ▸ l.2)]), zero_mul]).symm
    have hLHS_lim : Tendsto (fun t : ℝ ↦ (Et * ((A t)⁻¹ * (A t)⁻¹) * Xit) a b) atTop
        (𝓝 ((Et * (R_inf * R_inf) * Xit) a b)) := by
      simp_rw [Matrix.mul_apply]
      refine tendsto_finset_sum' _ fun m _ ↦ (tendsto_finset_sum' _ fun n _ ↦ ?_).mul_const _
      exact tendsto_const_nhds.mul
        (tendsto_finset_sum' _ fun p _ ↦ (hA_lim n p).mul (hA_lim p m))
    have hlim_eq := tendsto_nhds_unique
      (hLHS_lim.congr fun t ↦ (hconj_t t).symm.trans (hderiv_id t).symm) hRHS_lim
    rw [← hlim_eq, hR_eq]
    have hEt_R : Et * ((J * R_V * Jᵀ) * (J * R_V * Jᵀ)) * Xit = E_V * (R_V * R_V) * Xi_V := by
      calc Et * ((J * R_V * Jᵀ) * (J * R_V * Jᵀ)) * Xit
          = (Et * J) * (R_V * (Jᵀ * J) * R_V) * (Jᵀ * Xit) := by simp only [Matrix.mul_assoc]
        _ = E_V * (R_V * R_V) * Xi_V := by rw [hJJ, Matrix.mul_one]
    rw [hEt_R]
  let chi : Polynomial ℂ := K_V.charpoly
  let P_mat : Matrix V V (Polynomial ℂ) := Matrix.scalar V Polynomial.X - K_V.map Polynomial.C
  let Adj : Matrix V V (Polynomial ℂ) := P_mat.adjugate
  let Q : Polynomial ℂ := ∏ k : Fin N, (Polynomial.X - Polynomial.C (y k)) ^ 2
  let Q_j : Fin N → Polynomial ℂ := fun j ↦
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y k)) ^ 2
  have hpoly_eq : ∀ a b : Fin 2,
      (E_V.map Polynomial.C * (Adj * Adj) * Xi_V.map Polynomial.C) a b * Q =
        chi ^ 2 * ∑ j : Fin N, Polynomial.C (pauliC (c j) a b) * Q_j j := fun a b ↦ by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    let seq : ℕ → ℂ := fun n ↦ -Complex.I * ((R_bd + (n : ℝ) + 1 : ℝ) : ℂ)
    have hseq_inj : Function.Injective seq := fun n₁ n₂ h ↦ by
      have h1 := Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h)
      exact Nat.cast_injective (by linarith : (n₁ : ℝ) = n₂)
    refine (Set.infinite_range_of_injective hseq_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    let w := seq n
    have hR : 0 < R_bd := by
      dsimp only [R_bd]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (K i j)]
    have hw_im : w.im < 0 := by
      have : w.im = -(R_bd + (n : ℝ) + 1) := by simp [w, seq]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_norm : R_bd < ‖w‖ := by
      rw [show ‖w‖ = R_bd + (n : ℝ) + 1 by
        simp only [w, seq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n, hR] :
            0 ≤ R_bd + (n : ℝ) + 1)]]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hVu, hev⟩ := h_ident w hw_im hw_norm
    have hev_P : (Polynomial.evalRingHom w).mapMatrix P_mat = w • (1 : Matrix V V ℂ) - K_V := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P_mat, Matrix.sub_apply,
        Matrix.scalar_apply, Polynomial.coe_evalRingHom, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    have hev_Adj : (Polynomial.evalRingHom w).mapMatrix Adj =
        (chi.eval w) • (w • (1 : Matrix V V ℂ) - K_V)⁻¹ := by
      rw [show Adj = P_mat.adjugate from rfl, RingHom.map_adjugate, hev_P]
      have hchi_w : chi.eval w = (w • (1 : Matrix V V ℂ) - K_V).det := by
        dsimp only [chi]; rw [Matrix.eval_charpoly]
        congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hchi_w]
      have hdw := (Matrix.isUnit_iff_isUnit_det _).mp hVu
      calc (w • (1 : Matrix V V ℂ) - K_V).adjugate
          = (w • 1 - K_V)⁻¹ * (w • 1 - K_V) * (w • 1 - K_V).adjugate := by
            rw [Matrix.nonsing_inv_mul _ hdw, Matrix.one_mul]
        _ = (w • 1 - K_V)⁻¹ * ((w • 1 - K_V) * (w • 1 - K_V).adjugate) := Matrix.mul_assoc _ _ _
        _ = (w • 1 - K_V).det • (w • 1 - K_V)⁻¹ := by
            rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have hLHS_eval : ((E_V.map Polynomial.C * (Adj * Adj) * Xi_V.map Polynomial.C) a b).eval w =
        (chi.eval w) ^ 2 *
          (E_V * ((w • (1 : Matrix V V ℂ) - K_V)⁻¹ * (w • (1 : Matrix V V ℂ) - K_V)⁻¹) *
            Xi_V) a b := by
      have hm := congr_fun (congr_fun
        (show ((E_V.map Polynomial.C * (Adj * Adj) * Xi_V.map Polynomial.C).map
            (Polynomial.evalRingHom w)) =
          ((chi.eval w) ^ 2) • (E_V * ((w • (1 : Matrix V V ℂ) - K_V)⁻¹ *
            (w • (1 : Matrix V V ℂ) - K_V)⁻¹) * Xi_V) by
          have hE : (E_V.map Polynomial.C).map (Polynomial.evalRingHom w) = E_V := by
            ext i j; simp
          have hXi : (Xi_V.map Polynomial.C).map (Polynomial.evalRingHom w) = Xi_V := by
            ext i j; simp
          rw [Matrix.map_mul, Matrix.map_mul, hE, hXi, Matrix.map_mul]
          change E_V * ((Polynomial.evalRingHom w).mapMatrix Adj *
              (Polynomial.evalRingHom w).mapMatrix Adj) * Xi_V = _
          simp only [hev_Adj, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; rw [← sq]) a) b
      simpa [Polynomial.coe_evalRingHom] using hm
    have hQ_eval : ∀ j : Fin N, Q.eval w = (w - y j) ^ 2 * (Q_j j).eval w := fun j ↦ by
      simp only [Q, Q_j, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact (Finset.mul_prod_erase Finset.univ (fun k ↦ (w - y k) ^ 2) (Finset.mem_univ j)).symm
    have hwy : ∀ j : Fin N, w - y j ≠ 0 := fun j h ↦ by
      have := congr_arg Complex.im h; simp at this; linarith [hy_im j]
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, sub_eq_zero]
    rw [hLHS_eval, hev a b]
    have hsum_eq : (∑ j : Fin N, ((w - y j) ^ 2)⁻¹ • pauliC (c j)) a b =
        ∑ j : Fin N, ((w - y j) ^ 2)⁻¹ * pauliC (c j) a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsum_eq, mul_assoc]
    congr 1; rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    have hwy_sq : (w - y j) ^ 2 ≠ 0 := pow_ne_zero 2 (hwy j)
    calc ((w - y j) ^ 2)⁻¹ * pauliC (c j) a b * Q.eval (seq n)
        = ((w - y j) ^ 2)⁻¹ * pauliC (c j) a b * ((w - y j) ^ 2 * (Q_j j).eval w) := by
          rw [show Q.eval (seq n) = Q.eval w from rfl, hQ_eval j]
      _ = ((w - y j) ^ 2)⁻¹ * (w - y j) ^ 2 * (pauliC (c j) a b * (Q_j j).eval w) := by ring
      _ = pauliC (c j) a b * (Q_j j).eval (seq n) := by rw [inv_mul_cancel₀ hwy_sq, one_mul]
  have hroot_y : ∀ j : Fin N, chi.IsRoot (y j) := fun j ↦ by
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, pauliC (c j) a b ≠ 0 := by
      by_contra h; push Not at h
      exact hc_ne j (pauliC_injective ((Matrix.ext h).trans (map_zero pauliC).symm))
    have hev := congr_arg (Polynomial.eval (y j)) (hpoly_eq a b)
    have hQ0 : Q.eval (y j) = 0 := by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hsum_y : (∑ k : Fin N, pauliC (c k) a b * (Q_j k).eval (y j)) =
        pauliC (c j) a b * (Q_j j).eval (y j) :=
      Finset.sum_eq_single j (fun k _ hkj ↦ by
        have hk0 : (Q_j k).eval (y j) = 0 := by
          simp only [Q_j, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (by simp)
        rw [hk0, mul_zero]) (fun h ↦ (h (Finset.mem_univ j)).elim)
    have hQj_ne : (Q_j j).eval (y j) ≠ 0 := by
      simp only [Q_j, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
        pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hk (hy_inj h).symm)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, hQ0, mul_zero] at hev
    rw [← Polynomial.coe_evalRingHom, map_sum] at hev
    have hev_sum :
        (∑ k : Fin N, (Polynomial.evalRingHom (y j)) (Polynomial.C (pauliC (c k) a b) * Q_j k)) =
          ∑ k : Fin N, pauliC (c k) a b * (Q_j k).eval (y j) :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hev_sum, hsum_y] at hev
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev.symm).resolve_right (mul_ne_zero hab hQj_ne))
  have hsub_roots : Finset.univ.image y ⊆ chi.roots.toFinset := fun z hz ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic K_V).ne_zero).mpr (hroot_y j))
  have hcard_le : N ≤ (Finset.univ.filter fun j : Fin N ↦ lam j = v).card := by
    calc N = (Finset.univ.image y).card :=
          ((Finset.card_image_of_injective Finset.univ hy_inj).trans (Finset.card_fin N)).symm
      _ ≤ chi.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ chi.roots.card := Multiset.toFinset_card_le _
      _ ≤ chi.natDegree := Polynomial.card_roots' _
      _ = Fintype.card V := Matrix.charpoly_natDegree_eq_dim K_V
      _ = (Finset.univ.filter fun j : Fin N ↦ lam j = v).card := Fintype.card_subtype _
  have hfilter_univ : Finset.univ.filter (fun j : Fin N ↦ lam j = v) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard_le)
  have hlam_eq : ∀ j : Fin N, lam j = v := fun j ↦ by
    have hj := Finset.mem_univ j
    rw [← hfilter_univ, Finset.mem_filter] at hj
    exact hj.2
  have hL0_eq : laxL hsol 0 = (v : ℂ) • 1 := by
    rw [hL₀, show Matrix.diagonal (fun j ↦ (lam j : ℂ)) = (v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
        by ext i j; by_cases hij : i = j <;> simp [hlam_eq, hij],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hPd]
  exact lemma_LCT_forward hsol hL0_eq

/-- Main non-scattering theorem (`thm:scatterTrav`): if a rational HWM solution scatters in
`\dot{H}^{1/2}` as `t → +∞` to a rational traveling wave solution `G` with velocity `v`, then
the solution is completely traveling at velocity `v` for all `t : ℝ`. -/
theorem theorem_scatterTrav (hsol : IsRationalHWMSolution N m₀ s x) (v : ℝ)
    (c : Fin N → Fin 3 → ℂ) (y : Fin N → ℂ)
    (hG : IsRationalHWMSolution N m₀ (fun _ ↦ c) (fun t j ↦ y j + ((v * t : ℝ) : ℂ)))
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) -
       ratSolPerturbLp c (fun j ↦ y j + ((v * t : ℝ) : ℂ))
         (fun j ↦ (hG.constraints t (Set.mem_univ t)).2.1 j)))
      atTop (𝓝 0)) :
    (∀ t : ℝ, laxL hsol t = (v : ℂ) • 1 ∧ laxB hsol t = 0 ∧ laxS hsol t = 0 ∧
      Matrix.HasEntryDerivAt (laxX x) ((v : ℂ) • 1) t ∧ ∀ j : Fin N, s t j = s 0 j) ∧
      IsCompletelyTraveling hsol v :=
  theorem_scatterTrav_of_profile hsol v c y
    (fun j ↦ by simpa using (hG.constraints 0 trivial).2.1 j)
    (fun j k hjk ↦ (hG.constraints 0 trivial).2.2.1 (by simpa using hjk))
    (hG.spin_ne_zero 0 trivial)
    hsob

/-- Non-vacuity witness: every Blaschke `N`-soliton traveling wave (`|v| < 1`) satisfies
`IsCompletelyTraveling` at velocity `v`. -/
theorem isCompletelyTraveling_blaschke {v : ℝ} {a : Fin N → ℂ} (hv : |v| < 1)
    (ha_inj : Function.Injective a) (ha_im : ∀ j, 0 < (a j).im) :
    IsCompletelyTraveling
      (isRationalHWMSolution_blaschkeTravelingWave hv ha_inj ha_im) v :=
  (proposition_PTCT (isRationalHWMSolution_blaschkeTravelingWave hv ha_inj ha_im)
    ((isPolesTraveling_iff_poles_eq _ v).mpr fun t j ↦ by simp [blaschkePole_def])).1

end TransferFromInfty

end Papers.arxiv_2502_08604
