module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Yahao Ding, Zhaohui Yang,
   Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei, "Toward Efficient and
   Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication
   Approach", arXiv:2510.11514 (v2), https://arxiv.org/abs/2510.11514. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# System, Signal, Communication, and Sensing Models (`arXiv:2510.11514v2`, Section II)

This module formalizes Section II of Yang et al., *"Toward Efficient and Privacy-Aware eHealth
Systems: An Integrated Sensing, Computing, and Semantic Communication Approach"*
(`arXiv:2510.11514v2`):

- Transmit signal model (`\eqref{signal model}`, `\eqref{eq9}`): dual-functional beamforming
  matrices `W`, `R`, uncorrelated zero-mean unit-covariance symbols `c`, `z`, rank-one
  beamforming matrices `W_k = w_k w_kᴴ`, `R_l = r_l r_lᴴ`, exact derivation of the transmit
  covariance matrix `R_x = ∑ k, W_k + ∑ l, R_l`, positive semidefiniteness, and trace.
- Communication model (`\eqref{eq1}`, `\eqref{eq2}`, `\eqref{eq12}`, `\eqref{eq15}`):
  medical-device and patient received signals, ULA steering vectors, uncorrelated vs. coherent-sum
  SINR definitions, and quadratic-form equivalence.
- Sensing & vital-sign model (`\eqref{eq4}`, `\eqref{phase change}`, `\eqref{motion func}`,
  `\eqref{motion func2}`, `\eqref{rmse track}`): sinusoidal chest displacement, echo phase,
  multi-antenna phase averaging, and RMSE metrics.

## Main declarations

- `Papers.arxiv_2510_11514.rankOneMatrix`, `Papers.arxiv_2510_11514.transmitCovariance`,
  `Papers.arxiv_2510_11514.quadFormRe`: canonical beamforming matrices and quadratic forms.
- `Papers.arxiv_2510_11514.IsUncorrelatedUnitSignal`,
  `Papers.arxiv_2510_11514.expectation_outer_transmittedSignal_eq`,
  `Papers.arxiv_2510_11514.exists_isUncorrelatedUnitSignal`: covariance identity `\eqref{eq9}`
  and proper complex Gaussian witness on `TauCeti.Probability.properComplexGaussianMeasure`.
- `Papers.arxiv_2510_11514.sinrDevUncorr`, `Papers.arxiv_2510_11514.sinrDevCoherent`,
  `Papers.arxiv_2510_11514.sinrPatUncorr`, `Papers.arxiv_2510_11514.sinrPatCoherent`,
  `Papers.arxiv_2510_11514.exists_sinrDevCoherent_ne_sinrDevUncorr`.
- `Papers.arxiv_2510_11514.steeringVec`, `Papers.arxiv_2510_11514.chestMotion`,
  `Papers.arxiv_2510_11514.echoPhase`, `Papers.arxiv_2510_11514.echoSignal`,
  `Papers.arxiv_2510_11514.avgEchoPhase`, `Papers.arxiv_2510_11514.rmse`.

## Source correspondence

- `main.tex`, Section II (`L194-L363`) and `\eqref{rmse track}`
  (`L624-L635`).

## Formalization Notes

- Equations `\eqref{eq12}` and `\eqref{eq15}` (`main.tex:274, 279`) write the coherent sum inside
  `|hᴴ ∑ w|²`, whereas `\eqref{eq44}` (`main.tex:707-708`) uses the uncorrelated-symbol power
  `hᴴ (∑ W_k) h = ∑ |hᴴ w_k|²`. Both are formalized and shown distinct for `K ≥ 2`.
-/

public section

open Complex MeasureTheory Matrix TauCeti.Probability
open scoped ComplexOrder

namespace Papers.arxiv_2510_11514

section BeamformingAndCovariance

variable {N K L : ℕ}

/-- Rank-one Hermitian outer product `v vᴴ` associated with a beamforming vector `v : Fin N → ℂ`. -/
def rankOneMatrix (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec v (star v)

/-- Definitional unfolding of `rankOneMatrix`. -/
lemma rankOneMatrix_def (v : Fin N → ℂ) :
    rankOneMatrix v = Matrix.vecMulVec v (star v) := by rfl

/-- Entry `(i, j)` of `rankOneMatrix v`. -/
@[simp]
lemma rankOneMatrix_apply (v : Fin N → ℂ) (i j : Fin N) :
    rankOneMatrix v i j = v i * star (v j) := by rfl

/-- Every rank-one matrix `v vᴴ` is Hermitian. -/
theorem isHermitian_rankOneMatrix (v : Fin N → ℂ) : (rankOneMatrix v).IsHermitian := by
  ext i j
  simp [rankOneMatrix_apply, mul_comm]

/-- Every rank-one matrix `v vᴴ` is positive semidefinite. -/
theorem posSemidef_rankOneMatrix (v : Fin N → ℂ) : (rankOneMatrix v).PosSemidef := by
  rw [rankOneMatrix_def]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- Real-valued Hermitian quadratic form `Re(hᴴ M h)` on `Fin N → ℂ`. -/
def quadFormRe (h : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (star h ⬝ᵥ M *ᵥ h).re

/-- Definitional unfolding of `quadFormRe`. -/
lemma quadFormRe_def (h : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    quadFormRe h M = (star h ⬝ᵥ M *ᵥ h).re := by rfl

@[simp]
lemma quadFormRe_zero (h : Fin N → ℂ) : quadFormRe h (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [quadFormRe_def]

@[simp]
lemma quadFormRe_add (h : Fin N → ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    quadFormRe h (A + B) = quadFormRe h A + quadFormRe h B := by
  simp [quadFormRe_def, Matrix.add_mulVec, dotProduct_add]

@[simp]
lemma quadFormRe_sum {ι : Type*} (s : Finset ι) (h : Fin N → ℂ)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) :
    quadFormRe h (∑ i ∈ s, A i) = ∑ i ∈ s, quadFormRe h (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, quadFormRe_add, ih, Finset.sum_insert ha]

/-- For a rank-one matrix `v vᴴ`, `Re(hᴴ (v vᴴ) h) = ‖hᴴ v‖²`. -/
@[simp]
lemma quadFormRe_rankOneMatrix (h v : Fin N → ℂ) :
    quadFormRe h (rankOneMatrix v) = ‖star h ⬝ᵥ v‖ ^ 2 := by
  have hprod : star h ⬝ᵥ (rankOneMatrix v *ᵥ h) = (star h ⬝ᵥ v) * star (star h ⬝ᵥ v) := by
    simp [rankOneMatrix_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul,
      mul_left_comm, mul_comm]
  rw [quadFormRe_def, hprod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Nonnegativity of `quadFormRe h M` whenever `M` is positive semidefinite. -/
theorem quadFormRe_nonneg_of_posSemidef (h : Fin N → ℂ) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosSemidef) : 0 ≤ quadFormRe h M := by
  rw [quadFormRe_def]
  exact hM.re_dotProduct_nonneg h

/-- Transmit beamforming covariance matrix `R_x = ∑ k, w_k w_kᴴ + ∑ l, r_l r_lᴴ`
(`\eqref{eq9}`, `main.tex:251`). -/
def transmitCovariance (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    Matrix (Fin N) (Fin N) ℂ :=
  (∑ k : Fin K, rankOneMatrix (w k)) + (∑ l : Fin L, rankOneMatrix (r l))

/-- Definitional unfolding of `transmitCovariance`. -/
lemma transmitCovariance_def (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    transmitCovariance w r =
      (∑ k : Fin K, rankOneMatrix (w k)) + (∑ l : Fin L, rankOneMatrix (r l)) := by rfl

/-- Entry `(i, j)` of `transmitCovariance w r`. -/
@[simp]
lemma transmitCovariance_apply (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ))
    (i j : Fin N) :
    transmitCovariance w r i j =
      (∑ k : Fin K, w k i * star (w k j)) + (∑ l : Fin L, r l i * star (r l j)) := by
  simp [transmitCovariance_def, Matrix.add_apply, Matrix.sum_apply, rankOneMatrix_apply]

/-- Matrix factorization `W Wᴴ + R Rᴴ = transmitCovariance w r` when `w`, `r` are columns of
`W`, `R`. -/
theorem mul_conjTranspose_add_eq_transmitCovariance (W : Matrix (Fin N) (Fin K) ℂ)
    (R : Matrix (Fin N) (Fin L) ℂ) :
    W * Wᴴ + R * Rᴴ = transmitCovariance (fun k i ↦ W i k) (fun l i ↦ R i l) := by
  ext i j
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, transmitCovariance_apply]

/-- `transmitCovariance w r` is positive semidefinite. -/
theorem posSemidef_transmitCovariance (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    (transmitCovariance w r).PosSemidef := by
  rw [transmitCovariance_def]
  exact (posSemidef_sum Finset.univ fun k _ ↦ posSemidef_rankOneMatrix (w k)).add
    (posSemidef_sum Finset.univ fun l _ ↦ posSemidef_rankOneMatrix (r l))

/-- `transmitCovariance w r` is Hermitian. -/
theorem isHermitian_transmitCovariance (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    (transmitCovariance w r).IsHermitian :=
  (posSemidef_transmitCovariance w r).isHermitian

/-- Trace identity `Tr(R_x) = ∑ k, ‖w_k‖² + ∑ l, ‖r_l‖²` connecting `\eqref{eq9}` to
`\eqref{eq19}`. -/
theorem trace_transmitCovariance_eq (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    ((transmitCovariance w r).trace).re =
      (∑ k : Fin K, ∑ i : Fin N, ‖w k i‖ ^ 2) + (∑ l : Fin L, ∑ i : Fin N, ‖r l i‖ ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, transmitCovariance_apply, Complex.re_sum,
    Complex.add_re, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end BeamformingAndCovariance

section StochasticSignalModel

variable {Ω : Type*} {N K L : ℕ}

/-- Transmitted dual-functional signal `x(ω) = W c(ω) + R z(ω)` (`\eqref{signal model}`,
`main.tex:233`). -/
def transmittedSignal (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ)
    (c : Ω → Fin K → ℂ) (z : Ω → Fin L → ℂ) (ω : Ω) : Fin N → ℂ :=
  W *ᵥ c ω + R *ᵥ z ω

/-- Definitional unfolding of `transmittedSignal`. -/
lemma transmittedSignal_def (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ)
    (c : Ω → Fin K → ℂ) (z : Ω → Fin L → ℂ) (ω : Ω) :
    transmittedSignal W R c z ω = W *ᵥ c ω + R *ᵥ z ω := by rfl

/-- Coordinate `i` of `transmittedSignal`. -/
@[simp]
lemma transmittedSignal_apply (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ)
    (c : Ω → Fin K → ℂ) (z : Ω → Fin L → ℂ) (ω : Ω) (i : Fin N) :
    transmittedSignal W R c z ω i =
      (∑ k : Fin K, W i k * c ω k) + (∑ l : Fin L, R i l * z ω l) := by
  simp [transmittedSignal_def, Matrix.mulVec, dotProduct]

/-- Uncorrelated zero-mean unit-covariance assumptions for the semantic communication symbols
`c` and sensing signals `z` (`main.tex:241-243`). -/
structure IsUncorrelatedUnitSignal [MeasurableSpace Ω] (μ : Measure Ω) {K L : ℕ}
    (c : Ω → Fin K → ℂ) (z : Ω → Fin L → ℂ) : Prop where
  memLp_c : ∀ k, MemLp (fun ω ↦ c ω k) 2 μ
  memLp_z : ∀ l, MemLp (fun ω ↦ z ω l) 2 μ
  mean_c : ∀ k, ∫ ω, c ω k ∂μ = 0
  mean_z : ∀ l, ∫ ω, z ω l ∂μ = 0
  cov_cc : ∀ k k', ∫ ω, c ω k * star (c ω k') ∂μ = if k = k' then 1 else 0
  cov_zz : ∀ l l', ∫ ω, z ω l * star (z ω l') ∂μ = if l = l' then 1 else 0
  cov_cz : ∀ k l, ∫ ω, c ω k * star (z ω l) ∂μ = 0

private lemma integrable_sum_local {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℂ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma IsUncorrelatedUnitSignal.cov_zc [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → Fin K → ℂ} {z : Ω → Fin L → ℂ} (h : IsUncorrelatedUnitSignal μ c z)
    (l : Fin L) (k : Fin K) :
    ∫ ω, z ω l * star (c ω k) ∂μ = 0 := by
  have hconj :
      ∫ ω, z ω l * star (c ω k) ∂μ = star (∫ ω, c ω k * star (z ω l) ∂μ) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [mul_comm]
  rw [hconj, h.cov_cz k l, star_zero]

/-- Derivation of `\eqref{eq9}` (`main.tex:251`): under `IsUncorrelatedUnitSignal μ c z`, the
second-moment matrix `E[x xᴴ]` equals `∑ k, w_k w_kᴴ + ∑ l, r_l r_lᴴ`. -/
theorem expectation_outer_transmittedSignal_eq [MeasurableSpace Ω] {μ : Measure Ω}
    (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ)
    {c : Ω → Fin K → ℂ} {z : Ω → Fin L → ℂ}
    (h : IsUncorrelatedUnitSignal μ c z) (i j : Fin N) :
    ∫ ω, transmittedSignal W R c z ω i * star (transmittedSignal W R c z ω j) ∂μ =
      transmitCovariance (fun k i' ↦ W i' k) (fun l i' ↦ R i' l) i j := by
  have hcc : ∀ k k', Integrable (fun ω ↦ (W i k * c ω k) * (star (W j k') * star (c ω k'))) μ :=
    fun k k' ↦ ((h.memLp_c k).const_mul (W i k)).integrable_mul
      ((h.memLp_c k').star.const_mul (star (W j k')))
  have hcz : ∀ k l, Integrable (fun ω ↦ (W i k * c ω k) * (star (R j l) * star (z ω l))) μ :=
    fun k l ↦ ((h.memLp_c k).const_mul (W i k)).integrable_mul
      ((h.memLp_z l).star.const_mul (star (R j l)))
  have hzc : ∀ l k, Integrable (fun ω ↦ (R i l * z ω l) * (star (W j k) * star (c ω k))) μ :=
    fun l k ↦ ((h.memLp_z l).const_mul (R i l)).integrable_mul
      ((h.memLp_c k).star.const_mul (star (W j k)))
  have hzz : ∀ l l', Integrable (fun ω ↦ (R i l * z ω l) * (star (R j l') * star (z ω l'))) μ :=
    fun l l' ↦ ((h.memLp_z l).const_mul (R i l)).integrable_mul
      ((h.memLp_z l').star.const_mul (star (R j l')))
  have hsum_cc :
      Integrable (fun ω ↦ ∑ k, ∑ k', (W i k * c ω k) * (star (W j k') * star (c ω k'))) μ :=
    integrable_sum_local _ _ fun k _ ↦ integrable_sum_local _ _ fun k' _ ↦ hcc k k'
  have hsum_cz :
      Integrable (fun ω ↦ ∑ k, ∑ l, (W i k * c ω k) * (star (R j l) * star (z ω l))) μ :=
    integrable_sum_local _ _ fun k _ ↦ integrable_sum_local _ _ fun l _ ↦ hcz k l
  have hsum_zc :
      Integrable (fun ω ↦ ∑ l, ∑ k, (R i l * z ω l) * (star (W j k) * star (c ω k))) μ :=
    integrable_sum_local _ _ fun l _ ↦ integrable_sum_local _ _ fun k _ ↦ hzc l k
  have hsum_zz :
      Integrable (fun ω ↦ ∑ l, ∑ l', (R i l * z ω l) * (star (R j l') * star (z ω l'))) μ :=
    integrable_sum_local _ _ fun l _ ↦ integrable_sum_local _ _ fun l' _ ↦ hzz l l'
  have hexpand : ∀ ω,
      transmittedSignal W R c z ω i * star (transmittedSignal W R c z ω j) =
      ((∑ k, ∑ k', (W i k * c ω k) * (star (W j k') * star (c ω k'))) +
       (∑ k, ∑ l, (W i k * c ω k) * (star (R j l) * star (z ω l)))) +
      ((∑ l, ∑ k, (R i l * z ω l) * (star (W j k) * star (c ω k))) +
       (∑ l, ∑ l', (R i l * z ω l) * (star (R j l') * star (z ω l')))) := by
    intro ω
    simp only [transmittedSignal_apply, star_add, star_sum, star_mul]
    calc
      ((∑ k, W i k * c ω k) + ∑ l, R i l * z ω l) *
          ((∑ k', star (c ω k') * star (W j k')) + ∑ l', star (z ω l') * star (R j l'))
        = (∑ k, W i k * c ω k) * (∑ k', star (c ω k') * star (W j k')) +
          (∑ k, W i k * c ω k) * (∑ l', star (z ω l') * star (R j l')) +
          ((∑ l, R i l * z ω l) * (∑ k', star (c ω k') * star (W j k')) +
          (∑ l, R i l * z ω l) * (∑ l', star (z ω l') * star (R j l'))) := by ring
      _ = _ := by
          congr 1 <;> congr 1 <;>
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            ring
  have hsum_c : Integrable (fun ω ↦
      (∑ k, ∑ k', (W i k * c ω k) * (star (W j k') * star (c ω k'))) +
      (∑ k, ∑ l, (W i k * c ω k) * (star (R j l) * star (z ω l)))) μ :=
    hsum_cc.add hsum_cz
  have hsum_z : Integrable (fun ω ↦
      (∑ l, ∑ k, (R i l * z ω l) * (star (W j k) * star (c ω k))) +
      (∑ l, ∑ l', (R i l * z ω l) * (star (R j l') * star (z ω l')))) μ :=
    hsum_zc.add hsum_zz
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
    integral_add hsum_c hsum_z, integral_add hsum_cc hsum_cz, integral_add hsum_zc hsum_zz]
  have icc :
      (∫ ω, ∑ k, ∑ k', (W i k * c ω k) * (star (W j k') * star (c ω k')) ∂μ) =
        ∑ k, W i k * star (W j k) := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_sum_local _ _ fun k' _ ↦ hcc k k']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun k' _ ↦ hcc k k']
    have hterm : ∀ k',
        (∫ ω, (W i k * c ω k) * (star (W j k') * star (c ω k')) ∂μ) =
          if k = k' then W i k * star (W j k) else 0 := by
      intro k'
      have hmul :
          (fun ω ↦ (W i k * c ω k) * (star (W j k') * star (c ω k'))) =
            fun ω ↦ (W i k * star (W j k')) * (c ω k * star (c ω k')) := by
        ext ω; ring
      rw [hmul, integral_const_mul, h.cov_cc k k']
      split_ifs with hk <;> simp [hk]
    rw [Finset.sum_congr rfl fun k' _ ↦ hterm k']
    simp
  have icz :
      (∫ ω, ∑ k, ∑ l, (W i k * c ω k) * (star (R j l) * star (z ω l)) ∂μ) = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_sum_local _ _ fun l _ ↦ hcz k l]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hcz k l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hmul :
        (fun ω ↦ (W i k * c ω k) * (star (R j l) * star (z ω l))) =
          fun ω ↦ (W i k * star (R j l)) * (c ω k * star (z ω l)) := by
      ext ω; ring
    rw [hmul, integral_const_mul, h.cov_cz k l, mul_zero]
  have izc :
      (∫ ω, ∑ l, ∑ k, (R i l * z ω l) * (star (W j k) * star (c ω k)) ∂μ) = 0 := by
    rw [integral_finsetSum _ fun l _ ↦ integrable_sum_local _ _ fun k _ ↦ hzc l k]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hzc l k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmul :
        (fun ω ↦ (R i l * z ω l) * (star (W j k) * star (c ω k))) =
          fun ω ↦ (R i l * star (W j k)) * (z ω l * star (c ω k)) := by
      ext ω; ring
    rw [hmul, integral_const_mul, h.cov_zc l k, mul_zero]
  have izz :
      (∫ ω, ∑ l, ∑ l', (R i l * z ω l) * (star (R j l') * star (z ω l')) ∂μ) =
        ∑ l, R i l * star (R j l) := by
    rw [integral_finsetSum _ fun l _ ↦ integrable_sum_local _ _ fun l' _ ↦ hzz l l']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun l' _ ↦ hzz l l']
    have hterm : ∀ l',
        (∫ ω, (R i l * z ω l) * (star (R j l') * star (z ω l')) ∂μ) =
          if l = l' then R i l * star (R j l) else 0 := by
      intro l'
      have hmul :
          (fun ω ↦ (R i l * z ω l) * (star (R j l') * star (z ω l'))) =
            fun ω ↦ (R i l * star (R j l')) * (z ω l * star (z ω l')) := by
        ext ω; ring
      rw [hmul, integral_const_mul, h.cov_zz l l']
      split_ifs with hl <;> simp [hl]
    rw [Finset.sum_congr rfl fun l' _ ↦ hterm l']
    simp
  rw [icc, icz, izc, izz, add_zero, zero_add, transmitCovariance_apply]

/-- A concrete joint witness inhabiting `IsUncorrelatedUnitSignal` using the standard proper
complex Gaussian law `properComplexGaussianMeasure 0 1` on `Fin (K + L) → ℂ`, verifying
non-vacuity of the signal assumptions for arbitrary `K`, `L`. -/
theorem exists_isUncorrelatedUnitSignal (K L : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c : Ω → Fin K → ℂ) (z : Ω → Fin L → ℂ),
      @IsUncorrelatedUnitSignal Ω mΩ μ K L c z := by
  let c : (Fin (K + L) → ℂ) → Fin K → ℂ := fun ω k ↦ ω ⟨k.1, Nat.lt_add_right L k.2⟩
  let z : (Fin (K + L) → ℂ) → Fin L → ℂ := fun ω l ↦ ω ⟨K + l.1, Nat.add_lt_add_left l.2 K⟩
  refine ⟨Fin (K + L) → ℂ, inferInstance, properComplexGaussianMeasure 0 1, inferInstance, c, z,
    ?_⟩
  have hmean : ∀ i : Fin (K + L),
      ∫ ω : Fin (K + L) → ℂ, ω i ∂properComplexGaussianMeasure 0 1 = 0 := by
    intro i
    have hint : Integrable (fun ω : Fin (K + L) → ℂ ↦ ω) (properComplexGaussianMeasure 0 1) :=
      (ProbabilityTheory.IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) i).integral_comp_id_comm hint
    simp only [ContinuousLinearMap.proj_apply] at hproj
    rw [hproj, integral_id_properComplexGaussianMeasure, Pi.zero_apply]
  have hcov : ∀ i j : Fin (K + L),
      ∫ ω : Fin (K + L) → ℂ, ω i * star (ω j) ∂properComplexGaussianMeasure 0 1 =
        if i = j then 1 else 0 := by
    intro i j
    have h1 : (1 : Matrix (Fin (K + L)) (Fin (K + L)) ℂ).PosSemidef := Matrix.PosSemidef.one
    have h := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin (K + L) → ℂ) h1 i j
    simpa [Matrix.one_apply] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact memLp_apply_properComplexGaussianMeasure 0 1 _ 2 (by simp)
  · intro l; exact memLp_apply_properComplexGaussianMeasure 0 1 _ 2 (by simp)
  · intro k; exact hmean ⟨k.1, Nat.lt_add_right L k.2⟩
  · intro l; exact hmean ⟨K + l.1, Nat.add_lt_add_left l.2 K⟩
  · intro k k'
    have h := hcov ⟨k.1, Nat.lt_add_right L k.2⟩ ⟨k'.1, Nat.lt_add_right L k'.2⟩
    simpa [c, Fin.ext_iff] using h
  · intro l l'
    have h := hcov ⟨K + l.1, Nat.add_lt_add_left l.2 K⟩ ⟨K + l'.1, Nat.add_lt_add_left l'.2 K⟩
    simpa [z, Fin.ext_iff] using h
  · intro k l
    have hne : (⟨k.1, Nat.lt_add_right L k.2⟩ : Fin (K + L)) ≠
        ⟨K + l.1, Nat.add_lt_add_left l.2 K⟩ := by
      simp [Fin.ext_iff]; omega
    simpa [c, z, hne] using
      hcov ⟨k.1, Nat.lt_add_right L k.2⟩ ⟨K + l.1, Nat.add_lt_add_left l.2 K⟩

end StochasticSignalModel

section CommunicationModel

variable {N K L : ℕ}

/-- Received baseband signal at medical device `k` (`\eqref{eq1}`, `main.tex:263`). -/
def receivedSignalDev (hDev : Fin N → ℂ) (x : ℂ → Fin N → ℂ) (nDev : ℂ → ℂ) (t : ℂ) : ℂ :=
  star hDev ⬝ᵥ x t + nDev t

/-- Definitional unfolding of `receivedSignalDev`. -/
lemma receivedSignalDev_def (hDev : Fin N → ℂ) (x : ℂ → Fin N → ℂ) (nDev : ℂ → ℂ) (t : ℂ) :
    receivedSignalDev hDev x nDev t = star hDev ⬝ᵥ x t + nDev t := by rfl

/-- Received baseband signal at patient `l` (`\eqref{eq2}`, `main.tex:267`). -/
def receivedSignalPat (hPat : Fin N → ℂ) (x : ℂ → Fin N → ℂ) (nPat : ℂ → ℂ) (t : ℂ) : ℂ :=
  star hPat ⬝ᵥ x t + nPat t

/-- Definitional unfolding of `receivedSignalPat`. -/
lemma receivedSignalPat_def (hPat : Fin N → ℂ) (x : ℂ → Fin N → ℂ) (nPat : ℂ → ℂ) (t : ℂ) :
    receivedSignalPat hPat x nPat t = star hPat ⬝ᵥ x t + nPat t := by rfl

/-- ULA steering vector `a(θ)_n = exp(-j 2 π (d/λ) n sin θ)` (`main.tex:267-269`, `861`). -/
noncomputable def steeringVec (N : ℕ) (dOverLam θ : ℝ) : Fin N → ℂ :=
  fun n : Fin N ↦
    Complex.exp (((-(2 * Real.pi * dOverLam * Real.sin θ * (n : ℕ)) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `steeringVec`. -/
lemma steeringVec_def (N : ℕ) (dOverLam θ : ℝ) :
    steeringVec N dOverLam θ = fun n : Fin N ↦
      Complex.exp (((-(2 * Real.pi * dOverLam * Real.sin θ * (n : ℕ)) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Entry `n` of `steeringVec N dOverLam θ`. -/
lemma steeringVec_apply (N : ℕ) (dOverLam θ : ℝ) (n : Fin N) :
    steeringVec N dOverLam θ n =
      Complex.exp (((-(2 * Real.pi * dOverLam * Real.sin θ * (n : ℕ)) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Unit modulus of every entry of the ULA steering vector `steeringVec`. -/
@[simp]
theorem norm_steeringVec_apply (N : ℕ) (dOverLam θ : ℝ) (n : Fin N) :
    ‖steeringVec N dOverLam θ n‖ = 1 := by
  rw [steeringVec_apply]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Total squared norm `a(θ)ᴴ a(θ) = N` of the `N`-element ULA steering vector. -/
theorem star_dotProduct_steeringVec (N : ℕ) (dOverLam θ : ℝ) :
    star (steeringVec N dOverLam θ) ⬝ᵥ steeringVec N dOverLam θ = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  calc
    ∑ x : Fin N, (starRingEnd ℂ) (steeringVec N dOverLam θ x) * steeringVec N dOverLam θ x
      = ∑ x : Fin N, (steeringVec N dOverLam θ x * (starRingEnd ℂ) (steeringVec N dOverLam θ x)) :=
          Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    _ = ∑ _ : Fin N, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_steeringVec_apply, one_pow,
            Complex.ofReal_one]
    _ = (N : ℂ) := by simp

/-- Uncorrelated-symbol SINR `γ_k` for medical device `k` as used in `\eqref{eq44}`
(`main.tex:707`): interference sums `∑_{k' ≠ k} |h_kᴴ w_{k'}|² + ∑_l |h_kᴴ r_l|²`. -/
noncomputable def sinrDevUncorr (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σcSq : ℝ) (k : Fin K) : ℝ :=
  ‖star hDev ⬝ᵥ w k‖ ^ 2 /
    ((∑ k' ∈ Finset.univ.erase k, ‖star hDev ⬝ᵥ w k'‖ ^ 2) +
      (∑ l : Fin L, ‖star hDev ⬝ᵥ r l‖ ^ 2) + σcSq)

/-- Definitional unfolding of `sinrDevUncorr`. -/
lemma sinrDevUncorr_def (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σcSq : ℝ) (k : Fin K) :
    sinrDevUncorr hDev w r σcSq k =
      ‖star hDev ⬝ᵥ w k‖ ^ 2 /
        ((∑ k' ∈ Finset.univ.erase k, ‖star hDev ⬝ᵥ w k'‖ ^ 2) +
          (∑ l : Fin L, ‖star hDev ⬝ᵥ r l‖ ^ 2) + σcSq) := by rfl

/-- Literal coherent-sum SINR written in `\eqref{eq12}` (`main.tex:274`). -/
noncomputable def sinrDevCoherent (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σcSq : ℝ) (k : Fin K) : ℝ :=
  ‖star hDev ⬝ᵥ w k‖ ^ 2 /
    (‖star hDev ⬝ᵥ ∑ k' ∈ Finset.univ.erase k, w k'‖ ^ 2 +
      ‖star hDev ⬝ᵥ ∑ l : Fin L, r l‖ ^ 2 + σcSq)

/-- Definitional unfolding of `sinrDevCoherent`. -/
lemma sinrDevCoherent_def (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σcSq : ℝ) (k : Fin K) :
    sinrDevCoherent hDev w r σcSq k =
      ‖star hDev ⬝ᵥ w k‖ ^ 2 /
        (‖star hDev ⬝ᵥ ∑ k' ∈ Finset.univ.erase k, w k'‖ ^ 2 +
          ‖star hDev ⬝ᵥ ∑ l : Fin L, r l‖ ^ 2 + σcSq) := by rfl

/-- Uncorrelated-symbol eavesdropping SINR `Γ_{l|k}` for patient `l` decoding device `k`'s
signal as used in `\eqref{eq44}` (`main.tex:708`). -/
noncomputable def sinrPatUncorr (hPat : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σrSq : ℝ) (k : Fin K) : ℝ :=
  ‖star hPat ⬝ᵥ w k‖ ^ 2 /
    ((∑ k' ∈ Finset.univ.erase k, ‖star hPat ⬝ᵥ w k'‖ ^ 2) +
      (∑ l : Fin L, ‖star hPat ⬝ᵥ r l‖ ^ 2) + σrSq)

/-- Definitional unfolding of `sinrPatUncorr`. -/
lemma sinrPatUncorr_def (hPat : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σrSq : ℝ) (k : Fin K) :
    sinrPatUncorr hPat w r σrSq k =
      ‖star hPat ⬝ᵥ w k‖ ^ 2 /
        ((∑ k' ∈ Finset.univ.erase k, ‖star hPat ⬝ᵥ w k'‖ ^ 2) +
          (∑ l : Fin L, ‖star hPat ⬝ᵥ r l‖ ^ 2) + σrSq) := by rfl

/-- Literal coherent-sum SINR written in `\eqref{eq15}` (`main.tex:279`). -/
noncomputable def sinrPatCoherent (hPat : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σrSq : ℝ) (k : Fin K) : ℝ :=
  ‖star hPat ⬝ᵥ w k‖ ^ 2 /
    (‖star hPat ⬝ᵥ ∑ k' ∈ Finset.univ.erase k, w k'‖ ^ 2 +
      ‖star hPat ⬝ᵥ ∑ l : Fin L, r l‖ ^ 2 + σrSq)

/-- Definitional unfolding of `sinrPatCoherent`. -/
lemma sinrPatCoherent_def (hPat : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σrSq : ℝ) (k : Fin K) :
    sinrPatCoherent hPat w r σrSq k =
      ‖star hPat ⬝ᵥ w k‖ ^ 2 /
        (‖star hPat ⬝ᵥ ∑ k' ∈ Finset.univ.erase k, w k'‖ ^ 2 +
          ‖star hPat ⬝ᵥ ∑ l : Fin L, r l‖ ^ 2 + σrSq) := by rfl

/-- Nonnegativity of `sinrDevUncorr` for nonnegative noise variance `σcSq ≥ 0`. -/
theorem sinrDevUncorr_nonneg (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) {σcSq : ℝ} (hσ : 0 ≤ σcSq) (k : Fin K) :
    0 ≤ sinrDevUncorr hDev w r σcSq k := by
  rw [sinrDevUncorr_def]
  positivity

/-- Nonnegativity of `sinrPatUncorr` for nonnegative noise variance `σrSq ≥ 0`. -/
theorem sinrPatUncorr_nonneg (hPat : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) {σrSq : ℝ} (hσ : 0 ≤ σrSq) (k : Fin K) :
    0 ≤ sinrPatUncorr hPat w r σrSq k := by
  rw [sinrPatUncorr_def]
  positivity

/-- Rank-one matrix quadratic-form expression for `sinrDevUncorr` matching the numerator/denominator
structure of `\eqref{eq44}` (`main.tex:707`). -/
theorem sinrDevUncorr_eq_quadForm (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σcSq : ℝ) (k : Fin K) :
    sinrDevUncorr hDev w r σcSq k =
      quadFormRe hDev (rankOneMatrix (w k)) /
        (quadFormRe hDev (∑ k' ∈ Finset.univ.erase k, rankOneMatrix (w k')) +
          quadFormRe hDev (∑ l : Fin L, rankOneMatrix (r l)) + σcSq) := by
  rw [sinrDevUncorr_def, quadFormRe_rankOneMatrix, quadFormRe_sum, quadFormRe_sum]
  simp_rw [quadFormRe_rankOneMatrix]

/-- Concrete witness (`N = 1, K = 3, L = 1`) showing the literal coherent-sum formula written in
`\eqref{eq12}` (`main.tex:274`) differs from the uncorrelated-symbol interference formula used in
`\eqref{eq44}` (`main.tex:707`) when `K ≥ 2`. -/
theorem exists_sinrDevCoherent_ne_sinrDevUncorr :
    ∃ (hDev : Fin 1 → ℂ) (w : Fin 3 → (Fin 1 → ℂ)) (r : Fin 1 → (Fin 1 → ℂ)) (σcSq : ℝ),
      0 < σcSq ∧ sinrDevCoherent hDev w r σcSq 0 ≠ sinrDevUncorr hDev w r σcSq 0 := by
  let hDev : Fin 1 → ℂ := ![1]
  let w : Fin 3 → (Fin 1 → ℂ) := ![ ![1], ![1], ![-1] ]
  let r : Fin 1 → (Fin 1 → ℂ) := ![0]
  refine ⟨hDev, w, r, 1, one_pos, ?_⟩
  have hcoh : sinrDevCoherent hDev w r 1 0 = 1 := by
    simp [sinrDevCoherent, hDev, w, r, dotProduct, Fin.sum_univ_three]
  have huncorr : sinrDevUncorr hDev w r 1 0 = 1 / 3 := by
    simp [sinrDevUncorr, hDev, w, r, dotProduct, Fin.sum_univ_three]
    norm_num
  rw [hcoh, huncorr]
  norm_num

end CommunicationModel

section SensingModel

/-- Sinusoidal chest displacement model `m_l(t) = m_{0,l} + A_r sin(2 π f_r t) + A_h sin(2 π f_h t)`
(`\eqref{motion func}`, `\eqref{motion func2}`, `main.tex:299, 302`). -/
noncomputable def chestMotion (m0 Ar fr Ah fh t : ℝ) : ℝ :=
  m0 + Ar * Real.sin (2 * Real.pi * fr * t) + Ah * Real.sin (2 * Real.pi * fh * t)

/-- Definitional unfolding of `chestMotion`. -/
lemma chestMotion_def (m0 Ar fr Ah fh t : ℝ) :
    chestMotion m0 Ar fr Ah fh t =
      m0 + Ar * Real.sin (2 * Real.pi * fr * t) + Ah * Real.sin (2 * Real.pi * fh * t) := by rfl

/-- Instantaneous echo phase `φ_l(t - τ) = (4 π / λ) m_l(t - τ)` (`\eqref{phase change}`,
`main.tex:291`). -/
noncomputable def echoPhase (lam : ℝ) (m : ℝ → ℝ) (t tau : ℝ) : ℝ :=
  (4 * Real.pi / lam) * m (t - tau)

/-- Definitional unfolding of `echoPhase`. -/
lemma echoPhase_def (lam : ℝ) (m : ℝ → ℝ) (t tau : ℝ) :
    echoPhase lam m t tau = (4 * Real.pi / lam) * m (t - tau) := by rfl

/-- Received echo signal `ŷ_l(t) = β_l exp(j φ) a(θ) a(θ)ᴴ x(t - τ) + n_l` (`\eqref{eq4}`,
`main.tex:287`). -/
noncomputable def echoSignal {N : ℕ} (β : ℂ) (φ : ℝ) (a xDelayed noise : Fin N → ℂ) :
    Fin N → ℂ :=
  (β * Complex.exp (φ * Complex.I)) • (rankOneMatrix a *ᵥ xDelayed) + noise

/-- Definitional unfolding of `echoSignal`. -/
lemma echoSignal_def {N : ℕ} (β : ℂ) (φ : ℝ) (a xDelayed noise : Fin N → ℂ) :
    echoSignal β φ a xDelayed noise =
      (β * Complex.exp (φ * Complex.I)) • (rankOneMatrix a *ᵥ xDelayed) + noise := by rfl

/-- Multi-antenna average instantaneous phase estimate (`main.tex:319`). -/
noncomputable def avgEchoPhase {N : ℕ} (y : Fin N → ℂ) : ℝ :=
  (∑ n : Fin N, Real.arctan ((y n).im / (y n).re)) / (N : ℝ)

/-- Definitional unfolding of `avgEchoPhase`. -/
lemma avgEchoPhase_def {N : ℕ} (y : Fin N → ℂ) :
    avgEchoPhase y = (∑ n : Fin N, Real.arctan ((y n).im / (y n).re)) / (N : ℝ) := by rfl

/-- Exact recovery of a phase `φ ∈ (-π / 2, π / 2)` by `avgEchoPhase` when all `N ≥ 1` antenna
echoes have positive amplitude `A > 0` and phase `φ`. -/
theorem avgEchoPhase_eq_of_uniform_phase {N : ℕ} (hN : 0 < N) {A φ : ℝ} (hA : 0 < A)
    (hφ1 : -(Real.pi / 2) < φ) (hφ2 : φ < Real.pi / 2) :
    avgEchoPhase (fun _ : Fin N ↦ (A : ℂ) * Complex.exp (φ * Complex.I)) = φ := by
  have hterm :
      Real.arctan (((A : ℂ) * Complex.exp (φ * Complex.I)).im /
        ((A : ℂ) * Complex.exp (φ * Complex.I)).re) = φ := by
    have him : ((A : ℂ) * Complex.exp (φ * Complex.I)).im = A * Real.sin φ := by
      simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hre : ((A : ℂ) * Complex.exp (φ * Complex.I)).re = A * Real.cos φ := by
      simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [him, hre, mul_div_mul_left _ _ hA.ne', ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan hφ1 hφ2]
  rw [avgEchoPhase_def]
  simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Root-mean-square error `RMSE = √((x - x̂)²)` (`\eqref{rmse track}`, `main.tex:625, 633`). -/
noncomputable def rmse (x xHat : ℝ) : ℝ :=
  Real.sqrt ((x - xHat) ^ 2)

/-- Definitional unfolding of `rmse`. -/
lemma rmse_def (x xHat : ℝ) : rmse x xHat = Real.sqrt ((x - xHat) ^ 2) := by rfl

/-- Simplification `rmse x xHat = |x - xHat|`. -/
@[simp]
theorem rmse_eq_abs (x xHat : ℝ) : rmse x xHat = |x - xHat| :=
  Real.sqrt_sq_eq_abs (x - xHat)

end SensingModel

end Papers.arxiv_2510_11514
