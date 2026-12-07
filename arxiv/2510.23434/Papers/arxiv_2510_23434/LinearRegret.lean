module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristotelis Epanomeritakis, Davide Viviano,
   "Learning What to Learn: Experimental Design when Combining Experimental with Observational
   Evidence", arXiv:2510.23434 (v6), https://arxiv.org/abs/2510.23434v6. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_23434.Setup

import Mathlib.Algebra.Order.Star.Real

/-!
# Proportional Regret Minimax Characterization for Linear Estimators

Formalizes the proportional-regret minimax characterization for linear and weighted least-squares
estimators combining observational and experimental evidence (`arXiv:2510.23434v6`, Section 3 and
Sections 5.2–5.3).

## Main declarations

* **Linear estimators**: `linearEstimatorWeights`, `linearEstimatorThetaHat`,
  `IsAdmissibleWeightMatrix`, `IsFeasibleWeightSet`, `linearEstimatorWeights_transpose_mulVec`,
  `linearEstimator_inner_eq`, `weightedLeastSquaresObj_min`.
* **Scalar & bounded-radius proportional regret**: `oracleMinRisk`, `alphaStar`, `betaStar`,
  `mseProportionalRegret`, `restrictedMSEProportionalRegret`, `alphaStar_pos`,
  `oracleMinRisk_pos`, `mseProportionalRegret_eq_max`, `restrictedMSEProportionalRegret_eq_max`,
  `mseProportionalRegret_eq_worstCaseMSE_ratio`.
* **Multivalued estimands**: `gainMatrixMV`, `gainMatrixMV_mul`, `oracleMinRiskMV`, `alphaStarMV`,
  `betaStarMV`, `mseProportionalRegretMV`, `alphaVarMV_uniform_lower_bound`, `alphaStarMV_pos`,
  `multivalued_mseProportionalRegret_eq_max`,
  `multivalued_mseProportionalRegret_eq_worstCaseMSE_ratio`.
* **Direct estimation (`\ell_\infty` uncertainty)**: `linfUncertaintySet`,
  `dualSeminormSq_linfUncertaintySet`, `directWeightEstimator`,
  `betaSens_directWeightEstimator`, `betaSens_directWeightEstimator_zero`,
  `directDesignMatrix`, `directWeightMatrix`, `isAdmissibleWeightMatrix_directWeightMatrix`.

## Source correspondence

* `paper_v3.tex` (`arXiv:2510.23434v6`): Setting `\ref{setting:1}`
  (`linearEstimatorWeights`–`weightedLeastSquaresObj_min`), Definitions `\ref{defn:regreta}`–
  `\ref{defn:minima}` and Theorem `\ref{thm:1}` (`oracleMinRisk`–
  `mseProportionalRegret_eq_worstCaseMSE_ratio`), Section `\ref{sec:bound_known}` and Theorem
  `\ref{thm:restricted_B}` (`restrictedMSEProportionalRegret`,
  `restrictedMSEProportionalRegret_eq_max`), Section `\ref{sec:multivalued_estimands}` and Theorem
  `\ref{prop:multivalued_estimands}` (`gainMatrixMV`–
  `multivalued_mseProportionalRegret_eq_worstCaseMSE_ratio`), and Example `\ref{exmp:direct}`
  continued (`linfUncertaintySet`–`isAdmissibleWeightMatrix_directWeightMatrix`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2510_23434

/-! ### Linear estimators and weighted least squares -/

section LinearEstimators

variable {p_o p p_e : ℕ}

/-- Linear estimator weight vector
`a_W = W \Lambda_{\mathcal{E}} (\Lambda_{\mathcal{E}}^\top W \Lambda_{\mathcal{E}})^{-1} \omega`
associated with weighting matrix `W` and gradient `\omega`. -/
noncomputable def linearEstimatorWeights {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p_o ⊕ E) :=
  WithLp.toLp 2 ((W * Λ_E * (Λ_Eᵀ * W * Λ_E)⁻¹) *ᵥ ω.ofLp)

lemma linearEstimatorWeights_def {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (ω : EuclideanSpace ℝ (Fin p)) :
    linearEstimatorWeights Λ_E W ω = WithLp.toLp 2 ((W * Λ_E * (Λ_Eᵀ * W * Λ_E)⁻¹) *ᵥ ω.ofLp) := rfl

/-- Weighted least-squares parameter estimator
`\hat{\theta}_W = (\Lambda_{\mathcal{E}}^\top W \Lambda_{\mathcal{E}})^{-1}
\Lambda_{\mathcal{E}}^\top W S`. -/
noncomputable def linearEstimatorThetaHat {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (S : EuclideanSpace ℝ (Fin p_o ⊕ E)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (((Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W) *ᵥ S.ofLp)

lemma linearEstimatorThetaHat_def {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (S : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    linearEstimatorThetaHat Λ_E W S =
      WithLp.toLp 2 (((Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W) *ᵥ S.ofLp) := rfl

/-- Admissibility of a symmetric positive semidefinite weighting matrix `W` for design matrix
`\Lambda_{\mathcal{E}}`, requiring `W` to be positive semidefinite and
`\Lambda_{\mathcal{E}}^\top W \Lambda_{\mathcal{E}}` to be nonsingular. -/
def IsAdmissibleWeightMatrix {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) : Prop :=
  W.PosSemidef ∧ IsUnit (Λ_Eᵀ * W * Λ_E).det

lemma isAdmissibleWeightMatrix_def {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) :
    IsAdmissibleWeightMatrix Λ_E W ↔ W.PosSemidef ∧ IsUnit (Λ_Eᵀ * W * Λ_E).det := Iff.rfl

/-- Feasibility of a design-indexed family of weighting matrix sets `\mathcal{W}(d)`: every
weight matrix `W \in \mathcal{W}(d)` for `d \in \mathcal{D}` is admissible, and at least one
pair `(d, W)` is available. -/
def IsFeasibleWeightSet (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e))
    (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)) : Prop :=
  (∀ d ∈ D, ∀ W ∈ Wset d, IsAdmissibleWeightMatrix (Λ d.experiments) W) ∧
    (∃ d ∈ D, (Wset d).Nonempty)

lemma isFeasibleWeightSet_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)) :
    IsFeasibleWeightSet Λ D Wset ↔
      (∀ d ∈ D, ∀ W ∈ Wset d, IsAdmissibleWeightMatrix (Λ d.experiments) W) ∧
        (∃ d ∈ D, (Wset d).Nonempty) := Iff.rfl

/-- Unbiasedness constraint `\Lambda_{\mathcal{E}}^\top a_W = \omega` for the linear estimator
weights associated with an admissible weighting matrix `W`. -/
lemma linearEstimatorWeights_transpose_mulVec {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hW : IsAdmissibleWeightMatrix Λ_E W) (ω : EuclideanSpace ℝ (Fin p)) :
    Λ_Eᵀ *ᵥ (linearEstimatorWeights Λ_E W ω).ofLp = ω.ofLp := by
  change Λ_Eᵀ *ᵥ ((W * Λ_E * (Λ_Eᵀ * W * Λ_E)⁻¹) *ᵥ ω.ofLp) = ω.ofLp
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Λ_Eᵀ (W * Λ_E) _,
    ← Matrix.mul_assoc Λ_Eᵀ W Λ_E, Matrix.mul_nonsing_inv _ hW.2, Matrix.one_mulVec]

/-- Equivalence between the plug-in linear target `\omega_0 + \langle \omega, \hat{\theta}_W
\rangle` and the direct linear estimator `\omega_0 + \langle a_W, S \rangle` for any admissible
weighting matrix `W`. -/
lemma linearEstimator_inner_eq {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hW : IsAdmissibleWeightMatrix Λ_E W)
    (ω₀ : ℝ) (ω : EuclideanSpace ℝ (Fin p)) (S : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    ω₀ + ⟪ω, linearEstimatorThetaHat Λ_E W S⟫ = ω₀ + ⟪linearEstimatorWeights Λ_E W ω, S⟫ := by
  have hWsymm : Wᵀ = W := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1.isHermitian.eq
  have htrans : ((Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W)ᵀ = W * Λ_E * (Λ_Eᵀ * W * Λ_E)⁻¹ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hWsymm,
      Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ j : Fin p, (((Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W) *ᵥ S.ofLp) j * ω.ofLp j) =
    ∑ i : Fin p_o ⊕ E, S.ofLp i * ((W * Λ_E * (Λ_Eᵀ * W * Λ_E)⁻¹) *ᵥ ω.ofLp) i
  rw [← htrans]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Global optimality of `\hat{\theta}_W` for the weighted least-squares objective
`(S - \Lambda_{\mathcal{E}} \theta')^\top W (S - \Lambda_{\mathcal{E}} \theta')` when `W` is
admissible. -/
theorem weightedLeastSquaresObj_min {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hW : IsAdmissibleWeightMatrix Λ_E W)
    (S : EuclideanSpace ℝ (Fin p_o ⊕ E)) (θ' : EuclideanSpace ℝ (Fin p)) :
    (S.ofLp - Λ_E *ᵥ (linearEstimatorThetaHat Λ_E W S).ofLp) ⬝ᵥ
      W *ᵥ (S.ofLp - Λ_E *ᵥ (linearEstimatorThetaHat Λ_E W S).ofLp) ≤
    (S.ofLp - Λ_E *ᵥ θ'.ofLp) ⬝ᵥ W *ᵥ (S.ofLp - Λ_E *ᵥ θ'.ofLp) := by
  let θhat := (linearEstimatorThetaHat Λ_E W S).ofLp
  let r := S.ofLp - Λ_E *ᵥ θhat; let δ := Λ_E *ᵥ (θhat - θ'.ofLp)
  have h1 : (Λ_Eᵀ * W * Λ_E) *ᵥ θhat = (Λ_Eᵀ * W) *ᵥ S.ofLp := by
    change (Λ_Eᵀ * W * Λ_E) *ᵥ (((Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W) *ᵥ S.ofLp) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (Λ_Eᵀ * W * Λ_E) _ _,
      ← Matrix.mul_assoc (Λ_Eᵀ * W * Λ_E) _ _, Matrix.mul_nonsing_inv _ hW.2, Matrix.one_mul]
  have hcross1 : δ ⬝ᵥ W *ᵥ r = 0 := by
    dsimp only [δ]; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [r, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Λ_Eᵀ W Λ_E,
      h1, sub_self, zero_dotProduct]
  have hWsymm : Wᵀ = W := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1.isHermitian.eq
  have hcross2 : r ⬝ᵥ W *ᵥ δ = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWsymm, dotProduct_comm, hcross1]
  rw [show S.ofLp - Λ_E *ᵥ θ'.ofLp = r + δ from by simp only [r, δ, Matrix.mulVec_sub]; abel,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hcross2]
  linarith [show 0 ≤ δ ⬝ᵥ W *ᵥ δ from by simpa using hW.1.dotProduct_mulVec_nonneg δ]

end LinearEstimators

/-! ### Abstract quasi-convex minimax envelope helpers -/

section MinimaxEnvelope

private noncomputable def pairEnvelope (s : Set (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ p.1 + t * p.2) '' s)

private lemma pairEnvelope_zero (s : Set (ℝ × ℝ)) : pairEnvelope s 0 = sInf (Prod.fst '' s) :=
  congrArg sInf (by ext x; simp)

private lemma bddBelow_fst (s : Set (ℝ × ℝ)) (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    BddBelow (Prod.fst '' s) := ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hs p hp).1⟩

private lemma bddBelow_snd (s : Set (ℝ × ℝ)) (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    BddBelow (Prod.snd '' s) := ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hs p hp).2⟩

private lemma pairEnvelope_le (s : Set (ℝ × ℝ)) (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2)
    {t : ℝ} (ht : 0 ≤ t) {p : ℝ × ℝ} (hp : p ∈ s) : pairEnvelope s t ≤ p.1 + t * p.2 :=
  csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; have := (hs q hq).1; have := (hs q hq).2; positivity⟩
    (mem_image_of_mem _ hp)

private lemma alphaStar_add_mul_betaStar_le_pairEnvelope (s : Set (ℝ × ℝ)) (hs_ne : s.Nonempty)
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) {t : ℝ} (ht : 0 ≤ t) :
    sInf (Prod.fst '' s) + t * sInf (Prod.snd '' s) ≤ pairEnvelope s t :=
  le_csInf (hs_ne.image _) fun _ ⟨p, hp, r⟩ ↦ r ▸ by
    nlinarith [csInf_le (bddBelow_fst s hs) (mem_image_of_mem _ hp),
      csInf_le (bddBelow_snd s hs) (mem_image_of_mem _ hp)]

private lemma pairEnvelope_pos (s : Set (ℝ × ℝ)) (hs_ne : s.Nonempty)
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (hα : 0 < sInf (Prod.fst '' s))
    {t : ℝ} (ht : 0 ≤ t) : 0 < pairEnvelope s t := by
  have hβ : 0 ≤ sInf (Prod.snd '' s) :=
    le_csInf (hs_ne.image _) fun _ ⟨p, hp, h⟩ ↦ h ▸ (hs p hp).2
  nlinarith [alphaStar_add_mul_betaStar_le_pairEnvelope s hs_ne hs ht]

private lemma convex_comb_pair (t : ℝ) {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    ((T - t) / T) * a + (t / T) * (a + T * b) = a + t * b := by field_simp; ring

private lemma ratio_le_endpoints_of_mem_Icc (s : Set (ℝ × ℝ)) (hs_ne : s.Nonempty)
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (hα : 0 < sInf (Prod.fst '' s))
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {p : ℝ × ℝ} (hp : p ∈ s) :
    regretRatio (p.1 + t * p.2) (pairEnvelope s t) ≤
      max (regretRatio p.1 (pairEnvelope s 0))
        (regretRatio (p.1 + T * p.2) (pairEnvelope s T)) := by
  have hT0 := ht0.trans htT
  have hδ0 := pairEnvelope_pos s hs_ne hs hα le_rfl
  have hδt := pairEnvelope_pos s hs_ne hs hα ht0
  have hδT := pairEnvelope_pos s hs_ne hs hα hT0
  rw [regretRatio_eq_of_pos hδt, regretRatio_eq_of_pos hδ0, regretRatio_eq_of_pos hδT,
    ← Monotone.map_max ENNReal.ofReal_mono]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le hT0 with rfl | hTpos
  · obtain rfl : t = 0 := le_antisymm htT ht0; simp
  · let M := max (p.1 / pairEnvelope s 0) ((p.1 + T * p.2) / pairEnvelope s T)
    let u := (T - t) / T; let v := t / T
    have hM_nn : 0 ≤ M := le_trans (div_nonneg (hs p hp).1 hδ0.le) (le_max_left _ _)
    have hM0 : p.1 ≤ M * pairEnvelope s 0 := (div_le_iff₀ hδ0).1 (le_max_left _ _)
    have hMT : p.1 + T * p.2 ≤ M * pairEnvelope s T := (div_le_iff₀ hδT).1 (le_max_right _ _)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.2 htT) hTpos.le
    have hv : 0 ≤ v := div_nonneg ht0 hTpos.le
    have hconc : u * pairEnvelope s 0 + v * pairEnvelope s T ≤ pairEnvelope s t :=
      le_csInf (hs_ne.image _) fun _ ⟨q, hq, hr⟩ ↦ hr ▸ by
        have h1 := pairEnvelope_le s hs le_rfl hq; have h2 := pairEnvelope_le s hs hT0 hq
        have hc := convex_comb_pair t hTpos q.1 q.2; rw [zero_mul, add_zero] at h1; nlinarith
    rw [div_le_iff₀ hδt, ← convex_comb_pair t hTpos p.1 p.2]; nlinarith

private lemma exists_regretRatio_ge (s : Set (ℝ × ℝ)) (hs_ne : s.Nonempty)
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (hα : 0 < sInf (Prod.fst '' s))
    (α β r : ℝ) (hr_pos : 0 < r) (hgap : 0 < β - r * sInf (Prod.snd '' s)) :
    ∃ B ≥ 0, ENNReal.ofReal r ≤ regretRatio (α + B ^ 2 * β) (pairEnvelope s (B ^ 2)) := by
  let βS := sInf (Prod.snd '' s)
  obtain ⟨_, ⟨p₁, hp₁, rfl⟩, hp₁_lt⟩ := (csInf_lt_iff (bddBelow_snd s hs) (hs_ne.image _)).1
    (lt_add_of_pos_right βS (by positivity : 0 < (β - r * βS) / (2 * r)))
  have hrp2 : r * p₁.2 ≤ (β + r * βS) / 2 := by
    have h1 : p₁.2 - βS < (β - r * βS) / (2 * r) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  let B := √(max 0 (2 * (r * p₁.1 - α) / (β - r * βS)))
  have hrp1 : r * p₁.1 - α ≤ B ^ 2 * ((β - r * βS) / 2) := by
    have hB : 2 * (r * p₁.1 - α) / (β - r * βS) ≤ B ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    rw [div_le_iff₀ hgap] at hB; linarith
  have hδ_pos := pairEnvelope_pos s hs_ne hs hα (sq_nonneg B)
  have hr_le : r ≤ (α + B ^ 2 * β) / pairEnvelope s (B ^ 2) := by
    rw [le_div_iff₀ hδ_pos]
    nlinarith [mul_le_mul_of_nonneg_left (pairEnvelope_le s hs (sq_nonneg B) hp₁) hr_pos.le,
      mul_le_mul_of_nonneg_left hrp2 (sq_nonneg B)]
  exact ⟨B, Real.sqrt_nonneg _,
    (ENNReal.ofReal_le_ofReal hr_le).trans_eq (regretRatio_eq_of_pos hδ_pos).symm⟩

private lemma iSup_Icc_regretRatio_eq_max (s : Set (ℝ × ℝ)) (hs_ne : s.Nonempty)
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (hα : 0 < sInf (Prod.fst '' s))
    {Bbar : ℝ} (hBbar : 0 ≤ Bbar) {p : ℝ × ℝ} (hp : p ∈ s) :
    (⨆ (B : ℝ) (_ : B ∈ Set.Icc 0 Bbar), regretRatio (p.1 + B ^ 2 * p.2) (pairEnvelope s (B ^ 2))) =
      max (regretRatio p.1 (sInf (Prod.fst '' s)))
        (regretRatio (p.1 + Bbar ^ 2 * p.2) (pairEnvelope s (Bbar ^ 2))) :=
  le_antisymm (iSup₂_le fun B hB ↦ by
    have h := ratio_le_endpoints_of_mem_Icc s hs_ne hs hα (sq_nonneg B)
      (sq_le_sq' (by linarith [hB.1]) hB.2) hp
    rwa [pairEnvelope_zero] at h) (max_le
    (by have h := le_iSup₂ (f := fun B (_ : B ∈ Set.Icc 0 Bbar) ↦
          regretRatio (p.1 + B ^ 2 * p.2) (pairEnvelope s (B ^ 2))) 0 ⟨le_rfl, hBbar⟩
        simpa [pairEnvelope_zero] using h)
    (le_iSup₂ (f := fun B (_ : B ∈ Set.Icc 0 Bbar) ↦
      regretRatio (p.1 + B ^ 2 * p.2) (pairEnvelope s (B ^ 2))) Bbar ⟨hBbar, le_rfl⟩))

private lemma iSup_nonneg_regretRatio_eq_max (s : Set (ℝ × ℝ)) (hs_ne : s.Nonempty)
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (hα : 0 < sInf (Prod.fst '' s))
    {p : ℝ × ℝ} (hp : p ∈ s) :
    (⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio (p.1 + B ^ 2 * p.2) (pairEnvelope s (B ^ 2))) =
      max (regretRatio p.1 (sInf (Prod.fst '' s))) (regretRatio p.2 (sInf (Prod.snd '' s))) := by
  let α := p.1; let β := p.2; let αS := sInf (Prod.fst '' s); let βS := sInf (Prod.snd '' s)
  have hα_nn : 0 ≤ α := (hs p hp).1; have hβ_nn : 0 ≤ β := (hs p hp).2
  have hβS_nn : 0 ≤ βS := le_csInf (hs_ne.image _) fun _ ⟨q, hq, h⟩ ↦ h ▸ (hs q hq).2
  have hαS_le : αS ≤ α := csInf_le (bddBelow_fst s hs) (mem_image_of_mem _ hp)
  have hfirst : regretRatio α αS ≤ ⨆ (B : ℝ) (_ : 0 ≤ B),
      regretRatio (α + B ^ 2 * β) (pairEnvelope s (B ^ 2)) := by
    have hle := le_iSup₂ (f := fun B (_ : 0 ≤ B) ↦
      regretRatio (α + B ^ 2 * β) (pairEnvelope s (B ^ 2))) 0 le_rfl
    simpa [pairEnvelope_zero] using hle
  have h1_le : (1 : ℝ≥0∞) ≤ regretRatio α αS := by
    rw [← regretRatio_self hα.le]; exact regretRatio_mono_left hαS_le hα.le
  refine le_antisymm (iSup₂_le fun B _ ↦ ?_) (max_le hfirst ?_)
  · change regretRatio (α + B ^ 2 * β) (pairEnvelope s (B ^ 2)) ≤
      max (regretRatio α αS) (regretRatio β βS)
    have hδ_pos := pairEnvelope_pos s hs_ne hs hα (sq_nonneg B)
    rcases eq_or_lt_of_le hβS_nn with hβS0 | hβS_pos
    · rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
      · have hle_env : αS ≤ pairEnvelope s (B ^ 2) := by
          have h := alphaStar_add_mul_betaStar_le_pairEnvelope s hs_ne hs (sq_nonneg B)
          dsimp only [αS, βS] at *; rw [← hβS0, mul_zero, add_zero] at h; exact h
        rw [← hβ0, ← hβS0, mul_zero, add_zero, regretRatio_zero_zero, max_eq_left h1_le]
        exact regretRatio_anti_right hα_nn hα.le hle_env
      · rw [← hβS0, regretRatio_pos_zero hβ_pos, max_eq_right le_top]; exact le_top
    · rw [regretRatio_eq_of_pos hδ_pos, regretRatio_eq_of_pos hα,
        regretRatio_eq_of_pos hβS_pos, ← Monotone.map_max ENNReal.ofReal_mono]
      refine ENNReal.ofReal_le_ofReal ?_
      let M := max (α / αS) (β / βS)
      have hM_nn : 0 ≤ M := le_trans (div_nonneg hα_nn hα.le) (le_max_left _ _)
      have hMα : α ≤ M * αS := (div_le_iff₀ hα).1 (le_max_left _ _)
      have hMβ : β ≤ M * βS := (div_le_iff₀ hβS_pos).1 (le_max_right _ _)
      have hδ_le := alphaStar_add_mul_betaStar_le_pairEnvelope s hs_ne hs (sq_nonneg B)
      rw [div_le_iff₀ hδ_pos]; nlinarith
  · change regretRatio β βS ≤ _
    rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
    · rw [← hβ0]
      exact (show regretRatio 0 βS ≤ 1 from by
        rcases eq_or_lt_of_le hβS_nn with h | h
        · rw [← h, regretRatio_zero_zero]
        · rw [regretRatio_eq_of_pos h, zero_div, ENNReal.ofReal_zero]; exact zero_le_one).trans
        (h1_le.trans hfirst)
    · rcases eq_or_lt_of_le hβS_nn with hβS0 | hβS_pos
      · rw [← hβS0, regretRatio_pos_zero hβ_pos, top_le_iff]
        by_contra hne; obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
        obtain ⟨B, hB_nn, hB_ge⟩ := exists_regretRatio_ge s hs_ne hs hα α β ((n : ℝ) + 1)
          (by positivity)
          (by change 0 < β - ((n : ℝ) + 1) * βS; rw [← hβS0, mul_zero, sub_zero]; exact hβ_pos)
        exact absurd hn (not_lt_of_ge <|
          (by rw [← ENNReal.ofReal_natCast n]; exact ENNReal.ofReal_le_ofReal (by linarith) :
            (n : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1)).trans <| hB_ge.trans <|
            le_iSup₂ (f := fun B' (_ : 0 ≤ B') ↦
              regretRatio (α + B' ^ 2 * β) (pairEnvelope s (B' ^ 2))) B hB_nn)
      · rw [regretRatio_eq_of_pos hβS_pos]
        set S := ⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio (α + B ^ 2 * β) (pairEnvelope s (B ^ 2))
        by_cases hStop : S = ⊤
        · rw [hStop]; exact le_top
        · rw [← ENNReal.ofReal_toReal hStop]; refine ENNReal.ofReal_le_ofReal ?_
          by_contra! hlt_S
          let r : ℝ := (S.toReal + β / βS) / 2
          have hr_pos : 0 < r := by
            have := ENNReal.toReal_nonneg (a := S); have := div_pos hβ_pos hβS_pos; positivity
          have hgap : 0 < β - r * sInf (Prod.snd '' s) := by
            change 0 < β - r * βS; have hlt : r < β / βS := by dsimp only [r]; linarith
            rw [lt_div_iff₀ hβS_pos] at hlt; linarith
          obtain ⟨B, hB_nn, hB_ge⟩ := exists_regretRatio_ge s hs_ne hs hα α β r hr_pos hgap
          have hr_le : r ≤ S.toReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 <|
            hB_ge.trans <| (le_iSup₂ (f := fun B' (_ : 0 ≤ B') ↦
              regretRatio (α + B' ^ 2 * β) (pairEnvelope s (B' ^ 2))) B hB_nn).trans_eq
              (ENNReal.ofReal_toReal hStop).symm
          dsimp only [r] at hr_le; linarith

section RiskPairHelpers

variable {p_o p_e : ℕ} (D : Set (ExperimentDesign p_o p_e))
  (Wset : (d : ExperimentDesign p_o p_e) →
    Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
  (αFn βFn : (d : ExperimentDesign p_o p_e) →
    Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ → ℝ)

private def riskPairSet : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, q = (αFn d W, βFn d W) }

private lemma sInf_riskPair_image (g : ℝ × ℝ → ℝ) :
    sInf (g '' riskPairSet D Wset αFn βFn) =
      sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = g (αFn d W, βFn d W) } :=
  congrArg sInf (Set.ext fun r ↦ by
    simp only [riskPairSet, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨d, hd, W, hW, hq⟩, hr⟩ ↦ ⟨d, hd, W, hW, hr ▸ hq ▸ rfl⟩,
      fun ⟨d, hd, W, hW, hr⟩ ↦ ⟨_, ⟨d, hd, W, hW, rfl⟩, hr.symm⟩⟩)

private lemma iSup_nonneg_riskPair_eq_max
    (hnn : ∀ d ∈ D, ∀ W ∈ Wset d, 0 ≤ αFn d W ∧ 0 ≤ βFn d W)
    (hα_pos : 0 < sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = αFn d W })
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    (⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio (αFn d W + B ^ 2 * βFn d W)
      (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d', r = αFn d' W' + B ^ 2 * βFn d' W' })) =
      max (regretRatio (αFn d W) (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d', r = αFn d' W' }))
        (regretRatio (βFn d W) (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d', r = βFn d' W' })) := by
  have h := iSup_nonneg_regretRatio_eq_max (riskPairSet D Wset αFn βFn)
    ⟨_, ⟨d, hd, W, hW, rfl⟩⟩ (fun _ ⟨d', hd', W', hW', hq⟩ ↦ hq ▸ hnn d' hd' W' hW')
    (by rwa [sInf_riskPair_image D Wset αFn βFn Prod.fst]) ⟨d, hd, W, hW, rfl⟩
  rw [sInf_riskPair_image D Wset αFn βFn Prod.fst, sInf_riskPair_image D Wset αFn βFn Prod.snd] at h
  exact (iSup_congr fun B ↦ iSup_congr fun _ ↦ by
    rw [pairEnvelope, sInf_riskPair_image D Wset αFn βFn (fun p ↦ p.1 + B ^ 2 * p.2)]).trans h

private lemma iSup_Icc_riskPair_eq_max
    (hnn : ∀ d ∈ D, ∀ W ∈ Wset d, 0 ≤ αFn d W ∧ 0 ≤ βFn d W)
    (hα_pos : 0 < sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = αFn d W })
    {Bbar : ℝ} (hBbar : 0 ≤ Bbar) {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    (⨆ (B : ℝ) (_ : B ∈ Set.Icc 0 Bbar), regretRatio (αFn d W + B ^ 2 * βFn d W)
      (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d', r = αFn d' W' + B ^ 2 * βFn d' W' })) =
      max (regretRatio (αFn d W) (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d', r = αFn d' W' }))
        (regretRatio (αFn d W + Bbar ^ 2 * βFn d W)
          (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d', r = αFn d' W' + Bbar ^ 2 * βFn d' W' })) := by
  have h := iSup_Icc_regretRatio_eq_max (riskPairSet D Wset αFn βFn)
    ⟨_, ⟨d, hd, W, hW, rfl⟩⟩ (fun _ ⟨d', hd', W', hW', hq⟩ ↦ hq ▸ hnn d' hd' W' hW')
    (by rwa [sInf_riskPair_image D Wset αFn βFn Prod.fst]) hBbar ⟨d, hd, W, hW, rfl⟩
  rw [sInf_riskPair_image D Wset αFn βFn Prod.fst,
    pairEnvelope, sInf_riskPair_image D Wset αFn βFn (fun p ↦ p.1 + Bbar ^ 2 * p.2)] at h
  exact (iSup_congr fun B ↦ iSup_congr fun _ ↦ by
    rw [pairEnvelope, sInf_riskPair_image D Wset αFn βFn (fun p ↦ p.1 + B ^ 2 * p.2)]).trans h

end RiskPairHelpers

private lemma sInf_design_congr {p_o p_e : ℕ} (D : Set (ExperimentDesign p_o p_e))
    (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    {f g : (d : ExperimentDesign p_o p_e) →
      Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ → ℝ}
    (hfg : ∀ d ∈ D, ∀ W ∈ Wset d, f d W = g d W) :
    sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = f d W } =
      sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = g d W } :=
  congrArg sInf (Set.ext fun _ ↦
    ⟨fun ⟨d, hd, W, hW, hr⟩ ↦ ⟨d, hd, W, hW, hr ▸ hfg d hd W hW⟩,
     fun ⟨d, hd, W, hW, hr⟩ ↦ ⟨d, hd, W, hW, hr ▸ (hfg d hd W hW).symm⟩⟩)

end MinimaxEnvelope

/-! ### Proportional regret and quasi-convex ratio minimax -/

section ProportionalRegret

variable {p_o p p_e : ℕ} (C : UncertaintySet p_o)
  (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
  (D : Set (ExperimentDesign p_o p_e))
  (Wset : (d : ExperimentDesign p_o p_e) →
    Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
  (ω : EuclideanSpace ℝ (Fin p))

/-- Oracle minimum worst-case risk `R^*(B) = \inf_{d \in \mathcal{D}, W \in \mathcal{W}(d)}
R_B(d, a_W)` at bias radius `B`. -/
noncomputable def oracleMinRisk (B : ℝ) : ℝ := sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
  r = riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) B }

lemma oracleMinRisk_def (B : ℝ) : oracleMinRisk C Λ D Wset ω B = sInf { r : ℝ | ∃ d ∈ D,
    ∃ W ∈ Wset d, r = riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) B } := rfl

/-- Minimum achievable variance `\alpha^\star = \inf_{d \in \mathcal{D}, W \in \mathcal{W}(d)}
\alpha(d, a_W)`. -/
noncomputable def alphaStar : ℝ := oracleMinRisk C Λ D Wset ω 0

lemma alphaStar_def : alphaStar C Λ D Wset ω = oracleMinRisk C Λ D Wset ω 0 := rfl

lemma alphaStar_eq_sInf : alphaStar C Λ D Wset ω =
    sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
      r = alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ω) } := by
  rw [alphaStar_def, oracleMinRisk_def]; congr 1; ext r; simp [riskCurve_def]

/-- Minimum achievable bias sensitivity `\beta^\star = \inf_{d \in \mathcal{D},
W \in \mathcal{W}(d)} \beta(d, a_W)`. -/
noncomputable def betaStar : ℝ := sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
  r = betaSens C (linearEstimatorWeights (Λ d.experiments) W ω) }

lemma betaStar_def : betaStar C Λ D Wset ω = sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
    r = betaSens C (linearEstimatorWeights (Λ d.experiments) W ω) } := rfl

/-- Worst-case proportional regret `\mathcal{R}^{\mathrm{MSE}}(d, W) = \sup_{B \ge 0}
\mathrm{regretRatio}(R_B(d, a_W), R^*(B))` over all nonnegative bias radii `B`. -/
noncomputable def mseProportionalRegret (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) : ℝ≥0∞ :=
  ⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio
    (riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) B)
    (oracleMinRisk C Λ D Wset ω B)

lemma mseProportionalRegret_def (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) :
    mseProportionalRegret C Λ D Wset ω d W = ⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio
      (riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) B)
      (oracleMinRisk C Λ D Wset ω B) := rfl

/-- Restricted worst-case proportional regret `\mathcal{R}_{\bar{B}}^{\mathrm{MSE}}(d, W) =
\sup_{B \in [0, \bar{B}]} \mathrm{regretRatio}(R_B(d, a_W), R^*(B))` over a bounded interval
`[0, \bar{B}]` of bias radii. -/
noncomputable def restrictedMSEProportionalRegret (Bbar : ℝ) (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) : ℝ≥0∞ :=
  ⨆ (B : ℝ) (_ : B ∈ Set.Icc 0 Bbar), regretRatio
    (riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) B)
    (oracleMinRisk C Λ D Wset ω B)

lemma restrictedMSEProportionalRegret_def (Bbar : ℝ) (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) :
    restrictedMSEProportionalRegret C Λ D Wset ω Bbar d W = ⨆ (B : ℝ) (_ : B ∈ Set.Icc 0 Bbar),
      regretRatio (riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) B)
        (oracleMinRisk C Λ D Wset ω B) := rfl

end ProportionalRegret

section ProportionalRegretTheorems

variable {p_o p p_e : ℕ}
variable (C : UncertaintySet p_o)
  {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
  {D : Set (ExperimentDesign p_o p_e)}
  {Wset : (d : ExperimentDesign p_o p_e) →
    Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)}

/-- Strict positivity of the minimum achievable variance `\alpha^\star` when the design set is
feasible, the weight set is feasible, and `\omega \neq 0`. -/
lemma alphaStar_pos (hD : IsFeasibleDesignSet Λ D) (hWset : IsFeasibleWeightSet Λ D Wset)
    {ω : EuclideanSpace ℝ (Fin p)} (hω : ω ≠ 0) : 0 < alphaStar C Λ D Wset ω := by
  obtain ⟨c, hc_pos, hc⟩ := hD.exists_uniform_alpha_lower_bound
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2; rw [alphaStar_eq_sInf]
  exact lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.2 hω)))
    (le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ fun _ ⟨d, hd, W, hW, hr⟩ ↦
      hr ▸ hc d hd _ ω (linearEstimatorWeights_transpose_mulVec (hWset.1 d hd W hW) ω))

/-- Strict positivity of the oracle minimum risk `R^*(B)` for every bias radius `B` when the
design set is feasible, the weight set is feasible, and `\omega \neq 0`. -/
lemma oracleMinRisk_pos (hD : IsFeasibleDesignSet Λ D) (hWset : IsFeasibleWeightSet Λ D Wset)
    {ω : EuclideanSpace ℝ (Fin p)} (hω : ω ≠ 0) (B : ℝ) : 0 < oracleMinRisk C Λ D Wset ω B := by
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2
  refine lt_of_lt_of_le (alphaStar_pos C hD hWset hω) (le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ ?_)
  rintro _ ⟨d, hd, W, hW, rfl⟩
  have hα : alphaStar C Λ D Wset ω ≤
      alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ω) := by
    rw [alphaStar_eq_sInf]
    exact csInf_le ⟨0, fun _ ⟨d', hd', _, _, r⟩ ↦ r ▸ alphaVar_nonneg (hD.cov_posSemidef hd') _⟩
      ⟨d, hd, W, hW, rfl⟩
  rw [riskCurve_def]
  linarith [mul_nonneg (sq_nonneg B)
    (betaSens_nonneg C (linearEstimatorWeights (Λ d.experiments) W ω))]

/-- Minimax proportional regret characterization for linear estimators: for any feasible design
`d \in \mathcal{D}` and admissible weighting matrix `W \in \mathcal{W}(d)`, the worst-case
proportional regret over `B \ge 0` equals the maximum of the variance regret and the bias
regret. -/
theorem mseProportionalRegret_eq_max
    (hD : IsFeasibleDesignSet Λ D) (hWset : IsFeasibleWeightSet Λ D Wset)
    {ω : EuclideanSpace ℝ (Fin p)} (hω : ω ≠ 0)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    mseProportionalRegret C Λ D Wset ω d W = max
      (regretRatio (alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ω))
        (alphaStar C Λ D Wset ω))
      (regretRatio (betaSens C (linearEstimatorWeights (Λ d.experiments) W ω))
        (betaStar C Λ D Wset ω)) := by
  have h := iSup_nonneg_riskPair_eq_max D Wset
    (fun d' W' ↦ alphaVar d'.cov (linearEstimatorWeights (Λ d'.experiments) W' ω))
    (fun d' W' ↦ betaSens C (linearEstimatorWeights (Λ d'.experiments) W' ω))
    (fun d' hd' _ _ ↦ ⟨alphaVar_nonneg (hD.cov_posSemidef hd') _, betaSens_nonneg C _⟩)
    (by rw [← alphaStar_eq_sInf C]; exact alphaStar_pos C hD hWset hω) hd hW
  rw [← alphaStar_eq_sInf C, ← betaStar_def] at h
  exact (iSup_congr fun B ↦ iSup_congr fun _ ↦ by
    rw [riskCurve_def, oracleMinRisk_def]; simp_rw [riskCurve_def]).trans h

/-- Bounded-radius proportional regret characterization: for any `0 \le \bar{B}`, the worst-case
proportional regret over `B \in [0, \bar{B}]` equals the maximum of the zero-bias variance regret
and the proportional regret at the upper bound `\bar{B}`. -/
theorem restrictedMSEProportionalRegret_eq_max
    (hD : IsFeasibleDesignSet Λ D) (hWset : IsFeasibleWeightSet Λ D Wset)
    {ω : EuclideanSpace ℝ (Fin p)} (hω : ω ≠ 0) {Bbar : ℝ} (hBbar : 0 ≤ Bbar)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    restrictedMSEProportionalRegret C Λ D Wset ω Bbar d W = max
      (regretRatio (alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ω))
        (alphaStar C Λ D Wset ω))
      (regretRatio (riskCurve C d.cov (linearEstimatorWeights (Λ d.experiments) W ω) Bbar)
        (oracleMinRisk C Λ D Wset ω Bbar)) := by
  have h := iSup_Icc_riskPair_eq_max D Wset
    (fun d' W' ↦ alphaVar d'.cov (linearEstimatorWeights (Λ d'.experiments) W' ω))
    (fun d' W' ↦ betaSens C (linearEstimatorWeights (Λ d'.experiments) W' ω))
    (fun d' hd' _ _ ↦ ⟨alphaVar_nonneg (hD.cov_posSemidef hd') _, betaSens_nonneg C _⟩)
    (by rw [← alphaStar_eq_sInf C]; exact alphaStar_pos C hD hWset hω) hBbar hd hW
  rw [← alphaStar_eq_sInf C] at h; simp_rw [← riskCurve_def, ← oracleMinRisk_def] at h
  exact h

/-- Bridge between `mseProportionalRegret` and the worst-case mean-squared error of the
linearized estimator `\tau_L(\hat{\theta}_W)` over `b \in \mathcal{B}(B)`. -/
theorem mseProportionalRegret_eq_worstCaseMSE_ratio
    (hWset : IsFeasibleWeightSet Λ D Wset) {θ : EuclideanSpace ℝ (Fin p)}
    (μ : (d : ExperimentDesign p_o p_e) → ℝ →
      EuclideanSpace ℝ (Fin p_o) → Measure (EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)))
    (hμ : ∀ d ∈ D, ∀ B : ℝ, 0 ≤ B → ∀ b ∈ uncertaintyBall C B,
      IsReportedEstimateLaw (Λ d.experiments) d.cov θ b (μ d B b))
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    mseProportionalRegret C Λ D Wset (gradient τ θ₀) d W =
      ⨆ (B : ℝ) (_ : 0 ≤ B),
        regretRatio
          (sSup ((fun b ↦ ∫ s,
            (linearizedTarget τ θ₀ (linearEstimatorThetaHat (Λ d.experiments) W s) -
              linearizedTarget τ θ₀ θ) ^ 2 ∂(μ d B b)) '' uncertaintyBall C B))
          (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d',
            r = sSup ((fun b ↦ ∫ s,
              (linearizedTarget τ θ₀ (linearEstimatorThetaHat (Λ d'.experiments) W' s) -
                linearizedTarget τ θ₀ θ) ^ 2 ∂(μ d' B b)) '' uncertaintyBall C B) }) :=
  iSup_congr fun B ↦ iSup_congr fun hB ↦ by
    have hwc : ∀ d' ∈ D, ∀ W' ∈ Wset d',
        sSup ((fun b ↦ ∫ s,
          (linearizedTarget τ θ₀ (linearEstimatorThetaHat (Λ d'.experiments) W' s) -
            linearizedTarget τ θ₀ θ) ^ 2 ∂(μ d' B b)) '' uncertaintyBall C B) =
          riskCurve C d'.cov (linearEstimatorWeights (Λ d'.experiments) W' (gradient τ θ₀)) B :=
      fun d' hd' W' hW' ↦ by
        have hWadm := hWset.1 d' hd' W' hW'
        simp_rw [fun s ↦ linearizedTarget_eq_add_inner τ θ₀
          (linearEstimatorThetaHat (Λ d'.experiments) W' s), linearEstimator_inner_eq hWadm]
        exact linear_risk_curve_eq C B (μ d' B) (hμ d' hd' B hB) τ θ₀
          (linearEstimatorWeights (Λ d'.experiments) W' (gradient τ θ₀))
          (linearEstimatorWeights_transpose_mulVec hWadm (gradient τ θ₀))
    rw [hwc d hd W hW, oracleMinRisk_def, sInf_design_congr D Wset hwc]

end ProportionalRegretTheorems

/-! ### Multivalued estimands -/

section MultivaluedEstimands

variable {p_o p p_e q : ℕ}

/-- Gain matrix `\Gamma_{\mathcal{E}}(W) = (\Lambda_{\mathcal{E}}^\top W
\Lambda_{\mathcal{E}})^{-1} \Lambda_{\mathcal{E}}^\top W` mapping reported estimates
`\tilde{S}_{\mathcal{E}, \Sigma}` to `\hat{\theta}_W`. -/
noncomputable def gainMatrixMV {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) :
    Matrix (Fin p) (Fin p_o ⊕ E) ℝ := (Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W

lemma gainMatrixMV_def {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) :
    gainMatrixMV Λ_E W = (Λ_Eᵀ * W * Λ_E)⁻¹ * Λ_Eᵀ * W := rfl

/-- Left-inverse identity `\Gamma_{\mathcal{E}}(W) \Lambda_{\mathcal{E}} = I_p` for any
admissible weighting matrix `W`. -/
lemma gainMatrixMV_mul {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hW : IsAdmissibleWeightMatrix Λ_E W) : gainMatrixMV Λ_E W * Λ_E = 1 := by
  rw [gainMatrixMV_def, Matrix.mul_assoc _ W Λ_E, Matrix.mul_assoc _ Λ_Eᵀ _,
    ← Matrix.mul_assoc Λ_Eᵀ]
  exact Matrix.nonsing_inv_mul _ hW.2

variable (C : UncertaintySet p_o)
  (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
  (D : Set (ExperimentDesign p_o p_e))
  (Wset : (d : ExperimentDesign p_o p_e) →
    Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
  (Ω : Matrix (Fin q) (Fin p) ℝ)

/-- Multivalued oracle minimum risk `R^*(B) = \inf_{d \in \mathcal{D}, W \in \mathcal{W}(d)}
R_B(d, \Gamma_{\mathcal{E}}(W))`. -/
noncomputable def oracleMinRiskMV (B : ℝ) : ℝ := sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
  r = riskCurveMV C d.cov Ω (gainMatrixMV (Λ d.experiments) W) B }

lemma oracleMinRiskMV_def (B : ℝ) : oracleMinRiskMV C Λ D Wset Ω B = sInf { r : ℝ | ∃ d ∈ D,
    ∃ W ∈ Wset d, r = riskCurveMV C d.cov Ω (gainMatrixMV (Λ d.experiments) W) B } := rfl

/-- Multivalued minimum achievable variance `\alpha^\star = \inf_{d \in \mathcal{D},
W \in \mathcal{W}(d)} \alpha(d, \Gamma_{\mathcal{E}}(W))`. -/
noncomputable def alphaStarMV : ℝ := oracleMinRiskMV C Λ D Wset Ω 0

lemma alphaStarMV_def : alphaStarMV C Λ D Wset Ω = oracleMinRiskMV C Λ D Wset Ω 0 := rfl

lemma alphaStarMV_eq_sInf : alphaStarMV C Λ D Wset Ω =
    sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
      r = alphaVarMV d.cov Ω (gainMatrixMV (Λ d.experiments) W) } := by
  rw [alphaStarMV_def, oracleMinRiskMV_def]; congr 1; ext r; simp [riskCurveMV_def]

/-- Multivalued minimum achievable sensitivity `\beta^\star = \inf_{d \in \mathcal{D},
W \in \mathcal{W}(d)} \beta(d, \Gamma_{\mathcal{E}}(W))`. -/
noncomputable def betaStarMV : ℝ := sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
  r = betaSensMV C Ω (gainMatrixMV (Λ d.experiments) W) }

lemma betaStarMV_def : betaStarMV C Λ D Wset Ω = sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
    r = betaSensMV C Ω (gainMatrixMV (Λ d.experiments) W) } := rfl

/-- Multivalued worst-case proportional regret `\mathcal{R}^{\mathrm{MSE}}(d, W) =
\sup_{B \ge 0} \mathrm{regretRatio}(R_B(d, \Gamma_{\mathcal{E}}(W)), R^*(B))`. -/
noncomputable def mseProportionalRegretMV (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) : ℝ≥0∞ :=
  ⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio
    (riskCurveMV C d.cov Ω (gainMatrixMV (Λ d.experiments) W) B)
    (oracleMinRiskMV C Λ D Wset Ω B)

lemma mseProportionalRegretMV_def (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) :
    mseProportionalRegretMV C Λ D Wset Ω d W = ⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio
      (riskCurveMV C d.cov Ω (gainMatrixMV (Λ d.experiments) W) B)
      (oracleMinRiskMV C Λ D Wset Ω B) := rfl

end MultivaluedEstimands

section MultivaluedEstimandsTheorems

variable {p_o p p_e q : ℕ}

/-- Uniform strictly positive lower bound on the multivalued variance functional
`\alpha(\mathcal{E}, \Sigma, \Omega, \Gamma)` over all feasible designs and left-inverses
`\Gamma` of `\Lambda_{\mathcal{E}}` whenever `\Omega \neq 0`. -/
lemma alphaVarMV_uniform_lower_bound
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {Ω : Matrix (Fin q) (Fin p) ℝ} (hΩ : Ω ≠ 0) :
    ∃ c > 0, ∀ d ∈ D, ∀ Γ : Matrix (Fin p) (Fin p_o ⊕ d.experiments) ℝ,
      Γ * Λ d.experiments = 1 → c ≤ alphaVarMV d.cov Ω Γ := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hD.exists_uniform_alpha_lower_bound
  obtain ⟨j₀, k₀, hj₀k₀⟩ : ∃ j₀ k₀, Ω j₀ k₀ ≠ 0 := by by_contra! h; exact hΩ (Matrix.ext h)
  have hsum_pos : 0 < ∑ j : Fin q, ‖WithLp.toLp 2 (Ω j)‖ ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, by positivity⟩⟩
  refine ⟨c₀ * ∑ j : Fin q, ‖WithLp.toLp 2 (Ω j)‖ ^ 2, mul_pos hc₀_pos hsum_pos, fun d hd Γ hΓ ↦ ?_⟩
  rw [alphaVarMV_eq_sum_alphaVar, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ hc₀ d hd _ _ ?_
  have hΩΓΛ : Ω * Γ * Λ d.experiments = Ω := by rw [Matrix.mul_assoc, hΓ, Matrix.mul_one]
  ext k; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using
    congrFun (congrFun hΩΓΛ j) k

variable (C : UncertaintySet p_o)
  {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
  {D : Set (ExperimentDesign p_o p_e)}
  {Wset : (d : ExperimentDesign p_o p_e) →
    Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)}

/-- Strict positivity of the multivalued minimum variance `\alpha^\star` when `\Omega \neq 0`. -/
lemma alphaStarMV_pos (hD : IsFeasibleDesignSet Λ D) (hWset : IsFeasibleWeightSet Λ D Wset)
    {Ω : Matrix (Fin q) (Fin p) ℝ} (hΩ : Ω ≠ 0) : 0 < alphaStarMV C Λ D Wset Ω := by
  obtain ⟨c, hc_pos, hc⟩ := alphaVarMV_uniform_lower_bound hD hΩ
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2; rw [alphaStarMV_eq_sInf]
  exact lt_of_lt_of_le hc_pos (le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ fun _ ⟨d, hd, W, hW, hr⟩ ↦
    hr ▸ hc d hd _ (gainMatrixMV_mul (hWset.1 d hd W hW)))

/-- Minimax proportional regret characterization for multivalued estimands: for any feasible
design `d \in \mathcal{D}`, admissible weighting matrix `W \in \mathcal{W}(d)`, and nonzero
Jacobian `\Omega \neq 0`, the multivalued proportional regret equals the maximum of the
multivalued variance regret and bias regret. -/
theorem multivalued_mseProportionalRegret_eq_max
    (hD : IsFeasibleDesignSet Λ D) (hWset : IsFeasibleWeightSet Λ D Wset)
    {Ω : Matrix (Fin q) (Fin p) ℝ} (hΩ : Ω ≠ 0)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    mseProportionalRegretMV C Λ D Wset Ω d W = max
      (regretRatio (alphaVarMV d.cov Ω (gainMatrixMV (Λ d.experiments) W))
        (alphaStarMV C Λ D Wset Ω))
      (regretRatio (betaSensMV C Ω (gainMatrixMV (Λ d.experiments) W))
        (betaStarMV C Λ D Wset Ω)) := by
  have h := iSup_nonneg_riskPair_eq_max D Wset
    (fun d' W' ↦ alphaVarMV d'.cov Ω (gainMatrixMV (Λ d'.experiments) W'))
    (fun d' W' ↦ betaSensMV C Ω (gainMatrixMV (Λ d'.experiments) W'))
    (fun d' hd' _ _ ↦ ⟨alphaVarMV_nonneg (hD.cov_posSemidef hd') _ _, betaSensMV_nonneg C _ _⟩)
    (by rw [← alphaStarMV_eq_sInf C]; exact alphaStarMV_pos C hD hWset hΩ) hd hW
  rw [← alphaStarMV_eq_sInf C, ← betaStarMV_def] at h
  exact (iSup_congr fun B ↦ iSup_congr fun _ ↦ by
    rw [riskCurveMV_def, oracleMinRiskMV_def]; simp_rw [riskCurveMV_def]).trans h

/-- Bridge between `mseProportionalRegretMV` and the worst-case multivariate mean-squared error
of `\tau_L(\hat{\theta}_W)` over `b \in \mathcal{B}(B)`. -/
theorem multivalued_mseProportionalRegret_eq_worstCaseMSE_ratio
    (hWset : IsFeasibleWeightSet Λ D Wset) {θ : EuclideanSpace ℝ (Fin p)}
    (μ : (d : ExperimentDesign p_o p_e) → ℝ →
      EuclideanSpace ℝ (Fin p_o) → Measure (EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)))
    (hμ : ∀ d ∈ D, ∀ B : ℝ, 0 ≤ B → ∀ b ∈ uncertaintyBall C B,
      IsReportedEstimateLaw (Λ d.experiments) d.cov θ b (μ d B b))
    (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin p))
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    mseProportionalRegretMV C Λ D Wset (jacobianMatrix τ θ₀) d W =
      ⨆ (B : ℝ) (_ : 0 ≤ B),
        regretRatio
          (sSup ((fun b ↦ ∫ s,
            ‖linearizedTargetMV τ θ₀ (linearEstimatorThetaHat (Λ d.experiments) W s) -
              linearizedTargetMV τ θ₀ θ‖ ^ 2 ∂(μ d B b)) '' uncertaintyBall C B))
          (sInf { r : ℝ | ∃ d' ∈ D, ∃ W' ∈ Wset d',
            r = sSup ((fun b ↦ ∫ s,
              ‖linearizedTargetMV τ θ₀ (linearEstimatorThetaHat (Λ d'.experiments) W' s) -
                linearizedTargetMV τ θ₀ θ‖ ^ 2 ∂(μ d' B b)) '' uncertaintyBall C B) }) :=
  iSup_congr fun B ↦ iSup_congr fun hB ↦ by
    have hwc : ∀ d' ∈ D, ∀ W' ∈ Wset d',
        sSup ((fun b ↦ ∫ s,
          ‖linearizedTargetMV τ θ₀ (linearEstimatorThetaHat (Λ d'.experiments) W' s) -
            linearizedTargetMV τ θ₀ θ‖ ^ 2 ∂(μ d' B b)) '' uncertaintyBall C B) =
          riskCurveMV C d'.cov (jacobianMatrix τ θ₀) (gainMatrixMV (Λ d'.experiments) W') B :=
      fun d' hd' W' hW' ↦ by
        have hWadm := hWset.1 d' hd' W' hW'
        simp_rw [fun s ↦ show linearizedTargetMV τ θ₀
            (linearEstimatorThetaHat (Λ d'.experiments) W' s) =
            (τ θ₀ - WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ θ₀.ofLp)) +
              WithLp.toLp 2 ((jacobianMatrix τ θ₀ * gainMatrixMV (Λ d'.experiments) W') *ᵥ s.ofLp)
          from by rw [linearizedTargetMV_eq_add_mulVec, ← Matrix.mulVec_mulVec]; rfl]
        exact multivariate_risk_curve_eq C hB (μ d' B) (hμ d' hd' B hB) τ θ₀
          (gainMatrixMV (Λ d'.experiments) W') (gainMatrixMV_mul hWadm)
    rw [hwc d hd W hW, oracleMinRiskMV_def, sInf_design_congr D Wset hwc]

end MultivaluedEstimandsTheorems

/-! ### Direct parameter estimation under `\ell_\infty` uncertainty -/

section DirectEstimation

variable {p_o p : ℕ}

/-- Closed `\ell_\infty` unit ball `\mathcal{C} = \{u \in \mathbb{R}^{p_o} : \|u\|_\infty \le 1\}`
as a compact convex symmetric uncertainty set containing the origin. -/
def linfUncertaintySet (p_o : ℕ) : UncertaintySet p_o where
  carrier := { u : EuclideanSpace ℝ (Fin p_o) | ∀ i : Fin p_o, |u i| ≤ 1 }
  isCompact := (by
    ext u; simp only [mem_ofPred_eq, mem_image, mem_pi, mem_univ, mem_Icc, forall_const, abs_le]
    exact ⟨fun hu ↦ ⟨u.ofLp, hu, rfl⟩, fun ⟨f, hf, hfu⟩ ↦ hfu ▸ hf⟩ :
    { u : EuclideanSpace ℝ (Fin p_o) | ∀ i : Fin p_o, |u i| ≤ 1 } =
      WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin p_o ↦ Set.Icc (-1 : ℝ) 1)) ▸
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  convex := fun u hu v hv a b ha hb hab i ↦ by
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    have h1 : |a * u i + b * v i| ≤ a * |u i| + b * |v i| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    nlinarith [hu i, hv i]
  zero_mem := fun _ ↦ by simp

@[simp, grind =]
lemma mem_linfUncertaintySet_iff (p_o : ℕ) (u : EuclideanSpace ℝ (Fin p_o)) :
    u ∈ linfUncertaintySet p_o ↔ ∀ i : Fin p_o, |u i| ≤ 1 := Iff.rfl

/-- Exact formula for the squared dual seminorm under the `\ell_\infty` unit ball:
`\|v\|_*^2 = (\sum_{i=1}^{p_o} |v_i|)^2`. -/
lemma dualSeminormSq_linfUncertaintySet (p_o : ℕ) (v : EuclideanSpace ℝ (Fin p_o)) :
    dualSeminormSq (linfUncertaintySet p_o) v = (∑ i : Fin p_o, |v i|) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin p_o) := WithLp.toLp 2 fun i ↦ if 0 ≤ v i then (1 : ℝ) else -1
  have hu_inner : ⟪v, u⟫ = ∑ i : Fin p_o, |v i| := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [u]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  refine le_antisymm ?_ (hu_inner ▸ inner_sq_le_dualSeminormSq (linfUncertaintySet p_o) v
    fun i ↦ by dsimp only [u]; split_ifs <;> simp)
  refine csSup_le ((linfUncertaintySet p_o).nonempty.image _) ?_; rintro _ ⟨w, hw, rfl⟩
  have habs : |⟪v, w⟫| ≤ ∑ i : Fin p_o, |v i| := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc |∑ i : Fin p_o, w i * v i| ≤ ∑ i : Fin p_o, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin p_o, |w i| * |v i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin p_o, 1 * |v i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ((mem_linfUncertaintySet_iff p_o w).1 hw i) (abs_nonneg _)
      _ = ∑ i : Fin p_o, |v i| := by simp
  dsimp only; rw [← sq_abs ⟪v, w⟫]; gcongr

/-- Weight vector `a \in \mathbb{R}^{p + |\mathcal{E}|}` for the direct parameter estimator
`\hat{\theta}_{W, j} = (1 - W_j) S_j^{\mathrm{exp}} + W_j S_j^{\mathrm{obs}}` (`j \in \mathcal{E}`)
and `\hat{\theta}_{W, j} = S_j^{\mathrm{obs}}` (`j \notin \mathcal{E}`). -/
noncomputable def directWeightEstimator (E : Finset (Fin p))
    (W : Fin p → ℝ) (ω : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p ⊕ E) :=
  WithLp.toLp 2 (Sum.elim
    (fun j : Fin p ↦ if j ∈ E then W j * ω j else ω j) (fun j : E ↦ (1 - W j.1) * ω j.1))

lemma directWeightEstimator_def (E : Finset (Fin p)) (W : Fin p → ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) : directWeightEstimator E W ω = WithLp.toLp 2 (Sum.elim
      (fun j : Fin p ↦ if j ∈ E then W j * ω j else ω j)
      (fun j : E ↦ (1 - W j.1) * ω j.1)) := rfl

@[simp, grind =]
lemma directWeightEstimator_apply_inl (E : Finset (Fin p))
    (W : Fin p → ℝ) (ω : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    directWeightEstimator E W ω (Sum.inl j) = if j ∈ E then W j * ω j else ω j := rfl

@[simp, grind =]
lemma directWeightEstimator_apply_inr (E : Finset (Fin p))
    (W : Fin p → ℝ) (ω : EuclideanSpace ℝ (Fin p)) (j : E) :
    directWeightEstimator E W ω (Sum.inr j) = (1 - W j.1) * ω j.1 := rfl

/-- Exact sensitivity formula for the direct parameter estimator under `\ell_\infty` uncertainty:
`\beta(\mathcal{E}, a) = (\sum_{j \notin \mathcal{E}} |\omega_j| +
\sum_{j' \in \mathcal{E}} W_{j'} |\omega_{j'}|)^2` when `W_{j'} \ge 0` for `j' \in \mathcal{E}`. -/
theorem betaSens_directWeightEstimator (E : Finset (Fin p))
    {W : Fin p → ℝ} (hW : ∀ j ∈ E, 0 ≤ W j) (ω : EuclideanSpace ℝ (Fin p)) :
    betaSens (linfUncertaintySet p) (directWeightEstimator E W ω) =
      ((∑ j ∈ Finset.univ \ E, |ω j|) + ∑ j' ∈ E, W j' * |ω j'|) ^ 2 := by
  rw [betaSens_def, dualSeminormSq_linfUncertaintySet, ← Finset.sum_sdiff (Finset.subset_univ E)]
  congr 2 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_
  · simp [obsPart_apply, (Finset.mem_sdiff.1 hj).2]
  · simp [obsPart_apply, hj, abs_mul, abs_of_nonneg (hW j hj)]

/-- Special case of `betaSens_directWeightEstimator` when experimental coordinates receive full
weight (`W_{j'} = 0` for all `j' \in \mathcal{E}`), reducing sensitivity to
`(\sum_{j \notin \mathcal{E}} |\omega_j|)^2`. -/
theorem betaSens_directWeightEstimator_zero (E : Finset (Fin p))
    {W : Fin p → ℝ} (hW : ∀ j ∈ E, W j = 0) (ω : EuclideanSpace ℝ (Fin p)) :
    betaSens (linfUncertaintySet p) (directWeightEstimator E W ω) =
      (∑ j ∈ Finset.univ \ E, |ω j|) ^ 2 := by
  rw [betaSens_directWeightEstimator E (fun j hj ↦ by rw [hW j hj]),
    show ∑ j' ∈ E, W j' * |ω j'| = 0 from
      Finset.sum_eq_zero fun j' hj' ↦ by rw [hW j' hj', zero_mul], add_zero]

/-- Direct-estimation design matrix `\Lambda_{\mathcal{E}}` whose observational block is `I_p`
and whose experimental block selects coordinates in `\mathcal{E}`. -/
def directDesignMatrix (E : Finset (Fin p)) : Matrix (Fin p ⊕ E) (Fin p) ℝ := Matrix.of
  (Sum.elim (fun i k : Fin p ↦ if i = k then 1 else 0) (fun j k ↦ if j.1 = k then 1 else 0))

/-- Diagonal weighting matrix on `\mathbb{R}^{p + |\mathcal{E}|}` realizing
`directWeightEstimator E W \omega` within the general linear-estimator class. -/
def directWeightMatrix (E : Finset (Fin p)) (W : Fin p → ℝ) : Matrix (Fin p ⊕ E) (Fin p ⊕ E) ℝ :=
  Matrix.diagonal (Sum.elim (fun j : Fin p ↦ if j ∈ E then W j else 1) (fun j : E ↦ 1 - W j.1))

lemma isAdmissibleWeightMatrix_directWeightMatrix (E : Finset (Fin p))
    {W : Fin p → ℝ} (hW : ∀ j ∈ E, W j ∈ Set.Icc 0 1) :
    IsAdmissibleWeightMatrix (directDesignMatrix E) (directWeightMatrix E W) := by
  classical
  refine ⟨Matrix.PosSemidef.diagonal (fun r ↦ match r with
    | Sum.inl j => by
        simp only [Pi.zero_apply, Sum.elim_inl]
        split_ifs with hj <;> [exact (hW j hj).1; exact zero_le_one]
    | Sum.inr j => sub_nonneg.2 (hW j.1 j.2).2), ?_⟩
  suffices h : (directDesignMatrix E)ᵀ * directWeightMatrix E W * directDesignMatrix E = 1 by
    rw [h, Matrix.det_one]; exact isUnit_one
  ext k l
  have h1 : (∑ x : Fin p, directDesignMatrix E (Sum.inl x) k *
      (if x ∈ E then W x else 1) * directDesignMatrix E (Sum.inl x) l) =
      if k = l then (if k ∈ E then W k else 1) else 0 :=
    (Finset.sum_eq_single k (fun x _ hx ↦ by simp [directDesignMatrix, hx])
      (by simp)).trans (by simp [directDesignMatrix, eq_comm])
  have h2 : (∑ x : E, directDesignMatrix E (Sum.inr x) k *
      (1 - W x.1) * directDesignMatrix E (Sum.inr x) l) =
      if k = l then (if k ∈ E then 1 - W k else 0) else 0 := by
    by_cases hk : k ∈ E
    · exact (Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb ↦ by
        have e : b.1 ≠ k := fun h ↦ hb (Subtype.ext h); simp [directDesignMatrix, e])
        (by simp)).trans (by simp [directDesignMatrix, hk, eq_comm])
    · exact (Finset.sum_eq_zero fun b _ ↦ by
        have e : b.1 ≠ k := fun h ↦ hk (h ▸ b.2); simp [directDesignMatrix, e]).trans
        (by simp [hk])
  have hmul : ((directDesignMatrix E)ᵀ * directWeightMatrix E W * directDesignMatrix E) k l =
      (∑ x : Fin p, directDesignMatrix E (Sum.inl x) k *
        (if x ∈ E then W x else 1) * directDesignMatrix E (Sum.inl x) l) +
      ∑ x : E, directDesignMatrix E (Sum.inr x) k *
        (1 - W x.1) * directDesignMatrix E (Sum.inr x) l := by
    simp [Matrix.mul_apply, directWeightMatrix, Matrix.diagonal_apply, mul_assoc]
  rw [hmul, Matrix.one_apply, h1, h2]; split_ifs <;> ring

end DirectEstimation

end Papers.arxiv_2510_23434
