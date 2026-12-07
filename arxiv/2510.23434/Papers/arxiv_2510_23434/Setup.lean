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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Experimental Design with Observational Evidence: Setup, Risk Curve, and Target Linearization

This module establishes the foundational mathematical carriers, assumptions, and
variance-sensitivity risk identities for combining experimental and potentially biased observational
evidence (`arXiv:2510.23434v6`, Section 2):

1. **Designs, coordinate embeddings, and reported-estimate laws**:
   `ExperimentDesign` pairs a finite subset of selected experiments
   `\mathcal{E} \subseteq \{1, \dots, p_e\}` with a joint covariance matrix `\Sigma` on
   `\mathbb{R}^{p_o + |\mathcal{E}|}` (indexed by `Fin p_o ⊕ experiments`). `embedBias`,
   `obsPart`, `expPart`, and `meanVec` decompose combined vectors into observational and
   experimental blocks. `IsReportedEstimateLaw` and `IsReportedEstimateRV` formalize the moment
   conditions `\mathbb{E}[\tilde{S}_{\mathcal{E}, \Sigma}] - \Lambda_{\mathcal{E}} \theta =
   (b, 0)` and `\mathrm{Cov}(\tilde{S}_{\mathcal{E}, \Sigma}) = \Sigma`.
2. **Feasible design families and target linearization**:
   `IsFeasibleDesignSet` encodes uniform positive-definite eigenvalue bounds
   `\underline{\lambda} I \preceq \Sigma \preceq \overline{\lambda} I`, full column rank of
   `\Lambda_{\mathcal{E}}`, and uniform operator norm bounds
   `\|\Lambda_{\mathcal{E}}\|_{\mathrm{op}} \le U`. `linearizedTarget` and `linearizedTargetMV`
   formalize first-order Taylor approximations `\tau_L(\theta)` for scalar and multivalued
   estimands.
3. **Uncertainty sets, dual sensitivity seminorm, and risk curve**:
   `UncertaintySet` bundles compact convex sets `\mathcal{C} \subseteq \mathbb{R}^{p_o}` containing
   `0`, with scaled ambiguity sets `uncertaintyBall C B = B \mathcal{C}`. `dualSeminormSq`
   (`\|v\|_*^2 = \sup_{u \in \mathcal{C}} \langle v, u \rangle^2`), `alphaVar`, `betaSens`, and
   `riskCurve` (`R_B = \alpha + B^2 \beta`) are equipped with convexity, continuity, attainment,
   coercivity, and exact worst-case MSE identities (`linear_risk_curve_eq` and
   `multivariate_risk_curve_eq`).

## Main declarations

* `Papers.arxiv_2510_23434.ExperimentDesign`, `Papers.arxiv_2510_23434.embedBias`,
  `Papers.arxiv_2510_23434.obsPart`, `Papers.arxiv_2510_23434.expPart`,
  `Papers.arxiv_2510_23434.meanVec`.
* `Papers.arxiv_2510_23434.UncertaintySet`, `Papers.arxiv_2510_23434.uncertaintyBall`,
  `Papers.arxiv_2510_23434.dualSeminormSq`, `Papers.arxiv_2510_23434.alphaVar`,
  `Papers.arxiv_2510_23434.betaSens`, `Papers.arxiv_2510_23434.riskCurve`.
* `Papers.arxiv_2510_23434.alphaVarMV`, `Papers.arxiv_2510_23434.betaSensMV`,
  `Papers.arxiv_2510_23434.riskCurveMV`.
* `Papers.arxiv_2510_23434.IsReportedEstimateLaw`,
  `Papers.arxiv_2510_23434.IsReportedEstimateRV`,
  `Papers.arxiv_2510_23434.IsFeasibleDesignSet`,
  `Papers.arxiv_2510_23434.linearizedTarget`, `Papers.arxiv_2510_23434.jacobianMatrix`,
  `Papers.arxiv_2510_23434.linearizedTargetMV`.
* `Papers.arxiv_2510_23434.linear_risk_curve_eq`,
  `Papers.arxiv_2510_23434.multivariate_risk_curve_eq`.

## Source correspondence

* `paper_v3.tex` (`arXiv:2510.23434v6`):
  - Assumption `\ref{ass:1a}`: `IsReportedEstimateLaw`, `IsReportedEstimateRV`.
  - Assumption `\ref{ass:constraint_set}`: `IsFeasibleDesignSet`.
  - Assumption `\ref{ass:linearity}`: `linearizedTarget`, `linearizedTarget_eq_add_inner`.
  - Definition `\ref{defn:uncertainty_set}`: `UncertaintySet`, `uncertaintyBall`.
  - Definition `\ref{defn:variance_regret}`: `dualSeminormSq`, `alphaVar`, `betaSens`, `riskCurve`.
  - Equation `\eqref{eqn:linear_risk_curve}`: `linear_risk_curve_eq`.
  - Section `\ref{sec:multivalued_estimands}` Eqs. `\eqref{eqn:MSE_multivalued}`–
    `\eqref{eqn:alpha_multivalued}`: `alphaVarMV`, `betaSensMV`, `riskCurveMV`,
    `multivariate_risk_curve_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_23434

/-! ### Designs, coordinate embeddings, and block projections -/

/-- An experimental design `(\mathcal{E}, \Sigma)` consisting of a finite subset of selected
experiments `\mathcal{E} \subseteq \{1, \dots, p_e\}` and a joint variance-covariance matrix
`\Sigma` of size `(p_o + |\mathcal{E}|) \times (p_o + |\mathcal{E}|)`. -/
@[ext]
structure ExperimentDesign (p_o p_e : ℕ) where
  /-- Subset of candidate experiments included in the design. -/
  experiments : Finset (Fin p_e)
  /-- Joint variance-covariance matrix of observational and experimental estimates. -/
  cov : Matrix (Fin p_o ⊕ experiments) (Fin p_o ⊕ experiments) ℝ

section Embeddings

variable {p_o p p_e : ℕ}

/-- Embed an observational bias vector `b \in \mathbb{R}^{p_o}` into
`\mathbb{R}^{p_o + |\mathcal{E}|}` by padding the experimental coordinates with zeros. -/
def embedBias (E : Finset (Fin p_e)) (b : EuclideanSpace ℝ (Fin p_o)) :
    EuclideanSpace ℝ (Fin p_o ⊕ E) :=
  WithLp.toLp 2 (Sum.elim b 0)

lemma embedBias_def (E : Finset (Fin p_e)) (b : EuclideanSpace ℝ (Fin p_o)) :
    embedBias E b = WithLp.toLp 2 (Sum.elim b 0) := rfl

@[simp, grind =]
lemma embedBias_apply_inl (E : Finset (Fin p_e)) (b : EuclideanSpace ℝ (Fin p_o)) (i : Fin p_o) :
    embedBias E b (Sum.inl i) = b i := rfl

@[simp, grind =]
lemma embedBias_apply_inr (E : Finset (Fin p_e)) (b : EuclideanSpace ℝ (Fin p_o)) (j : E) :
    embedBias E b (Sum.inr j) = 0 := rfl

@[simp]
lemma embedBias_zero (E : Finset (Fin p_e)) :
    embedBias E (0 : EuclideanSpace ℝ (Fin p_o)) = 0 := by
  ext x
  cases x <;> simp

lemma embedBias_add (E : Finset (Fin p_e)) (b₁ b₂ : EuclideanSpace ℝ (Fin p_o)) :
    embedBias E (b₁ + b₂) = embedBias E b₁ + embedBias E b₂ := by
  ext x
  cases x <;> simp

lemma embedBias_smul (E : Finset (Fin p_e)) (c : ℝ) (b : EuclideanSpace ℝ (Fin p_o)) :
    embedBias E (c • b) = c • embedBias E b := by
  ext x
  cases x <;> simp

/-- Extract the observational block `a_{1:p_o} \in \mathbb{R}^{p_o}` of a weight vector
`a \in \mathbb{R}^{p_o + |\mathcal{E}|}`. -/
def obsPart {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    EuclideanSpace ℝ (Fin p_o) :=
  WithLp.toLp 2 (fun i ↦ a (Sum.inl i))

lemma obsPart_def {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    obsPart a = WithLp.toLp 2 (fun i ↦ a (Sum.inl i)) := rfl

@[simp, grind =]
lemma obsPart_apply {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (i : Fin p_o) :
    obsPart a i = a (Sum.inl i) := rfl

@[simp]
lemma obsPart_zero {E : Finset (Fin p_e)} :
    obsPart (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) = 0 := by
  ext i
  simp

@[simp]
lemma obsPart_add {E : Finset (Fin p_e)} (a₁ a₂ : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    obsPart (a₁ + a₂) = obsPart a₁ + obsPart a₂ := by
  ext i
  simp

@[simp]
lemma obsPart_smul {E : Finset (Fin p_e)} (c : ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    obsPart (c • a) = c • obsPart a := by
  ext i
  simp

@[simp]
lemma obsPart_embedBias (E : Finset (Fin p_e)) (b : EuclideanSpace ℝ (Fin p_o)) :
    obsPart (embedBias E b) = b := by
  ext i
  simp

/-- Continuous linear map extracting the observational block `a_{1:p_o}`. -/
noncomputable def obsPartCLM (E : Finset (Fin p_e)) :
    EuclideanSpace ℝ (Fin p_o ⊕ E) →L[ℝ] EuclideanSpace ℝ (Fin p_o) :=
  LinearMap.toContinuousLinearMap
    { toFun := obsPart
      map_add' := obsPart_add
      map_smul' := obsPart_smul }

@[simp]
lemma obsPartCLM_apply {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    obsPartCLM E a = obsPart a := rfl

@[fun_prop]
lemma continuous_obsPart {E : Finset (Fin p_e)} :
    Continuous (obsPart (p_o := p_o) (E := E)) :=
  (obsPartCLM E).continuous

/-- Extract the experimental block `a_{\mathrm{exp}} \in \mathbb{R}^{|\mathcal{E}|}` of a
weight vector `a \in \mathbb{R}^{p_o + |\mathcal{E}|}`. -/
def expPart {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun j ↦ a (Sum.inr j))

lemma expPart_def {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    expPart a = WithLp.toLp 2 (fun j ↦ a (Sum.inr j)) := rfl

@[simp, grind =]
lemma expPart_apply {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (j : E) :
    expPart a j = a (Sum.inr j) := rfl

@[simp]
lemma expPart_zero {E : Finset (Fin p_e)} :
    expPart (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) = 0 := by
  ext j
  simp

@[simp]
lemma expPart_add {E : Finset (Fin p_e)} (a₁ a₂ : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    expPart (a₁ + a₂) = expPart a₁ + expPart a₂ := by
  ext j
  simp

@[simp]
lemma expPart_smul {E : Finset (Fin p_e)} (c : ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    expPart (c • a) = c • expPart a := by
  ext j
  simp

/-- Inner product of any vector `a` with an embedded observational bias `embedBias E b` equals
the inner product `⟪obsPart a, b⟫`. -/
@[simp]
lemma inner_embedBias_eq_inner_obsPart {E : Finset (Fin p_e)}
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (b : EuclideanSpace ℝ (Fin p_o)) :
    ⟪a, embedBias E b⟫ = ⟪obsPart a, b⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, embedBias_apply_inl, embedBias_apply_inr,
    inner_zero_right, Finset.sum_const_zero, add_zero, obsPart_apply]

/-- Mean vector `\Lambda_{\mathcal{E}} \theta + (b, 0_{|\mathcal{E}|})^\top` of the reported
estimate vector `\tilde{S}_{\mathcal{E}, \Sigma}`. -/
def meanVec (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (E : Finset (Fin p_e)) (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o)) :
    EuclideanSpace ℝ (Fin p_o ⊕ E) :=
  WithLp.toLp 2 ((Λ E) *ᵥ θ.ofLp) + embedBias E b

lemma meanVec_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (E : Finset (Fin p_e)) (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o)) :
    meanVec Λ E θ b = WithLp.toLp 2 ((Λ E) *ᵥ θ.ofLp) + embedBias E b := rfl

@[simp, grind =]
lemma meanVec_apply_inl (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (E : Finset (Fin p_e)) (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o))
    (i : Fin p_o) :
    meanVec Λ E θ b (Sum.inl i) = ((Λ E) *ᵥ θ.ofLp) (Sum.inl i) + b i := rfl

@[simp, grind =]
lemma meanVec_apply_inr (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (E : Finset (Fin p_e)) (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o))
    (j : E) :
    meanVec Λ E θ b (Sum.inr j) = ((Λ E) *ᵥ θ.ofLp) (Sum.inr j) := by
  simp [meanVec]

lemma inner_meanVec_eq {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (θ : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p_o)) :
    ⟪a, WithLp.toLp 2 (Λ_E *ᵥ θ.ofLp) + embedBias E b⟫ =
      ⟪WithLp.toLp 2 (Λ_Eᵀ *ᵥ a.ofLp), θ⟫ + ⟪obsPart a, b⟫ := by
  rw [inner_add_right, inner_embedBias_eq_inner_obsPart]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
    transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Embeddings

/-! ### Uncertainty sets and dual sensitivity seminorm -/

/-- A compact, convex uncertainty set `\mathcal{C} \subseteq \mathbb{R}^{p_o}` containing `0`. -/
@[ext]
structure UncertaintySet (p_o : ℕ) where
  /-- Underlying subset of `\mathbb{R}^{p_o}`. -/
  carrier : Set (EuclideanSpace ℝ (Fin p_o))
  /-- Compactness of `\mathcal{C}`. -/
  isCompact : IsCompact carrier
  /-- Convexity of `\mathcal{C}`. -/
  convex : Convex ℝ carrier
  /-- Origin membership `0 \in \mathcal{C}`. -/
  zero_mem : (0 : EuclideanSpace ℝ (Fin p_o)) ∈ carrier

namespace UncertaintySet

instance {p_o : ℕ} : SetLike (UncertaintySet p_o) (EuclideanSpace ℝ (Fin p_o)) where
  coe := UncertaintySet.carrier
  coe_injective C₁ C₂ h := by
    cases C₁
    cases C₂
    congr

/-- Symmetry `\mathcal{C} = -\mathcal{C}` of an uncertainty set. -/
def IsSymmetric {p_o : ℕ} (C : UncertaintySet p_o) : Prop :=
  ∀ u ∈ C, -u ∈ C

lemma isSymmetric_def {p_o : ℕ} (C : UncertaintySet p_o) :
    C.IsSymmetric ↔ ∀ u ∈ C, -u ∈ C := Iff.rfl

lemma neg_mem {p_o : ℕ} {C : UncertaintySet p_o} (hC : C.IsSymmetric)
    {u : EuclideanSpace ℝ (Fin p_o)} (hu : u ∈ C) : -u ∈ C :=
  hC u hu

lemma nonempty {p_o : ℕ} (C : UncertaintySet p_o) :
    (C : Set (EuclideanSpace ℝ (Fin p_o))).Nonempty :=
  ⟨0, C.zero_mem⟩

end UncertaintySet

section RiskCurve

variable {p_o p p_e q : ℕ}

/-- Scaled ambiguity set `\mathcal{B}(B) = \{B u : u \in \mathcal{C}\}` for radius `B \ge 0`. -/
def uncertaintyBall (C : UncertaintySet p_o) (B : ℝ) : Set (EuclideanSpace ℝ (Fin p_o)) :=
  { b | ∃ u ∈ C, b = B • u }

lemma uncertaintyBall_def (C : UncertaintySet p_o) (B : ℝ) :
    uncertaintyBall C B = { b | ∃ u ∈ C, b = B • u } := rfl

@[simp, grind =]
lemma mem_uncertaintyBall_iff (C : UncertaintySet p_o) (B : ℝ)
    (b : EuclideanSpace ℝ (Fin p_o)) :
    b ∈ uncertaintyBall C B ↔ ∃ u ∈ C, b = B • u := Iff.rfl

lemma zero_mem_uncertaintyBall (C : UncertaintySet p_o) (B : ℝ) :
    (0 : EuclideanSpace ℝ (Fin p_o)) ∈ uncertaintyBall C B :=
  ⟨0, C.zero_mem, (smul_zero B).symm⟩

lemma uncertaintyBall_nonempty (C : UncertaintySet p_o) (B : ℝ) :
    (uncertaintyBall C B).Nonempty :=
  ⟨0, zero_mem_uncertaintyBall C B⟩

lemma isCompact_uncertaintyBall (C : UncertaintySet p_o) (B : ℝ) :
    IsCompact (uncertaintyBall C B) := by
  have h : uncertaintyBall C B = (fun u : EuclideanSpace ℝ (Fin p_o) ↦ B • u) '' C := by
    ext b
    simp [eq_comm]
  rw [h]
  exact C.isCompact.image (continuous_const_smul B)

/-- Dual sensitivity seminorm squared `\|v\|_*^2 = \sup_{u \in \mathcal{C}} \langle v, u \rangle^2`.
-/
noncomputable def dualSeminormSq (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o)) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, u⟫ ^ 2) '' C)

lemma dualSeminormSq_def (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o)) :
    dualSeminormSq C v = sSup ((fun u : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, u⟫ ^ 2) '' C) := rfl

lemma bddAbove_image_inner_sq (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o)) :
    BddAbove ((fun u : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, u⟫ ^ 2) '' C) :=
  (C.isCompact.image (by fun_prop)).bddAbove

lemma inner_sq_le_dualSeminormSq (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o))
    {u : EuclideanSpace ℝ (Fin p_o)} (hu : u ∈ C) :
    ⟪v, u⟫ ^ 2 ≤ dualSeminormSq C v :=
  le_csSup (bddAbove_image_inner_sq C v) (mem_image_of_mem _ hu)

lemma dualSeminormSq_nonneg (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o)) :
    0 ≤ dualSeminormSq C v := by
  have h0 : (0 : ℝ) = ⟪v, (0 : EuclideanSpace ℝ (Fin p_o))⟫ ^ 2 := by simp
  rw [h0]
  exact inner_sq_le_dualSeminormSq C v C.zero_mem

lemma exists_mem_dualSeminormSq_eq (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o)) :
    ∃ u ∈ C, ⟪v, u⟫ ^ 2 = dualSeminormSq C v := by
  obtain ⟨u, hu, hmax⟩ := C.isCompact.exists_isMaxOn C.nonempty
    (f := fun u : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, u⟫ ^ 2) (by fun_prop)
  refine ⟨u, hu, le_antisymm (inner_sq_le_dualSeminormSq C v hu) ?_⟩
  exact csSup_le (C.nonempty.image _) (forall_mem_image.2 fun w hw ↦ hmax hw)

lemma sSup_uncertaintyBall_inner_sq (C : UncertaintySet p_o) (v : EuclideanSpace ℝ (Fin p_o))
    (B : ℝ) :
    sSup ((fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, b⟫ ^ 2) '' uncertaintyBall C B) =
      B ^ 2 * dualSeminormSq C v := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C v
  refine le_antisymm ?_ ?_
  · refine csSup_le ((uncertaintyBall_nonempty C B).image _) ?_
    rintro _ ⟨b, ⟨w, hw, rfl⟩, rfl⟩
    dsimp only
    rw [real_inner_smul_right, mul_pow]
    exact mul_le_mul_of_nonneg_left (inner_sq_le_dualSeminormSq C v hw) (sq_nonneg B)
  · rw [← hu_eq, ← mul_pow, ← real_inner_smul_right]
    exact le_csSup ((isCompact_uncertaintyBall C B).image (by fun_prop)).bddAbove
      (mem_image_of_mem _ ⟨u, hu, rfl⟩)

lemma dualSeminormSq_smul (C : UncertaintySet p_o) (c : ℝ) (v : EuclideanSpace ℝ (Fin p_o)) :
    dualSeminormSq C (c • v) = c ^ 2 * dualSeminormSq C v := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C v
  refine le_antisymm ?_ ?_
  · refine csSup_le (C.nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [real_inner_smul_left, mul_pow]
    exact mul_le_mul_of_nonneg_left (inner_sq_le_dualSeminormSq C v hw) (sq_nonneg c)
  · rw [← hu_eq, ← mul_pow, ← real_inner_smul_left]
    exact inner_sq_le_dualSeminormSq C (c • v) hu

lemma dualSeminormSq_le_bound (C : UncertaintySet p_o) {K : ℝ}
    (hK : ∀ u ∈ C, ‖u‖ ^ 2 ≤ K) (v : EuclideanSpace ℝ (Fin p_o)) :
    dualSeminormSq C v ≤ K * ‖v‖ ^ 2 := by
  refine csSup_le (C.nonempty.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have habs := abs_le.mp (abs_real_inner_le_norm v u)
  calc
    ⟪v, u⟫ ^ 2 ≤ (‖v‖ * ‖u‖) ^ 2 := sq_le_sq' habs.1 habs.2
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ K * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hK u hu) (sq_nonneg _)

lemma convexOn_dualSeminormSq (C : UncertaintySet p_o) :
    ConvexOn ℝ univ (dualSeminormSq C) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C (a • v₁ + b • v₂)
  rw [← hu_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hsq : (a * ⟪v₁, u⟫ + b * ⟪v₂, u⟫) ^ 2 ≤ a * ⟪v₁, u⟫ ^ 2 + b * ⟪v₂, u⟫ ^ 2 := by
    have hdiff : a * ⟪v₁, u⟫ ^ 2 + b * ⟪v₂, u⟫ ^ 2 - (a * ⟪v₁, u⟫ + b * ⟪v₂, u⟫) ^ 2 =
        a * b * (⟪v₁, u⟫ - ⟪v₂, u⟫) ^ 2 := by
      calc
        a * ⟪v₁, u⟫ ^ 2 + b * ⟪v₂, u⟫ ^ 2 - (a * ⟪v₁, u⟫ + b * ⟪v₂, u⟫) ^ 2
            = (a + b) * (a * ⟪v₁, u⟫ ^ 2 + b * ⟪v₂, u⟫ ^ 2) -
              (a * ⟪v₁, u⟫ + b * ⟪v₂, u⟫) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (⟪v₁, u⟫ - ⟪v₂, u⟫) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (⟪v₁, u⟫ - ⟪v₂, u⟫))]
  exact hsq.trans (add_le_add
    (mul_le_mul_of_nonneg_left (inner_sq_le_dualSeminormSq C v₁ hu) ha)
    (mul_le_mul_of_nonneg_left (inner_sq_le_dualSeminormSq C v₂ hu) hb))

@[fun_prop]
lemma continuous_dualSeminormSq (C : UncertaintySet p_o) :
    Continuous (dualSeminormSq C) := by
  obtain ⟨R, hR⟩ := C.isCompact.isBounded.subset_closedBall 0
  have hR_nonneg : 0 ≤ R := by
    have h0 := hR C.zero_mem
    simpa using h0
  rw [Metric.continuous_iff]
  intro v ε hε
  let M : ℝ := 2 * R ^ 2 * (‖v‖ + 1)
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (by positivity), fun w hw ↦ ?_⟩
  have hvw1 : ‖w - v‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
  have hvw2 : ‖w - v‖ < ε / (M + 1) := lt_of_lt_of_le hw (min_le_right _ _)
  have hw_norm : ‖w‖ ≤ ‖v‖ + 1 := by
    calc
      ‖w‖ = ‖(w - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 + ‖v‖ := by gcongr
      _ = ‖v‖ + 1 := add_comm _ _
  have h_one_side : ∀ x y : EuclideanSpace ℝ (Fin p_o), ‖x‖ ≤ ‖v‖ + 1 → ‖y‖ ≤ ‖v‖ + 1 →
      dualSeminormSq C x - dualSeminormSq C y ≤ M * ‖x - y‖ := by
    intro x y hx hy
    obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C x
    have huR : ‖u‖ ≤ R := by
      have := hR hu
      simpa [dist_zero_right] using this
    rw [← hu_eq]
    have hle := inner_sq_le_dualSeminormSq C y hu
    have hdiff : ⟪x, u⟫ ^ 2 - ⟪y, u⟫ ^ 2 = ⟪x - y, u⟫ * (⟪x, u⟫ + ⟪y, u⟫) := by
      rw [inner_sub_left]
      ring
    have hbound : ⟪x - y, u⟫ * (⟪x, u⟫ + ⟪y, u⟫) ≤ M * ‖x - y‖ := by
      have hxu : ‖x‖ * ‖u‖ ≤ (‖v‖ + 1) * R := mul_le_mul hx huR (norm_nonneg u) (by positivity)
      have hyu : ‖y‖ * ‖u‖ ≤ (‖v‖ + 1) * R := mul_le_mul hy huR (norm_nonneg u) (by positivity)
      calc
        ⟪x - y, u⟫ * (⟪x, u⟫ + ⟪y, u⟫) ≤ |⟪x - y, u⟫| * (|⟪x, u⟫| + |⟪y, u⟫|) := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ (‖x - y‖ * ‖u‖) * (‖x‖ * ‖u‖ + ‖y‖ * ‖u‖) := by
          refine mul_le_mul (abs_real_inner_le_norm _ _)
            (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
            (by positivity) (by positivity)
        _ ≤ (‖x - y‖ * R) * ((‖v‖ + 1) * R + (‖v‖ + 1) * R) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left huR (norm_nonneg _))
            (add_le_add hxu hyu) (by positivity) (by positivity)
        _ = M * ‖x - y‖ := by simp only [M]; ring
    linarith
  have hv_norm : ‖v‖ ≤ ‖v‖ + 1 := le_add_of_nonneg_right zero_le_one
  have h1 := h_one_side w v hw_norm hv_norm
  have h2 : dualSeminormSq C v - dualSeminormSq C w ≤ M * ‖w - v‖ := by
    rw [← norm_sub_rev v w]
    exact h_one_side v w hv_norm hw_norm
  have hMlt : M * ‖w - v‖ < ε := by
    calc
      M * ‖w - v‖ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hvw2.le hM_nonneg
      _ = (M / (M + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (lt_add_one M)) hε
      _ = ε := one_mul ε
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

lemma sSup_uncertaintyBall_inner_eq {C : UncertaintySet p_o} (hC : C.IsSymmetric)
    (v : EuclideanSpace ℝ (Fin p_o)) {B : ℝ} (hB : 0 ≤ B) :
    sSup ((fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, b⟫) '' uncertaintyBall C B) =
      B * √(dualSeminormSq C v) := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C v
  have hBdd : BddAbove ((fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪v, b⟫) '' uncertaintyBall C B) :=
    ((isCompact_uncertaintyBall C B).image (by fun_prop)).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le ((uncertaintyBall_nonempty C B).image _) ?_
    rintro _ ⟨b, ⟨w, hw, rfl⟩, rfl⟩
    dsimp only
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (inner_sq_le_dualSeminormSq C v hw)) hB
  · have hsqrt : √(dualSeminormSq C v) = |⟪v, u⟫| := by
      rw [← hu_eq, Real.sqrt_sq_eq_abs]
    rw [hsqrt]
    rcases le_total 0 ⟪v, u⟫ with hpos | hneg
    · rw [abs_of_nonneg hpos, ← real_inner_smul_right]
      exact le_csSup hBdd (mem_image_of_mem _ ⟨u, hu, rfl⟩)
    · rw [abs_of_nonpos hneg, ← inner_neg_right, ← real_inner_smul_right]
      exact le_csSup hBdd (mem_image_of_mem _ ⟨-u, UncertaintySet.neg_mem hC hu, rfl⟩)

lemma exists_mem_uncertaintyBall_inner_eq_neg {C : UncertaintySet p_o} (hC : C.IsSymmetric)
    (v : EuclideanSpace ℝ (Fin p_o)) (B : ℝ) :
    ∃ b ∈ uncertaintyBall C B, ⟪v, b⟫ = -(B * √(dualSeminormSq C v)) := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_dualSeminormSq_eq C v
  have hsqrt : √(dualSeminormSq C v) = |⟪v, u⟫| := by
    rw [← hu_eq, Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  rcases le_total 0 ⟪v, u⟫ with hpos | hneg
  · refine ⟨B • (-u), ⟨-u, UncertaintySet.neg_mem hC hu, rfl⟩, ?_⟩
    rw [real_inner_smul_right, inner_neg_right, abs_of_nonneg hpos]
    ring
  · refine ⟨B • u, ⟨u, hu, rfl⟩, ?_⟩
    rw [real_inner_smul_right, abs_of_nonpos hneg]
    ring

/-- Variance component `\alpha(\mathcal{E}, \Sigma, a) = a^\top \Sigma a`. -/
def alphaVar {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ :=
  a.ofLp ⬝ᵥ covM *ᵥ a.ofLp

lemma alphaVar_def {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    alphaVar covM a = a.ofLp ⬝ᵥ covM *ᵥ a.ofLp := rfl

lemma alphaVar_nonneg {E : Finset (Fin p_e)} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hcov : covM.PosSemidef) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    0 ≤ alphaVar covM a := by
  simpa [alphaVar_def] using hcov.dotProduct_mulVec_nonneg a.ofLp

lemma alphaVar_smul {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (c : ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    alphaVar covM (c • a) = c ^ 2 * alphaVar covM a := by
  simp only [alphaVar_def]
  have hvec : (c • a).ofLp = c • a.ofLp := rfl
  rw [hvec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

@[fun_prop]
lemma continuous_alphaVar {E : Finset (Fin p_e)}
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) :
    Continuous (alphaVar covM) := by
  have h : alphaVar covM = fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦
      ∑ i, a i * ∑ j, covM i j * a j := by
    ext a
    simp [alphaVar_def, dotProduct, mulVec]
  rw [h]
  fun_prop

lemma convexOn_alphaVar {E : Finset (Fin p_e)} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hcov : covM.PosSemidef) :
    ConvexOn ℝ univ (alphaVar covM) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hquad : alphaVar covM (a • x + b • y) =
      a * alphaVar covM x + b * alphaVar covM y - a * b * alphaVar covM (x - y) := by
    have hxy : a • x + b • y = x + b • (y - x) := by
      have : a = 1 - b := by linarith
      rw [this]
      ext i
      simp
      ring
    rw [hxy]
    have hexp : ∀ u v : EuclideanSpace ℝ (Fin p_o ⊕ E),
        alphaVar covM (u + v) =
          alphaVar covM u + 2 * (u.ofLp ⬝ᵥ covM *ᵥ v.ofLp) + alphaVar covM v := by
      intro u v
      have hsymm : v.ofLp ⬝ᵥ covM *ᵥ u.ofLp = u.ofLp ⬝ᵥ covM *ᵥ v.ofLp := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hcov.isHermitian.apply j i, star_trivial]
        ring
      have hadd : (u + v).ofLp = u.ofLp + v.ofLp := rfl
      rw [alphaVar_def, alphaVar_def, alphaVar_def, hadd, mulVec_add, dotProduct_add,
        add_dotProduct, add_dotProduct]
      linarith
    have hcross : x.ofLp ⬝ᵥ covM *ᵥ (b • (y - x)).ofLp =
        b * (x.ofLp ⬝ᵥ covM *ᵥ y.ofLp - alphaVar covM x) := by
      have hvec : (b • (y - x)).ofLp = b • (y.ofLp - x.ofLp) := rfl
      rw [alphaVar_def, hvec, mulVec_smul, mulVec_sub, dotProduct_smul, dotProduct_sub,
        smul_eq_mul]
    have hsub : alphaVar covM (x - y) =
        alphaVar covM x - 2 * (x.ofLp ⬝ᵥ covM *ᵥ y.ofLp) + alphaVar covM y := by
      have : x - y = x + (-1 : ℝ) • y := by ext i; simp; ring
      rw [this, hexp, alphaVar_smul]
      have hvec : ((-1 : ℝ) • y).ofLp = (-1 : ℝ) • y.ofLp := rfl
      rw [hvec, mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring
    have hyx : alphaVar covM (y - x) = alphaVar covM (x - y) := by
      have : y - x = (-1 : ℝ) • (x - y) := by ext i; simp
      rw [this, alphaVar_smul]
      ring
    rw [hexp, alphaVar_smul, hcross, hyx, hsub]
    have : a = 1 - b := by linarith
    rw [this]
    ring
  rw [hquad]
  have hnonneg : 0 ≤ a * b * alphaVar covM (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (alphaVar_nonneg hcov (x - y))
  simp only [smul_eq_mul]
  linarith

/-- Sensitivity component `\beta(\mathcal{E}, a) = \|a_{1:p_o}\|_*^2`. -/
noncomputable def betaSens {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ :=
  dualSeminormSq C (obsPart a)

lemma betaSens_def {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    betaSens C a = dualSeminormSq C (obsPart a) := rfl

lemma betaSens_nonneg {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    0 ≤ betaSens C a :=
  dualSeminormSq_nonneg C (obsPart a)

lemma betaSens_smul {E : Finset (Fin p_e)} (C : UncertaintySet p_o) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    betaSens C (c • a) = c ^ 2 * betaSens C a := by
  simp only [betaSens_def, obsPart_smul, dualSeminormSq_smul]

@[fun_prop]
lemma continuous_betaSens {E : Finset (Fin p_e)} (C : UncertaintySet p_o) :
    Continuous (betaSens C (E := E)) :=
  (continuous_dualSeminormSq C).comp continuous_obsPart

lemma convexOn_betaSens {E : Finset (Fin p_e)} (C : UncertaintySet p_o) :
    ConvexOn ℝ univ (betaSens C (E := E)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [betaSens_def, obsPart_add, obsPart_smul]
  exact (convexOn_dualSeminormSq C).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Risk curve `R_B(\mathcal{E}, \Sigma, a) = \alpha(\mathcal{E}, \Sigma, a) +
B^2 \beta(\mathcal{E}, a)`. -/
noncomputable def riskCurve {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (B : ℝ) : ℝ :=
  alphaVar covM a + B ^ 2 * betaSens C a

lemma riskCurve_def {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (B : ℝ) :
    riskCurve C covM a B = alphaVar covM a + B ^ 2 * betaSens C a := rfl

lemma riskCurve_nonneg {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosSemidef)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (B : ℝ) :
    0 ≤ riskCurve C covM a B :=
  add_nonneg (alphaVar_nonneg hcov a) (mul_nonneg (sq_nonneg B) (betaSens_nonneg C a))

@[fun_prop]
lemma continuous_riskCurve_weight {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (B : ℝ) :
    Continuous (fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ riskCurve C covM a B) :=
  (continuous_alphaVar covM).add (continuous_const.mul (continuous_betaSens C))

lemma convexOn_riskCurve_weight {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosSemidef) (B : ℝ) :
    ConvexOn ℝ univ (fun a : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ riskCurve C covM a B) :=
  (convexOn_alphaVar hcov).add ((convexOn_betaSens C).smul (sq_nonneg B))

/-! ### Multivalued variance and sensitivity functionals -/

/-- Multivalued variance functional
`\mathrm{Trace}(\Omega \Gamma \Sigma \Gamma^\top \Omega^\top)` for
`\Omega \in \mathbb{R}^{q \times p}` and `\Gamma \in \mathbb{R}^{p \times (p_o + |\mathcal{E}|)}`.
-/
def alphaVarMV {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) : ℝ :=
  Matrix.trace (Ω * Γ * covM * Γᵀ * Ωᵀ)

lemma alphaVarMV_def {E : Finset (Fin p_e)} (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) :
    alphaVarMV covM Ω Γ = Matrix.trace (Ω * Γ * covM * Γᵀ * Ωᵀ) := rfl

lemma alphaVarMV_eq_sum_alphaVar {E : Finset (Fin p_e)}
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (Ω : Matrix (Fin q) (Fin p) ℝ)
    (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) :
    alphaVarMV covM Ω Γ = ∑ j : Fin q, alphaVar covM (WithLp.toLp 2 ((Ω * Γ) j)) := by
  have hmul : Ω * Γ * covM * Γᵀ * Ωᵀ = (Ω * Γ) * covM * (Ω * Γ)ᵀ := by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [alphaVarMV_def, hmul]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let M := Ω * Γ
  change ((M * covM) * Mᵀ) j j = alphaVar covM (WithLp.toLp 2 (M j))
  simp only [alphaVar_def, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma alphaVarMV_nonneg {E : Finset (Fin p_e)} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    (hcov : covM.PosSemidef) (Ω : Matrix (Fin q) (Fin p) ℝ)
    (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) :
    0 ≤ alphaVarMV covM Ω Γ := by
  rw [alphaVarMV_eq_sum_alphaVar]
  exact Finset.sum_nonneg fun j _ ↦ alphaVar_nonneg hcov _

/-- Multivalued sensitivity functional `\sup_{u \in \mathcal{C}}
\|[\Omega \Gamma]_{\cdot, 1:p_o} u\|_2^2`. -/
noncomputable def betaSensMV {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin p_o) ↦
    ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ u.ofLp)‖ ^ 2) '' C)

lemma betaSensMV_def {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) :
    betaSensMV C Ω Γ = sSup ((fun u : EuclideanSpace ℝ (Fin p_o) ↦
      ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ u.ofLp)‖ ^ 2) '' C) := rfl

lemma betaSensMV_nonneg {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) :
    0 ≤ betaSensMV C Ω Γ := by
  have hmem : (0 : ℝ) ∈ (fun u : EuclideanSpace ℝ (Fin p_o) ↦
      ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ u.ofLp)‖ ^ 2) '' C :=
    ⟨0, C.zero_mem, by simp⟩
  exact le_csSup ((C.isCompact.image (by fun_prop)).bddAbove) hmem

lemma sSup_uncertaintyBall_mulVec_norm_sq {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    sSup ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
      ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2) ''
        uncertaintyBall C B) =
      B ^ 2 * betaSensMV C Ω Γ := by
  let M : Matrix (Fin q) (Fin p_o) ℝ := (Ω * Γ).submatrix id Sum.inl
  let f : EuclideanSpace ℝ (Fin p_o) → ℝ := fun u ↦ ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖ ^ 2
  have hf_smul : ∀ u : EuclideanSpace ℝ (Fin p_o), f (B • u) = B ^ 2 * f u := by
    intro u
    have hvec : WithLp.toLp 2 (M *ᵥ (B • u).ofLp) = B • WithLp.toLp 2 (M *ᵥ u.ofLp) := by
      ext j
      simp [mulVec_smul]
    dsimp only [f]
    rw [hvec, norm_smul, Real.norm_of_nonneg hB, mul_pow]
  obtain ⟨u, hu, hu_eq⟩ := C.isCompact.exists_isMaxOn C.nonempty (f := f) (by fun_prop)
  have hbeta : betaSensMV C Ω Γ = f u :=
    le_antisymm (csSup_le (C.nonempty.image _) (forall_mem_image.2 fun w hw ↦ hu_eq hw))
      (le_csSup (C.isCompact.image (by fun_prop)).bddAbove (mem_image_of_mem f hu))
  refine le_antisymm ?_ ?_
  · refine csSup_le ((uncertaintyBall_nonempty C B).image _) ?_
    rintro _ ⟨b, ⟨w, hw, rfl⟩, rfl⟩
    change f (B • w) ≤ B ^ 2 * betaSensMV C Ω Γ
    rw [hf_smul, hbeta]
    exact mul_le_mul_of_nonneg_left (hu_eq hw) (sq_nonneg B)
  · rw [hbeta, ← hf_smul]
    exact le_csSup ((isCompact_uncertaintyBall C B).image (by fun_prop)).bddAbove
      (mem_image_of_mem f ⟨u, hu, rfl⟩)

/-- Multivalued worst-case risk curve `R_B(\mathcal{E}, \Sigma, \Gamma) = \alpha(\mathcal{E},
\Sigma, \Gamma) + B^2 \beta(\mathcal{E}, \Gamma)`. -/
noncomputable def riskCurveMV {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) (B : ℝ) : ℝ :=
  alphaVarMV covM Ω Γ + B ^ 2 * betaSensMV C Ω Γ

lemma riskCurveMV_def {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) (B : ℝ) :
    riskCurveMV C covM Ω Γ B = alphaVarMV covM Ω Γ + B ^ 2 * betaSensMV C Ω Γ := rfl

lemma riskCurveMV_nonneg {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosSemidef)
    (Ω : Matrix (Fin q) (Fin p) ℝ) (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) (B : ℝ) :
    0 ≤ riskCurveMV C covM Ω Γ B :=
  add_nonneg (alphaVarMV_nonneg hcov Ω Γ) (mul_nonneg (sq_nonneg B) (betaSensMV_nonneg C Ω Γ))

end RiskCurve

/-! ### Proportional regret ratio with 0/0 = 1 and x/0 = +\infty conventions -/

section RegretRatio

open scoped ENNReal

/-- Proportional regret ratio `x / y` in `ℝ≥0∞`, encoding the paper's conventions `0 / 0 = 1`
(for nonpositive `x, y`) and `x / 0 = +\infty` for `x > 0`. -/
noncomputable def regretRatio (x y : ℝ) : ℝ≥0∞ :=
  if x ≤ 0 ∧ y ≤ 0 then 1 else ENNReal.ofReal x / ENNReal.ofReal y

lemma regretRatio_def (x y : ℝ) :
    regretRatio x y =
      if x ≤ 0 ∧ y ≤ 0 then 1 else ENNReal.ofReal x / ENNReal.ofReal y := rfl

@[simp]
lemma regretRatio_zero_zero : regretRatio 0 0 = 1 := by
  simp [regretRatio_def]

lemma regretRatio_eq_of_pos {x y : ℝ} (hy : 0 < y) :
    regretRatio x y = ENNReal.ofReal (x / y) := by
  have hnot : ¬(x ≤ 0 ∧ y ≤ 0) := fun h ↦ absurd h.2 (not_le_of_gt hy)
  simp [regretRatio_def, hnot, ENNReal.ofReal_div_of_pos hy]

lemma regretRatio_eq_div_of_pos {x y : ℝ} (hy : 0 < y) :
    regretRatio x y = ENNReal.ofReal x / ENNReal.ofReal y := by
  have hnot : ¬(x ≤ 0 ∧ y ≤ 0) := fun h ↦ absurd h.2 (not_le_of_gt hy)
  simp [regretRatio_def, hnot]

lemma regretRatio_pos_zero {x : ℝ} (hx : 0 < x) :
    regretRatio x 0 = ⊤ := by
  have hnot : ¬(x ≤ 0 ∧ (0 : ℝ) ≤ 0) := fun h ↦ absurd h.1 (not_le_of_gt hx)
  rw [regretRatio_def]
  simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
  exact ENNReal.div_zero (ENNReal.ofReal_pos.2 hx).ne'

lemma regretRatio_self {x : ℝ} (hx : 0 ≤ x) :
    regretRatio x x = 1 := by
  rcases eq_or_lt_of_le hx with hx0 | hpos
  · rw [← hx0]
    exact regretRatio_zero_zero
  · rw [regretRatio_eq_of_pos hpos, div_self hpos.ne', ENNReal.ofReal_one]

lemma regretRatio_mono_left {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂) (hy : 0 ≤ y) :
    regretRatio x₁ y ≤ regretRatio x₂ y := by
  rcases eq_or_lt_of_le hy with hy0 | ypos
  · rw [← hy0]
    by_cases h2 : x₂ ≤ 0
    · have h1 : x₁ ≤ 0 := hx.trans h2
      simp [regretRatio_def, h1, h2]
    · have h2pos : 0 < x₂ := lt_of_not_ge h2
      rw [regretRatio_pos_zero h2pos]
      exact le_top
  · rw [regretRatio_eq_div_of_pos ypos, regretRatio_eq_div_of_pos ypos]
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hx) _

lemma regretRatio_anti_right {x y₁ y₂ : ℝ} (hx : 0 ≤ x) (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    regretRatio x y₂ ≤ regretRatio x y₁ := by
  rcases eq_or_lt_of_le hy1 with hy10 | y1pos
  · rw [← hy10]
    rcases eq_or_lt_of_le hx with hx0 | xpos
    · rw [← hx0]
      simp only [regretRatio_zero_zero]
      rcases eq_or_lt_of_le (hy10 ▸ hy) with hy20 | y2pos
      · rw [← hy20]
        simp
      · rw [regretRatio_eq_of_pos y2pos, zero_div, ENNReal.ofReal_zero]
        exact zero_le_one
    · rw [regretRatio_pos_zero xpos]
      exact le_top
  · have y2pos : 0 < y₂ := lt_of_lt_of_le y1pos hy
    rw [regretRatio_eq_div_of_pos y1pos, regretRatio_eq_div_of_pos y2pos]
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hy) _

end RegretRatio

/-! ### Assumptions 1–3 and MSE risk-curve identities -/

section AssumptionsAndMSE

variable {p_o p p_e q : ℕ}

/-- Law-form reported estimate condition: a probability law `\mu` on
`\mathbb{R}^{p_o + |\mathcal{E}|}` representing `\tilde{S}_{\mathcal{E}, \Sigma}` has finite
second moments, mean `\Lambda_{\mathcal{E}} \theta + (b, 0_{|\mathcal{E}|})^\top`, and
covariance matrix `\Sigma`. -/
def IsReportedEstimateLaw {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o))
    (μ : Measure (EuclideanSpace ℝ (Fin p_o ⊕ E))) : Prop :=
  IsProbabilityMeasure μ ∧
    MemLp id 2 μ ∧
    ∫ s, s ∂μ = WithLp.toLp 2 (Λ_E *ᵥ θ.ofLp) + embedBias E b ∧
    TauCeti.covMatrix μ = covM

lemma isReportedEstimateLaw_def {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o))
    (μ : Measure (EuclideanSpace ℝ (Fin p_o ⊕ E))) :
    IsReportedEstimateLaw Λ_E covM θ b μ ↔
      IsProbabilityMeasure μ ∧
      MemLp id 2 μ ∧
      ∫ s, s ∂μ = WithLp.toLp 2 (Λ_E *ᵥ θ.ofLp) + embedBias E b ∧
      TauCeti.covMatrix μ = covM := Iff.rfl

/-- Random-variable reported estimate condition: a random vector
`S : \Omega \to \mathbb{R}^{p_o + |\mathcal{E}|}` on `(\Omega, P)` has finite second moments,
mean `\Lambda_{\mathcal{E}} \theta + (b, 0_{|\mathcal{E}|})^\top`, and covariance matrix
`\Sigma`. -/
def IsReportedEstimateRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o))
    (S : Ω → EuclideanSpace ℝ (Fin p_o ⊕ E)) : Prop :=
  IsProbabilityMeasure P ∧
    MemLp S 2 P ∧
    ∫ ω, S ω ∂P = WithLp.toLp 2 (Λ_E *ᵥ θ.ofLp) + embedBias E b ∧
    TauCeti.covMatrix (P.map S) = covM

lemma isReportedEstimateRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Finset (Fin p_e)} (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p_o))
    (S : Ω → EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    IsReportedEstimateRV P Λ_E covM θ b S ↔
      IsProbabilityMeasure P ∧
      MemLp S 2 P ∧
      ∫ ω, S ω ∂P = WithLp.toLp 2 (Λ_E *ᵥ θ.ofLp) + embedBias E b ∧
      TauCeti.covMatrix (P.map S) = covM := Iff.rfl

/-- Feasible experimental design set condition: `\mathcal{D}` is nonempty, every feasible
`\Sigma` is symmetric with uniform eigenvalue bounds `\underline{\lambda} I \preceq \Sigma
\preceq \overline{\lambda} I` (`0 < \underline{\lambda} \le \overline{\lambda}`), and every
feasible `\Lambda_{\mathcal{E}}` has full column rank and operator norm bounded by `U`. -/
def IsFeasibleDesignSet
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) : Prop :=
  D.Nonempty ∧
    ∃ lamMin lamMax U : ℝ, 0 < lamMin ∧ 0 < lamMax ∧ 0 ≤ U ∧
      ∀ d ∈ D,
        d.cov.IsHermitian ∧
        (∀ v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          lamMin * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ d.cov *ᵥ v.ofLp) ∧
        (∀ v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          v.ofLp ⬝ᵥ d.cov *ᵥ v.ofLp ≤ lamMax * ‖v‖ ^ 2) ∧
        Function.Injective (Λ d.experiments).mulVecLin ∧
        (∀ θ : EuclideanSpace ℝ (Fin p),
          ‖WithLp.toLp 2 ((Λ d.experiments) *ᵥ θ.ofLp)‖ ≤ U * ‖θ‖)

lemma isFeasibleDesignSet_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) :
    IsFeasibleDesignSet Λ D ↔
      D.Nonempty ∧
        ∃ lamMin lamMax U : ℝ, 0 < lamMin ∧ 0 < lamMax ∧ 0 ≤ U ∧
          ∀ d ∈ D,
            d.cov.IsHermitian ∧
            (∀ v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
              lamMin * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ d.cov *ᵥ v.ofLp) ∧
            (∀ v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
              v.ofLp ⬝ᵥ d.cov *ᵥ v.ofLp ≤ lamMax * ‖v‖ ^ 2) ∧
            Function.Injective (Λ d.experiments).mulVecLin ∧
            (∀ θ : EuclideanSpace ℝ (Fin p),
              ‖WithLp.toLp 2 ((Λ d.experiments) *ᵥ θ.ofLp)‖ ≤ U * ‖θ‖) := Iff.rfl

lemma IsFeasibleDesignSet.cov_posDef
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    d.cov.PosDef := by
  obtain ⟨_, lamMin, _, _, hlam, _, _, hprop⟩ := hD
  obtain ⟨hherm, hlo, _⟩ := hprop d hd
  refine ⟨hherm, fun x hx ↦ ?_⟩
  have hx' : (WithLp.toLp 2 ⇑x : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) ≠ 0 := by
    intro hzero
    apply hx
    ext i
    exact congrFun (congrArg WithLp.ofLp hzero) i
  have hnorm : 0 < ‖(WithLp.toLp 2 ⇑x : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 hx')
  have hlo' : lamMin * ‖(WithLp.toLp 2 ⇑x : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments))‖ ^ 2 ≤
      ∑ i, x i * ∑ j, d.cov i j * x j := by
    simpa [dotProduct, mulVec] using hlo (WithLp.toLp 2 ⇑x)
  have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * d.cov i j * xj) =
      ∑ i, x i * ∑ j, d.cov i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [star_trivial, mul_assoc]
  rw [hsum_eq]
  exact lt_of_lt_of_le (mul_pos hlam hnorm) hlo'

lemma IsFeasibleDesignSet.cov_posSemidef
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    d.cov.PosSemidef :=
  (hD.cov_posDef hd).posSemidef

/-- Uniform entry bound `|\Sigma_{ij}| \le \overline{\lambda}` implied by `0 \preceq \Sigma \preceq
\overline{\lambda} I`. -/
lemma IsFeasibleDesignSet.cov_entry_abs_le
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)}
    {lamMin lamMax U : ℝ} (hlamMax : 0 < lamMax)
    (hprop : ∀ d ∈ D,
      d.cov.IsHermitian ∧
      (∀ v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        lamMin * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ d.cov *ᵥ v.ofLp) ∧
      (∀ v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        v.ofLp ⬝ᵥ d.cov *ᵥ v.ofLp ≤ lamMax * ‖v‖ ^ 2) ∧
      Function.Injective (Λ d.experiments).mulVecLin ∧
      (∀ θ : EuclideanSpace ℝ (Fin p),
        ‖WithLp.toLp 2 ((Λ d.experiments) *ᵥ θ.ofLp)‖ ≤ U * ‖θ‖))
    (hlamMin : 0 < lamMin)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) (i j : Fin p_o ⊕ d.experiments) :
    |d.cov i j| ≤ lamMax := by
  classical
  have hherm : d.cov.IsHermitian := (hprop d hd).1
  have hlo := (hprop d hd).2.1
  have hup := (hprop d hd).2.2.1
  let ei : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  let ej : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hquad : ∀ t : ℝ, 0 ≤ (ei + t • ej).ofLp ⬝ᵥ d.cov *ᵥ (ei + t • ej).ofLp := fun t ↦ by
    have h := hlo (ei + t • ej)
    have hnn : 0 ≤ lamMin * ‖ei + t • ej‖ ^ 2 := mul_nonneg hlamMin.le (sq_nonneg _)
    exact hnn.trans h
  have hdot_basis : ∀ u v : Fin p_o ⊕ d.experiments,
      (WithLp.toLp 2 (Pi.single u (1 : ℝ)) : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)).ofLp ⬝ᵥ
        d.cov *ᵥ
        (WithLp.toLp 2 (Pi.single v (1 : ℝ)) : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)).ofLp =
        d.cov u v := by
    intro u v
    simp [dotProduct, mulVec, Pi.single_apply]
  have hii : d.cov i i ≤ lamMax := by
    have h1 := hup ei
    have hnorm : ‖ei‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [ei, Pi.single_apply]
    have hdot : ei.ofLp ⬝ᵥ d.cov *ᵥ ei.ofLp = d.cov i i := hdot_basis i i
    rw [hdot, hnorm, mul_one] at h1
    exact h1
  have hjj : d.cov j j ≤ lamMax := by
    have h1 := hup ej
    have hnorm : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [ej, Pi.single_apply]
    have hdot : ej.ofLp ⬝ᵥ d.cov *ᵥ ej.ofLp = d.cov j j := hdot_basis j j
    rw [hdot, hnorm, mul_one] at h1
    exact h1
  have hij_symm : d.cov j i = d.cov i j := (hherm.apply j i).symm
  have hpoly : ∀ t : ℝ, 0 ≤ d.cov i i + 2 * d.cov i j * t + d.cov j j * t ^ 2 := by
    intro t
    have h := hquad t
    have hexp : (ei + t • ej).ofLp ⬝ᵥ d.cov *ᵥ (ei + t • ej).ofLp =
        d.cov i i + 2 * d.cov i j * t + d.cov j j * t ^ 2 := by
      have hvec : (ei + t • ej).ofLp = ei.ofLp + t • ej.ofLp := rfl
      rw [hvec]
      dsimp only [ei, ej]
      simp_rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hdot_basis i i, hdot_basis i j, hdot_basis j i, hdot_basis j j, hij_symm]
      ring
    rw [hexp] at h
    exact h
  have hjj_nonneg : 0 ≤ d.cov j j := by
    have h0 := hlo ej
    have hnn : 0 ≤ lamMin * ‖ej‖ ^ 2 := mul_nonneg hlamMin.le (sq_nonneg _)
    have hdot : ej.ofLp ⬝ᵥ d.cov *ᵥ ej.ofLp = d.cov j j := hdot_basis j j
    rw [hdot] at h0
    exact hnn.trans h0
  have hdisc : d.cov i j ^ 2 ≤ d.cov i i * d.cov j j := by
    by_cases hjj0 : d.cov j j = 0
    · have h0 : ∀ t : ℝ, 0 ≤ d.cov i i + 2 * d.cov i j * t := fun t ↦ by
        have h := hpoly t
        rw [hjj0, zero_mul, add_zero] at h
        exact h
      have hij0 : d.cov i j = 0 := by
        by_contra hne
        have hneg := h0 (-(d.cov i i + 1) / (2 * d.cov i j))
        have hcalc : d.cov i i + 2 * d.cov i j * (-(d.cov i i + 1) / (2 * d.cov i j)) = -1 := by
          field_simp
          ring
        linarith
      simp [hij0, hjj0]
    · have hjj_pos : 0 < d.cov j j := lt_of_le_of_ne hjj_nonneg (Ne.symm hjj0)
      have hmin := hpoly (-d.cov i j / d.cov j j)
      have hcalc : d.cov i i + 2 * d.cov i j * (-d.cov i j / d.cov j j) +
          d.cov j j * (-d.cov i j / d.cov j j) ^ 2 =
          (d.cov i i * d.cov j j - d.cov i j ^ 2) / d.cov j j := by
        field_simp
        ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsq : d.cov i j ^ 2 ≤ lamMax ^ 2 := by
    calc
      d.cov i j ^ 2 ≤ d.cov i i * d.cov j j := hdisc
      _ ≤ lamMax * lamMax := mul_le_mul hii hjj hjj_nonneg hlamMax.le
      _ = lamMax ^ 2 := (sq lamMax).symm
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq hlamMax.le)

/-- Uniform norm lower bound for feasible weights: under `IsFeasibleDesignSet Λ D`,
if `d ∈ D` and `\Lambda_{\mathcal{E}}^\top a = \omega`, then
`(\underline{\lambda} / (U + 1)^2) \|\omega\|^2 \le \alpha(\mathcal{E}, \Sigma, a)`. -/
lemma IsFeasibleDesignSet.exists_uniform_alpha_lower_bound
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D) :
    ∃ c > 0, ∀ d ∈ D, ∀ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
      ∀ ω : EuclideanSpace ℝ (Fin p),
      (Λ d.experiments)ᵀ *ᵥ a.ofLp = ω.ofLp →
      c * ‖ω‖ ^ 2 ≤ alphaVar d.cov a := by
  obtain ⟨hd₀, lamMin, lamMax, U, hlam, _, hU, hprop⟩ := hD
  refine ⟨lamMin / (U + 1) ^ 2, by positivity, fun d hd a ω ha ↦ ?_⟩
  obtain ⟨_, hlo, _, _, hop⟩ := hprop d hd
  have hω_norm : ‖ω‖ ^ 2 ≤ (U + 1) ^ 2 * ‖a‖ ^ 2 := by
    have hinner : ‖ω‖ ^ 2 = ⟪a, WithLp.toLp 2 ((Λ d.experiments) *ᵥ ω.ofLp)⟫ := by
      rw [← real_inner_self_eq_norm_sq ω]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← ha]
      simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hcs : ‖ω‖ ^ 2 ≤ ‖a‖ * (U * ‖ω‖) := by
      calc
        ‖ω‖ ^ 2 = ⟪a, WithLp.toLp 2 ((Λ d.experiments) *ᵥ ω.ofLp)⟫ := hinner
        _ ≤ ‖a‖ * ‖WithLp.toLp 2 ((Λ d.experiments) *ᵥ ω.ofLp)‖ := real_inner_le_norm _ _
        _ ≤ ‖a‖ * (U * ‖ω‖) := mul_le_mul_of_nonneg_left (hop ω) (norm_nonneg a)
    by_cases hω0 : ‖ω‖ = 0
    · rw [hω0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hωpos : 0 < ‖ω‖ := lt_of_le_of_ne (norm_nonneg ω) (Ne.symm hω0)
      have hmul : ‖ω‖ * ‖ω‖ ≤ (U * ‖a‖) * ‖ω‖ := by
        calc
          ‖ω‖ * ‖ω‖ = ‖ω‖ ^ 2 := (sq ‖ω‖).symm
          _ ≤ ‖a‖ * (U * ‖ω‖) := hcs
          _ = (U * ‖a‖) * ‖ω‖ := by ring
      have hle_U : ‖ω‖ ≤ U * ‖a‖ := le_of_mul_le_mul_right hmul hωpos
      have hlin : ‖ω‖ ≤ (U + 1) * ‖a‖ :=
        hle_U.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a))
      have hU1 : 0 ≤ (U + 1) * ‖a‖ := mul_nonneg (by linarith) (norm_nonneg a)
      calc
        ‖ω‖ ^ 2 ≤ ((U + 1) * ‖a‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg ω]) hlin
        _ = (U + 1) ^ 2 * ‖a‖ ^ 2 := by ring
  have halpha : lamMin * ‖a‖ ^ 2 ≤ alphaVar d.cov a := hlo a
  calc
    (lamMin / (U + 1) ^ 2) * ‖ω‖ ^ 2
        ≤ (lamMin / (U + 1) ^ 2) * ((U + 1) ^ 2 * ‖a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hω_norm (by positivity)
    _ = lamMin * ‖a‖ ^ 2 := by field_simp
    _ ≤ alphaVar d.cov a := halpha

/-- First-order linear approximation `\tau_L(\theta) = \tau(\theta_0) +
\langle \nabla \tau(\theta_0), \theta - \theta_0 \rangle`. -/
noncomputable def linearizedTarget (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  τ θ₀ + ⟪gradient τ θ₀, θ - θ₀⟫

lemma linearizedTarget_def (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin p)) :
    linearizedTarget τ θ₀ θ = τ θ₀ + ⟪gradient τ θ₀, θ - θ₀⟫ := rfl

lemma linearizedTarget_eq_add_inner (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin p)) :
    linearizedTarget τ θ₀ θ =
      (τ θ₀ - ⟪gradient τ θ₀, θ₀⟫) + ⟪gradient τ θ₀, θ⟫ := by
  rw [linearizedTarget_def, inner_sub_right]
  ring

/-- Jacobian matrix `D\tau(\theta_0) \in \mathbb{R}^{q \times p}` of a multivalued target map
`\tau : \mathbb{R}^p \to \mathbb{R}^q`. -/
noncomputable def jacobianMatrix (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin q) (Fin p) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin q) ℝ).toBasis (fderiv ℝ τ θ₀).toLinearMap

lemma jacobianMatrix_def (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    jacobianMatrix τ θ₀ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin q) ℝ).toBasis (fderiv ℝ τ θ₀).toLinearMap := rfl

lemma toLp_jacobianMatrix_mulVec (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ v : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ v.ofLp) = fderiv ℝ τ θ₀ v := by
  ext j
  have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin q) ℝ).toBasis (fderiv ℝ τ θ₀).toLinearMap v
  have hj := congrFun h j
  simp only [mulVec, dotProduct] at hj
  rw [OrthonormalBasis.coe_toBasis_repr_apply (EuclideanSpace.basisFun (Fin q) ℝ),
    EuclideanSpace.basisFun_repr] at hj
  simp_rw [OrthonormalBasis.coe_toBasis_repr_apply (EuclideanSpace.basisFun (Fin p) ℝ),
    EuclideanSpace.basisFun_repr] at hj
  simpa [jacobianMatrix_def, mulVec, dotProduct] using hj

/-- First-order linear approximation `\tau_L(\theta) = \tau(\theta_0) +
D\tau(\theta_0)(\theta - \theta_0)` for a multivalued target `\tau : \mathbb{R}^p \to \mathbb{R}^q`.
-/
noncomputable def linearizedTargetMV (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin q) :=
  τ θ₀ + WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ (θ - θ₀).ofLp)

lemma linearizedTargetMV_def (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ θ : EuclideanSpace ℝ (Fin p)) :
    linearizedTargetMV τ θ₀ θ =
      τ θ₀ + WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ (θ - θ₀).ofLp) := rfl

lemma linearizedTargetMV_eq_add_mulVec (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ₀ θ : EuclideanSpace ℝ (Fin p)) :
    linearizedTargetMV τ θ₀ θ =
      (τ θ₀ - WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ θ₀.ofLp)) +
        WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ θ.ofLp) := by
  ext j; simp [linearizedTargetMV_def, mulVec_sub]; ring

/-- General affine MSE identity for a fixed bias `b`: if `\tilde{S}` has mean
`\Lambda_{\mathcal{E}} \theta + (b, 0)^\top`, covariance `\Sigma`, and
`\Lambda_{\mathcal{E}}^\top a = \omega`, then `\mathbb{E}[(\omega_0 + \langle a, \tilde{S} \rangle
- (\omega_0 + \langle \omega, \theta \rangle))^2] = \alpha(\mathcal{E}, \Sigma, a) +
\langle a_{1:p_o}, b \rangle^2`. -/
theorem mse_affine_eq_alphaVar_add_inner_sq {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {b : EuclideanSpace ℝ (Fin p_o)}
    {μ : Measure (EuclideanSpace ℝ (Fin p_o ⊕ E))}
    (hμ : IsReportedEstimateLaw Λ_E covM θ b μ)
    (ω₀ : ℝ) (ω : EuclideanSpace ℝ (Fin p))
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E))
    (ha : Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp) :
    ∫ s, ((ω₀ + ⟪a, s⟫) - (ω₀ + ⟪ω, θ⟫)) ^ 2 ∂μ =
      alphaVar covM a + ⟪obsPart a, b⟫ ^ 2 := by
  rcases hμ with ⟨hprob, hmem, hmean, hcov⟩
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p_o ⊕ E)) := innerSL ℝ a
  have hL_mem : MemLp L 2 μ := hmem.continuousLinearMap_comp L
  have hL_int : Integrable L μ := hL_mem.integrable one_le_two
  have hL_mean : ∫ s, L s ∂μ = ⟪ω, θ⟫ + ⟪obsPart a, b⟫ := by
    have hid : (∫ x : EuclideanSpace ℝ (Fin p_o ⊕ E), id x ∂μ) = ∫ s, s ∂μ := rfl
    change ∫ s, L (id s) ∂μ = ⟪ω, θ⟫ + ⟪obsPart a, b⟫
    rw [L.integral_comp_comm (hmem.integrable one_le_two), hid, hmean]
    simp only [L, innerSL_apply_apply]
    rw [inner_meanVec_eq]
    have ha' : WithLp.toLp 2 (Λ_Eᵀ *ᵥ a.ofLp) = ω := by
      ext j
      exact congrFun ha j
    rw [ha']
  have hvar_eq : Var[L; μ] = alphaVar covM a := by
    have h1 : Var[L; μ] = covarianceBilin μ a a := by
      rw [← covariance_self hL_mem.aemeasurable]
      exact (covarianceBilin_apply_eq_cov hmem a a).symm
    rw [h1, TauCeti.covarianceBilin_eq_covMatrix μ hmem a a, hcov]
    simp only [alphaVar_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 1
  have hdecomp := variance_eq_integral (μ := μ) hL_mem.aemeasurable
  have hint_eq :
      (fun s ↦ ((ω₀ + ⟪a, s⟫) - (ω₀ + ⟪ω, θ⟫)) ^ 2) =
      (fun s ↦ ((L s - ∫ x, L x ∂μ) + ⟪obsPart a, b⟫) ^ 2) := by
    ext s
    rw [hL_mean]
    simp only [L, innerSL_apply_apply]
    ring
  rw [hint_eq]
  have hexp :
      (fun s ↦ ((L s - ∫ x, L x ∂μ) + ⟪obsPart a, b⟫) ^ 2) =
      (fun s ↦ (L s - ∫ x, L x ∂μ) ^ 2 +
        (2 * ⟪obsPart a, b⟫ * (L s - ∫ x, L x ∂μ) + ⟪obsPart a, b⟫ ^ 2)) := by
    ext s
    ring
  rw [hexp]
  have hint1 : Integrable (fun s ↦ (L s - ∫ x, L x ∂μ) ^ 2) μ :=
    (hL_mem.sub (memLp_const _)).integrable_sq
  have hint2a : Integrable (fun s ↦ 2 * ⟪obsPart a, b⟫ * (L s - ∫ x, L x ∂μ)) μ :=
    (hL_int.sub (integrable_const _)).const_mul _
  have hint2b : Integrable (fun _ : EuclideanSpace ℝ (Fin p_o ⊕ E) ↦ ⟪obsPart a, b⟫ ^ 2) μ :=
    integrable_const _
  have hint2 : Integrable (fun s ↦
      2 * ⟪obsPart a, b⟫ * (L s - ∫ x, L x ∂μ) + ⟪obsPart a, b⟫ ^ 2) μ :=
    hint2a.add hint2b
  have hconst : (∫ _ : EuclideanSpace ℝ (Fin p_o ⊕ E), ⟪obsPart a, b⟫ ^ 2 ∂μ) =
      ⟪obsPart a, b⟫ ^ 2 := by simp
  rw [integral_add hint1 hint2, integral_add hint2a hint2b,
    integral_const_mul, integral_sub hL_int (integrable_const _),
    hconst, integral_const, probReal_univ, one_smul, sub_self, mul_zero, zero_add,
    ← hdecomp, hvar_eq]

/-- Worst-case MSE identity for linear estimators: worst-case MSE of
`\hat{\tau}_a = \omega_0 + \langle a, \tilde{S}_{\mathcal{E}, \Sigma} \rangle` over
`b \in \mathcal{B}(B)` equals `R_B(\mathcal{E}, \Sigma, a) = \alpha(\mathcal{E}, \Sigma, a) +
B^2 \beta(\mathcal{E}, a)`. -/
theorem linear_risk_curve_eq {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} (C : UncertaintySet p_o) (B : ℝ)
    (μ : EuclideanSpace ℝ (Fin p_o) → Measure (EuclideanSpace ℝ (Fin p_o ⊕ E)))
    (hμ : ∀ b ∈ uncertaintyBall C B, IsReportedEstimateLaw Λ_E covM θ b (μ b))
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E))
    (ha : Λ_Eᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp) :
    sSup ((fun b ↦ ∫ s,
      ((τ θ₀ - ⟪gradient τ θ₀, θ₀⟫) + ⟪a, s⟫ - linearizedTarget τ θ₀ θ) ^ 2 ∂(μ b)) ''
        uncertaintyBall C B) =
      riskCurve C covM a B := by
  let ω₀ := τ θ₀ - ⟪gradient τ θ₀, θ₀⟫
  have hpt : ∀ b ∈ uncertaintyBall C B,
      ∫ s, (ω₀ + ⟪a, s⟫ - linearizedTarget τ θ₀ θ) ^ 2 ∂(μ b) =
        alphaVar covM a + ⟪obsPart a, b⟫ ^ 2 := by
    intro b hb
    have heq : (fun s ↦ (ω₀ + ⟪a, s⟫ - linearizedTarget τ θ₀ θ) ^ 2) =
        (fun s ↦ ((ω₀ + ⟪a, s⟫) - (ω₀ + ⟪gradient τ θ₀, θ⟫)) ^ 2) := by
      ext s
      rw [linearizedTarget_eq_add_inner]
    rw [heq]
    exact mse_affine_eq_alphaVar_add_inner_sq (hμ b hb) ω₀ (gradient τ θ₀) a ha
  have himg : ((fun b ↦ ∫ s, (ω₀ + ⟪a, s⟫ - linearizedTarget τ θ₀ θ) ^ 2 ∂(μ b)) ''
        uncertaintyBall C B) =
      (fun x : ℝ ↦ alphaVar covM a + x) ''
        ((fun b ↦ ⟪obsPart a, b⟫ ^ 2) '' uncertaintyBall C B) := by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟪obsPart a, b⟫ ^ 2, ⟨b, hb, rfl⟩, (hpt b hb).symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, hpt b hb⟩
  rw [himg, riskCurve_def, betaSens_def, ← sSup_uncertaintyBall_inner_sq C (obsPart a) B]
  let imgS := (fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪obsPart a, b⟫ ^ 2) '' uncertaintyBall C B
  have hS_ne : imgS.Nonempty := (uncertaintyBall_nonempty C B).image _
  have hS_bdd : BddAbove imgS := ((isCompact_uncertaintyBall C B).image (by fun_prop)).bddAbove
  have himg_bdd : BddAbove ((fun x : ℝ ↦ alphaVar covM a + x) '' imgS) := by
    obtain ⟨M, hM⟩ := hS_bdd
    refine ⟨alphaVar covM a + M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hM hx]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    gcongr
    exact le_csSup hS_bdd hx
  · rw [← le_sub_iff_add_le']
    refine csSup_le hS_ne fun x hx ↦ ?_
    rw [le_sub_iff_add_le']
    exact le_csSup himg_bdd (mem_image_of_mem _ hx)

/-- Multivariate MSE identity for a fixed bias `b` and gain matrix
`\Gamma \in \mathbb{R}^{p \times (p_o + |\mathcal{E}|)}` satisfying `\Gamma \Lambda_{\mathcal{E}}
= I_p`. -/
theorem mse_multivariate_eq_alphaVarMV_add_norm_sq {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {b : EuclideanSpace ℝ (Fin p_o)}
    {μ : Measure (EuclideanSpace ℝ (Fin p_o ⊕ E))}
    (hμ : IsReportedEstimateLaw Λ_E covM θ b μ)
    (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)) (θ₀ : EuclideanSpace ℝ (Fin p))
    (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) (hΓ : Γ * Λ_E = 1) :
    ∫ s, ‖((τ θ₀ - WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ θ₀.ofLp)) +
      WithLp.toLp 2 ((jacobianMatrix τ θ₀ * Γ) *ᵥ s.ofLp) -
      linearizedTargetMV τ θ₀ θ)‖ ^ 2 ∂μ =
      alphaVarMV covM (jacobianMatrix τ θ₀) Γ +
        ‖WithLp.toLp 2 (((jacobianMatrix τ θ₀ * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2 := by
  have : IsProbabilityMeasure μ := hμ.1
  let Ω := jacobianMatrix τ θ₀
  change ∫ s, ‖(τ θ₀ - WithLp.toLp 2 (Ω *ᵥ θ₀.ofLp)) + WithLp.toLp 2 ((Ω * Γ) *ᵥ s.ofLp) -
    linearizedTargetMV τ θ₀ θ‖ ^ 2 ∂μ =
    alphaVarMV covM Ω Γ +
      ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2
  have hΩΓΛ : Ω * Γ * Λ_E = Ω := by
    rw [Matrix.mul_assoc, hΓ, Matrix.mul_one]
  have hnorm_sum : ∀ s : EuclideanSpace ℝ (Fin p_o ⊕ E),
      ‖(τ θ₀ - WithLp.toLp 2 (Ω *ᵥ θ₀.ofLp)) + WithLp.toLp 2 ((Ω * Γ) *ᵥ s.ofLp) -
        linearizedTargetMV τ θ₀ θ‖ ^ 2 =
      ∑ j : Fin q, (((0 : ℝ) + ⟪WithLp.toLp 2 ((Ω * Γ) j), s⟫) -
        ((0 : ℝ) + ⟪WithLp.toLp 2 (Ω j), θ⟫)) ^ 2 := by
    intro s
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearizedTargetMV_eq_add_mulVec]
    have h1 : ⟪WithLp.toLp 2 ((Ω * Γ) j), s⟫ = ((Ω * Γ) *ᵥ s.ofLp) j := by
      simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]
    have h2 : ⟪WithLp.toLp 2 (Ω j), θ⟫ = (Ω *ᵥ θ.ofLp) j := by
      simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]
    rw [h1, h2]
    simp only [PiLp.sub_apply, PiLp.add_apply, zero_add]
    dsimp only [Ω]
    ring
  simp_rw [hnorm_sum]
  let g : Fin q → EuclideanSpace ℝ (Fin p_o ⊕ E) → ℝ := fun j s ↦
    (((0 : ℝ) + ⟪WithLp.toLp 2 ((Ω * Γ) j), s⟫) - ((0 : ℝ) + ⟪WithLp.toLp 2 (Ω j), θ⟫)) ^ 2
  have hint_j : ∀ j : Fin q, Integrable (g j) μ := by
    intro j
    let aj : EuclideanSpace ℝ (Fin p_o ⊕ E) := WithLp.toLp 2 ((Ω * Γ) j)
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p_o ⊕ E)) := innerSL ℝ aj
    have hL : MemLp L 2 μ := hμ.2.1.continuousLinearMap_comp L
    have hfn : g j = fun s ↦ (L s - ⟪WithLp.toLp 2 (Ω j), θ⟫) ^ 2 := by
      ext s; simp only [g, L, innerSL_apply_apply, zero_add]; rfl
    rw [hfn]
    exact (hL.sub (memLp_const _)).integrable_sq
  have hint_sum : ∀ S : Finset (Fin q),
      Integrable (fun s ↦ ∑ j ∈ S, g j s) μ ∧
      ∫ s, ∑ j ∈ S, g j s ∂μ = ∑ j ∈ S, ∫ s, g j s ∂μ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      have hj_int : Integrable (g j) μ := hint_j j
      have hadd_fn : (fun s ↦ ∑ k ∈ insert j S, g k s) =
          (fun s ↦ g j s + ∑ k ∈ S, g k s) := by ext s; exact Finset.sum_insert hj
      refine ⟨?_, ?_⟩
      · rw [hadd_fn]; exact hj_int.add ih.1
      · rw [hadd_fn, integral_add hj_int ih.1, ih.2, Finset.sum_insert hj]
  change ∫ s, ∑ j : Fin q, g j s ∂μ =
    alphaVarMV covM Ω Γ + ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2
  rw [(hint_sum Finset.univ).2, alphaVarMV_eq_sum_alphaVar,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have haj : Λ_Eᵀ *ᵥ (WithLp.toLp 2 ((Ω * Γ) j) : EuclideanSpace ℝ (Fin p_o ⊕ E)).ofLp =
      (WithLp.toLp 2 (Ω j) : EuclideanSpace ℝ (Fin p)).ofLp := by
    ext k
    have h := congrFun (congrFun hΩΓΛ j) k
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using h
  change ∫ s, (((0 : ℝ) + ⟪WithLp.toLp 2 ((Ω * Γ) j), s⟫) -
      ((0 : ℝ) + ⟪WithLp.toLp 2 (Ω j), θ⟫)) ^ 2 ∂μ =
    alphaVar covM (WithLp.toLp 2 ((Ω * Γ) j)) +
      (WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp) : EuclideanSpace ℝ (Fin q)) j ^ 2
  rw [mse_affine_eq_alphaVar_add_inner_sq hμ 0 (WithLp.toLp 2 (Ω j))
    (WithLp.toLp 2 ((Ω * Γ) j)) haj]
  congr 1
  have hinner : ⟪obsPart (WithLp.toLp 2 ((Ω * Γ) j) : EuclideanSpace ℝ (Fin p_o ⊕ E)), b⟫ =
      (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp) j := by
    simp [obsPart_def, PiLp.inner_apply, mulVec, dotProduct, mul_comm]
  rw [hinner]

/-- Multivariate worst-case MSE identity: worst-case multivariate MSE over `b \in \mathcal{B}(B)`
equals `R_B(\mathcal{E}, \Sigma, \Gamma_{\mathcal{E}}(W))`. -/
theorem multivariate_risk_curve_eq {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} (C : UncertaintySet p_o) {B : ℝ} (hB : 0 ≤ B)
    (μ : EuclideanSpace ℝ (Fin p_o) → Measure (EuclideanSpace ℝ (Fin p_o ⊕ E)))
    (hμ : ∀ b ∈ uncertaintyBall C B, IsReportedEstimateLaw Λ_E covM θ b (μ b))
    (τ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)) (θ₀ : EuclideanSpace ℝ (Fin p))
    (Γ : Matrix (Fin p) (Fin p_o ⊕ E) ℝ) (hΓ : Γ * Λ_E = 1) :
    sSup ((fun b ↦ ∫ s, ‖((τ θ₀ - WithLp.toLp 2 (jacobianMatrix τ θ₀ *ᵥ θ₀.ofLp)) +
      WithLp.toLp 2 ((jacobianMatrix τ θ₀ * Γ) *ᵥ s.ofLp) -
      linearizedTargetMV τ θ₀ θ)‖ ^ 2 ∂(μ b)) '' uncertaintyBall C B) =
      riskCurveMV C covM (jacobianMatrix τ θ₀) Γ B := by
  let Ω := jacobianMatrix τ θ₀
  let Ω₀ := τ θ₀ - WithLp.toLp 2 (Ω *ᵥ θ₀.ofLp)
  have himg : ((fun b ↦ ∫ s, ‖Ω₀ + WithLp.toLp 2 ((Ω * Γ) *ᵥ s.ofLp) -
        linearizedTargetMV τ θ₀ θ‖ ^ 2 ∂(μ b)) '' uncertaintyBall C B) =
      (fun x : ℝ ↦ alphaVarMV covM Ω Γ + x) ''
        ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
          ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2) ''
            uncertaintyBall C B) := by
    ext y; simp only [mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2,
        ⟨b, hb, rfl⟩, (mse_multivariate_eq_alphaVarMV_add_norm_sq (hμ b hb) τ θ₀ Γ hΓ).symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, mse_multivariate_eq_alphaVarMV_add_norm_sq (hμ b hb) τ θ₀ Γ hΓ⟩
  rw [himg, riskCurveMV_def, ← sSup_uncertaintyBall_mulVec_norm_sq C Ω Γ hB]
  let imgS := (fun b : EuclideanSpace ℝ (Fin p_o) ↦
    ‖WithLp.toLp 2 (((Ω * Γ).submatrix id Sum.inl) *ᵥ b.ofLp)‖ ^ 2) '' uncertaintyBall C B
  have hS_ne : imgS.Nonempty := (uncertaintyBall_nonempty C B).image _
  have hS_bdd : BddAbove imgS := ((isCompact_uncertaintyBall C B).image (by fun_prop)).bddAbove
  have himg_bdd : BddAbove ((fun x : ℝ ↦ alphaVarMV covM Ω Γ + x) '' imgS) := by
    obtain ⟨M, hM⟩ := hS_bdd
    refine ⟨alphaVarMV covM Ω Γ + M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hM hx]
  change sSup ((fun x : ℝ ↦ alphaVarMV covM Ω Γ + x) '' imgS) = alphaVarMV covM Ω Γ + sSup imgS
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; gcongr; exact le_csSup hS_bdd hx
  · rw [← le_sub_iff_add_le']
    refine csSup_le hS_ne fun x hx ↦ ?_
    rw [le_sub_iff_add_le']
    exact le_csSup himg_bdd (mem_image_of_mem _ hx)

end AssumptionsAndMSE

end Papers.arxiv_2510_23434

