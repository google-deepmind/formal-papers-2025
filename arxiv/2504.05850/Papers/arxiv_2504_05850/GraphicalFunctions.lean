module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TwoVecStabWeyl
public import Papers.arxiv_2504_05850.TwoPointPeriodLift

/-!
# Graphical Functions with Spin and Tensor Component Extraction

Section 6 of `arXiv:2504.05850v2` (`gft2.tex:702--774`): graphical functions
`graphicalFunction` (`\label{fdef0}`), orthogonal covariance equivalence (`\label{fdef}`),
stabilizer $O(D-2)$ invariance, real `PairPartition2` Gram duality `graphicalFunctionDualReal`,
scalar components `graphicalFunctionCoeff` (`\label{fGcomps}`, `\label{FG}`), uniqueness, and
the explicit spin-1 dual lift (`\label{zz}`).

## Main declarations

* `graphicalFunction`, `graphicalFunction_def`, `threePointIntegral_eq_smul_graphicalFunction`,
  `threePointIntegral_frame_smul`.
* `graphicalFunction_isTwoVecStabInvariant`.
* `sum_pairTensor2_frame_mul_eq_real`, `graphicalFunctionDualReal`,
  `graphicalFunctionDualReal_symm`, `sum_evalPairBilin2Real_mul_graphicalFunctionDualReal`.
* `graphicalFunctionCoeff`, `graphicalFunction_eq_sum_pairTensor2`,
  `graphicalFunctionCoeff_unique`, `graphicalFunctionCoeff_fin1_eq`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 6
(`\label{fdef0}`, `\label{fdef}`, `\label{fGcomps}`, `\label{FG}`, `\label{zz}`,
lines 702--774).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

/-! ### Graphical functions and orthogonal covariance (`\label{fdef0}`, `\label{fdef}`) -/

/-- Graphical function of a three-point spin Feynman graph `G` (`\label{fdef0}`, `gft2.tex:702`):
$f_G^\alpha(z) = A_G^\alpha(0, \hat z_1, \hat z_2)$. -/
def graphicalFunction {Vint E I C : Type*} (D : ℕ) (hD : 2 ≤ D) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (z : ℂ) (α : I → Fin D) : ℝ :=
  threePointIntegral D G 0 (frameZ1 D hD) (frameZ2 D hD z) α

theorem graphicalFunction_def {Vint E I C : Type*} (D : ℕ) (hD : 2 ≤ D) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (z : ℂ) (α : I → Fin D) :
    graphicalFunction D hD G z α = threePointIntegral D G 0 (frameZ1 D hD) (frameZ2 D hD z) α := by
  unfold graphicalFunction; rfl

/-- Orthogonal equivalence between $A_G^\alpha(0, z_1, z_2)$ and $\|z_1\|^{-2\lambda N_G}
f_G^\alpha(z)$ (`\label{fdef}`, `gft2.tex:708--711`). -/
theorem threePointIntegral_eq_smul_graphicalFunction {Vint E I C : Type*} {D : ℕ}
    (hD : 2 ≤ D) (hD2 : D ≠ 2) [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    {z₁ z₂ : EuclideanSpace ℝ (Fin D)} (hz₁ : z₁ ≠ 0) {z : ℂ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (hU₁ : U (‖z₁‖⁻¹ • z₁) = frameZ1 D hD) (hU₂ : U (‖z₁‖⁻¹ • z₂) = frameZ2 D hD z)
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G ![0, frameZ1 D hD, frameZ2 D hD z] β))
    (α : I → Fin D) :
    threePointIntegral D G 0 z₁ z₂ α =
      ‖z₁‖ ^ (-(2 * lambdaDim D * scalingWeight D G)) *
        ∑ β : I → Fin D,
          (∏ i : I, U.symm (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
            graphicalFunction D hD G z β := by
  have hvec : (![0, ‖z₁‖⁻¹ • z₁, ‖z₁‖⁻¹ • z₂] : Fin 3 → EuclideanSpace ℝ (Fin D)) =
      fun j ↦ U.symm (![0, frameZ1 D hD, frameZ2 D hD z] j) := by
    ext j μ; fin_cases j
    · simp
    · change (‖z₁‖⁻¹ • z₁) μ = (U.symm (frameZ1 D hD)) μ
      rw [← hU₁, U.symm_apply_apply]
    · change (‖z₁‖⁻¹ • z₂) μ = (U.symm (frameZ2 D hD z)) μ
      rw [← hU₂, U.symm_apply_apply]
  rw [threePointIntegral_smul hD2 G hz₁, threePointIntegral_def, hvec,
    feynmanIntegral_comp_linearIsometryEquiv U.symm G ![0, frameZ1 D hD, frameZ2 D hD z] hint α]
  simp_rw [← threePointIntegral_def, ← graphicalFunction_def]

/-- Direct scaling specialization of `\label{fdef}` in the canonical frame (`r > 0`). -/
theorem threePointIntegral_frame_smul {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D) (hD2 : D ≠ 2)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) {r : ℝ} (hr : 0 < r) (z : ℂ) (α : I → Fin D) :
    threePointIntegral D G 0 (r • frameZ1 D hD) (r • frameZ2 D hD z) α =
      r ^ (-(2 * lambdaDim D * scalingWeight D G)) * graphicalFunction D hD G z α := by
  have hvec : (![0, r • frameZ1 D hD, r • frameZ2 D hD z] : Fin 3 → EuclideanSpace ℝ (Fin D)) =
      fun j ↦ r • ![0, frameZ1 D hD, frameZ2 D hD z] j := by
    ext j μ; fin_cases j <;> simp
  rw [threePointIntegral_def, hvec, feynmanIntegral_smul hD2 G hr, ← threePointIntegral_def,
    ← graphicalFunction_def]

/-- Every integrable graphical function `graphicalFunction D hD G z` is invariant under the
stabilizer $O(D-2)$ fixing $\hat z_1$ and $\hat z_2$. -/
theorem graphicalFunction_isTwoVecStabInvariant {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z : ℂ)
    (hint : ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, frameZ1 D hD, frameZ2 D hD z] β)) :
    IsTwoVecStabInvariant (frameZ1 D hD) (frameZ2 D hD z) (graphicalFunction D hD G z) := by
  rw [isTwoVecStabInvariant_def]
  intro U hU₁ hU₂ α
  have hcov := feynmanIntegral_comp_linearIsometryEquiv U G
    ![0, frameZ1 D hD, frameZ2 D hD z] hint α
  have hvec : (fun v : Fin 3 ↦ U (![0, frameZ1 D hD, frameZ2 D hD z] v)) =
      ![0, frameZ1 D hD, frameZ2 D hD z] := by
    ext j μ; fin_cases j
    · simp
    · change (U (frameZ1 D hD)) μ = frameZ1 D hD μ; rw [hU₁]
    · change (U (frameZ2 D hD z)) μ = frameZ2 D hD z μ; rw [hU₂]
  rw [hvec] at hcov
  simpa [graphicalFunction_def, threePointIntegral_def] using hcov.symm

/-! ### Real `PairPartition2` Gram duality, coefficients, and spin-1 dual lift (`\label{zz}`) -/

private lemma ofReal_pairTensor2_frame {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 ≤ D) (z : ℂ) (π : PairPartition2 I) (α : I → Fin D) :
    (pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] π α : ℂ) =
      pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π α := by
  have h1 : ∀ (σ : Equiv.Perm I) (hσ : Function.Involutive σ),
      (pairTensor ℝ σ hσ D α : ℂ) = pairTensor ℂ σ hσ D α := fun σ hσ ↦ by
    rw [pairTensor_eq_ite, pairTensor_eq_ite]; split_ifs <;> simp
  have hv : ∀ (a : Fin 2) (μ : Fin D),
      ((![frameZ1 D hD, frameZ2 D hD z] a μ : ℝ) : ℂ) = ![z1Vec D hD, z2Vec D hD z] a μ := by
    intro a μ; fin_cases a
    · simp [frameZ1_apply]; split_ifs <;> simp
    · simp [frameZ2_apply]; split_ifs <;> simp
  rw [pairTensor2_def, pairTensor2_def, Complex.ofReal_mul, h1, Complex.ofReal_prod]
  congr 1; refine Finset.prod_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp [hv]

/-- Real Gram matrix contraction for canonical frame vectors (`\label{zij}`, `gft2.tex:729, 749`).
-/
theorem sum_pairTensor2_frame_mul_eq_real {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 ≤ D) (z : ℂ) (π₁ π₂ : PairPartition2 I) :
    (∑ α : I → Fin D, pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] π₁ α *
      pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] π₂ α) =
      evalPairBilinMatrix2Real I D z π₁ π₂ := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_pairTensor2_frame hD z]
  rw [sum_pairTensor2_canonical_bilinear_mul_eq hD z π₁ π₂, ofReal_evalPairBilinMatrix2Real]

/-- Real-evaluated dual basis matrix $\langle \pi, \hat\sigma \rangle_2$ on `PairPartition2 I`
(`gft2.tex:746--750`). -/
def graphicalFunctionDualReal (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) (z : ℂ) :
    Matrix (PairPartition2 I) (PairPartition2 I) ℝ :=
  (evalPairBilinMatrix2Real I D z)⁻¹

theorem graphicalFunctionDualReal_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) (z : ℂ) :
    graphicalFunctionDualReal I D z = (evalPairBilinMatrix2Real I D z)⁻¹ := by
  unfold graphicalFunctionDualReal; rfl

theorem graphicalFunctionDualReal_symm (I : Type*) [Fintype I] [DecidableEq I]
    (π σ : PairPartition2 I) (D : ℕ) (z : ℂ) :
    graphicalFunctionDualReal I D z π σ = graphicalFunctionDualReal I D z σ π := by
  have hsym : (evalPairBilinMatrix2Real I D z)ᵀ = evalPairBilinMatrix2Real I D z := by
    ext a b
    rw [Matrix.transpose_apply, evalPairBilinMatrix2Real_apply, evalPairBilinMatrix2Real_apply,
      evalPairBilin2_symm]
  have hinv_symm : (evalPairBilinMatrix2Real I D z)⁻¹ᵀ = (evalPairBilinMatrix2Real I D z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  rw [graphicalFunctionDualReal_def]
  exact congrFun (congrFun hinv_symm σ) π

/-- Biorthogonality $\sum_{\sigma \in \Pi_2^I} \langle \tau, \sigma \rangle_2
\hat D_2(\pi, \sigma) = \delta_{\tau, \pi}$ for $2 + |I|/2 \le D$ and $\mathrm{Im}\, z \ne 0$. -/
theorem sum_evalPairBilin2Real_mul_graphicalFunctionDualReal (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) (τ π : PairPartition2 I) :
    (∑ σ : PairPartition2 I,
      evalPairBilinMatrix2Real I D z τ σ * graphicalFunctionDualReal I D z π σ) =
      if τ = π then 1 else 0 := by
  have hunit : IsUnit (evalPairBilinMatrix2Real I D z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (evalPairBilinMatrix2Real_posDef I hD hz).isUnit
  have hmul := Matrix.mul_nonsing_inv (evalPairBilinMatrix2Real I D z) hunit
  have hent := congrFun (congrFun hmul τ) π
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hent
  rw [graphicalFunctionDualReal_symm I π σ D z, graphicalFunctionDualReal_def]

/-- Scalar graphical function component $f_{G,\pi}(z)$ (`\label{fGcomps}`, `\label{FG}`,
`gft2.tex:734--744`). -/
def graphicalFunctionCoeff {Vint E I C : Type*} (D : ℕ) (hD : 2 ≤ D) [Fintype Vint]
    [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z : ℂ) (π : PairPartition2 I) : ℝ :=
  ∑ σ : PairPartition2 I, graphicalFunctionDualReal I D z π σ *
    ∑ α : I → Fin D, graphicalFunction D hD G z α *
      pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] σ α

theorem graphicalFunctionCoeff_def {Vint E I C : Type*} (D : ℕ) (hD : 2 ≤ D) [Fintype Vint]
    [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z : ℂ) (π : PairPartition2 I) :
    graphicalFunctionCoeff D hD G z π =
      ∑ σ : PairPartition2 I, graphicalFunctionDualReal I D z π σ *
        ∑ α : I → Fin D, graphicalFunction D hD G z α *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] σ α := by
  unfold graphicalFunctionCoeff; rfl

/-- Tensor component decomposition (`\label{fGcomps}`, `\label{FG}`, `gft2.tex:734--744`):
for $2 + |I|/2 \le D$, $\mathrm{Im}\, z \ne 0$, and integrable $A_G^\alpha(0, \hat z_1, \hat z_2)$,
$f_G^\alpha(z) = \sum_{\pi \in \Pi_2^I} f_{G,\pi}(z) g^{\pi^0} \hat z_1^{\pi^1}
\hat z_2^{\pi^2}$. -/
theorem graphicalFunction_eq_sum_pairTensor2 {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D) (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    {z : ℂ} (hz : z.im ≠ 0)
    (hint : ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, frameZ1 D (by omega), frameZ2 D (by omega) z] β))
    (α : I → Fin D) :
    graphicalFunction D (by omega) G z α =
      ∑ π : PairPartition2 I, graphicalFunctionCoeff D (by omega) G z π *
        pairTensor2 ℝ ![frameZ1 D (by omega), frameZ2 D (by omega) z] π α := by
  have h2D : 2 ≤ D := by omega
  obtain ⟨c, hc⟩ := twoVecStabInvariant_eq_sum_pairTensor2 h2D hz
    (graphicalFunction_isTwoVecStabInvariant h2D G z hint)
  have hc_eq : ∀ π : PairPartition2 I, graphicalFunctionCoeff D h2D G z π = c π := fun π ↦ by
    rw [graphicalFunctionCoeff_def]
    have hinner : ∀ σ : PairPartition2 I,
        (∑ β : I → Fin D, graphicalFunction D h2D G z β *
          pairTensor2 ℝ ![frameZ1 D h2D, frameZ2 D h2D z] σ β) =
          ∑ τ : PairPartition2 I, c τ * evalPairBilinMatrix2Real I D z τ σ := fun σ ↦ by
      simp_rw [hc, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_pairTensor2_frame_mul_eq_real h2D z τ σ]
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
    have hτ : ∀ τ : PairPartition2 I,
        (∑ σ : PairPartition2 I, graphicalFunctionDualReal I D z π σ *
          (c τ * evalPairBilinMatrix2Real I D z τ σ)) =
          c τ * if τ = π then 1 else 0 := fun τ ↦ by
      rw [← sum_evalPairBilin2Real_mul_graphicalFunctionDualReal I hD hz τ π, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [hτ]; simp
  simp_rw [hc_eq]; exact hc α

/-- Uniqueness of the graphical-function component coefficients $f_{G,\pi}(z)$ (`\label{FG}`)
for $2 + |I|/2 \le D$ and $\mathrm{Im}\, z \ne 0$. -/
theorem graphicalFunctionCoeff_unique {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D) (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    {z : ℂ} (hz : z.im ≠ 0) (c : PairPartition2 I → ℝ)
    (hc : ∀ α : I → Fin D, graphicalFunction D (by omega) G z α =
      ∑ π : PairPartition2 I,
        c π * pairTensor2 ℝ ![frameZ1 D (by omega), frameZ2 D (by omega) z] π α)
    (π : PairPartition2 I) :
    graphicalFunctionCoeff D (by omega) G z π = c π := by
  have h2D : 2 ≤ D := by omega
  rw [graphicalFunctionCoeff_def]
  have hinner : ∀ σ : PairPartition2 I,
      (∑ β : I → Fin D, graphicalFunction D h2D G z β *
        pairTensor2 ℝ ![frameZ1 D h2D, frameZ2 D h2D z] σ β) =
        ∑ τ : PairPartition2 I, c τ * evalPairBilinMatrix2Real I D z τ σ := fun σ ↦ by
    simp_rw [hc, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_pairTensor2_frame_mul_eq_real h2D z τ σ]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  have hτ : ∀ τ : PairPartition2 I,
      (∑ σ : PairPartition2 I, graphicalFunctionDualReal I D z π σ *
        (c τ * evalPairBilinMatrix2Real I D z τ σ)) = c τ * if τ = π then 1 else 0 := fun τ ↦ by
    rw [← sum_evalPairBilin2Real_mul_graphicalFunctionDualReal I hD hz τ π, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hτ]; simp

/-- Explicit spin-1 dual lift (`\label{zz}`, `gft2.tex:760--773`): for `I = Fin 1`, $2 \le D$,
and $\mathrm{Im}\, z \ne 0$, the coefficients $f_{G,\hat{(\emptyset,1,\emptyset)}}(z)$ and
$f_{G,\hat{(\emptyset,\emptyset,1)}}(z)$ recover the explicit formulas from
`BilinearDuals.dualPartition2_fin1_qSlot1` and `dualPartition2_fin1_qSlot2`. -/
theorem graphicalFunctionCoeff_fin1_eq {Vint E C : Type*} {D : ℕ} (hD : 2 ≤ D) [Fintype Vint]
    [Fintype E] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E (Fin 1) C)
    {z : ℂ} (hz : z.im ≠ 0) :
    let zbar := starRingEnd ℂ z
    let G₁ : ℂ := ∑ α : Fin 1 → Fin D,
      (graphicalFunction D hD G z α : ℂ) * (frameZ1 D hD (α 0) : ℂ)
    let G₂ : ℂ := ∑ α : Fin 1 → Fin D,
      (graphicalFunction D hD G z α : ℂ) * (frameZ2 D hD z (α 0) : ℂ)
    (graphicalFunctionCoeff D hD G z qSlot1 : ℂ) =
      (-4 * z * zbar * G₁ + 2 * (z + zbar) * G₂) / (z - zbar) ^ 2 ∧
    (graphicalFunctionCoeff D hD G z qSlot2 : ℂ) =
      (2 * (z + zbar) * G₁ - 4 * G₂) / (z - zbar) ^ 2 := by
  have hD' : 2 + Fintype.card (Fin 1) / 2 ≤ D := by simp; omega
  have hne : z - starRingEnd ℂ z ≠ 0 := by rw [Complex.sub_conj]; simp [hz, Complex.I_ne_zero]
  have hsq : (z - starRingEnd ℂ z) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hq12 : qSlot1 ≠ qSlot2 := fun h ↦ by
    have hs := congrArg (fun π : PairPartition2 (Fin 1) ↦ π.slot 0) h
    simp [qSlot1_def, qSlot2_def] at hs
  have ht1 : ∀ α : Fin 1 → Fin D,
      pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] qSlot1 α = frameZ1 D hD (α 0) := fun α ↦ by
    have hf : (Finset.univ.filter fun x : Fin 1 ↦ qSlot1.pair x = x) = {0} := by
      ext x; fin_cases x; simp [qSlot1_def]
    have hpt : pairTensor ℝ qSlot1.pair qSlot1.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp [qSlot1_def]
    rw [pairTensor2_def, hpt, one_mul, hf, Finset.prod_singleton]
    have hfix : qSlot1.pair 0 = 0 := by simp [qSlot1_def]
    rw [dite_eq_left hfix, fixedSlot_def]; simp [qSlot1_def]
  have ht2 : ∀ α : Fin 1 → Fin D,
      pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] qSlot2 α = frameZ2 D hD z (α 0) := fun α ↦ by
    have hf : (Finset.univ.filter fun x : Fin 1 ↦ qSlot2.pair x = x) = {0} := by
      ext x; fin_cases x; simp [qSlot2_def]
    have hpt : pairTensor ℝ qSlot2.pair qSlot2.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp [qSlot2_def]
    rw [pairTensor2_def, hpt, one_mul, hf, Finset.prod_singleton]
    have hfix : qSlot2.pair 0 = 0 := by simp [qSlot2_def]
    rw [dite_eq_left hfix, fixedSlot_def]; simp [qSlot2_def]
  let zbar := starRingEnd ℂ z
  let G₁ : ℂ := ∑ α : Fin 1 → Fin D, (graphicalFunction D hD G z α : ℂ) * (frameZ1 D hD (α 0) : ℂ)
  let G₂ : ℂ := ∑ α : Fin 1 → Fin D,
    (graphicalFunction D hD G z α : ℂ) * (frameZ2 D hD z (α 0) : ℂ)
  let d1 : ℂ := graphicalFunctionDualReal (Fin 1) D z qSlot1 qSlot1
  let d2 : ℂ := graphicalFunctionDualReal (Fin 1) D z qSlot1 qSlot2
  let e1 : ℂ := graphicalFunctionDualReal (Fin 1) D z qSlot2 qSlot1
  let e2 : ℂ := graphicalFunctionDualReal (Fin 1) D z qSlot2 qSlot2
  have hB11 : (evalPairBilinMatrix2Real (Fin 1) D z qSlot1 qSlot1 : ℂ) = 1 := by
    rw [← sum_pairTensor2_frame_mul_eq_real hD z qSlot1 qSlot1]
    push_cast; simp_rw [ht1]
    let e : (Fin 1 → Fin D) ≃ Fin D := ⟨fun α ↦ α 0, fun μ _ ↦ μ, fun α ↦ by
      ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun x : Fin 1 → Fin D ↦
      (frameZ1 D hD (x 0) : ℂ) * (frameZ1 D hD (x 0) : ℂ))
      (fun μ : Fin D ↦ (frameZ1 D hD μ : ℂ) * (frameZ1 D hD μ : ℂ)) fun _ ↦ rfl]
    have hin : (∑ μ : Fin D, frameZ1 D hD μ * frameZ1 D hD μ) =
        ⟪frameZ1 D hD, frameZ1 D hD⟫ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hre : (∑ x : Fin D, (frameZ1 D hD x : ℂ) * (frameZ1 D hD x : ℂ)) =
        ((∑ μ : Fin D, frameZ1 D hD μ * frameZ1 D hD μ : ℝ) : ℂ) := by push_cast; rfl
    rw [hre, hin, inner_frameZ1, Complex.ofReal_one]
  have hB12 : (evalPairBilinMatrix2Real (Fin 1) D z qSlot1 qSlot2 : ℂ) = (z + zbar) / 2 := by
    rw [← sum_pairTensor2_frame_mul_eq_real hD z qSlot1 qSlot2]
    push_cast; simp_rw [ht1, ht2]
    let e : (Fin 1 → Fin D) ≃ Fin D := ⟨fun α ↦ α 0, fun μ _ ↦ μ, fun α ↦ by
      ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun x : Fin 1 → Fin D ↦
      (frameZ1 D hD (x 0) : ℂ) * (frameZ2 D hD z (x 0) : ℂ))
      (fun μ : Fin D ↦ (frameZ1 D hD μ : ℂ) * (frameZ2 D hD z μ : ℂ)) fun _ ↦ rfl]
    have hin : (∑ μ : Fin D, frameZ1 D hD μ * frameZ2 D hD z μ) =
        ⟪frameZ1 D hD, frameZ2 D hD z⟫ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hre : (∑ x : Fin D, (frameZ1 D hD x : ℂ) * (frameZ2 D hD z x : ℂ)) =
        ((∑ μ : Fin D, frameZ1 D hD μ * frameZ2 D hD z μ : ℝ) : ℂ) := by push_cast; rfl
    rw [hre, hin, inner_frameZ1_frameZ2]
    exact Complex.ext (by simp [zbar]) (by simp [zbar])
  have hB21 : (evalPairBilinMatrix2Real (Fin 1) D z qSlot2 qSlot1 : ℂ) = (z + zbar) / 2 := by
    rw [evalPairBilinMatrix2Real_apply, evalPairBilin2_symm]; exact hB12
  have hB22 : (evalPairBilinMatrix2Real (Fin 1) D z qSlot2 qSlot2 : ℂ) = z * zbar := by
    rw [← sum_pairTensor2_frame_mul_eq_real hD z qSlot2 qSlot2]
    let e : (Fin 1 → Fin D) ≃ Fin D := ⟨fun α ↦ α 0, fun μ _ ↦ μ, fun α ↦ by
      ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    push_cast; simp_rw [ht2]
    rw [Fintype.sum_equiv e (fun x : Fin 1 → Fin D ↦
      (frameZ2 D hD z (x 0) : ℂ) * (frameZ2 D hD z (x 0) : ℂ))
      (fun μ : Fin D ↦ (frameZ2 D hD z μ : ℂ) * (frameZ2 D hD z μ : ℂ)) fun _ ↦ rfl]
    have hin : (∑ μ : Fin D, frameZ2 D hD z μ * frameZ2 D hD z μ) =
        ⟪frameZ2 D hD z, frameZ2 D hD z⟫ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hre : (∑ x : Fin D, (frameZ2 D hD z x : ℂ) * (frameZ2 D hD z x : ℂ)) =
        ((∑ μ : Fin D, frameZ2 D hD z μ * frameZ2 D hD z μ : ℝ) : ℂ) := by push_cast; rfl
    rw [hre, hin, inner_frameZ2]
    exact Complex.ext (by simp [zbar]) (by simp [zbar]; ring)
  have hb11 := congrArg (Complex.ofReal)
    (sum_evalPairBilin2Real_mul_graphicalFunctionDualReal (Fin 1) hD' hz qSlot1 qSlot1)
  have hb21 := congrArg (Complex.ofReal)
    (sum_evalPairBilin2Real_mul_graphicalFunctionDualReal (Fin 1) hD' hz qSlot2 qSlot1)
  have hb12 := congrArg (Complex.ofReal)
    (sum_evalPairBilin2Real_mul_graphicalFunctionDualReal (Fin 1) hD' hz qSlot1 qSlot2)
  have hb22 := congrArg (Complex.ofReal)
    (sum_evalPairBilin2Real_mul_graphicalFunctionDualReal (Fin 1) hD' hz qSlot2 qSlot2)
  rw [univ_pairPartition2_fin1, Finset.sum_pair hq12] at hb11 hb21 hb12 hb22
  simp only [Complex.ofReal_add, Complex.ofReal_mul, hB11, hB12, hB21, hB22, ↓reduceIte,
    hq12, hq12.symm, Complex.ofReal_one, Complex.ofReal_zero] at hb11 hb21 hb12 hb22
  have hd1_eq : d1 = -4 * z * zbar / (z - zbar) ^ 2 := by
    apply eq_div_of_mul_eq hsq
    have hlin : d1 + (z + zbar) / 2 * d2 = 1 := by simpa [d1, d2] using hb11
    have hlin2 : (z + zbar) / 2 * d1 + z * zbar * d2 = 0 := by simpa [d1, d2] using hb21
    linear_combination -4 * z * zbar * hlin + 2 * (z + zbar) * hlin2
  have hd2_eq : d2 = 2 * (z + zbar) / (z - zbar) ^ 2 := by
    apply eq_div_of_mul_eq hsq
    have hlin : d1 + (z + zbar) / 2 * d2 = 1 := by simpa [d1, d2] using hb11
    have hlin2 : (z + zbar) / 2 * d1 + z * zbar * d2 = 0 := by simpa [d1, d2] using hb21
    linear_combination 2 * (z + zbar) * hlin - 4 * hlin2
  have he1_eq : e1 = 2 * (z + zbar) / (z - zbar) ^ 2 := by
    apply eq_div_of_mul_eq hsq
    have hlin : e1 + (z + zbar) / 2 * e2 = 0 := by simpa [e1, e2] using hb12
    have hlin2 : (z + zbar) / 2 * e1 + z * zbar * e2 = 1 := by simpa [e1, e2] using hb22
    linear_combination -4 * z * zbar * hlin + 2 * (z + zbar) * hlin2
  have he2_eq : e2 = -4 / (z - zbar) ^ 2 := by
    apply eq_div_of_mul_eq hsq
    have hlin : e1 + (z + zbar) / 2 * e2 = 0 := by simpa [e1, e2] using hb12
    have hlin2 : (z + zbar) / 2 * e1 + z * zbar * e2 = 1 := by simpa [e1, e2] using hb22
    linear_combination 2 * (z + zbar) * hlin - 4 * hlin2
  constructor <;>
  · rw [graphicalFunctionCoeff_def, univ_pairPartition2_fin1, Finset.sum_pair hq12]
    push_cast; simp_rw [ht1, ht2]
    first
    | (change d1 * G₁ + d2 * G₂ = _; rw [hd1_eq, hd2_eq]; ring)
    | (change e1 * G₁ + e2 * G₂ = _; rw [he1_eq, he2_eq]; ring)

end Papers.arxiv_2504_05850
end
