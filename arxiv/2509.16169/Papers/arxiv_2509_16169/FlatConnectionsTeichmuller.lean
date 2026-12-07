module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16169.LoopSl2Cocycle
public import Papers.arxiv_2509_16169.SurfaceConnections

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Flat `\mathfrak{sl}_2(\mathbb{R})`-Connections, Hyperbolic Coframes, and Teichmüller Reduction

This module formalizes Sections 3.2 and 3.3 (`Paper/Sec3/3.2_Ex2/` and `Paper/Sec3/3.3_Ex3/`) of
Viacheslav Goncharov, *"An easier way to compute 2-cocycles coming from a reduction for semidirect
products"* (`arXiv:2509.16169v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Section 3.2 (Boundary `L\mathfrak{sl}_2(\mathbb{R})` connections and stabilizer cocycles)**:
  `Papers.arxiv_2509_16169.cartanVectFieldLoop`,
  `Papers.arxiv_2509_16169.cartanLieDerivative`,
  `Papers.arxiv_2509_16169.cartanLieDerivative_eq_derivLoopSl2_funMul`,
  `Papers.arxiv_2509_16169.isInfinitesimalLift_neg_cartanVectFieldLoop`,
  `Papers.arxiv_2509_16169.diffMomentum_eq_neg_half_tracePairing_cartan`,
  `Papers.arxiv_2509_16169.flatConnection_boundary_diffCocycle_eq_zero`,
  `Papers.arxiv_2509_16169.flatConnection_stabilizerCocycle_right_eq_gelfandFuchs`,
  `Papers.arxiv_2509_16169.flatConnection_stabilizerCocycle_left_eq_neg_gelfandFuchs`,
  `Papers.arxiv_2509_16169.flatConnection_stabilizerCocycle_add_eq`,
  `Papers.arxiv_2509_16169.flatConnection_stabilizerCocycle_add_eq_gelfandFuchs`,
  and the `2`-dimensional `SmoothForm` boundary pullback bridge
  `Papers.arxiv_2509_16169.pullbackBoundaryLoop`,
  `Papers.arxiv_2509_16169.pullbackBoundaryZeroForm`,
  `Papers.arxiv_2509_16169.pullbackBoundaryLoop_lieDeriv_of_isFlat`, and
  `Papers.arxiv_2509_16169.boundaryIntegral_wedgeWith_mextDeriv_eq_neg_loopSl2Cocycle`.
* **Section 3.3.0 (Alekseev–Meinrenken coframe connection and hyperbolic Cartan equations)**:
  `Papers.arxiv_2509_16169.coframeConnection`,
  `Papers.arxiv_2509_16169.IsHyperbolicCoframe`,
  `Papers.arxiv_2509_16169.isFlatConnection_coframeConnection_iff`, and the global non-degenerate
  hyperbolic plane witness `Papers.arxiv_2509_16169.hyperbolicPlane_coframe_nonvacuous`.
* **Section 3.3.1 (Teichmüller momentum map and stabilizer cocycle)**:
  `Papers.arxiv_2509_16169.teichMomentum`,
  `Papers.arxiv_2509_16169.teichMomentum_stabilizerCocycle_left_eq_neg_gelfandFuchs`,
  `Papers.arxiv_2509_16169.teichMomentum_stabilizerCocycle_signFlip_eq_gelfandFuchs`, and
  `Papers.arxiv_2509_16169.teichMomentum_stabilizerCocycle_cartan_eq_neg_gelfandFuchs`.
-/

public section

open LieAlgebra LieAlgebra.Virasoro LieModule.Cohomology Matrix MeasureTheory TauCeti
  intervalIntegral
open scoped ContDiff Manifold Matrix.Norms.Operator Real Papers.arxiv_2509_16169

namespace Papers.arxiv_2509_16169

/-! ### Part 1: Section 3.2 — Boundary `L\mathfrak{sl}_2(\mathbb{R})` Connection and Cocycle -/

/-- Contraction `X_f = \iota_{f\partial_\theta} A_\theta = f A_\theta \in
L\mathfrak{sl}_2(\mathbb{R})` of a boundary connection `1`-form `A_\theta` with a vector field
`f\partial_\theta \in \mathfrak{X}(S^1)` (`3.2.2_Diff.tex`, line 8). -/
def cartanVectFieldLoop (A : LoopSl2Alg) (f : SmoothCircleVect) : LoopSl2Alg :=
  LoopSl2Alg.funMul f A

theorem cartanVectFieldLoop_def (A : LoopSl2Alg) (f : SmoothCircleVect) :
    cartanVectFieldLoop A f = LoopSl2Alg.funMul f A := by rfl

/-- Cartan's Lie derivative `\mathcal{L}_{f\partial_\theta} A_\theta = dX_f - [X_f, A_\theta]`
for a boundary connection `1`-form (`3.2.2_Diff.tex`, Eq. (3.33)). -/
noncomputable def cartanLieDerivative (A : LoopSl2Alg) (f : SmoothCircleVect) : LoopSl2Alg :=
  LoopSl2Alg.derivLoopSl2 (cartanVectFieldLoop A f) - ⁅cartanVectFieldLoop A f, A⁆

theorem cartanLieDerivative_def (A : LoopSl2Alg) (f : SmoothCircleVect) :
    cartanLieDerivative A f =
      LoopSl2Alg.derivLoopSl2 (cartanVectFieldLoop A f) - ⁅cartanVectFieldLoop A f, A⁆ := by rfl

/-- Because `X_f = f A_\theta` commutes pointwise with `A_\theta`, Cartan's formula simplifies
to `\mathcal{L}_{f\partial_\theta} A_\theta = (f A_\theta)'`. -/
theorem cartanLieDerivative_eq_derivLoopSl2_funMul (A : LoopSl2Alg) (f : SmoothCircleVect) :
    cartanLieDerivative A f = LoopSl2Alg.derivLoopSl2 (LoopSl2Alg.funMul f A) := by
  rw [cartanLieDerivative_def, cartanVectFieldLoop_def, LoopSl2Alg.bracket_funMul_self, sub_zero]

/-- Consequently, `r_f = -X_f = -f A_\theta` satisfies the infinitesimal lift identity
`[r_f, A_\theta] - r_f' = (f A_\theta)'` (`3.2.2_Diff.tex`, line 8). -/
theorem isInfinitesimalLift_neg_cartanVectFieldLoop (A : LoopSl2Alg) (f : SmoothCircleVect) :
    IsInfinitesimalLift A (-cartanVectFieldLoop A f) f := by
  rw [cartanVectFieldLoop_def]
  exact isInfinitesimalLift_neg_funMul A f

/-- **Section 3.2.2 (`3.2.2_Diff.tex`, Eq. (3.35))**: pairing the boundary loop
momentum map with `X_f = f A_\theta` yields
`\langle \mu_D([A]), f\partial_\theta \rangle = -\frac{1}{2}\int_{\partial\Sigma}
\mathrm{tr}(f A_\theta^2)`. -/
theorem diffMomentum_eq_neg_half_tracePairing_cartan (A : LoopSl2Alg) (f : SmoothCircleVect) :
    diffMomentum A f = -(1 / 2 : ℝ) * LoopSl2Alg.tracePairing A (cartanVectFieldLoop A f) := by
  rfl

/-- Vanishing of the `\widetilde{\mathrm{Diff}^+}(S^1)` `2`-cocycle on the boundary of a flat
connection, instantiated at the Cartan lift `r_f = -f A_\theta`. -/
theorem flatConnection_boundary_diffCocycle_eq_zero (A : LoopSl2Alg)
    (f g : SmoothCircleVect) :
    let r_f := -cartanVectFieldLoop A f
    let r_g := -cartanVectFieldLoop A g
    LoopSl2Alg.tracePairing A ⁅r_f, r_g⁆ + LoopSl2Alg.loopSl2Cocycle r_f r_g -
      diffMomentum A ⁅f, g⁆ = 0 :=
  diffMomentumCocycle_eq_zero
    (isInfinitesimalLift_neg_cartanVectFieldLoop A f)
    (isInfinitesimalLift_neg_cartanVectFieldLoop A g)

private theorem flatConnection_stabilizerCocycle_all (A : LoopSl2Alg)
    (f g : SmoothCircleVect) (l₁ l₂ a : ℝ) :
    let r_f := -cartanVectFieldLoop A f
    let r_g := -cartanVectFieldLoop A g
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    ((LoopSl2Alg.tracePairing A ⁅r_f - Nf, r_g - Ng⁆ +
          LoopSl2Alg.loopSl2Cocycle (r_f - Nf) (r_g - Ng)) -
        combinedRightMomentum A ⁅u, v⁆ =
        (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v) ∧
      ((-(LoopSl2Alg.tracePairing A ⁅-r_f + Nf, -r_g + Ng⁆ +
            LoopSl2Alg.loopSl2Cocycle (-r_f + Nf) (-r_g + Ng)) -
          combinedLeftMomentum A ⁅u, v⁆) =
        -(1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v) ∧
      ((LoopSl2Alg.tracePairing A ⁅r_f + Nf, r_g + Ng⁆ +
          LoopSl2Alg.loopSl2Cocycle (r_f + Nf) (r_g + Ng)) -
        combinedSl2Momentum A ⁅u, v⁆ =
        (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v +
          2 * LoopSl2Alg.tracePairing (LoopSl2Alg.lowerPart A) ⁅Nf, Ng⁆) := by
  have hf := isInfinitesimalLift_neg_cartanVectFieldLoop A f
  have hg := isInfinitesimalLift_neg_cartanVectFieldLoop A g
  exact ⟨loopSl2_stabilizerCocycle_right_eq_gelfandFuchs hf hg l₁ l₂ a,
    loopSl2_stabilizerCocycle_left_eq_neg_gelfandFuchs hf hg l₁ l₂ a,
    loopSl2_stabilizerCocycle_add_eq hf hg l₁ l₂ a⟩

/-- **Section 3.2.3 (`3.2.3_Stab.tex`, right-action convention)**: for flat
`\mathrm{PSL}_2(\mathbb{R})`-connections on `\Sigma`, the stabilizer `2`-cocycle on
`\mathfrak{g}_{(\eta, a)}` with `r_f - N_f` and `combinedRightMomentum` equals
`\frac{1}{4} c_3(f\partial_\theta, g\partial_\theta)`. -/
theorem flatConnection_stabilizerCocycle_right_eq_gelfandFuchs
    (A : LoopSl2Alg) (f g : SmoothCircleVect) (l₁ l₂ a : ℝ) :
    (LoopSl2Alg.tracePairing A
          ⁅-cartanVectFieldLoop A f - ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop,
           -cartanVectFieldLoop A g - ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop⁆ +
        LoopSl2Alg.loopSl2Cocycle
          (-cartanVectFieldLoop A f - ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop)
          (-cartanVectFieldLoop A g - ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop)) -
      combinedRightMomentum A ⁅stabilizerElement l₁ l₂ a f, stabilizerElement l₁ l₂ a g⁆ =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1
        (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) :=
  (flatConnection_stabilizerCocycle_all A f g l₁ l₂ a).1

/-- **Section 3.2.3 (`3.2.3_Stab.tex`, left-action convention)**: with `-r_f + N_f` and
`combinedLeftMomentum`, the stabilizer `2`-cocycle equals
`-\frac{1}{4} c_3(f\partial_\theta, g\partial_\theta)`. -/
theorem flatConnection_stabilizerCocycle_left_eq_neg_gelfandFuchs
    (A : LoopSl2Alg) (f g : SmoothCircleVect) (l₁ l₂ a : ℝ) :
    (-(LoopSl2Alg.tracePairing A
            ⁅-(-cartanVectFieldLoop A f) + ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop,
             -(-cartanVectFieldLoop A g) + ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop⁆ +
          LoopSl2Alg.loopSl2Cocycle
            (-(-cartanVectFieldLoop A f) + ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop)
            (-(-cartanVectFieldLoop A g) +
              ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop)) -
        combinedLeftMomentum A ⁅stabilizerElement l₁ l₂ a f, stabilizerElement l₁ l₂ a g⁆) =
      -(1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1
        (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) :=
  (flatConnection_stabilizerCocycle_all A f g l₁ l₂ a).2.1

/-- **Section 3.2.3 (`3.2.3_Stab.tex`, additive sign convention)**: exact stabilizer cocycle
identity for `r_f + N_f` and `combinedSl2Momentum`, displaying the Borel commutator term
`2 \langle A^-, [N_f, N_g] \rangle`. -/
theorem flatConnection_stabilizerCocycle_add_eq
    (A : LoopSl2Alg) (f g : SmoothCircleVect) (l₁ l₂ a : ℝ) :
    (LoopSl2Alg.tracePairing A
          ⁅-cartanVectFieldLoop A f + ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop,
           -cartanVectFieldLoop A g + ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop⁆ +
        LoopSl2Alg.loopSl2Cocycle
          (-cartanVectFieldLoop A f + ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop)
          (-cartanVectFieldLoop A g + ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop)) -
      combinedSl2Momentum A ⁅stabilizerElement l₁ l₂ a f, stabilizerElement l₁ l₂ a g⁆ =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1
          (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) +
        2 * LoopSl2Alg.tracePairing (LoopSl2Alg.lowerPart A)
          ⁅ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop,
           ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop⁆ :=
  (flatConnection_stabilizerCocycle_all A f g l₁ l₂ a).2.2

/-- When `a = 0` or `\lambda_1/2 + \lambda_2 = 0`, `r_f + N_f` with `combinedSl2Momentum` recovers
`\frac{1}{4} c_3(f\partial_\theta, g\partial_\theta)` directly. -/
theorem flatConnection_stabilizerCocycle_add_eq_gelfandFuchs
    (A : LoopSl2Alg) (f g : SmoothCircleVect) {l₁ l₂ a : ℝ} (hdeg : a = 0 ∨ l₁ / 2 + l₂ = 0) :
    (LoopSl2Alg.tracePairing A
          ⁅-cartanVectFieldLoop A f + ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop,
           -cartanVectFieldLoop A g + ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop⁆ +
        LoopSl2Alg.loopSl2Cocycle
          (-cartanVectFieldLoop A f + ofLoopBorel (stabilizerElement l₁ l₂ a f).left.unop)
          (-cartanVectFieldLoop A g + ofLoopBorel (stabilizerElement l₁ l₂ a g).left.unop)) -
      combinedSl2Momentum A ⁅stabilizerElement l₁ l₂ a f, stabilizerElement l₁ l₂ a g⁆ =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1
        (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) :=
  loopSl2_stabilizerCocycle_add_eq_gelfandFuchs
    (isInfinitesimalLift_neg_cartanVectFieldLoop A f)
    (isInfinitesimalLift_neg_cartanVectFieldLoop A g) hdeg

/-! #### 2D `SmoothForm` Boundary Pullback Bridge (`3.2.0_Intro.tex`–`3.2.2_Diff.tex`) -/

section BoundaryBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma form_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ ψ : SmoothForm I M F k) (p : M) (v : Fin k → TangentSpace I p) :
    (φ + ψ).1 p v = φ.1 p v + ψ.1 p v := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]

private lemma form_smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (c : ℝ) (φ : SmoothForm I M F k) (p : M) (v : Fin k → TangentSpace I p) :
    (c • φ).1 p v = c • φ.1 p v := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply]

private lemma sl2Form_sub_eval {k : ℕ} (φ ψ : SmoothForm I M Sl2Alg k) (p : M)
    (v : Fin k → TangentSpace I p) : (φ - ψ).1 p v = φ.1 p v - ψ.1 p v := by
  change (φ + (-1 : ℝ) • ψ).1 p v = _
  rw [form_add_apply, form_smul_apply, neg_one_smul, ← sub_eq_add_neg]

private lemma form_wedge_zero_one_eval {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] (μ : NormedCLM F₁ (NormedCLM F₂ F₃))
    (x : SmoothForm I M F₁ 0) (A : SmoothForm I M F₂ 1) (p : M) (v : TangentSpace I p) :
    (SmoothForm.wedgeWith μ x A).1 p ![v] = μ (x.1 p 0) (A.1 p ![v]) := by
  rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  simpa using ContinuousAlternatingMap.pairedWedge_apply_zero_left μ μ.continuous₂
    (x.1 p) (A.1 p) ![v]

private lemma form_one_map_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : SmoothForm I M F 1) (p : M) (c : ℝ) (v : TangentSpace I p) :
    A.1 p ![c • v] = c • A.1 p ![v] := by
  have h := (A.1 p).map_update_smul ![v] (0 : Fin 1) c v
  have h1 : Function.update (![v] : Fin 1 → TangentSpace I p) 0 (c • v) = ![c • v] := by
    ext k; fin_cases k; rfl
  have h2 : Function.update (![v] : Fin 1 → TangentSpace I p) 0 v = ![v] := by
    ext k; fin_cases k; rfl
  simpa [h1, h2] using h

private lemma contDiff_smoothForm_real_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (φ : SmoothForm 𝓘(ℝ) ℝ F k) (v : Fin k → ℝ) :
    ContDiff ℝ ∞ (fun θ : ℝ ↦ φ.1 θ v) := by
  have hφ : ContDiff ℝ (E := ℝ) (F := ℝ [⋀^Fin k]→L[ℝ] F) ∞ φ.1 :=
    (isSmoothForm_modelSpace_iff (n := ∞) (φ := φ.1)).mp φ.isSmoothForm
  exact (ContinuousAlternatingMap.apply ℝ ℝ F v).contDiff.comp hφ

private lemma deriv_comp_clm_smoothForm_real_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : NormedCLM F ℝ) (φ : SmoothForm 𝓘(ℝ) ℝ F 0) (θ : ℝ) :
    L ((mextDerivₗ 𝓘(ℝ) 0 φ).1 θ ![(1 : ℝ)]) = deriv (fun s : ℝ ↦ L (φ.1 s 0)) θ := by
  set g : ℝ → F := fun s ↦ φ.1 s 0
  have hφ_of : φ.1 = RoughForm.ofFunction 𝓘(ℝ) g := by
    refine funext fun s ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [RoughForm.ofFunction_apply]
    exact congrArg (φ.1 s) (Subsingleton.elim v 0)
  have hmext : (mextDerivₗ 𝓘(ℝ) 0 φ).1 θ ![(1 : ℝ)] = fderiv ℝ g θ (1 : ℝ) := by
    let u : TangentSpace 𝓘(ℝ) θ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm (1 : ℝ)
    have hu : (![(1 : ℝ)] : Fin 1 → TangentSpace 𝓘(ℝ) θ) = ![u] := by
      ext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply θ (1 : ℝ)).symm
    rw [mextDerivₗ_apply, hφ_of, hu, mextDeriv_ofFunction_apply, mfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    have hu_eq : (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ) u = (1 : ℝ) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).apply_symm_apply (1 : ℝ)
    change fderiv ℝ g θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ) u) = fderiv ℝ g θ (1 : ℝ)
    rw [hu_eq]
  rw [hmext, ← fderiv_apply_one_eq_deriv]
  have hg_diff : DifferentiableAt ℝ g θ :=
    ((contDiff_smoothForm_real_apply φ 0).differentiable (by simp)).differentiableAt
  have hfd : HasFDerivAt (fun s : ℝ ↦ L (g s)) (L.comp (fderiv ℝ g θ)) θ :=
    L.hasFDerivAt.comp θ hg_diff.hasFDerivAt
  rw [hfd.fderiv]
  rfl

private noncomputable def sl2EntryCLM (i j : Fin 2) : NormedCLM Sl2Alg ℝ :=
  { toFun := fun X ↦ X.val i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val) }

private lemma mpullback_periodic_apply {k : ℕ} (φ : SmoothForm I M Sl2Alg k) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (v : Fin k → ℝ) (θ : ℝ) :
    (SmoothForm.mpullback γ hγ φ).1 (θ + 2 * Real.pi) v =
      (SmoothForm.mpullback γ hγ φ).1 θ v := by
  let shift : ℝ → ℝ := fun s ↦ s + 2 * Real.pi
  have hshift : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ shift := contMDiff_id.add contMDiff_const
  have hcomp : γ ∘ shift = γ := funext hper
  have hpb : SmoothForm.mpullback shift hshift (SmoothForm.mpullback γ hγ φ) =
      SmoothForm.mpullback γ hγ φ := by
    rw [SmoothForm.mpullback_mpullback]
    refine Subtype.ext (funext fun s ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
    rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
    have hmf : (fun i : Fin k ↦ mfderiv 𝓘(ℝ) I (γ ∘ shift) s (w i)) =
        (fun i : Fin k ↦ mfderiv 𝓘(ℝ) I γ s (w i)) := by
      funext x; rw [hcomp]
    rw [hmf, Function.comp_apply, hper s]
  let u : Fin k → TangentSpace 𝓘(ℝ) θ := fun i ↦
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm (v i)
  have hval := congrArg (fun ψ : SmoothForm 𝓘(ℝ) ℝ Sl2Alg k ↦ ψ.1 θ u) hpb
  rw [SmoothForm.mpullback_apply] at hval
  have hdv : (fun i : Fin k ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) shift θ (u i)) =
      (fun i : Fin k ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (shift θ)).symm (v i)) := by
    ext i
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    have hf : HasFDerivAt shift (ContinuousLinearMap.id ℝ ℝ) θ := by
      have h1 : HasFDerivAt (fun s : ℝ ↦ s) (ContinuousLinearMap.id ℝ ℝ) θ := hasFDerivAt_id θ
      have h2 : HasFDerivAt (fun _ : ℝ ↦ 2 * Real.pi) (0 : ℝ →L[ℝ] ℝ) θ :=
        hasFDerivAt_const (2 * Real.pi) θ
      convert h1.add h2 using 1
      ext; simp
    rw [hf.fderiv]
    simp only [u, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]
  rw [hdv] at hval
  exact hval

/-- Boundary restriction `A_\theta(\theta) = A_{\gamma(\theta)}(\gamma'(\theta)) \in
L\mathfrak{sl}_2(\mathbb{R})` of a smooth `\mathfrak{sl}_2(\mathbb{R})`-valued `1`-form `A`
along a smooth `2\pi`-periodic boundary circle `\gamma : \mathbb{R} \to M`. -/
noncomputable def pullbackBoundaryLoop (A : SmoothForm I M Sl2Alg 1) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) : LoopSl2Alg :=
  ⟨{ toFun := fun θ ↦ ((SmoothForm.mpullback γ hγ A).1 θ ![(1 : ℝ)]).val
     contDiff_entry := fun i j ↦
       (sl2EntryCLM i j).contDiff.comp
         (contDiff_smoothForm_real_apply (SmoothForm.mpullback γ hγ A) ![(1 : ℝ)])
     periodic := fun θ ↦ congrArg Subtype.val
       (mpullback_periodic_apply A hγ hper ![(1 : ℝ)] θ) },
   fun θ ↦ SpecialLinear.mem_sl_iff.mp ((SmoothForm.mpullback γ hγ A).1 θ ![(1 : ℝ)]).2⟩

@[simp]
theorem pullbackBoundaryLoop_apply (A : SmoothForm I M Sl2Alg 1) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) (θ : ℝ) :
    (pullbackBoundaryLoop A γ hγ hper).1 θ =
      (A.1 (γ θ) ![mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)]).val := by
  change ((SmoothForm.mpullback γ hγ A).1 θ ![(1 : ℝ)]).val = _
  rw [SmoothForm.mpullback_apply]
  congr 2; ext i; fin_cases i; rfl

/-- Boundary restriction `x_\theta(\theta) = x(\gamma(\theta)) \in L\mathfrak{sl}_2(\mathbb{R})`
of a smooth `\mathfrak{sl}_2(\mathbb{R})`-valued `0`-form `x` along a smooth `2\pi`-periodic
boundary circle `\gamma : \mathbb{R} \to M`. -/
noncomputable def pullbackBoundaryZeroForm (x : SmoothForm I M Sl2Alg 0) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) : LoopSl2Alg :=
  ⟨{ toFun := fun θ ↦ ((SmoothForm.mpullback γ hγ x).1 θ 0).val
     contDiff_entry := fun i j ↦
       (sl2EntryCLM i j).contDiff.comp
         (contDiff_smoothForm_real_apply (SmoothForm.mpullback γ hγ x) 0)
     periodic := fun θ ↦ congrArg Subtype.val
       (mpullback_periodic_apply x hγ hper 0 θ) },
   fun θ ↦ SpecialLinear.mem_sl_iff.mp ((SmoothForm.mpullback γ hγ x).1 θ 0).2⟩

@[simp]
theorem pullbackBoundaryZeroForm_apply (x : SmoothForm I M Sl2Alg 0) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) (θ : ℝ) :
    (pullbackBoundaryZeroForm x γ hγ hper).1 θ = (x.1 (γ θ) 0).val := by
  change ((SmoothForm.mpullback γ hγ x).1 θ 0).val = _
  rw [SmoothForm.mpullback_apply]
  congr 2; exact Subsingleton.elim _ _

/-- Exterior differentiation of a `0`-form pulls back along the boundary circle `\gamma` to spatial
differentiation `LoopSl2Alg.derivLoopSl2`. -/
theorem pullbackBoundaryLoop_mextDerivₗ (x : SmoothForm I M Sl2Alg 0) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) :
    pullbackBoundaryLoop (mextDerivₗ I 0 x) γ hγ hper =
      LoopSl2Alg.derivLoopSl2 (pullbackBoundaryZeroForm x γ hγ hper) := by
  apply Subtype.ext
  ext θ i j
  have h1 : (pullbackBoundaryLoop (mextDerivₗ I 0 x) γ hγ hper).1 θ i j =
      (sl2EntryCLM i j) ((mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.mpullback γ hγ x)).1 θ ![(1 : ℝ)]) := by
    change ((SmoothForm.mpullback γ hγ (mextDerivₗ I 0 x)).1 θ ![(1 : ℝ)]).val i j = _
    rw [SmoothForm.mextDerivₗ_mpullback]
    rfl
  rw [h1, LoopSl2Alg.derivLoopSl2_coe, SmoothMatrixLoop.derivLoop_apply]
  exact deriv_comp_clm_smoothForm_real_zero (sl2EntryCLM i j) (SmoothForm.mpullback γ hγ x) θ

/-- Contraction of a surface connection `1`-form `A` with a smooth vector field `V` extending
`f(\theta)\gamma'(\theta)` along `\gamma` restricts on the boundary to `cartanVectFieldLoop`. -/
theorem pullbackBoundaryZeroForm_interior_eq_cartanVectFieldLoop
    (A : SmoothForm I M Sl2Alg 1) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : SmoothCircleVect)
    (hV : ∀ θ, V (γ θ) = f θ • mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)) :
    pullbackBoundaryZeroForm (smoothFormInterior A V) γ hγ hper =
      cartanVectFieldLoop (pullbackBoundaryLoop A γ hγ hper) f := by
  apply Subtype.ext
  ext θ i j
  rw [pullbackBoundaryZeroForm_apply, cartanVectFieldLoop_def, LoopSl2Alg.funMul_coe_apply,
    pullbackBoundaryLoop_apply, smoothFormInterior_apply]
  have hcons : Matrix.vecCons (V (γ θ)) (0 : Fin 0 → TangentSpace I (γ θ)) =
      ![f θ • mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)] := by
    ext k; fin_cases k; exact hV θ
  rw [hcons, form_one_map_smul A (γ θ) (f θ) (mfderiv 𝓘(ℝ) I γ θ (1 : ℝ))]
  rfl

/-- **2D-to-boundary Cartan Lie derivative bridge (`3.2.2_Diff.tex`, Eq. (3.33))**: for any flat
connection `A` on `M` and smooth vector field `V` extending `f(\theta)\gamma'(\theta)` along the
boundary circle `\gamma`, the boundary pullback of `\mathcal{L}_V A` coincides with
`cartanLieDerivative (pullbackBoundaryLoop A γ hγ hper) f`. -/
theorem pullbackBoundaryLoop_lieDeriv_of_isFlat
    {A : SmoothForm I M Sl2Alg 1} (hA : IsFlatConnection A) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : SmoothCircleVect)
    (hV : ∀ θ, V (γ θ) = f θ • mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)) :
    pullbackBoundaryLoop (smoothFormLieDeriv V A) γ hγ hper =
      cartanLieDerivative (pullbackBoundaryLoop A γ hγ hper) f := by
  have hint := pullbackBoundaryZeroForm_interior_eq_cartanVectFieldLoop A γ hγ hper V f hV
  have hd := pullbackBoundaryLoop_mextDerivₗ (smoothFormInterior A V) γ hγ hper
  apply Subtype.ext
  ext θ i j
  rw [lieDeriv_sl2OneForm_of_isFlat V hA, cartanLieDerivative_def, ← hint, ← hd,
    pullbackBoundaryLoop_apply, sl2Form_sub_eval,
    form_wedge_zero_one_eval sl2BracketBilin (smoothFormInterior A V) A (γ θ)
      (mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)), sl2BracketBilin_apply]
  change ((mextDerivₗ I 0 (smoothFormInterior A V)).1 (γ θ)
        ![mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)]).val i j -
      (⁅(smoothFormInterior A V).1 (γ θ) 0,
        A.1 (γ θ) ![mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)]⁆ : Sl2Alg).val i j =
    (pullbackBoundaryLoop (mextDerivₗ I 0 (smoothFormInterior A V)) γ hγ hper).1 θ i j -
      (⁅(pullbackBoundaryZeroForm (smoothFormInterior A V) γ hγ hper).1,
        (pullbackBoundaryLoop A γ hγ hper).1⁆ θ) i j
  rw [pullbackBoundaryLoop_apply, SmoothMatrixLoop.lie_apply, pullbackBoundaryZeroForm_apply,
    pullbackBoundaryLoop_apply, SpecialLinear.sl_bracket]

/-- **Boundary cocycle integral bridge (`3.2.0_Intro.tex`, Eq. (3.28))**: for any
`x, y : SmoothForm I M Sl2Alg 0`, integrating the boundary pullback of `\mathrm{tr}(x \wedge dy)`
over `[0, 2\pi]` yields `-LoopSl2Alg.loopSl2Cocycle` of their boundary loop restrictions. -/
theorem boundaryIntegral_wedgeWith_mextDeriv_eq_neg_loopSl2Cocycle
    (x y : SmoothForm I M Sl2Alg 0) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (SmoothForm.mpullback γ hγ
        (SmoothForm.wedgeWith sl2TraceBilin x (mextDerivₗ I 0 y))).1 θ ![(1 : ℝ)] =
      -LoopSl2Alg.loopSl2Cocycle
        (pullbackBoundaryZeroForm x γ hγ hper)
        (pullbackBoundaryZeroForm y γ hγ hper) := by
  have hdy := pullbackBoundaryLoop_mextDerivₗ y γ hγ hper
  rw [LoopSl2Alg.loopSl2Cocycle_def, ← neg_neg (LoopSl2Alg.tracePairing _ _),
    ← LoopSl2Alg.tracePairing_deriv_right, neg_neg, LoopSl2Alg.tracePairing_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [SmoothForm.mpullback_wedgeWith,
    form_wedge_zero_one_eval sl2TraceBilin (SmoothForm.mpullback γ hγ x)
      (SmoothForm.mpullback γ hγ (mextDerivₗ I 0 y)) θ (1 : ℝ),
    sl2TraceBilin_apply, ← hdy]
  rfl

/-- On `\mathrm{Lie}(\mathcal{G}_0)` (`BoundaryZeroGaugeAlg`), the boundary cocycle integral
vanishes identically (`3.2.0_Intro.tex`, lines 34–39). -/
theorem boundaryIntegral_wedgeWith_mextDeriv_eq_zero_of_boundaryZero
    {x : SmoothForm I M Sl2Alg 0} (y : SmoothForm I M Sl2Alg 0) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hx : x ∈ BoundaryZeroGaugeAlg (I := I) γ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (SmoothForm.mpullback γ hγ
        (SmoothForm.wedgeWith sl2TraceBilin x (mextDerivₗ I 0 y))).1 θ ![(1 : ℝ)] = 0 := by
  rw [mpullback_wedgeWith_mextDeriv_eq_zero_of_boundaryZero γ hγ hx y]
  simp

end BoundaryBridge

/-! ### Part 2: Section 3.3.0 — Alekseev–Meinrenken Coframe Connection & Hyperbolic Cartan
Equations (`3.3.0_Intro.tex`) -/

section CoframeConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private noncomputable def sl2BasisH : Sl2Alg := SpecialLinear.singleSubSingle 0 1 (1 : ℝ)
private noncomputable def sl2BasisE : Sl2Alg := SpecialLinear.single 0 1 (by decide) (1 : ℝ)
private noncomputable def sl2BasisF : Sl2Alg := SpecialLinear.single 1 0 (by decide) (1 : ℝ)

private noncomputable def smulBasisCLM (X : Sl2Alg) : NormedCLM ℝ Sl2Alg :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight X

/-- **Section 3.3.0 (`3.3.0_Intro.tex`, lines 13–16)**: the Alekseev–Meinrenken
`\mathfrak{sl}_2(\mathbb{R})`-valued coframe connection `1`-form
`A(\alpha_1, \alpha_2, \kappa) = \frac{1}{2} \begin{pmatrix} \alpha_2 & \alpha_1 - \kappa \\
\alpha_1 + \kappa & -\alpha_2 \end{pmatrix}` associated to a coframe `(\alpha_1, \alpha_2)` and
spin connection `1`-form `\kappa`. -/
noncomputable def coframeConnection (α₁ α₂ κ : SmoothForm I M ℝ 1) : SmoothForm I M Sl2Alg 1 :=
  (1 / 2 : ℝ) •
    (SmoothForm.mapCoeff (smulBasisCLM sl2BasisH) α₂ +
      SmoothForm.mapCoeff (smulBasisCLM sl2BasisE) (α₁ - κ) +
      SmoothForm.mapCoeff (smulBasisCLM sl2BasisF) (α₁ + κ))

private lemma coframeConnection_eval₁_raw (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v : TangentSpace I p) :
    ((coframeConnection α₁ α₂ κ).1 p ![v]).val =
      (1 / 2 : ℝ) •
        (α₂.1 p ![v] • sl2BasisH.val +
          (α₁.1 p ![v] - κ.1 p ![v]) • sl2BasisE.val +
          (α₁.1 p ![v] + κ.1 p ![v]) • sl2BasisF.val) := by
  rw [coframeConnection, form_smul_apply, form_add_apply, form_add_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hsub : (α₁ - κ).1 p ![v] = α₁.1 p ![v] - κ.1 p ![v] := by
    rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  have hadd : (α₁ + κ).1 p ![v] = α₁.1 p ![v] + κ.1 p ![v] := form_add_apply α₁ κ p ![v]
  rw [hsub, hadd]
  rfl

@[simp]
theorem coframeConnection_eval₁_zero_zero (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v : TangentSpace I p) :
    ((coframeConnection α₁ α₂ κ).1 p ![v]).val 0 0 = (1 / 2 : ℝ) * α₂.1 p ![v] := by
  rw [coframeConnection_eval₁_raw]
  simp [sl2BasisH, sl2BasisE, sl2BasisF, SpecialLinear.val_singleSubSingle,
    SpecialLinear.val_single]

@[simp]
theorem coframeConnection_eval₁_zero_one (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v : TangentSpace I p) :
    ((coframeConnection α₁ α₂ κ).1 p ![v]).val 0 1 =
      (1 / 2 : ℝ) * (α₁.1 p ![v] - κ.1 p ![v]) := by
  rw [coframeConnection_eval₁_raw]
  simp [sl2BasisH, sl2BasisE, sl2BasisF, SpecialLinear.val_singleSubSingle,
    SpecialLinear.val_single]

@[simp]
theorem coframeConnection_eval₁_one_zero (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v : TangentSpace I p) :
    ((coframeConnection α₁ α₂ κ).1 p ![v]).val 1 0 =
      (1 / 2 : ℝ) * (α₁.1 p ![v] + κ.1 p ![v]) := by
  rw [coframeConnection_eval₁_raw]
  simp [sl2BasisH, sl2BasisE, sl2BasisF, SpecialLinear.val_singleSubSingle,
    SpecialLinear.val_single]

theorem coframeConnection_eval₁_one_one (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v : TangentSpace I p) :
    ((coframeConnection α₁ α₂ κ).1 p ![v]).val 1 1 = -(1 / 2 : ℝ) * α₂.1 p ![v] := by
  rw [coframeConnection_eval₁_raw]
  simp [sl2BasisH, sl2BasisE, sl2BasisF, SpecialLinear.val_singleSubSingle,
    SpecialLinear.val_single]

/-- **Hyperbolic Cartan structure equations** (`3.3.0_Intro.tex`, lines 13–16): torsion-freeness
`d\alpha_1 + \kappa \wedge \alpha_2 = 0`, `d\alpha_2 - \kappa \wedge \alpha_1 = 0` and constant
Gauss curvature `K = -1` (`d\kappa + \alpha_1 \wedge \alpha_2 = 0`). -/
def IsHyperbolicCoframe (α₁ α₂ κ : SmoothForm I M ℝ 1) : Prop :=
  mextDerivₗ I 1 α₁ + SmoothForm.wedge κ α₂ = 0 ∧
    mextDerivₗ I 1 α₂ - SmoothForm.wedge κ α₁ = 0 ∧
    mextDerivₗ I 1 κ + SmoothForm.wedge α₁ α₂ = 0

theorem isHyperbolicCoframe_iff (α₁ α₂ κ : SmoothForm I M ℝ 1) :
    IsHyperbolicCoframe α₁ α₂ κ ↔
      mextDerivₗ I 1 α₁ + SmoothForm.wedge κ α₂ = 0 ∧
        mextDerivₗ I 1 α₂ - SmoothForm.wedge κ α₁ = 0 ∧
        mextDerivₗ I 1 κ + SmoothForm.wedge α₁ α₂ = 0 :=
  Iff.rfl

private lemma mextDerivₗ_coframeConnection_eval₂ (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v w : TangentSpace I p) :
    ((mextDerivₗ I 1 (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val =
      (1 / 2 : ℝ) •
        ((mextDerivₗ I 1 α₂).1 p ![v, w] • sl2BasisH.val +
          ((mextDerivₗ I 1 α₁).1 p ![v, w] - (mextDerivₗ I 1 κ).1 p ![v, w]) • sl2BasisE.val +
          ((mextDerivₗ I 1 α₁).1 p ![v, w] + (mextDerivₗ I 1 κ).1 p ![v, w]) •
            sl2BasisF.val) := by
  rw [coframeConnection, map_smul, map_add, map_add,
    SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.mextDerivₗ_mapCoeff,
    SmoothForm.mextDerivₗ_mapCoeff, map_sub, map_add,
    form_smul_apply, form_add_apply, form_add_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hsub : (mextDerivₗ I 1 α₁ - mextDerivₗ I 1 κ).1 p ![v, w] =
      (mextDerivₗ I 1 α₁).1 p ![v, w] - (mextDerivₗ I 1 κ).1 p ![v, w] := by
    rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  have hadd : (mextDerivₗ I 1 α₁ + mextDerivₗ I 1 κ).1 p ![v, w] =
      (mextDerivₗ I 1 α₁).1 p ![v, w] + (mextDerivₗ I 1 κ).1 p ![v, w] :=
    form_add_apply _ _ p ![v, w]
  rw [hsub, hadd]
  rfl

private lemma curvature_coframeConnection_entries (α₁ α₂ κ : SmoothForm I M ℝ 1) (p : M)
    (v w : TangentSpace I p) :
    ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 0 0 =
        (1 / 2 : ℝ) * (mextDerivₗ I 1 α₂ - SmoothForm.wedge κ α₁).1 p ![v, w] ∧
      ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 0 1 =
        (1 / 2 : ℝ) * ((mextDerivₗ I 1 α₁ + SmoothForm.wedge κ α₂).1 p ![v, w] -
          (mextDerivₗ I 1 κ + SmoothForm.wedge α₁ α₂).1 p ![v, w]) ∧
      ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 1 0 =
        (1 / 2 : ℝ) * ((mextDerivₗ I 1 α₁ + SmoothForm.wedge κ α₂).1 p ![v, w] +
          (mextDerivₗ I 1 κ + SmoothForm.wedge α₁ α₂).1 p ![v, w]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [curvature_eval₂]
    change ((mextDerivₗ I 1 (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 0 0 +
        (⁅(coframeConnection α₁ α₂ κ).1 p ![v], (coframeConnection α₁ α₂ κ).1 p ![w]⁆ :
          Sl2Alg).val 0 0 = _
    rw [mextDerivₗ_coframeConnection_eval₂, SpecialLinear.sl_bracket,
      Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      SmoothForm.wedge_apply_one_one]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, sl2BasisH, sl2BasisE, sl2BasisF,
      SpecialLinear.val_singleSubSingle, SpecialLinear.val_single, Matrix.single_apply,
      coframeConnection_eval₁_zero_zero, coframeConnection_eval₁_zero_one,
      coframeConnection_eval₁_one_zero]
    norm_num; ring
  · rw [curvature_eval₂]
    change ((mextDerivₗ I 1 (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 0 1 +
        (⁅(coframeConnection α₁ α₂ κ).1 p ![v], (coframeConnection α₁ α₂ κ).1 p ![w]⁆ :
          Sl2Alg).val 0 1 = _
    rw [mextDerivₗ_coframeConnection_eval₂, SpecialLinear.sl_bracket,
      form_add_apply, form_add_apply, SmoothForm.wedge_apply_one_one,
      SmoothForm.wedge_apply_one_one]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, sl2BasisH, sl2BasisE, sl2BasisF,
      SpecialLinear.val_singleSubSingle, SpecialLinear.val_single, Matrix.single_apply,
      coframeConnection_eval₁_zero_zero, coframeConnection_eval₁_zero_one,
      coframeConnection_eval₁_one_one]
    norm_num; ring
  · rw [curvature_eval₂]
    change ((mextDerivₗ I 1 (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 1 0 +
        (⁅(coframeConnection α₁ α₂ κ).1 p ![v], (coframeConnection α₁ α₂ κ).1 p ![w]⁆ :
          Sl2Alg).val 1 0 = _
    rw [mextDerivₗ_coframeConnection_eval₂, SpecialLinear.sl_bracket,
      form_add_apply, form_add_apply, SmoothForm.wedge_apply_one_one,
      SmoothForm.wedge_apply_one_one]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, sl2BasisH, sl2BasisE, sl2BasisF,
      SpecialLinear.val_singleSubSingle, SpecialLinear.val_single, Matrix.single_apply,
      coframeConnection_eval₁_zero_zero, coframeConnection_eval₁_one_zero,
      coframeConnection_eval₁_one_one]
    norm_num; ring

private lemma smoothForm_eq_zero_of_eval₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : SmoothForm I M F 2} (h : ∀ p v w, φ.1 p ![v, w] = 0) : φ = 0 := by
  refine SmoothBundleForm.ext fun p u ↦ ?_
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu, h p (u 0) (u 1)]; rfl

/-- **Section 3.3.0 (`3.3.0_Intro.tex`, lines 13–16)**: the Alekseev–Meinrenken coframe connection
`A(\alpha_1, \alpha_2, \kappa)` is flat (`F_A = 0`) if and only if `(\alpha_1, \alpha_2, \kappa)`
satisfies the hyperbolic Cartan structure equations. -/
theorem isFlatConnection_coframeConnection_iff (α₁ α₂ κ : SmoothForm I M ℝ 1) :
    IsFlatConnection (coframeConnection α₁ α₂ κ) ↔ IsHyperbolicCoframe α₁ α₂ κ := by
  rw [isFlatConnection_iff, isHyperbolicCoframe_iff]
  constructor
  · intro hflat
    have h00 : ∀ p v w, (mextDerivₗ I 1 α₂ - SmoothForm.wedge κ α₁).1 p ![v, w] = 0 := by
      intro p v w
      have h := (curvature_coframeConnection_entries α₁ α₂ κ p v w).1
      rw [hflat] at h
      have h0 : ((0 : SmoothForm I M Sl2Alg 2).1 p ![v, w]).val 0 0 = 0 := rfl
      linarith
    have h01 : ∀ p v w,
        (mextDerivₗ I 1 α₁ + SmoothForm.wedge κ α₂).1 p ![v, w] -
          (mextDerivₗ I 1 κ + SmoothForm.wedge α₁ α₂).1 p ![v, w] = 0 := by
      intro p v w
      have h := (curvature_coframeConnection_entries α₁ α₂ κ p v w).2.1
      rw [hflat] at h
      have h0 : ((0 : SmoothForm I M Sl2Alg 2).1 p ![v, w]).val 0 1 = 0 := rfl
      linarith
    have h10 : ∀ p v w,
        (mextDerivₗ I 1 α₁ + SmoothForm.wedge κ α₂).1 p ![v, w] +
          (mextDerivₗ I 1 κ + SmoothForm.wedge α₁ α₂).1 p ![v, w] = 0 := by
      intro p v w
      have h := (curvature_coframeConnection_entries α₁ α₂ κ p v w).2.2
      rw [hflat] at h
      have h0 : ((0 : SmoothForm I M Sl2Alg 2).1 p ![v, w]).val 1 0 = 0 := rfl
      linarith
    refine ⟨smoothForm_eq_zero_of_eval₂ fun p v w ↦ by linarith [h01 p v w, h10 p v w],
      smoothForm_eq_zero_of_eval₂ h00,
      smoothForm_eq_zero_of_eval₂ fun p v w ↦ by linarith [h01 p v w, h10 p v w]⟩
  · rintro ⟨h1, h2, h3⟩
    refine smoothForm_eq_zero_of_eval₂ fun p v w ↦ ?_
    obtain ⟨c00, c01, c10⟩ := curvature_coframeConnection_entries α₁ α₂ κ p v w
    have e00 : ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 0 0 = 0 := by
      rw [c00, h2]; simp
    have e01 : ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 0 1 = 0 := by
      rw [c01, h1, h3]; simp
    have e10 : ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 1 0 = 0 := by
      rw [c10, h1, h3]; simp
    have e11 : ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).val 1 1 = 0 := by
      have htr := ((curvature (coframeConnection α₁ α₂ κ)).1 p ![v, w]).2
      rw [SpecialLinear.mem_sl_iff, Matrix.trace_fin_two] at htr
      linarith
    ext i j; fin_cases i <;> fin_cases j <;> assumption

end CoframeConnection

/-! #### Global Hyperbolic Plane Non-Vacuity Witness on `\mathbb{R} \times \mathbb{R}` -/

private noncomputable def planeExpNegSnd : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
  ⟨fun p ↦ Real.exp (-p.2),
    ((Real.contDiff_exp.comp contDiff_neg).comp contDiff_snd).contMDiff⟩

private noncomputable def planeDx : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff SmoothForm.realLineCoordForm

private noncomputable def planeDt : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff SmoothForm.realLineCoordForm

/-- First hyperbolic plane coframe `1`-form `\alpha_1 = e^{-t}\,dx` on `\mathbb{R}^2`
(corresponding to the upper half-plane metric `e^{-2t}\,dx^2 + dt^2` with `y = e^t`). -/
noncomputable def hypAlpha1 : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ planeExpNegSnd planeDx

/-- Second hyperbolic plane coframe `1`-form `\alpha_2 = dt` on `\mathbb{R}^2`. -/
noncomputable def hypAlpha2 : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  planeDt

/-- Hyperbolic plane spin connection `1`-form `\kappa = -e^{-t}\,dx` on `\mathbb{R}^2`. -/
noncomputable def hypKappa : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  -hypAlpha1

private lemma planeDx_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planeDx.1 p ![v] = (NormedSpace.fromTangentSpace p v).1 := by
  rw [planeDx, SmoothForm.mpullback_apply, SmoothForm.realLineCoordForm_apply]
  change NormedSpace.fromTangentSpace p.1 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst p v) = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hf : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) p = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
  rw [hf]
  rfl

private lemma planeDt_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planeDt.1 p ![v] = (NormedSpace.fromTangentSpace p v).2 := by
  rw [planeDt, SmoothForm.mpullback_apply, SmoothForm.realLineCoordForm_apply]
  change NormedSpace.fromTangentSpace p.2 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd p v) = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hf : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) p = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv
  rw [hf]
  rfl

private lemma hypAlpha1_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    hypAlpha1.1 p ![v] = Real.exp (-p.2) * (NormedSpace.fromTangentSpace p v).1 := by
  rw [hypAlpha1, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, planeDx_apply]
  rfl

private lemma mextDerivₗ_planeDx : mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeDx = 0 := by
  rw [planeDx, SmoothForm.mextDerivₗ_mpullback]
  have h0 : mextDerivₗ 𝓘(ℝ) 1 SmoothForm.realLineCoordForm = 0 :=
    SmoothForm.eq_zero_of_finrank_lt (by simp) _
  rw [h0, map_zero]

private lemma mextDerivₗ_planeDt : mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeDt = 0 := by
  rw [planeDt, SmoothForm.mextDerivₗ_mpullback]
  have h0 : mextDerivₗ 𝓘(ℝ) 1 SmoothForm.realLineCoordForm = 0 :=
    SmoothForm.eq_zero_of_finrank_lt (by simp) _
  rw [h0, map_zero]

private lemma hypAlpha1_eq_wedge :
    hypAlpha1 = SmoothForm.wedge (SmoothForm.ofFunction planeExpNegSnd) planeDx := by
  refine SmoothBundleForm.ext fun p u ↦ ?_
  have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
  rw [hu, hypAlpha1, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  have hpw := ContinuousAlternatingMap.pairedWedge_apply_zero_left
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    ((SmoothForm.ofFunction planeExpNegSnd).1 p) (planeDx.1 p) ![u 0]
  rw [show ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      ((SmoothForm.ofFunction planeExpNegSnd).1 p) (planeDx.1 p) ![u 0] =
      ((SmoothForm.ofFunction planeExpNegSnd).1 p 0) * planeDx.1 p ![u 0] from by simpa using hpw]
  have hfn : (SmoothForm.ofFunction planeExpNegSnd).1 p 0 = planeExpNegSnd p :=
    congrFun (SmoothForm.ofFunction_apply_zero planeExpNegSnd) p
  rw [hfn, smul_eq_mul]

private lemma mextDerivₗ_planeExpNegSnd_apply (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (SmoothForm.ofFunction planeExpNegSnd)).1 p ![v] =
      -Real.exp (-p.2) * (NormedSpace.fromTangentSpace p v).2 := by
  have hof : (SmoothForm.ofFunction planeExpNegSnd).1 =
      RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (planeExpNegSnd : ℝ × ℝ → ℝ) := by
    funext q; ext u
    rw [RoughForm.ofFunction_apply, Subsingleton.elim u 0]
    exact congrFun (SmoothForm.ofFunction_apply_zero planeExpNegSnd) q
  rw [mextDerivₗ_apply, hof, mextDeriv_ofFunction_apply,
    ← NormedSpace.fromTangentSpace_apply (planeExpNegSnd p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (planeExpNegSnd : ℝ × ℝ → ℝ) p v),
    mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hd : HasFDerivAt (planeExpNegSnd : ℝ × ℝ → ℝ)
      (Real.exp (-p.2) • -ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := (Real.hasDerivAt_exp (-p.2)).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
    exact h1
  rw [hd.fderiv]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring_nf
  rfl

private lemma mextDerivₗ_hypAlpha1_eval₂ (p : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 hypAlpha1).1 p ![v, w] =
      Real.exp (-p.2) *
        ((NormedSpace.fromTangentSpace p v).1 * (NormedSpace.fromTangentSpace p w).2 -
          (NormedSpace.fromTangentSpace p w).1 * (NormedSpace.fromTangentSpace p v).2) := by
  rw [hypAlpha1_eq_wedge, mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  have hd0 : mextDeriv planeDx.1 = 0 := by
    have h := congrArg Subtype.val mextDerivₗ_planeDx
    rw [mextDerivₗ_apply] at h
    exact h
  rw [hd0, RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_zero_right]
  have hzero : (0 : RoughForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ (0 + (1 + 1))) p
      (![v, w] ∘ Fin.cast (show 0 + (1 + 1) = 0 + 1 + 1 from rfl)) = 0 := rfl
  rw [hzero, smul_zero, add_zero]
  have hcast : (![v, w] ∘ Fin.cast (show 0 + 1 + 1 = 0 + 1 + 1 from rfl) :
      Fin 2 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) = ![v, w] := rfl
  rw [hcast, ← RoughForm.wedge_def, RoughForm.wedge_apply_one_one, ← mextDerivₗ_apply,
    mextDerivₗ_planeExpNegSnd_apply, mextDerivₗ_planeExpNegSnd_apply,
    planeDx_apply, planeDx_apply]
  ring

/-- **Global non-vacuity of hyperbolic coframes and flat `\mathfrak{sl}_2(\mathbb{R})` coframe
connections**: on `\mathbb{R} \times \mathbb{R}`, the hyperbolic plane coframe
`(\alpha_1, \alpha_2, \kappa) = (e^{-t}\,dx, dt, -e^{-t}\,dx)` satisfies the hyperbolic Cartan
structure equations, induces a nonzero flat `\mathfrak{sl}_2(\mathbb{R})`-connection, and has
non-degenerate area `2`-form `(\alpha_1 \wedge \alpha_2)_{(0,0)}(e_1, e_2) = 1`. -/
theorem hyperbolicPlane_coframe_nonvacuous :
    let o : ℝ × ℝ := (0, 0)
    let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) o := (NormedSpace.fromTangentSpace o).symm (1, 0)
    let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) o := (NormedSpace.fromTangentSpace o).symm (0, 1)
    IsHyperbolicCoframe hypAlpha1 hypAlpha2 hypKappa ∧
      IsFlatConnection (coframeConnection hypAlpha1 hypAlpha2 hypKappa) ∧
      (SmoothForm.wedge hypAlpha1 hypAlpha2).1 o ![e₁, e₂] = 1 ∧
      coframeConnection hypAlpha1 hypAlpha2 hypKappa ≠ 0 := by
  intro o e₁ e₂
  have hhyp : IsHyperbolicCoframe hypAlpha1 hypAlpha2 hypKappa := by
    rw [isHyperbolicCoframe_iff]
    refine ⟨smoothForm_eq_zero_of_eval₂ fun p v w ↦ ?_,
      smoothForm_eq_zero_of_eval₂ fun p v w ↦ ?_,
      smoothForm_eq_zero_of_eval₂ fun p v w ↦ ?_⟩
    · rw [form_add_apply, mextDerivₗ_hypAlpha1_eval₂, SmoothForm.wedge_apply_one_one, hypKappa,
        hypAlpha2]
      simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        hypAlpha1_apply, planeDt_apply]
      ring
    · simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hypAlpha2,
        mextDerivₗ_planeDt, SmoothForm.wedge_apply_one_one, hypKappa,
        SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
      change (0 : ℝ) - _ = 0
      ring
    · rw [form_add_apply, hypKappa, map_neg, SmoothForm.neg_toRoughForm, Pi.neg_apply,
        ContinuousAlternatingMap.neg_apply, mextDerivₗ_hypAlpha1_eval₂,
        SmoothForm.wedge_apply_one_one, hypAlpha2]
      simp only [hypAlpha1_apply, planeDt_apply]
      ring
  have hflat : IsFlatConnection (coframeConnection hypAlpha1 hypAlpha2 hypKappa) :=
    (isFlatConnection_coframeConnection_iff hypAlpha1 hypAlpha2 hypKappa).mpr hhyp
  have hvol : (SmoothForm.wedge hypAlpha1 hypAlpha2).1 o ![e₁, e₂] = 1 := by
    rw [SmoothForm.wedge_apply_one_one, hypAlpha2, hypAlpha1_apply, hypAlpha1_apply,
      planeDt_apply, planeDt_apply]
    simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply, o, neg_zero, Real.exp_zero,
      mul_one, mul_zero, sub_zero]
  have hne : coframeConnection hypAlpha1 hypAlpha2 hypKappa ≠ 0 := by
    intro h0
    have he := coframeConnection_eval₁_zero_zero hypAlpha1 hypAlpha2 hypKappa o e₂
    rw [h0, hypAlpha2, planeDt_apply] at he
    simp only [e₂, ContinuousLinearEquiv.apply_symm_apply] at he
    have hz : ((0 : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) Sl2Alg 1).1 o ![e₂]).val 0 0 = 0 := rfl
    linarith
  exact ⟨hhyp, hflat, hvol, hne⟩

/-! ### Part 3: Section 3.3.1 — Teichmüller Momentum Map & Stabilizer Cocycle
(`3.3.1_Example.tex`) -/

/-- **Section 3.3.1 (`3.3.1_Example.tex`, Eq. (3.39))**: the Teichmüller momentum map
`\mu([\theta]) = (\frac{1}{2}\mathrm{tr}\,A^2, A)` for `\widetilde{\mathrm{Diff}^+}(S^1) \ltimes
LB`, equal to `combinedLeftMomentum`. -/
noncomputable def teichMomentum (A : LoopSl2Alg) (u : DiffBorelLieAlg) : ℝ :=
  combinedLeftMomentum A u

@[simp]
theorem teichMomentum_apply (A : LoopSl2Alg) (u : DiffBorelLieAlg) :
    teichMomentum A u = -diffMomentum A u.right + loopBorelMomentum A u.left.unop := by rfl

/-- **Section 3.3.1 (`3.3.1_Example.tex`)**: in the left-action convention, the stabilizer
`2`-cocycle for `teichMomentum` equals `-\frac{1}{4} c_3(f\partial_\theta, g\partial_\theta)`. -/
theorem teichMomentum_stabilizerCocycle_left_eq_neg_gelfandFuchs
    {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g)
    (l₁ l₂ a : ℝ) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    (-(LoopSl2Alg.tracePairing A ⁅-r_f + Nf, -r_g + Ng⁆ +
          LoopSl2Alg.loopSl2Cocycle (-r_f + Nf) (-r_g + Ng)) -
        teichMomentum A ⁅u, v⁆) =
      -(1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  exact loopSl2_stabilizerCocycle_left_eq_neg_gelfandFuchs hf hg l₁ l₂ a

/-- **Section 3.3.1 (`3.3.1_Example.tex`, lines 12–14)**: flipping the sign of `\mu_D` in
`teichMomentum` (paired with the corresponding sign flip on the `\mathfrak{X}(S^1)` symplectic
pairing) leaves the stabilizer Gelfand–Fuchs `2`-cocycle unchanged because `c_D = 0`
(`diffMomentumCocycle_eq_zero`). -/
theorem teichMomentum_stabilizerCocycle_signFlip_eq_gelfandFuchs
    {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g)
    (l₁ l₂ a : ℝ) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    ((LoopSl2Alg.tracePairing A ⁅r_f - Nf, r_g - Ng⁆ +
        LoopSl2Alg.loopSl2Cocycle (r_f - Nf) (r_g - Ng)) -
        2 * (LoopSl2Alg.tracePairing A ⁅r_f, r_g⁆ + LoopSl2Alg.loopSl2Cocycle r_f r_g)) +
      (teichMomentum A ⁅u, v⁆ + 2 * diffMomentum A ⁅u, v⁆.right) =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  intro u v Nf Ng
  have hmain := loopSl2_stabilizerCocycle_right_eq_gelfandFuchs hf hg l₁ l₂ a
  have hdiff0 := diffMomentumCocycle_eq_zero hf hg
  have hteich : teichMomentum A ⁅u, v⁆ = -combinedRightMomentum A ⁅u, v⁆ := by
    rw [teichMomentum_apply, combinedRightMomentum_apply]; ring
  have hright : ⁅u, v⁆.right = ⁅f, g⁆ := by
    rw [diffBorelLieAlg_bracket_right]; simp only [u, v, stabilizerElement_right]
  rw [hteich, hright]
  linarith

/-- Instantiation of `teichMomentum_stabilizerCocycle_left_eq_neg_gelfandFuchs` at the Cartan lift
`r_f = -cartanVectFieldLoop A f`. -/
theorem teichMomentum_stabilizerCocycle_cartan_eq_neg_gelfandFuchs
    (A : LoopSl2Alg) (f g : SmoothCircleVect) (l₁ l₂ a : ℝ) :
    let r_f := -cartanVectFieldLoop A f
    let r_g := -cartanVectFieldLoop A g
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    (-(LoopSl2Alg.tracePairing A ⁅-r_f + Nf, -r_g + Ng⁆ +
          LoopSl2Alg.loopSl2Cocycle (-r_f + Nf) (-r_g + Ng)) -
        teichMomentum A ⁅u, v⁆) =
      -(1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v :=
  teichMomentum_stabilizerCocycle_left_eq_neg_gelfandFuchs
    (isInfinitesimalLift_neg_cartanVectFieldLoop A f)
    (isInfinitesimalLift_neg_cartanVectFieldLoop A g) l₁ l₂ a

end Papers.arxiv_2509_16169
