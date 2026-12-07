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

public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Lie.Classical

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Surface `\mathfrak{sl}_2(\mathbb{R})`-Connections, Atiyah–Bott Form, and Cartan Formula

This module formalizes the `2`-dimensional surface `\Sigma` gauge-theoretic differential-form
calculus from Section 3.2 (`Paper/Sec3/3.2_Ex2/3.2.0_Intro.tex` and `3.2.2_Diff.tex`) of
Viacheslav Goncharov, *"An easier way to compute 2-cocycles coming from a reduction for
semidirect products"* (`arXiv:2509.16169v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2509_16169.Sl2Alg`, `Papers.arxiv_2509_16169.sl2TraceBilin`,
  `Papers.arxiv_2509_16169.sl2BracketBilin`, `Papers.arxiv_2509_16169.sl2HalfBracketBilin`,
  `Papers.arxiv_2509_16169.sl2ToGl2CLM`, `Papers.arxiv_2509_16169.gl2MulBilin`:
  continuous bilinear pairings on `\mathfrak{sl}_2(\mathbb{R})`, including symmetry,
  `\mathrm{Ad}`-invariance, and nondegeneracy of the trace pairing.
* `Papers.arxiv_2509_16169.curvature`, `Papers.arxiv_2509_16169.IsFlatConnection`,
  `Papers.arxiv_2509_16169.curvature_eval₂`,
  `Papers.arxiv_2509_16169.coe_curvature_eq_mextDeriv_add_wedge_mul`,
  `Papers.arxiv_2509_16169.mpullback_curvature`: curvature `F_A = dA + \frac{1}{2}[A, A]`
  (`dA + A \wedge A` in `\mathfrak{gl}_2(\mathbb{R})`), flatness, and pullback naturality.
* `Papers.arxiv_2509_16169.atiyahBottIntegrand`,
  `Papers.arxiv_2509_16169.atiyahBottIntegrand_skew`,
  `Papers.arxiv_2509_16169.atiyahBottIntegrand_exact_of_mextDeriv`: the Atiyah–Bott
  `2`-form integrand `\mathrm{tr}(A_1 \wedge A_2)` (`3.2.0_Intro.tex`, Eq. (3.26)).
* `Papers.arxiv_2509_16169.infGaugeAction`, `Papers.arxiv_2509_16169.linearizedCurvature`,
  `Papers.arxiv_2509_16169.curvature_add_smul`,
  `Papers.arxiv_2509_16169.linearizedCurvature_infGaugeAction`,
  `Papers.arxiv_2509_16169.atiyahBottIntegrand_infGaugeAction`,
  `Papers.arxiv_2509_16169.BoundaryZeroGaugeAlg`,
  `Papers.arxiv_2509_16169.mpullback_wedgeWith_mextDeriv_eq_zero_of_boundaryZero`:
  infinitesimal gauge covariance, moment-map variational identity, and vanishing of the boundary
  cocycle integrand `\iota_{\partial\Sigma}^* \mathrm{tr}(x \wedge dy)` on
  `\mathrm{Lie}(\mathcal{G}_0)`.
* `Papers.arxiv_2509_16169.lieDeriv_sl2OneForm_eq`,
  `Papers.arxiv_2509_16169.lieDeriv_sl2OneForm_of_isFlat`: the surface Cartan magic formula
  `\mathcal{L}_V A = d(\iota_V A) - [\iota_V A, A] + \iota_V F_A` (`3.2.2_Diff.tex`, lines 10–16).
-/

public section

noncomputable section

open LieAlgebra Matrix TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace Papers.arxiv_2509_16169

/-! ### 1. Lie Algebra `\mathfrak{sl}_2(\mathbb{R})` and Continuous Bilinear Pairings -/

/-- The real Lie algebra `\mathfrak{sl}_2(\mathbb{R})`. -/
abbrev Sl2Alg : Type := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-- Continuous linear map type using the `NormedAddCommGroup`/`NormedSpace` instances expected by
`SmoothForm.wedgeWith` and `SmoothForm.mapCoeff`. -/
abbrev NormedCLM (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] : Type _ :=
  F →L[ℝ] G

/-- Subtraction on `Sl2Alg`-valued smooth `k`-forms via `φ + (-1 : ℝ) • ψ`, avoiding
`TopologicalSpace` diamond unifications with `LieSubalgebra`. -/
@[expose, instance_reducible] def instSubSmoothFormSl2
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {k : ℕ} : Sub (SmoothForm I M Sl2Alg k) :=
  ⟨fun φ ψ ↦ φ + (-1 : ℝ) • ψ⟩

scoped[Papers.arxiv_2509_16169] attribute [instance] instSubSmoothFormSl2

open scoped Papers.arxiv_2509_16169

private def mkNormedCLM {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F →ₗ[ℝ] G) (hf : Continuous f) :
    NormedCLM F G :=
  ⟨f, hf⟩

/-- Inclusion `\mathfrak{sl}_2(\mathbb{R}) \hookrightarrow \mathfrak{gl}_2(\mathbb{R})` as a
continuous linear map. -/
def sl2ToGl2CLM : NormedCLM Sl2Alg (Matrix (Fin 2) (Fin 2) ℝ) :=
  mkNormedCLM
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ by rfl
      map_smul' := fun _ _ ↦ by rfl }
    continuous_subtype_val

@[simp]
theorem sl2ToGl2CLM_apply (X : Sl2Alg) : sl2ToGl2CLM X = X.val := by rfl

/-- Matrix multiplication on `\mathfrak{gl}_2(\mathbb{R})` as a continuous bilinear map. -/
def gl2MulBilin :
    NormedCLM (Matrix (Fin 2) (Fin 2) ℝ)
      (NormedCLM (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)) :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)

@[simp]
theorem gl2MulBilin_apply (X Y : Matrix (Fin 2) (Fin 2) ℝ) : gl2MulBilin X Y = X * Y := by rfl

/-- The invariant trace bilinear pairing `(X, Y) \mapsto \mathrm{tr}(XY)` on
`\mathfrak{sl}_2(\mathbb{R})`. -/
def sl2TraceBilin : NormedCLM Sl2Alg (NormedCLM Sl2Alg ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun X ↦
        { toFun := fun Y ↦ Matrix.trace (X.val * Y.val)
          map_add' := fun Y₁ Y₂ ↦ by
            change Matrix.trace (X.val * (Y₁.val + Y₂.val)) =
              Matrix.trace (X.val * Y₁.val) + Matrix.trace (X.val * Y₂.val)
            rw [mul_add, Matrix.trace_add]
          map_smul' := fun c Y ↦ by
            change Matrix.trace (X.val * (c • Y.val)) = c • Matrix.trace (X.val * Y.val)
            rw [mul_smul_comm, Matrix.trace_smul] }
      map_add' := fun X₁ X₂ ↦ by
        ext Y
        change Matrix.trace ((X₁.val + X₂.val) * Y.val) =
          Matrix.trace (X₁.val * Y.val) + Matrix.trace (X₂.val * Y.val)
        rw [add_mul, Matrix.trace_add]
      map_smul' := fun c X ↦ by
        ext Y
        change Matrix.trace ((c • X.val) * Y.val) = c • Matrix.trace (X.val * Y.val)
        rw [smul_mul_assoc, Matrix.trace_smul] }
    ‖mkNormedCLM (Matrix.traceLinearMap (Fin 2) ℝ ℝ) (by
        change Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i : Fin 2, A i i
        fun_prop)‖
    fun X Y ↦ by
      let trCLM : NormedCLM (Matrix (Fin 2) (Fin 2) ℝ) ℝ :=
        mkNormedCLM (Matrix.traceLinearMap (Fin 2) ℝ ℝ) <| by
          change Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i : Fin 2, A i i
          fun_prop
      have h1 : ‖Matrix.trace (X.val * Y.val)‖ ≤ ‖trCLM‖ * ‖X.val * Y.val‖ :=
        trCLM.le_opNorm (X.val * Y.val)
      have h2 : ‖X.val * Y.val‖ ≤ ‖X.val‖ * ‖Y.val‖ := norm_mul_le _ _
      calc
        ‖Matrix.trace (X.val * Y.val)‖ ≤ ‖trCLM‖ * ‖X.val * Y.val‖ := h1
        _ ≤ ‖trCLM‖ * (‖X.val‖ * ‖Y.val‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖trCLM‖ * ‖X‖ * ‖Y‖ := by
          change ‖trCLM‖ * (‖X.val‖ * ‖Y.val‖) = ‖trCLM‖ * ‖X.val‖ * ‖Y.val‖
          ring

@[simp]
theorem sl2TraceBilin_apply (X Y : Sl2Alg) :
    sl2TraceBilin X Y = Matrix.trace (X.val * Y.val) := by rfl

/-- Symmetry of the trace pairing on `\mathfrak{sl}_2(\mathbb{R})`. -/
theorem sl2TraceBilin_symm (X Y : Sl2Alg) : sl2TraceBilin X Y = sl2TraceBilin Y X := by
  rw [sl2TraceBilin_apply, sl2TraceBilin_apply, Matrix.trace_mul_comm]

/-- `\mathrm{Ad}`-invariance of the trace pairing: `\mathrm{tr}([X, Y]Z) = \mathrm{tr}(X[Y, Z])`. -/
theorem sl2TraceBilin_lie (X Y Z : Sl2Alg) :
    sl2TraceBilin ⁅X, Y⁆ Z = sl2TraceBilin X ⁅Y, Z⁆ := by
  simp only [sl2TraceBilin_apply, SpecialLinear.sl_bracket, sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.mul_assoc]
  have hcyc : Matrix.trace (Y.val * (X.val * Z.val)) = Matrix.trace (X.val * (Z.val * Y.val)) := by
    rw [Matrix.trace_mul_comm Y.val (X.val * Z.val), Matrix.mul_assoc]
  linarith

/-- Nondegeneracy of the trace pairing on `\mathfrak{sl}_2(\mathbb{R})`. -/
theorem sl2TraceBilin_nondegenerate (X : Sl2Alg) (h : ∀ Y, sl2TraceBilin X Y = 0) : X = 0 := by
  have h01 : X.val 0 1 = 0 := by
    have hY := h (SpecialLinear.single 1 0 (by decide) 1)
    simpa [sl2TraceBilin_apply, SpecialLinear.val_single, Matrix.trace_fin_two] using hY
  have h10 : X.val 1 0 = 0 := by
    have hY := h (SpecialLinear.single 0 1 (by decide) 1)
    simpa [sl2TraceBilin_apply, SpecialLinear.val_single, Matrix.trace_fin_two] using hY
  have hdiag : X.val 0 0 - X.val 1 1 = 0 := by
    have hY := h (SpecialLinear.singleSubSingle 0 1 1)
    simpa [sl2TraceBilin_apply, SpecialLinear.val_singleSubSingle, mul_sub, Matrix.trace_sub,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using hY
  have htr : X.val 0 0 + X.val 1 1 = 0 := by
    have hmem := X.2
    rw [SpecialLinear.mem_sl_iff, Matrix.trace_fin_two] at hmem
    exact hmem
  ext i j
  fin_cases i <;> fin_cases j
  · change X.val 0 0 = 0; linarith
  · change X.val 0 1 = 0; exact h01
  · change X.val 1 0 = 0; exact h10
  · change X.val 1 1 = 0; linarith

/-- The Lie bracket on `\mathfrak{sl}_2(\mathbb{R})` as a continuous bilinear map. -/
def sl2BracketBilin : NormedCLM Sl2Alg (NormedCLM Sl2Alg Sl2Alg) :=
  LinearMap.mkContinuous₂
    { toFun := fun X ↦
        { toFun := fun Y ↦ ⁅X, Y⁆
          map_add' := fun Y₁ Y₂ ↦ lie_add X Y₁ Y₂
          map_smul' := fun c Y ↦ lie_smul c X Y }
      map_add' := fun X₁ X₂ ↦ by ext Y; simp [add_lie]
      map_smul' := fun c X ↦ by ext Y; simp [smul_lie] }
    2
    fun X Y ↦ by
      change ‖(⁅X, Y⁆ : Sl2Alg).val‖ ≤ 2 * ‖X.val‖ * ‖Y.val‖
      rw [SpecialLinear.sl_bracket]
      calc
        ‖X.val * Y.val - Y.val * X.val‖
            ≤ ‖X.val * Y.val‖ + ‖Y.val * X.val‖ := norm_sub_le _ _
        _ ≤ ‖X.val‖ * ‖Y.val‖ + ‖Y.val‖ * ‖X.val‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖X.val‖ * ‖Y.val‖ := by ring

@[simp]
theorem sl2BracketBilin_apply (X Y : Sl2Alg) : sl2BracketBilin X Y = ⁅X, Y⁆ := by rfl

/-- Skew-symmetry of `sl2BracketBilin`. -/
theorem sl2BracketBilin_skew (X Y : Sl2Alg) : sl2BracketBilin X Y = -sl2BracketBilin Y X := by
  simp only [sl2BracketBilin_apply, lie_skew]

/-- Half the Lie bracket `(X, Y) \mapsto \frac{1}{2}[X, Y]` as a continuous bilinear map. -/
def sl2HalfBracketBilin : NormedCLM Sl2Alg (NormedCLM Sl2Alg Sl2Alg) :=
  (1 / 2 : ℝ) • sl2BracketBilin

@[simp]
theorem sl2HalfBracketBilin_apply (X Y : Sl2Alg) :
    sl2HalfBracketBilin X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ := by rfl

/-! ### 2. Connection Curvature, Flatness, and Pullback Naturality -/

section SurfaceForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma smoothForm_ext_eval₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ ψ : SmoothForm I M F 2} (h : ∀ p v w, φ.1 p ![v, w] = ψ.1 p ![v, w]) :
    φ = ψ := by
  refine SmoothBundleForm.ext fun p u ↦ ?_
  have hu : u = ![u 0, u 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hu, h p (u 0) (u 1)]

private lemma smoothForm_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ ψ : SmoothForm I M F k) (p : M) (v : Fin k → TangentSpace I p) :
    (φ + ψ).1 p v = φ.1 p v + ψ.1 p v := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]

private lemma smoothForm_neg_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm I M F k) (p : M) (v : Fin k → TangentSpace I p) :
    (-φ).1 p v = -φ.1 p v := by
  rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]

private lemma smoothForm_sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ ψ : SmoothForm I M F k) (p : M) (v : Fin k → TangentSpace I p) :
    (φ - ψ).1 p v = φ.1 p v - ψ.1 p v := by
  rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]

private lemma smoothForm_smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (c : ℝ) (φ : SmoothForm I M F k) (p : M) (v : Fin k → TangentSpace I p) :
    (c • φ).1 p v = c • φ.1 p v := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply]

private lemma sl2Form_add_apply {k : ℕ} (φ ψ : SmoothForm I M Sl2Alg k) (p : M)
    (v : Fin k → TangentSpace I p) : (φ + ψ).1 p v = φ.1 p v + ψ.1 p v :=
  smoothForm_add_apply φ ψ p v

private lemma sl2Form_smul_apply {k : ℕ} (c : ℝ) (φ : SmoothForm I M Sl2Alg k) (p : M)
    (v : Fin k → TangentSpace I p) : (c • φ).1 p v = c • φ.1 p v :=
  smoothForm_smul_apply c φ p v

private lemma sl2Form_sub_eq {k : ℕ} (φ ψ : SmoothForm I M Sl2Alg k) :
    φ - ψ = φ + (-1 : ℝ) • ψ := rfl

private lemma sl2Form_sub_apply {k : ℕ} (φ ψ : SmoothForm I M Sl2Alg k) (p : M)
    (v : Fin k → TangentSpace I p) : (φ - ψ).1 p v = φ.1 p v - ψ.1 p v := by
  rw [sl2Form_sub_eq, sl2Form_add_apply, sl2Form_smul_apply, neg_one_smul, ← sub_eq_add_neg]

private lemma mextDerivₗ_mextDerivₗ_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : SmoothForm I M F 0) (p : M) (v : Fin 2 → TangentSpace I p) :
    (mextDerivₗ I 1 (mextDerivₗ I 0 x)).1 p v = 0 := by
  have h := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (F := F) I 0) x
  change mextDerivₗ I 1 (mextDerivₗ I 0 x) = 0 at h
  rw [h]
  rfl

private lemma sl2MextDeriv_mextDeriv_apply (x : SmoothForm I M Sl2Alg 0) (p : M)
    (v : Fin 2 → TangentSpace I p) :
    (mextDerivₗ I 1 (mextDerivₗ I 0 x)).1 p v = 0 :=
  mextDerivₗ_mextDerivₗ_apply x p v

private lemma mextDerivₗ_add_smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (A B : SmoothForm I M F k) (t : ℝ) (p : M)
    (v : Fin (k + 1) → TangentSpace I p) :
    (mextDerivₗ I k (A + t • B)).1 p v =
      (mextDerivₗ I k A).1 p v + t • (mextDerivₗ I k B).1 p v := by
  rw [map_add, map_smul, smoothForm_add_apply, smoothForm_smul_apply]

private lemma sl2MextDeriv_add_smul_apply {k : ℕ} (A B : SmoothForm I M Sl2Alg k) (t : ℝ)
    (p : M) (v : Fin (k + 1) → TangentSpace I p) :
    (mextDerivₗ I k (A + t • B)).1 p v =
      (mextDerivₗ I k A).1 p v + t • (mextDerivₗ I k B).1 p v :=
  mextDerivₗ_add_smul_apply A B t p v

private theorem wedgeWith_zero_one_apply {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] (μ : NormedCLM F₁ (NormedCLM F₂ F₃))
    (x : SmoothForm I M F₁ 0) (A : SmoothForm I M F₂ 1) (p : M) (v : TangentSpace I p) :
    (SmoothForm.wedgeWith μ x A).1 p ![v] = μ (x.1 p 0) (A.1 p ![v]) := by
  rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  simpa using ContinuousAlternatingMap.pairedWedge_apply_zero_left μ μ.continuous₂
    (x.1 p) (A.1 p) ![v]

private theorem wedgeWith_zero_two_eval₂ {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] (μ : NormedCLM F₁ (NormedCLM F₂ F₃))
    (x : SmoothForm I M F₁ 0) (ψ : SmoothForm I M F₂ 2) (p : M) (v w : TangentSpace I p) :
    (SmoothForm.wedgeWith μ x ψ).1 p ![v, w] = μ (x.1 p 0) (ψ.1 p ![v, w]) := by
  rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  simpa using ContinuousAlternatingMap.pairedWedge_apply_zero_left μ μ.continuous₂
    (x.1 p) (ψ.1 p) ![v, w]

private theorem sl2Wedge_zero_one_apply {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : NormedCLM Sl2Alg (NormedCLM Sl2Alg F₃))
    (x : SmoothForm I M Sl2Alg 0) (A : SmoothForm I M Sl2Alg 1) (p : M) (v : TangentSpace I p) :
    (SmoothForm.wedgeWith μ x A).1 p ![v] = μ (x.1 p 0) (A.1 p ![v]) :=
  wedgeWith_zero_one_apply μ x A p v

private theorem sl2Wedge_zero_two_eval₂ {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : NormedCLM Sl2Alg (NormedCLM Sl2Alg F₃))
    (x : SmoothForm I M Sl2Alg 0) (ψ : SmoothForm I M Sl2Alg 2) (p : M)
    (v w : TangentSpace I p) :
    (SmoothForm.wedgeWith μ x ψ).1 p ![v, w] = μ (x.1 p 0) (ψ.1 p ![v, w]) :=
  wedgeWith_zero_two_eval₂ μ x ψ p v w

private theorem sl2Wedge_one_one_eval₂ {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : NormedCLM Sl2Alg (NormedCLM Sl2Alg F₃))
    (A B : SmoothForm I M Sl2Alg 1) (p : M) (v w : TangentSpace I p) :
    (SmoothForm.wedgeWith μ A B).1 p ![v, w] =
      μ (A.1 p ![v]) (B.1 p ![w]) - μ (A.1 p ![w]) (B.1 p ![v]) :=
  SmoothForm.wedgeWith_apply_one_one μ A B p v w

/-- Curvature `F_A = dA + \frac{1}{2}[A, A]` of an `\mathfrak{sl}_2(\mathbb{R})`-valued
connection `1`-form `A` (`3.2.0_Intro.tex`, Eq. (3.27) and `3.3.0_Intro.tex`, line 16). -/
def curvature (A : SmoothForm I M Sl2Alg 1) : SmoothForm I M Sl2Alg 2 :=
  mextDerivₗ I 1 A + SmoothForm.wedgeWith sl2HalfBracketBilin A A

theorem curvature_def (A : SmoothForm I M Sl2Alg 1) :
    curvature A = mextDerivₗ I 1 A + SmoothForm.wedgeWith sl2HalfBracketBilin A A := by rfl

/-- A connection `1`-form `A` is flat if `F_A = 0`. -/
def IsFlatConnection (A : SmoothForm I M Sl2Alg 1) : Prop :=
  curvature A = 0

@[simp]
theorem isFlatConnection_iff (A : SmoothForm I M Sl2Alg 1) :
    IsFlatConnection A ↔ curvature A = 0 := Iff.rfl

/-- Evaluation of the curvature `2`-form on tangent vectors `(v, w)`:
`F_A(v, w) = dA(v, w) + [A(v), A(w)]`. -/
theorem curvature_eval₂ (A : SmoothForm I M Sl2Alg 1) (p : M) (v w : TangentSpace I p) :
    (curvature A).1 p ![v, w] = (mextDerivₗ I 1 A).1 p ![v, w] + ⁅A.1 p ![v], A.1 p ![w]⁆ := by
  rw [curvature_def, smoothForm_add_apply, SmoothForm.wedgeWith_apply_one_one]
  simp only [sl2HalfBracketBilin_apply]
  have hskew : ⁅A.1 p ![w], A.1 p ![v]⁆ = -⁅A.1 p ![v], A.1 p ![w]⁆ := (lie_skew _ _).symm
  rw [hskew]
  module

/-- In `\mathfrak{gl}_2(\mathbb{R})`, the curvature `2`-form equals `dA + A \wedge A`
(`3.2.0_Intro.tex`, Eq. (3.27)). -/
theorem coe_curvature_eq_mextDeriv_add_wedge_mul (A : SmoothForm I M Sl2Alg 1) :
    SmoothForm.mapCoeff sl2ToGl2CLM (curvature A) =
      mextDerivₗ I 1 (SmoothForm.mapCoeff sl2ToGl2CLM A) +
        SmoothForm.wedgeWith gl2MulBilin
          (SmoothForm.mapCoeff sl2ToGl2CLM A) (SmoothForm.mapCoeff sl2ToGl2CLM A) := by
  rw [SmoothForm.mextDerivₗ_mapCoeff]
  apply smoothForm_ext_eval₂
  intro p v w
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, curvature_eval₂,
    smoothForm_add_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.wedgeWith_apply_one_one gl2MulBilin]
  have hA : ∀ u : TangentSpace I p,
      (SmoothForm.mapCoeff sl2ToGl2CLM A).1 p ![u] = (A.1 p ![u]).val := fun u ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, sl2ToGl2CLM_apply]
  rw [hA v, hA w]
  simp only [sl2ToGl2CLM_apply, gl2MulBilin_apply, map_add, SpecialLinear.sl_bracket]

/-- Smooth pullback commutes with curvature: `f^* F_A = F_{f^* A}`. -/
theorem mpullback_curvature {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A : SmoothForm I M Sl2Alg 1) :
    SmoothForm.mpullback f hf (curvature A) = curvature (SmoothForm.mpullback f hf A) := by
  rw [curvature_def, curvature_def, map_add, SmoothForm.mextDerivₗ_mpullback]
  congr 1
  exact SmoothForm.mpullback_wedgeWith sl2HalfBracketBilin f hf A A

/-! ### 3. Atiyah–Bott `2`-Form Integrand -/

/-- The Atiyah–Bott `2`-form integrand `\mathrm{tr}(A_1 \wedge A_2)` on `\Sigma`
(`3.2.0_Intro.tex`, Eq. (3.26)). -/
def atiyahBottIntegrand (A₁ A₂ : SmoothForm I M Sl2Alg 1) : SmoothForm I M ℝ 2 :=
  SmoothForm.wedgeWith sl2TraceBilin A₁ A₂

theorem atiyahBottIntegrand_def (A₁ A₂ : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand A₁ A₂ = SmoothForm.wedgeWith sl2TraceBilin A₁ A₂ := by rfl

@[simp]
theorem atiyahBottIntegrand_add_left (A₁ A₁' A₂ : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand (A₁ + A₁') A₂ =
      atiyahBottIntegrand A₁ A₂ + atiyahBottIntegrand A₁' A₂ := by
  simp only [atiyahBottIntegrand_def, map_add, LinearMap.add_apply]

@[simp]
theorem atiyahBottIntegrand_add_right (A₁ A₂ A₂' : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand A₁ (A₂ + A₂') =
      atiyahBottIntegrand A₁ A₂ + atiyahBottIntegrand A₁ A₂' := by
  simp only [atiyahBottIntegrand_def, map_add]

@[simp]
theorem atiyahBottIntegrand_smul_left (c : ℝ) (A₁ A₂ : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand (c • A₁) A₂ = c • atiyahBottIntegrand A₁ A₂ := by
  simp only [atiyahBottIntegrand_def, map_smul, LinearMap.smul_apply]

@[simp]
theorem atiyahBottIntegrand_smul_right (c : ℝ) (A₁ A₂ : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand A₁ (c • A₂) = c • atiyahBottIntegrand A₁ A₂ := by
  simp only [atiyahBottIntegrand_def, map_smul]

/-- Skew-symmetry of the Atiyah–Bott `2`-form integrand:
`\mathrm{tr}(A_1 \wedge A_2) = -\mathrm{tr}(A_2 \wedge A_1)`. -/
theorem atiyahBottIntegrand_skew (A₁ A₂ : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand A₁ A₂ = -atiyahBottIntegrand A₂ A₁ := by
  apply smoothForm_ext_eval₂
  intro p v w
  rw [smoothForm_neg_apply]
  simp only [atiyahBottIntegrand_def, SmoothForm.wedgeWith_apply_one_one]
  rw [sl2TraceBilin_symm (A₁.1 p ![v]) (A₂.1 p ![w]),
    sl2TraceBilin_symm (A₁.1 p ![w]) (A₂.1 p ![v])]
  ring

/-- Exactness of `\mathrm{tr}(dx \wedge dy) = d(\mathrm{tr}(x\,dy))` for `0`-forms `x, y`,
producing the boundary cocycle integrand (`3.2.0_Intro.tex`, Eq. (3.28)). -/
theorem atiyahBottIntegrand_exact_of_mextDeriv (x y : SmoothForm I M Sl2Alg 0) :
    atiyahBottIntegrand (mextDerivₗ I 0 x) (mextDerivₗ I 0 y) =
      mextDerivₗ I 1 (SmoothForm.wedgeWith sl2TraceBilin x (mextDerivₗ I 0 y)) := by
  rw [atiyahBottIntegrand_def]
  change _ = mextDerivₗ I (0 + 1) (SmoothForm.wedgeWith sl2TraceBilin x (mextDerivₗ I 0 y))
  rw [SmoothForm.mextDerivₗ_wedgeWith]
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 y) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) y
  rw [hd2, map_zero, map_zero, smul_zero, add_zero]
  rfl

/-! ### 4. Infinitesimal Gauge Action, Covariance, and Boundary Cocycle Vanishing -/

/-- Infinitesimal gauge action `\delta_x A = [x, A] - dx` on connection `1`-forms
(`3.2.0_Intro.tex`, line 23). -/
def infGaugeAction (x : SmoothForm I M Sl2Alg 0) (A : SmoothForm I M Sl2Alg 1) :
    SmoothForm I M Sl2Alg 1 :=
  SmoothForm.wedgeWith sl2BracketBilin x A - mextDerivₗ I 0 x

theorem infGaugeAction_def (x : SmoothForm I M Sl2Alg 0) (A : SmoothForm I M Sl2Alg 1) :
    infGaugeAction x A = SmoothForm.wedgeWith sl2BracketBilin x A - mextDerivₗ I 0 x := by rfl

/-- Linearized curvature `DF_A(B) = dB + [A, B]` (`3.2.0_Intro.tex`, lines 23–28). -/
def linearizedCurvature (A B : SmoothForm I M Sl2Alg 1) : SmoothForm I M Sl2Alg 2 :=
  mextDerivₗ I 1 B + SmoothForm.wedgeWith sl2BracketBilin A B

theorem linearizedCurvature_def (A B : SmoothForm I M Sl2Alg 1) :
    linearizedCurvature A B = mextDerivₗ I 1 B + SmoothForm.wedgeWith sl2BracketBilin A B := by rfl

private lemma curvature_add_smul_lhs (A B : SmoothForm I M Sl2Alg 1) (t : ℝ) (p : M)
    (v w : TangentSpace I p) :
    (curvature (A + t • B)).1 p ![v, w] =
      (mextDerivₗ I 1 A).1 p ![v, w] + t • (mextDerivₗ I 1 B).1 p ![v, w] +
        ⁅A.1 p ![v] + t • B.1 p ![v], A.1 p ![w] + t • B.1 p ![w]⁆ := by
  rw [curvature_eval₂, sl2MextDeriv_add_smul_apply, sl2Form_add_apply, sl2Form_smul_apply,
    sl2Form_add_apply, sl2Form_smul_apply]

private lemma curvature_add_smul_rhs (A B : SmoothForm I M Sl2Alg 1) (t : ℝ) (p : M)
    (v w : TangentSpace I p) :
    (curvature A + t • linearizedCurvature A B +
        t ^ 2 • SmoothForm.wedgeWith sl2HalfBracketBilin B B).1 p ![v, w] =
      (mextDerivₗ I 1 A).1 p ![v, w] + ⁅A.1 p ![v], A.1 p ![w]⁆ +
        t • ((mextDerivₗ I 1 B).1 p ![v, w] +
          (⁅A.1 p ![v], B.1 p ![w]⁆ - ⁅A.1 p ![w], B.1 p ![v]⁆)) +
        t ^ 2 • ⁅B.1 p ![v], B.1 p ![w]⁆ := by
  rw [sl2Form_add_apply, sl2Form_add_apply, sl2Form_smul_apply, sl2Form_smul_apply,
    curvature_eval₂, linearizedCurvature_def, sl2Form_add_apply,
    sl2Wedge_one_one_eval₂, sl2Wedge_one_one_eval₂]
  simp only [sl2BracketBilin_apply, sl2HalfBracketBilin_apply]
  rw [(lie_skew (B.1 p ![w]) (B.1 p ![v])).symm]
  module

/-- Quadratic expansion of curvature along perturbations:
`F_{A + t B} = F_A + t\,DF_A(B) + \frac{t^2}{2}[B, B]`. -/
theorem curvature_add_smul (A B : SmoothForm I M Sl2Alg 1) (t : ℝ) :
    curvature (A + t • B) =
      curvature A + t • linearizedCurvature A B +
        t ^ 2 • SmoothForm.wedgeWith sl2HalfBracketBilin B B := by
  apply smoothForm_ext_eval₂
  intro p v w
  rw [curvature_add_smul_lhs, curvature_add_smul_rhs, lie_add, add_lie, add_lie,
    smul_lie, lie_smul, smul_lie, lie_smul, smul_smul, ← sq,
    (lie_skew (A.1 p ![w]) (B.1 p ![v])).symm]
  module

private lemma mextDerivₗ_wedgeWith_zero_one_eval₂ {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] (μ : NormedCLM F₁ (NormedCLM F₂ F₃))
    (x : SmoothForm I M F₁ 0) (A : SmoothForm I M F₂ 1) (p : M) (v w : TangentSpace I p) :
    (mextDerivₗ I 1 (SmoothForm.wedgeWith μ x A)).1 p ![v, w] =
      μ ((mextDerivₗ I 0 x).1 p ![v]) (A.1 p ![w]) -
        μ ((mextDerivₗ I 0 x).1 p ![w]) (A.1 p ![v]) +
        μ (x.1 p 0) ((mextDerivₗ I 1 A).1 p ![v, w]) := by
  simp only [mextDerivₗ_apply]
  rw [SmoothForm.coe_wedgeWith, SmoothForm.mextDeriv_wedgeWith_apply μ x A p ![v, w]]
  simp only [pow_zero, one_smul, Fin.cast_refl]
  have hvw : (![v, w] ∘ (id : Fin 2 → Fin 2) : Fin 2 → TangentSpace I p) = ![v, w] := rfl
  rw [hvw, RoughForm.wedgeWith_apply_one_one, RoughForm.wedgeWith_apply']
  rw [show ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (x.1 p) (mextDeriv A.1 p) ![v, w] =
      μ (x.1 p 0) (mextDeriv A.1 p ![v, w]) from by
    simpa using ContinuousAlternatingMap.pairedWedge_apply_zero_left μ μ.continuous₂
      (x.1 p) (mextDeriv A.1 p) ![v, w]]

private lemma sl2MextDeriv_wedgeWith_zero_one_eval₂ {F₃ : Type*}
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] (μ : NormedCLM Sl2Alg (NormedCLM Sl2Alg F₃))
    (x : SmoothForm I M Sl2Alg 0) (A : SmoothForm I M Sl2Alg 1) (p : M)
    (v w : TangentSpace I p) :
    (mextDerivₗ I 1 (SmoothForm.wedgeWith μ x A)).1 p ![v, w] =
      μ ((mextDerivₗ I 0 x).1 p ![v]) (A.1 p ![w]) -
        μ ((mextDerivₗ I 0 x).1 p ![w]) (A.1 p ![v]) +
        μ (x.1 p 0) ((mextDerivₗ I 1 A).1 p ![v, w]) :=
  mextDerivₗ_wedgeWith_zero_one_eval₂ μ x A p v w

private lemma mextDerivₗ_infGaugeAction_eval₂ (x : SmoothForm I M Sl2Alg 0)
    (A : SmoothForm I M Sl2Alg 1) (p : M) (v w : TangentSpace I p) :
    (mextDerivₗ I 1 (infGaugeAction x A)).1 p ![v, w] =
      (mextDerivₗ I 1 (SmoothForm.wedgeWith sl2BracketBilin x A)).1 p ![v, w] := by
  rw [infGaugeAction_def, sl2Form_sub_eq, sl2MextDeriv_add_smul_apply, sl2MextDeriv_mextDeriv_apply,
    smul_zero, add_zero]

private lemma infGaugeAction_eval₁ (x : SmoothForm I M Sl2Alg 0)
    (A : SmoothForm I M Sl2Alg 1) (p : M) (u : TangentSpace I p) :
    (infGaugeAction x A).1 p ![u] = ⁅x.1 p 0, A.1 p ![u]⁆ - (mextDerivₗ I 0 x).1 p ![u] := by
  rw [infGaugeAction_def, sl2Form_sub_apply, sl2Wedge_zero_one_apply, sl2BracketBilin_apply]

private lemma sl2_jacobi_diff (x a b : Sl2Alg) :
    ⁅x, ⁅a, b⁆⁆ = ⁅a, ⁅x, b⁆⁆ - ⁅b, ⁅x, a⁆⁆ := by
  have hj := lie_jacobi x a b
  rw [(lie_skew b x).symm, lie_neg] at hj
  rw [← sub_eq_zero, ← hj]
  abel

private lemma linearizedCurvature_infGaugeAction_lhs (x : SmoothForm I M Sl2Alg 0)
    (A : SmoothForm I M Sl2Alg 1) (p : M) (v w : TangentSpace I p) :
    (linearizedCurvature A (infGaugeAction x A)).1 p ![v, w] =
      (⁅(mextDerivₗ I 0 x).1 p ![v], A.1 p ![w]⁆ -
          ⁅(mextDerivₗ I 0 x).1 p ![w], A.1 p ![v]⁆ +
          ⁅x.1 p 0, (mextDerivₗ I 1 A).1 p ![v, w]⁆) +
        (⁅A.1 p ![v], ⁅x.1 p 0, A.1 p ![w]⁆ - (mextDerivₗ I 0 x).1 p ![w]⁆ -
          ⁅A.1 p ![w], ⁅x.1 p 0, A.1 p ![v]⁆ - (mextDerivₗ I 0 x).1 p ![v]⁆) := by
  rw [linearizedCurvature_def, sl2Form_add_apply, sl2Wedge_one_one_eval₂,
    mextDerivₗ_infGaugeAction_eval₂, sl2MextDeriv_wedgeWith_zero_one_eval₂,
    infGaugeAction_eval₁ x A p v, infGaugeAction_eval₁ x A p w]
  simp only [sl2BracketBilin_apply]

/-- **Infinitesimal gauge covariance of curvature** (`3.2.0_Intro.tex`, lines 23–28):
`DF_A(\delta_x A) = [x, F_A]`. -/
theorem linearizedCurvature_infGaugeAction (x : SmoothForm I M Sl2Alg 0)
    (A : SmoothForm I M Sl2Alg 1) :
    linearizedCurvature A (infGaugeAction x A) =
      SmoothForm.wedgeWith sl2BracketBilin x (curvature A) := by
  apply smoothForm_ext_eval₂
  intro p v w
  rw [linearizedCurvature_infGaugeAction_lhs, sl2Wedge_zero_two_eval₂, curvature_eval₂]
  simp only [sl2BracketBilin_apply, lie_sub]
  rw [(lie_skew (A.1 p ![v]) ((mextDerivₗ I 0 x).1 p ![w])).symm,
    (lie_skew (A.1 p ![w]) ((mextDerivₗ I 0 x).1 p ![v])).symm,
    lie_add, sl2_jacobi_diff (x.1 p 0) (A.1 p ![v]) (A.1 p ![w])]
  abel

/-- On a flat connection, infinitesimal gauge variations lie in the kernel of `DF_A`. -/
theorem linearizedCurvature_infGaugeAction_of_isFlat (x : SmoothForm I M Sl2Alg 0)
    {A : SmoothForm I M Sl2Alg 1} (hA : IsFlatConnection A) :
    linearizedCurvature A (infGaugeAction x A) = 0 := by
  rw [linearizedCurvature_infGaugeAction, (isFlatConnection_iff A).mp hA, map_zero]

/-- **Atiyah–Bott moment map variational identity** (`3.2.0_Intro.tex`, lines 23–31):
`\mathrm{tr}(\delta_x A \wedge B) = \mathrm{tr}(x \cdot DF_A(B)) - d\,\mathrm{tr}(x B)`. -/
theorem atiyahBottIntegrand_infGaugeAction (x : SmoothForm I M Sl2Alg 0)
    (A B : SmoothForm I M Sl2Alg 1) :
    atiyahBottIntegrand (infGaugeAction x A) B =
      SmoothForm.wedgeWith sl2TraceBilin x (linearizedCurvature A B) -
        mextDerivₗ I 1 (SmoothForm.wedgeWith sl2TraceBilin x B) := by
  apply smoothForm_ext_eval₂
  intro p v w
  rw [atiyahBottIntegrand_def, linearizedCurvature_def,
    smoothForm_sub_apply, sl2Wedge_one_one_eval₂, sl2Wedge_zero_two_eval₂,
    sl2Form_add_apply, sl2Wedge_one_one_eval₂, sl2MextDeriv_wedgeWith_zero_one_eval₂,
    infGaugeAction_eval₁ x A p v, infGaugeAction_eval₁ x A p w]
  simp only [sl2BracketBilin_apply, map_sub, sub_apply, map_add]
  rw [← sl2TraceBilin_lie (x.1 p 0) (A.1 p ![v]) (B.1 p ![w]),
    ← sl2TraceBilin_lie (x.1 p 0) (A.1 p ![w]) (B.1 p ![v])]
  ring

/-- The Lie subalgebra / submodule `\mathrm{Lie}(\mathcal{G}_0)` of smooth
`\mathfrak{sl}_2(\mathbb{R})`-valued `0`-forms vanishing on the image of a boundary map
`\iota_\partial : \partial\Sigma \to \Sigma` (`3.2.0_Intro.tex`, lines 37–39). -/
def BoundaryZeroGaugeAlg {B : Type*} (iotaB : B → M) :
    Submodule ℝ (SmoothForm I M Sl2Alg 0) where
  carrier := {x | ∀ b, x.1 (iotaB b) 0 = 0}
  zero_mem' _ := by simp
  add_mem' hx hy b := by
    rw [smoothForm_add_apply, hx b, hy b, add_zero]
  smul_mem' c x hx b := by
    rw [smoothForm_smul_apply, hx b, smul_zero]

@[simp]
theorem mem_boundaryZeroGaugeAlg_iff {B : Type*} (iotaB : B → M)
    (x : SmoothForm I M Sl2Alg 0) :
    x ∈ BoundaryZeroGaugeAlg (I := I) iotaB ↔ ∀ b, x.1 (iotaB b) 0 = 0 :=
  Iff.rfl

/-- Pullback of the boundary cocycle integrand `\mathrm{tr}(x \wedge dy)` along a smooth
boundary inclusion `\iota_\partial : \partial\Sigma \to \Sigma` vanishes whenever
`x \in \mathrm{Lie}(\mathcal{G}_0)` (`3.2.0_Intro.tex`, lines 34–39). -/
theorem mpullback_wedgeWith_mextDeriv_eq_zero_of_boundaryZero
    {E' H' B : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I' ∞ B]
    (iotaB : B → M) (hiota : ContMDiff I' I ∞ iotaB) {x : SmoothForm I M Sl2Alg 0}
    (hx : x ∈ BoundaryZeroGaugeAlg (I := I) iotaB) (y : SmoothForm I M Sl2Alg 0) :
    SmoothForm.mpullback iotaB hiota (SmoothForm.wedgeWith sl2TraceBilin x (mextDerivₗ I 0 y)) =
      0 := by
  rw [SmoothForm.mpullback_wedgeWith]
  have hpx : SmoothForm.mpullback iotaB hiota x = 0 := by
    refine Subtype.ext (funext fun b ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    rw [SmoothForm.mpullback_apply]
    have h0 : (fun i : Fin 0 ↦ (mfderiv I' I iotaB b) ((0 : Fin 0 → TangentSpace I' b) i)) = 0 :=
      Subsingleton.elim _ _
    rw [h0, (mem_boundaryZeroGaugeAlg_iff iotaB x).mp hx b]
    rfl
  rw [hpx, map_zero, LinearMap.zero_apply]

/-! ### 5. Surface 2D Cartan Magic Formula -/

/-- Interior product of a smooth `(k + 1)`-form with a smooth vector field `X`, bundled as a
smooth `k`-form. -/
def smoothFormInterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm I M F (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm I M F k :=
  ⟨RoughForm.interior (F := F) (k := k) X φ.1,
    (φ.isSmoothForm.interior X.contMDiff).mem_smoothBundleForms⟩

private theorem coe_smoothFormInterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (φ : SmoothForm I M F (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (smoothFormInterior φ X : RoughForm I M F k) =
      RoughForm.interior (F := F) (k := k) X (φ : RoughForm I M F (k + 1)) := by rfl

/-- Pointwise evaluation formula `(smoothFormInterior φ X).1 x v = φ.1 x (X x, v)`. -/
@[simp]
theorem smoothFormInterior_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm I M F (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (v : Fin k → TangentSpace I x) :
    (smoothFormInterior φ X).1 x v = φ.1 x (Matrix.vecCons (X x) v) := by
  rw [coe_smoothFormInterior, RoughForm.interior_apply]

/-- Additivity of `smoothFormInterior` in the form argument. -/
@[simp]
theorem smoothFormInterior_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ ψ : SmoothForm I M F (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothFormInterior (φ + ψ) X = smoothFormInterior φ X + smoothFormInterior ψ X :=
  Subtype.ext <| by
    rw [coe_smoothFormInterior, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
      coe_smoothFormInterior, coe_smoothFormInterior]
    exact RoughForm.interior_add (F := F) X φ.1 ψ.1

/-- Lie derivative of smooth differential forms along a smooth vector field `X`, bundled as an
`ℝ`-linear endomorphism of `SmoothForm I M F k`. -/
def smoothFormLieDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨mlieDerivForm X (φ : RoughForm I M F k),
    SmoothForm.mlieDerivForm_mem_smoothBundleForms φ X.contMDiff⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ mlieDerivForm_add
    (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.1
      (φ.mdifferentiableAt x))
    (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.1
      (ψ.mdifferentiableAt x))
  map_smul' c φ := Subtype.ext <| mlieDerivForm_smul c φ.1

/-- Cartan's magic formula `L_X φ = ι_X(dφ) + d(ι_X φ)` on positive-degree smooth forms. -/
theorem smoothFormLieDeriv_eq_interior_mextDeriv_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M F (k + 1)) :
    smoothFormLieDeriv X φ =
      smoothFormInterior (mextDerivₗ I (k + 1) φ) X +
        mextDerivₗ I k (smoothFormInterior φ X) := by
  have hX : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)) :=
    X.contMDiff.mdifferentiable (by simp)
  apply Subtype.ext
  change mlieDerivForm X (φ : RoughForm I M F (k + 1)) =
    (smoothFormInterior (mextDerivₗ I (k + 1) φ) X : RoughForm I M F (k + 1)) +
      (mextDerivₗ I k (smoothFormInterior φ X) : RoughForm I M F (k + 1))
  rw [SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add hX, coe_smoothFormInterior,
    mextDerivₗ_apply, mextDerivₗ_apply, coe_smoothFormInterior]

private lemma wedgeWith_sl2HalfBracket_interior (A : SmoothForm I M Sl2Alg 1)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothFormInterior (SmoothForm.wedgeWith sl2HalfBracketBilin A A) V =
      SmoothForm.wedgeWith sl2BracketBilin (smoothFormInterior A V) A := by
  refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  have hw : w = ![w 0] := (FinVec.etaExpand_eq w).symm
  rw [hw, smoothFormInterior_apply]
  have hcons : Matrix.vecCons (V p) ![w 0] = ![V p, w 0] := by
    ext i
    fin_cases i <;> rfl
  rw [hcons, SmoothForm.wedgeWith_apply_one_one, wedgeWith_zero_one_apply]
  simp only [sl2HalfBracketBilin_apply, sl2BracketBilin_apply, smoothFormInterior_apply]
  have h0 : Matrix.vecCons (V p) (0 : Fin 0 → TangentSpace I p) = ![V p] := by
    ext i
    fin_cases i
    rfl
  rw [h0, (lie_skew (A.1 p ![V p]) (A.1 p ![w 0])).symm]
  module

/-- **Genuine 2D Cartan magic formula on `\Sigma`** (`3.2.2_Diff.tex`, lines 10–16):
`\mathcal{L}_V A = d(\iota_V A) - [\iota_V A, A] + \iota_V F_A`. -/
theorem lieDeriv_sl2OneForm_eq (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : SmoothForm I M Sl2Alg 1) :
    smoothFormLieDeriv V A =
      mextDerivₗ I 0 (smoothFormInterior A V) -
        SmoothForm.wedgeWith sl2BracketBilin (smoothFormInterior A V) A +
          smoothFormInterior (curvature A) V := by
  refine SmoothBundleForm.ext fun p v ↦ ?_
  rw [smoothFormLieDeriv_eq_interior_mextDeriv_add, curvature_def, smoothFormInterior_add,
    wedgeWith_sl2HalfBracket_interior, smoothForm_add_apply, smoothForm_add_apply,
    smoothForm_add_apply, sl2Form_sub_apply]
  abel

/-- On a flat `\mathfrak{sl}_2(\mathbb{R})`-connection `A`, Cartan's magic formula simplifies to
`\mathcal{L}_V A = d(\iota_V A) - [\iota_V A, A]` (`3.2.2_Diff.tex`, Eq. (3.33)). -/
theorem lieDeriv_sl2OneForm_of_isFlat (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : SmoothForm I M Sl2Alg 1} (hA : IsFlatConnection A) :
    smoothFormLieDeriv V A =
      mextDerivₗ I 0 (smoothFormInterior A V) -
        SmoothForm.wedgeWith sl2BracketBilin (smoothFormInterior A V) A := by
  refine SmoothBundleForm.ext fun p v ↦ ?_
  rw [lieDeriv_sl2OneForm_eq, smoothForm_add_apply, smoothFormInterior_apply,
    (isFlatConnection_iff A).mp hA]
  have h0 : (0 : SmoothForm I M Sl2Alg 2).1 p (Matrix.vecCons (V p) v) = 0 := rfl
  rw [h0, add_zero]

end SurfaceForms

end Papers.arxiv_2509_16169
