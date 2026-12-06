module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.SSSMBase
public import Papers.arxiv_2509_05081.SolitonSurface

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Geometric Interpretation: Field-Dependent Metrics and Moving-Frame Soliton Surfaces
Formalizes Section 6 (lines 2265–2568) of `arXiv:2509.05081v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Section 6.1 (Lemma 6.1)**: lightcone metric $\eta$, $\eta^{-1}$, $R = \eta M \in SL(2)$,
   `lemma_6_1_commutator_identities`, explicit AF-SSSM $R$, $h^{-1}$, $h$, EOM equivalence, and
   the singular $\pm\sqrt{\nu_2}$ vs. $\sqrt{T\bar{T}}$ locus.
2. **Section 6.1 (Lemma 6.2 — counterexample + two repairs)**: `trace_sq_j_eq_factor`,
   `erratum_lemma_6_2_euclidean_counterexample`, `lemma_6_2_repair_nondegenerate_branch`, and
   `lemma_6_2_repair_lorentzian_skewAdjoint`.
3. **Section 6.2 (Moving frame & Eq. (2561) counterexample)**: `fixedBodyTangentAfSSSM`,
   `fixedBodyTangentSssm`, `matDerivZ_afSSSMLax`, `movingFrameLambda`,
   `fixedBodyTangent_afSSSM_eq_movingFrameLambda_mul`,
   `solitonMetric_afSSSM_eq_movingFrameLambda_conj`, `symTafelTangent_afSSSM_repaired`, and
   `erratum_eq_2561_counterexample`. -/

public section
namespace Papers.arxiv_2509_05081
open Complex Matrix
open scoped Matrix MatrixGroups Matrix.Norms.Frobenius Topology
noncomputable section
local notation "Mat" m:max => Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
local notation "Mat2" k:max => Matrix (Fin 2) (Fin 2) k

private theorem afSSSMJ2_eq {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [Module ℂ 𝔤]
    (g0 g2 : Submodule ℂ 𝔤) (h : IsCompl g0 g2) (j v : Fin 2 → E → 𝔤) (μ : Fin 2) (y : E) :
    afSSSMJ2 g0 g2 h j v μ y = afSSSMJ (proj2 g0 g2 h (j μ y)) (proj2 g0 g2 h (v μ y)) := rfl

/-! ### 1. Field-dependent metrics and Lemma 6.1 -/
section FieldDependentMetric
/-- Flat lightcone Minkowski metric $\eta_{\mu\nu}$ with $\eta_{+-} = \eta_{-+} = -2$. -/
def minkowskiLightconeMetric {𝕜 : Type*} [CommRing 𝕜] : Mat2 𝕜 := !![0, -2; -2, 0]
theorem minkowskiLightconeMetric_def {𝕜 : Type*} [CommRing 𝕜] :
    (minkowskiLightconeMetric : Mat2 𝕜) = !![0, -2; -2, 0] := by rfl
@[simp] theorem minkowskiLightconeMetric_apply {𝕜 : Type*} [CommRing 𝕜] (i j : Fin 2) :
    (minkowskiLightconeMetric : Mat2 𝕜) i j = if i = j then 0 else -2 := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Inverse lightcone Minkowski metric $\eta^{\mu\nu}$ with $\eta^{+-} = \eta^{-+} = -1/2$. -/
def minkowskiLightconeMetricInv {𝕜 : Type*} [Field 𝕜] : Mat2 𝕜 := !![0, -(1 / 2); -(1 / 2), 0]
theorem minkowskiLightconeMetricInv_def {𝕜 : Type*} [Field 𝕜] :
    (minkowskiLightconeMetricInv : Mat2 𝕜) = !![0, -(1 / 2); -(1 / 2), 0] := by rfl
@[simp] theorem minkowskiLightconeMetricInv_apply {𝕜 : Type*} [Field 𝕜] (i j : Fin 2) :
    (minkowskiLightconeMetricInv : Mat2 𝕜) i j = if i = j then 0 else -(2⁻¹ : 𝕜) := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiLightconeMetricInv_def]
private theorem four_ne_zero {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) : (4 : 𝕜) ≠ 0 := by
  rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
theorem minkowskiLightconeMetric_det {𝕜 : Type*} [CommRing 𝕜] :
    (minkowskiLightconeMetric : Mat2 𝕜).det = -4 := by rw [Matrix.det_fin_two]; simp; ring
theorem minkowskiLightconeMetricInv_det {𝕜 : Type*} [Field 𝕜] :
    (minkowskiLightconeMetricInv : Mat2 𝕜).det = -(1 / 4 : 𝕜) := by
  rw [Matrix.det_fin_two]; simp [one_div, ← sq]; norm_num
theorem minkowskiLightconeMetric_mul_inv {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) :
    (minkowskiLightconeMetric : Mat2 𝕜) * minkowskiLightconeMetricInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2]
theorem minkowskiLightconeMetricInv_mul {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) :
    (minkowskiLightconeMetricInv : Mat2 𝕜) * minkowskiLightconeMetric = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2]
/-- Mixed-index operator $R_\mu{}^\nu = \eta_{\mu\rho} M^{\rho\nu}$. -/
def metricToRMat {𝕜 : Type*} [CommRing 𝕜] (M : Mat2 𝕜) : Mat2 𝕜 := minkowskiLightconeMetric * M
theorem metricToRMat_def {𝕜 : Type*} [CommRing 𝕜] (M : Mat2 𝕜) :
    metricToRMat M = minkowskiLightconeMetric * M := by rfl
@[simp] theorem metricToRMat_apply {𝕜 : Type*} [CommRing 𝕜] (M : Mat2 𝕜) (i j : Fin 2) :
    metricToRMat M i j = if i = 0 then -2 * M 1 j else -2 * M 0 j := by
  fin_cases i <;> simp [metricToRMat_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- For symmetric $M^{\mu\nu}$, $R = \eta M$ is a $2 \times 2$ Toeplitz matrix. -/
theorem metricToRMat_eq_toeplitz {𝕜 : Type*} [CommRing 𝕜] {M : Mat2 𝕜} (hsymm : M 0 1 = M 1 0) :
    metricToRMat M = !![-2 * M 0 1, -2 * M 1 1; -2 * M 0 0, -2 * M 0 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hsymm]
/-- Unimodularity $\det(R) = 1$ when $\det(M) = -1/4$ and $2 \neq 0$. -/
theorem metricToRMat_det_eq_one {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) {M : Mat2 𝕜}
    (hdet : M.det = -(1 / 4 : 𝕜)) : (metricToRMat M).det = 1 := by
  rw [metricToRMat_def, Matrix.det_mul, minkowskiLightconeMetric_det, hdet, neg_mul_neg,
    mul_one_div, div_self (four_ne_zero h2)]
/-- Unimodular $SL(2, \mathbb{k})$ matrix associated to $M$ with $\det(M) = -1/4$. -/
def metricToSL2 {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) (M : Mat2 𝕜)
    (hdet : M.det = -(1 / 4 : 𝕜)) : Matrix.SpecialLinearGroup (Fin 2) 𝕜 :=
  ⟨metricToRMat M, metricToRMat_det_eq_one h2 hdet⟩
@[simp] theorem coe_metricToSL2 {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) (M : Mat2 𝕜)
    (hdet : M.det = -(1 / 4 : 𝕜)) :
    ((metricToSL2 h2 M hdet : Matrix.SpecialLinearGroup (Fin 2) 𝕜) : Mat2 𝕜) =
      metricToRMat M := by rfl
theorem metricToSL2_apply {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) (M : Mat2 𝕜)
    (hdet : M.det = -(1 / 4 : 𝕜)) (i j : Fin 2) :
    metricToSL2 h2 M hdet i j = metricToRMat M i j := by rfl
private theorem lie_skew_gen {𝔤 : Type*} [AddCommGroup 𝔤] [Bracket 𝔤 𝔤] [IsLieRingBracket 𝔤]
    (a b : 𝔤) : ⁅a, b⁆ = -⁅b, a⁆ := eq_neg_of_add_eq_zero_right <| by
  simpa [IsLieRingBracket.add_lie, IsLieRingBracket.lie_self] using
    (IsLieRingBracket.lie_add (a + b) a b).symm.trans (IsLieRingBracket.lie_self (a + b))
private theorem lie_smul_left {𝕜 𝔤 : Type*} [CommRing 𝕜] [AddCommGroup 𝔤] [Module 𝕜 𝔤]
    [Bracket 𝔤 𝔤] [IsLieBracket 𝕜 𝔤] (c : 𝕜) (x y : 𝔤) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  rw [lie_skew_gen (c • x) y, IsLieBracket.lie_smul, ← smul_neg, ← lie_skew_gen]
/-- Toeplitz $SL(2, \mathbb{k})$ commutator identities for any Lie algebra over $\mathbb{k}$. -/
theorem toeplitz_sl2_commutator_identities {𝕜 𝔤 : Type*} [CommRing 𝕜] [AddCommGroup 𝔤]
    [Module 𝕜 𝔤] [Bracket 𝔤 𝔤] [IsLieBracket 𝕜 𝔤] (R : Matrix.SpecialLinearGroup (Fin 2) 𝕜)
    (hdiag : R 0 0 = R 1 1) (j₀ j₁ : 𝔤) :
    let J₀ := R 0 0 • j₀ + R 0 1 • j₁; let J₁ := R 1 0 • j₀ + R 1 1 • j₁
    ⁅J₀, J₁⁆ = ⁅j₀, j₁⁆ ∧ ⁅J₀, j₁⁆ = ⁅j₀, J₁⁆ := by
  have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    have h := R.det_coe; rwa [Matrix.det_fin_two] at h
  refine ⟨?_, ?_⟩
  · simp only [IsLieRingBracket.add_lie, IsLieRingBracket.lie_add, lie_smul_left,
      IsLieBracket.lie_smul, IsLieRingBracket.lie_self, smul_zero, zero_add, add_zero, smul_smul]
    rw [lie_skew_gen j₁ j₀, smul_neg, ← neg_smul, ← add_smul,
      show -(R 1 0 * R 0 1) + R 1 1 * R 0 0 = R 0 0 * R 1 1 - R 0 1 * R 1 0 by ring,
      hdet, one_smul]
  · simp only [IsLieRingBracket.add_lie, IsLieRingBracket.lie_add, lie_smul_left,
      IsLieBracket.lie_smul, IsLieRingBracket.lie_self, smul_zero, zero_add, add_zero, hdiag]
/-- Lemma 6.1 commutator identities from a symmetric tensor $M$ with $\det(M) = -1/4$. -/
theorem lemma_6_1_commutator_identities {𝕜 𝔤 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    [AddCommGroup 𝔤] [Module 𝕜 𝔤] [Bracket 𝔤 𝔤] [IsLieBracket 𝕜 𝔤] {M : Mat2 𝕜}
    (hsymm : M 0 1 = M 1 0) (hdet : M.det = -(1 / 4 : 𝕜)) (j₀ j₁ : 𝔤) :
    let R := metricToSL2 h2 M hdet
    let J₀ := R 0 0 • j₀ + R 0 1 • j₁; let J₁ := R 1 0 • j₀ + R 1 1 • j₁
    ⁅J₀, J₁⁆ = ⁅j₀, j₁⁆ ∧ ⁅J₀, j₁⁆ = ⁅j₀, J₁⁆ :=
  toeplitz_sl2_commutator_identities (metricToSL2 h2 M hdet) (by simp [hsymm]) j₀ j₁
/-- Explicit Toeplitz matrix $R$ of the $\nu_2$-dependent AF-SSSM. -/
def afSSSMMetricR {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) : Mat2 𝕜 :=
  (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) • !![1 + 4 * E' ^ 2 * (tpp * tmm), -4 * E' * tpp;
    -4 * E' * tmm, 1 + 4 * E' ^ 2 * (tpp * tmm)]
theorem afSSSMMetricR_def {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) : afSSSMMetricR E' tpp tmm =
    (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) • !![1 + 4 * E' ^ 2 * (tpp * tmm), -4 * E' * tpp;
      -4 * E' * tmm, 1 + 4 * E' ^ 2 * (tpp * tmm)] := by rfl
@[simp] theorem afSSSMMetricR_apply {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) (i j : Fin 2) :
    afSSSMMetricR E' tpp tmm i j = (1 - 4 * E' ^ 2 * (tpp * tmm))⁻¹ *
      ![![1 + 4 * E' ^ 2 * (tpp * tmm), -4 * E' * tpp],
        ![-4 * E' * tmm, 1 + 4 * E' ^ 2 * (tpp * tmm)]] i j := by
  simp [afSSSMMetricR_def, one_div, smul_eq_mul]
/-- Unimodularity $\det(R) = 1$ on the regular locus $1 - 4(E')^2 \nu_2 \neq 0$. -/
theorem afSSSMMetricR_det_eq_one {𝕜 : Type*} [Field 𝕜] {E' tpp tmm : 𝕜}
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) : (afSSSMMetricR E' tpp tmm).det = 1 := by
  rw [afSSSMMetricR_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1 + 4 * E' ^ 2 * (tpp * tmm)) * (1 + 4 * E' ^ 2 * (tpp * tmm)) -
    (-4 * E' * tpp) * (-4 * E' * tmm) = (1 - 4 * E' ^ 2 * (tpp * tmm)) ^ 2 by ring,
    div_pow, one_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
/-- Explicit $SL(2, \mathbb{k})$ Toeplitz element for the AF-SSSM on $1 - 4(E')^2\nu_2 \neq 0$. -/
def afSSSMMetricSL2 {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜)
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) 𝕜 :=
  ⟨afSSSMMetricR E' tpp tmm, afSSSMMetricR_det_eq_one hD⟩
@[simp] theorem coe_afSSSMMetricSL2 {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜)
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) :
    ((afSSSMMetricSL2 E' tpp tmm hD : Matrix.SpecialLinearGroup (Fin 2) 𝕜) : Mat2 𝕜) =
      afSSSMMetricR E' tpp tmm := by rfl
theorem afSSSMMetricSL2_apply {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜)
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) (i j : Fin 2) :
    afSSSMMetricSL2 E' tpp tmm hD i j = afSSSMMetricR E' tpp tmm i j := by rfl
private theorem afSSSM_solve_step {𝕜 𝔤 : Type*} [Field 𝕜] [AddCommGroup 𝔤] [Module 𝕜 𝔤]
    (a b : 𝕜) (hd : 1 - a * b ≠ 0) {u₀ u₁ x₀ x₁ : 𝔤}
    (h0 : u₀ + a • u₁ = -x₀) (h1 : u₁ + b • u₀ = -x₁) :
    afSSSMJ x₀ u₀ = ((1 - a * b)⁻¹ * (1 + a * b)) • x₀ + ((1 - a * b)⁻¹ * (-2 * a)) • x₁ := by
  have hdu : (1 - a * b) • u₀ = -x₀ + a • x₁ := by
    calc (1 - a * b) • u₀ = (u₀ + a • u₁) - a • (u₁ + b • u₀) := by module
      _ = -x₀ + a • x₁ := by rw [h0, h1, smul_neg, sub_neg_eq_add]
  have hJ : (1 - a * b) • afSSSMJ x₀ u₀ = (1 + a * b) • x₀ + (-2 * a) • x₁ := by
    rw [afSSSMJ_def, smul_neg, smul_add,
      show (1 - a * b) • (2 • u₀) = (2 : 𝕜) • ((1 - a * b) • u₀) by module, hdu]; module
  simpa [smul_smul, inv_mul_cancel₀ hd, smul_add] using congrArg ((1 - a * b)⁻¹ • ·) hJ
/-- Solving the AF-SSSM $v$-EOM expresses $\mathfrak{J}_\mu = R_\mu{}^\nu j_\nu$. -/
theorem afSSSM_J_eq_R_mul_j {𝕜 𝔤 : Type*} [Field 𝕜] [AddCommGroup 𝔤] [Module 𝕜 𝔤]
    {E' tpp tmm : 𝕜} (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) {j v : Fin 2 → 𝔤}
    (hv : afSSSMvEOM j v
      (fun μ ↦ if μ = 0 then (2 * E' * tpp) • v 1 else (2 * E' * tmm) • v 0)) :
    let R := afSSSMMetricR E' tpp tmm
    afSSSMJ (j 0) (v 0) = R 0 0 • j 0 + R 0 1 • j 1 ∧
      afSSSMJ (j 1) (v 1) = R 1 0 • j 0 + R 1 1 • j 1 := by
  rw [afSSSMvEOM_iff] at hv
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hv0 : v 0 + (2 * E' * tpp) • v 1 = -j 0 := eq_neg_of_add_eq_zero_left <| by
    have h0 := hv 0; simp only [↓reduceIte] at h0; rw [← h0]; module
  have hv1 : v 1 + (2 * E' * tmm) • v 0 = -j 1 := eq_neg_of_add_eq_zero_left <| by
    have h1 := hv 1; simp only [h10, ↓reduceIte] at h1; rw [← h1]; module
  have hab : (2 * E' * tpp) * (2 * E' * tmm) = 4 * E' ^ 2 * (tpp * tmm) := by ring
  have hba : (2 * E' * tmm) * (2 * E' * tpp) = 4 * E' ^ 2 * (tpp * tmm) := by ring
  refine ⟨?_, ?_⟩
  · simpa [afSSSMMetricR_apply, hab, show (-2 : 𝕜) * (2 * E' * tpp) = -4 * E' * tpp by ring] using
      afSSSM_solve_step (2 * E' * tpp) (2 * E' * tmm) (by rwa [hab]) hv0 hv1
  · have h := afSSSM_solve_step (2 * E' * tmm) (2 * E' * tpp) (by rwa [hba]) hv1 hv0
    rw [add_comm] at h; simpa [afSSSMMetricR_apply, hba,
      show (-2 : 𝕜) * (2 * E' * tmm) = -4 * E' * tmm by ring] using h
/-- Field-dependent inverse metric $(h^{-1})^{\mu\nu}$ for the AF-SSSM. -/
def afSSSMMetricHInv {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) : Mat2 𝕜 :=
  (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) • !![2 * E' * tmm, -(1 / 2) - 2 * E' ^ 2 * (tpp * tmm);
    -(1 / 2) - 2 * E' ^ 2 * (tpp * tmm), 2 * E' * tpp]
theorem afSSSMMetricHInv_def {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) :
    afSSSMMetricHInv E' tpp tmm = (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) •
      !![2 * E' * tmm, -(1 / 2) - 2 * E' ^ 2 * (tpp * tmm);
        -(1 / 2) - 2 * E' ^ 2 * (tpp * tmm), 2 * E' * tpp] := by rfl
@[simp] theorem afSSSMMetricHInv_apply {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) (i j : Fin 2) :
    afSSSMMetricHInv E' tpp tmm i j = (1 - 4 * E' ^ 2 * (tpp * tmm))⁻¹ *
      ![![2 * E' * tmm, -(2⁻¹ : 𝕜) - 2 * E' ^ 2 * (tpp * tmm)],
        ![-(2⁻¹ : 𝕜) - 2 * E' ^ 2 * (tpp * tmm), 2 * E' * tpp]] i j := by
  simp [afSSSMMetricHInv_def, one_div, smul_eq_mul]
/-- Field-dependent metric $h_{\mu\nu}$ for the AF-SSSM. -/
def afSSSMMetricH {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) : Mat2 𝕜 :=
  (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) • !![-8 * E' * tpp, -2 - 8 * E' ^ 2 * (tpp * tmm);
    -2 - 8 * E' ^ 2 * (tpp * tmm), -8 * E' * tmm]
theorem afSSSMMetricH_def {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) : afSSSMMetricH E' tpp tmm =
    (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) • !![-8 * E' * tpp, -2 - 8 * E' ^ 2 * (tpp * tmm);
      -2 - 8 * E' ^ 2 * (tpp * tmm), -8 * E' * tmm] := by rfl
@[simp] theorem afSSSMMetricH_apply {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) (i j : Fin 2) :
    afSSSMMetricH E' tpp tmm i j = (1 - 4 * E' ^ 2 * (tpp * tmm))⁻¹ *
      ![![-8 * E' * tpp, -2 - 8 * E' ^ 2 * (tpp * tmm)],
        ![-2 - 8 * E' ^ 2 * (tpp * tmm), -8 * E' * tmm]] i j := by
  simp [afSSSMMetricH_def, one_div, smul_eq_mul]
theorem afSSSMMetricHInv_symm {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) :
    (afSSSMMetricHInv E' tpp tmm)ᵀ = afSSSMMetricHInv E' tpp tmm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem afSSSMMetricH_symm {𝕜 : Type*} [Field 𝕜] (E' tpp tmm : 𝕜) :
    (afSSSMMetricH E' tpp tmm)ᵀ = afSSSMMetricH E' tpp tmm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem afSSSMMetricH_det {𝕜 : Type*} [Field 𝕜] {E' tpp tmm : 𝕜}
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) : (afSSSMMetricH E' tpp tmm).det = -4 := by
  rw [afSSSMMetricH_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (-8 * E' * tpp) * (-8 * E' * tmm) - (-2 - 8 * E' ^ 2 * (tpp * tmm)) *
    (-2 - 8 * E' ^ 2 * (tpp * tmm)) = (1 - 4 * E' ^ 2 * (tpp * tmm)) ^ 2 * (-4) by ring,
    div_pow, one_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hD), one_mul]
theorem afSSSMMetricHInv_det {𝕜 : Type*} [Field 𝕜] {E' tpp tmm : 𝕜}
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) :
    (afSSSMMetricHInv E' tpp tmm).det = -(1 / 4 : 𝕜) := by
  rw [afSSSMMetricHInv_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h2 : (2 : 𝕜) = 0
  · simp [h2, show (4 : 𝕜) = 0 by linear_combination 2 * h2]
  · rw [show (2 * E' * tmm) * (2 * E' * tpp) - (-(1 / 2 : 𝕜) - 2 * E' ^ 2 * (tpp * tmm)) *
      (-(1 / 2 : 𝕜) - 2 * E' ^ 2 * (tpp * tmm)) = (1 - 4 * E' ^ 2 * (tpp * tmm)) ^ 2 * -(1 / 4)
      by field_simp [h2, four_ne_zero h2]; ring, div_pow, one_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hD), one_mul]
theorem afSSSMMetricH_mul_inv {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) {E' tpp tmm : 𝕜}
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) :
    afSSSMMetricH E' tpp tmm * afSSSMMetricHInv E' tpp tmm = 1 := by
  rw [afSSSMMetricH_def, afSSSMMetricHInv_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_smul]
  have hmat : !![-8 * E' * tpp, -2 - 8 * E' ^ 2 * (tpp * tmm);
      -2 - 8 * E' ^ 2 * (tpp * tmm), -8 * E' * tmm] *
      !![2 * E' * tmm, -(1 / 2 : 𝕜) - 2 * E' ^ 2 * (tpp * tmm);
      -(1 / 2 : 𝕜) - 2 * E' ^ 2 * (tpp * tmm), 2 * E' * tpp] =
      (1 - 4 * E' ^ 2 * (tpp * tmm)) ^ 2 • (1 : Mat2 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring
  rw [hmat, smul_smul, one_div, ← mul_inv, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hD), one_smul]
theorem afSSSMMetricHInv_mul {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) {E' tpp tmm : 𝕜}
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) :
    afSSSMMetricHInv E' tpp tmm * afSSSMMetricH E' tpp tmm = 1 := by
  have ht := congrArg Matrix.transpose (afSSSMMetricH_mul_inv h2 hD)
  rwa [Matrix.transpose_mul, afSSSMMetricHInv_symm, afSSSMMetricH_symm, Matrix.transpose_one] at ht
theorem minkowskiLightconeMetric_mul_afSSSMMetricHInv {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    (E' tpp tmm : 𝕜) :
    minkowskiLightconeMetric * afSSSMMetricHInv E' tpp tmm = afSSSMMetricR E' tpp tmm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, afSSSMMetricHInv_apply, afSSSMMetricR_apply] <;>
    field_simp [h2] <;> ring
private theorem dirDeriv_const_smul_real {E 𝔤 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] (c : ℝ) (hc : c ≠ 0) (u : E) (f : E → 𝔤) (x : E) :
    dirDeriv u (fun y ↦ c • f y) x = c • dirDeriv u f x := by
  let e : 𝔤 ≃L[ℝ] 𝔤 :=
    { toFun := (c • ·), invFun := (c⁻¹ • ·),
      left_inv := fun w ↦ by simp [smul_smul, inv_mul_cancel₀ hc],
      right_inv := fun w ↦ by simp [smul_smul, mul_inv_cancel₀ hc],
      map_add' := smul_add c, map_smul' := fun r a ↦ smul_comm c r a,
      continuous_toFun := continuous_const_smul c,
      continuous_invFun := continuous_const_smul c⁻¹ }
  rw [dirDeriv_def, dirDeriv_def, show (fun y ↦ c • f y) = e ∘ f from rfl, e.comp_fderiv]; rfl
/-- Equivalence between covariant divergence of $(h^{-1})^{\mu\nu} j_\nu^{(2)}$ and
`afSSSMOnShellEOM`. -/
theorem fieldDepMetricEOM_iff_afSSSMOnShellEOM
    {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [NormedSpace ℂ 𝔤]
    [IsScalarTower ℝ ℂ 𝔤] [Bracket 𝔤 𝔤] [IsLieBracket ℂ 𝔤]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (basis : Fin 2 → E) (g0 g2 : Submodule ℂ 𝔤)
    (h : IsCompl g0 g2) (j v : Fin 2 → E → 𝔤) (E' tpp tmm : E → ℂ) (x : E)
    (hD : ∀ᶠ y in 𝓝 x, 1 - 4 * E' y ^ 2 * (tpp y * tmm y) ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, afSSSMvEOM (fun μ ↦ proj2 g0 g2 h (j μ y))
      (fun μ ↦ proj2 g0 g2 h (v μ y))
      (fun μ ↦ if μ = 0 then (2 * E' y * tpp y) • proj2 g0 g2 h (v 1 y)
        else (2 * E' y * tmm y) • proj2 g0 g2 h (v 0 y))) :
    ∑ μ : Fin 2, sssmCovDeriv basis g0 g2 h j μ
      (fun y ↦ ∑ ν : Fin 2, afSSSMMetricHInv (E' y) (tpp y) (tmm y) μ ν •
        proj2 g0 g2 h (j ν y)) x = 0 ↔ afSSSMOnShellEOM basis g0 g2 h j v x := by
  have hhalf : ∀ w : 𝔤, (-(1 / 2 : ℝ)) • w = (-(1 / 2 : ℂ)) • w := fun w ↦ by
    rw [← algebraMap_smul ℂ (-(1 / 2 : ℝ)) w]; congr 1; simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcov : ∀ μ : Fin 2, sssmCovDeriv basis g0 g2 h j μ
      (fun y ↦ ∑ ν : Fin 2, afSSSMMetricHInv (E' y) (tpp y) (tmm y) μ ν •
        proj2 g0 g2 h (j ν y)) x = (-(1 / 2 : ℝ)) •
      sssmCovDeriv basis g0 g2 h j μ (afSSSMJ2 g0 g2 h j v (if μ = 0 then 1 else 0)) x := by
    intro μ
    have hμ : (fun y ↦ ∑ ν : Fin 2, afSSSMMetricHInv (E' y) (tpp y) (tmm y) μ ν •
        proj2 g0 g2 h (j ν y)) =ᶠ[𝓝 x] fun y ↦ (-(1 / 2 : ℝ)) •
        afSSSMJ2 g0 g2 h j v (if μ = 0 then 1 else 0) y := by
      refine (hD.and hv).mono fun y ⟨hyD, hyv⟩ ↦ ?_
      obtain ⟨hR0, hR1⟩ := afSSSM_J_eq_R_mul_j hyD hyv
      dsimp only at hR0 hR1 ⊢
      rw [hhalf, Fin.sum_univ_two]
      rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl
      · simp only [↓reduceIte]
        rw [afSSSMJ2_eq, hR1]
        simp only [afSSSMMetricHInv_apply, afSSSMMetricR_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
        congr 1 <;> · congr 1; field_simp [hyD]; ring
      · simp only [h10, ↓reduceIte]
        rw [afSSSMJ2_eq, hR0]
        simp only [afSSSMMetricHInv_apply, afSSSMMetricR_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
        congr 1 <;> · congr 1; field_simp [hyD]; ring
    have hx := hμ.self_of_nhds; dsimp only at hx
    rw [sssmCovDeriv_def, sssmCovDeriv_def, dirDeriv_def, hμ.fderiv_eq, hx, ← dirDeriv_def,
      dirDeriv_const_smul_real (-(1 / 2 : ℝ)) (by norm_num), hhalf, hhalf,
      IsLieBracket.lie_smul (𝕜 := ℂ), ← hhalf, ← hhalf, ← smul_add]
  rw [Fin.sum_univ_two, hcov 0, hcov 1]
  simp only [↓reduceIte, h10, ← smul_add, smul_eq_zero, show (-(1 / 2 : ℝ)) ≠ 0 by norm_num,
    false_or, afSSSMOnShellEOM_iff]
/-- Algebraic characterization of the singular denominator locus $1 - 4 (E')^2 \nu_2 = 0$. -/
theorem afSSSMMetricR_denom_eq_zero_iff {E' ν₂ : ℝ} (hν : 0 < ν₂) :
    1 - 4 * E' ^ 2 * ν₂ = 0 ↔ E' = 1 / (2 * √ν₂) ∨ E' = -1 / (2 * √ν₂) := by
  have hsr : √ν₂ ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  rw [show 1 - 4 * E' ^ 2 * ν₂ = (1 - 2 * E' * √ν₂) * (1 + 2 * E' * √ν₂) by
    nlinarith [Real.sq_sqrt hν.le], mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro (h | h) <;> [left; right] <;> field_simp [hsr] <;> linarith
  · rintro (rfl | rfl) <;> [left; right] <;> field_simp [hsr]
/-- Singular locus of $R$: vanishes iff $E'(\nu_2) = \pm \frac{1}{2\sqrt{\nu_2}}$ (i.e. on
$\pm\sqrt{\nu_2}$), while finite-$\gamma$ $\sqrt{T\bar{T}}$ gives $\cosh^{-2}(\gamma/2) \neq 0$.
-/
theorem afSSSMMetricR_singular_iff_rootTT (E : ℝ → ℝ) {ν₂ : ℝ} (hν : 0 < ν₂) :
    (1 - 4 * (deriv E ν₂) ^ 2 * ν₂ = 0 ↔
        deriv E ν₂ = 1 / (2 * √ν₂) ∨ deriv E ν₂ = -1 / (2 * √ν₂)) ∧
      (1 - 4 * (deriv (fun x : ℝ ↦ √x) ν₂) ^ 2 * ν₂ = 0 ∧
        1 - 4 * (deriv (fun x : ℝ ↦ -√x) ν₂) ^ 2 * ν₂ = 0) ∧
      (∀ γ : ℝ, 1 - 4 * (deriv (fun x : ℝ ↦ Real.tanh (γ / 2) * √x) ν₂) ^ 2 * ν₂ =
          Real.cosh (γ / 2) ^ (-2 : ℤ) ∧ Real.cosh (γ / 2) ^ (-2 : ℤ) ≠ 0) := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √ν₂)) ν₂ := by
    simpa [one_div] using Real.hasDerivAt_sqrt hν.ne'
  have hneg : HasDerivAt (fun x : ℝ ↦ -√x) (-1 / (2 * √ν₂)) ν₂ := by
    convert hsqrt.neg using 1; ring
  refine ⟨afSSSMMetricR_denom_eq_zero_iff hν,
    ⟨(afSSSMMetricR_denom_eq_zero_iff hν).mpr (.inl hsqrt.deriv),
     (afSSSMMetricR_denom_eq_zero_iff hν).mpr (.inr hneg.deriv)⟩, fun γ ↦ ?_⟩
  have hch : Real.cosh (γ / 2) ≠ 0 := (Real.cosh_pos (γ / 2)).ne'
  have hsr : √ν₂ ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  refine ⟨?_, zpow_ne_zero (-2) hch⟩
  rw [(hsqrt.const_mul (Real.tanh (γ / 2))).deriv,
    show 4 * (Real.tanh (γ / 2) * (1 / (2 * √ν₂))) ^ 2 * ν₂ = Real.tanh (γ / 2) ^ 2 by
      field_simp [hsr]; rw [Real.sq_sqrt hν.le]; ring,
    Real.tanh_eq_sinh_div_cosh, _root_.zpow_neg, _root_.zpow_two]
  field_simp [hch]; linear_combination Real.cosh_sq_sub_sinh_sq (γ / 2)
end FieldDependentMetric

/-! ### 2. Lemma 6.2: counterexample and two sharp repairs -/
section Lemma62
private theorem trace_add_smul_sq {n : ℕ} (a b : Mat n) (c : ℂ) :
    ((a + c • b) ^ 2).trace = (a ^ 2).trace + 2 * c * (a * b).trace + c ^ 2 * (b ^ 2).trace := by
  simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_mul_comm b a, smul_eq_mul]; ring
/-- Exact algebraic trace factorization for $\mathrm{tr}(j_\pm^2)$ under the $v$-EOM. -/
theorem trace_sq_j_eq_factor {n : ℕ} (E' : ℂ) {v₀ v₁ j₀ j₁ : Mat n}
    (hv : afSSSMvEOM (fun μ ↦ if μ = 0 then j₀ else j₁) (fun μ ↦ if μ = 0 then v₀ else v₁)
      (fun μ ↦ if μ = 0 then cpnDeltaNu2 E' v₀ v₁ else cpnDeltaNu2 E' v₁ v₀)) :
    (j₀ ^ 2).trace = (v₀ ^ 2).trace *
        (1 + 4 * E' * (v₀ * v₁).trace + 4 * E' ^ 2 * cpnNu2 v₀ v₁) ∧
      (j₁ ^ 2).trace = (v₁ ^ 2).trace *
        (1 + 4 * E' * (v₀ * v₁).trace + 4 * E' ^ 2 * cpnNu2 v₀ v₁) := by
  rw [afSSSMvEOM_iff] at hv; have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hj0 : j₀ = -(v₀ + (2 * E' * (v₀ ^ 2).trace) • v₁) :=
    eq_neg_of_add_eq_zero_left
      (by simpa [cpnDeltaNu2_def, add_comm j₀ v₀, ← add_assoc] using hv 0)
  have hj1 : j₁ = -(v₁ + (2 * E' * (v₁ ^ 2).trace) • v₀) :=
    eq_neg_of_add_eq_zero_left
      (by simpa [h10, cpnDeltaNu2_def, add_comm j₁ v₁, ← add_assoc] using hv 1)
  rw [hj0, hj1, neg_sq, neg_sq, trace_add_smul_sq, trace_add_smul_sq, Matrix.trace_mul_comm v₁ v₀,
    cpnNu2_def]; constructor <;> ring
private theorem cpnCosetG2_fin2 (a b : ℂ) : !![0, a; b, 0] ∈ cpnCosetG2 1 := by
  rw [mem_cpnCosetG2_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
private theorem trace_sq_offdiag (a b : ℂ) : (!![0, a; b, 0] ^ 2).trace = 2 * a * b := by
  simp [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply, Fin.sum_univ_two]; ring
private theorem proj0_eq_zero_of_mem_g2 {n : ℕ} (hcompl : IsCompl (cpnCosetG0 n) (cpnCosetG2 n))
    {A : Mat n} (hA : A ∈ cpnCosetG2 n) : proj0 (cpnCosetG0 n) (cpnCosetG2 n) hcompl A = 0 :=
  (eq_zero_of_add_mem_g0_g2 hcompl (proj0_mem _ _ hcompl A)
    ((cpnCosetG2 n).sub_mem (proj2_mem _ _ hcompl A) hA)
    (by rw [← add_sub_assoc, proj0_add_proj2, sub_self])).1
private theorem proj2_eq_self_of_mem_g2 {n : ℕ} (hcompl : IsCompl (cpnCosetG0 n) (cpnCosetG2 n))
    {A : Mat n} (hA : A ∈ cpnCosetG2 n) : proj2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl A = A := by
  have hs := proj0_add_proj2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl A
  rwa [proj0_eq_zero_of_mem_g2 hcompl hA, zero_add] at hs
private theorem skewAdjoint_sub_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A + (-Aᴴ) ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) ∧
      Complex.I • (A - (-Aᴴ)) ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨?_, ?_⟩ <;> change star _ = -_ <;>
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul] <;> module
/-- Counterexample for Lemma 6.2: concrete Euclidean $N = 2$ configuration with vanishing stress
tensor $\mathrm{tr}(j_\pm^2) = 0$, regular denominator $1 - 4(E')^2\nu_2 = 3/4 \neq 0$,
constant-field AF-SSSM EOM satisfied, yet $\nu_2 = 16 \neq 0$ and $h \neq \eta$. -/
theorem erratum_lemma_6_2_euclidean_counterexample :
    let v₀ : Mat2 ℂ := !![0, 2; 1, 0]; let v₁ : Mat2 ℂ := -v₀ᴴ
    let E : ℝ → ℝ := fun ν₂ ↦ (1 / 16 : ℝ) * ν₂; let E' : ℂ := ((deriv E 16 : ℝ) : ℂ)
    let j₀ : Mat2 ℂ := !![0, -(3 / 2); 0, 0]; let j₁ : Mat2 ℂ := -j₀ᴴ
    let hcompl : IsCompl (cpnCosetG0 1) (cpnCosetG2 1) := (isSymmZ2Grading_cpnCoset 1).isCompl
    v₀ ∈ cpnCosetG2 1 ∧ v₁ ∈ cpnCosetG2 1 ∧ j₀ ∈ cpnCosetG2 1 ∧ j₁ ∈ cpnCosetG2 1 ∧
      v₀ + v₁ ∈ skewAdjoint (Mat2 ℂ) ∧ Complex.I • (v₀ - v₁) ∈ skewAdjoint (Mat2 ℂ) ∧
      j₀ + j₁ ∈ skewAdjoint (Mat2 ℂ) ∧ Complex.I • (j₀ - j₁) ∈ skewAdjoint (Mat2 ℂ) ∧
      deriv E 16 = 1 / 16 ∧
      afSSSMvEOM (fun μ ↦ if μ = 0 then j₀ else j₁) (fun μ ↦ if μ = 0 then v₀ else v₁)
        (fun μ ↦ if μ = 0 then cpnDeltaNu2 E' v₀ v₁ else cpnDeltaNu2 E' v₁ v₀) ∧
      (∀ (basis : Fin 2 → Spacetime2D) (x : Spacetime2D),
        afSSSMOnShellEOM basis (cpnCosetG0 1) (cpnCosetG2 1) hcompl
          (fun μ _ ↦ if μ = 0 then j₀ else j₁) (fun μ _ ↦ if μ = 0 then v₀ else v₁) x ∧
        afSSSMgEOM basis (cpnCosetG0 1) (cpnCosetG2 1) hcompl
          (fun μ _ ↦ if μ = 0 then j₀ else j₁) (fun μ _ ↦ if μ = 0 then v₀ else v₁) x) ∧
      (j₀ ^ 2).trace = 0 ∧ (j₁ ^ 2).trace = 0 ∧
      1 - 4 * E' ^ 2 * cpnNu2 v₀ v₁ = (3 / 4 : ℂ) ∧ 1 - 4 * E' ^ 2 * cpnNu2 v₀ v₁ ≠ 0 ∧
      (v₀ ^ 2).trace = 4 ∧ (v₀ ^ 2).trace ≠ 0 ∧ (v₁ ^ 2).trace = 4 ∧ (v₁ ^ 2).trace ≠ 0 ∧
      cpnNu2 v₀ v₁ = 16 ∧ cpnNu2 v₀ v₁ ≠ 0 ∧
      afSSSMMetricH E' (v₀ ^ 2).trace (v₁ ^ 2).trace ≠ minkowskiLightconeMetric := by
  dsimp only
  set v₀ : Mat2 ℂ := !![0, 2; 1, 0]; set v₁ : Mat2 ℂ := -v₀ᴴ
  set E : ℝ → ℝ := fun ν₂ ↦ (1 / 16 : ℝ) * ν₂
  set j₀ : Mat2 ℂ := !![0, -(3 / 2); 0, 0]; set j₁ : Mat2 ℂ := -j₀ᴴ
  let hcompl := (isSymmZ2Grading_cpnCoset 1).isCompl
  have hdE : deriv E 16 = 1 / 16 := by simp [E]
  have hE' : ((deriv E 16 : ℝ) : ℂ) = (1 / 16 : ℂ) := by rw [hdE]; norm_num
  have hv1_eq : v₁ = !![(0 : ℂ), -1; -2, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [v₁, v₀, Matrix.conjTranspose_apply]
  have hj1_eq : j₁ = !![(0 : ℂ), 0; 3 / 2, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [j₁, j₀, Matrix.conjTranspose_apply]
  have hv0_mem : v₀ ∈ cpnCosetG2 1 := cpnCosetG2_fin2 2 1
  have hv1_mem : v₁ ∈ cpnCosetG2 1 := hv1_eq ▸ cpnCosetG2_fin2 (-1) (-2)
  have hj0_mem : j₀ ∈ cpnCosetG2 1 := cpnCosetG2_fin2 (-(3 / 2)) 0
  have hj1_mem : j₁ ∈ cpnCosetG2 1 := hj1_eq ▸ cpnCosetG2_fin2 0 (3 / 2)
  have htr_v0 : (v₀ ^ 2).trace = 4 := by rw [trace_sq_offdiag]; norm_num
  have htr_v1 : (v₁ ^ 2).trace = 4 := by rw [hv1_eq, trace_sq_offdiag]; norm_num
  have hnu2 : cpnNu2 v₀ v₁ = 16 := by rw [cpnNu2_def, htr_v0, htr_v1]; norm_num
  have htr_j0 : (j₀ ^ 2).trace = 0 := by rw [trace_sq_offdiag]; norm_num
  have htr_j1 : (j₁ ^ 2).trace = 0 := by rw [hj1_eq, trace_sq_offdiag]; norm_num
  have hveom : afSSSMvEOM (fun μ ↦ if μ = 0 then j₀ else j₁) (fun μ ↦ if μ = 0 then v₀ else v₁)
      (fun μ ↦ if μ = 0 then cpnDeltaNu2 ((deriv E 16 : ℝ) : ℂ) v₀ v₁
        else cpnDeltaNu2 ((deriv E 16 : ℝ) : ℂ) v₁ v₀) := by
    rw [afSSSMvEOM_iff]; intro μ; fin_cases μ
    · simp only [cpnDeltaNu2_def, hE', htr_v0]
      ext a b; fin_cases a <;> fin_cases b <;> simp [v₀, hv1_eq, j₀] <;> norm_num
    · simp only [cpnDeltaNu2_def, hE', htr_v1]
      ext a b; fin_cases a <;> fin_cases b <;> simp [v₀, hv1_eq, hj1_eq] <;> norm_num
  have hconst_eom : ∀ (basis : Fin 2 → Spacetime2D) (x : Spacetime2D),
      afSSSMOnShellEOM basis (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (fun μ _ ↦ if μ = 0 then j₀ else j₁) (fun μ _ ↦ if μ = 0 then v₀ else v₁) x ∧
      afSSSMgEOM basis (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (fun μ _ ↦ if μ = 0 then j₀ else j₁) (fun μ _ ↦ if μ = 0 then v₀ else v₁) x := by
    intro basis x
    have hp0 (μ : Fin 2) : proj0 (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (if μ = 0 then j₀ else j₁) = 0 :=
      proj0_eq_zero_of_mem_g2 hcompl (by fin_cases μ <;> assumption)
    have hp2_j (μ : Fin 2) : proj2 (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (if μ = 0 then j₀ else j₁) = if μ = 0 then j₀ else j₁ :=
      proj2_eq_self_of_mem_g2 hcompl (by fin_cases μ <;> assumption)
    have hp2_v (μ : Fin 2) : proj2 (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (if μ = 0 then v₀ else v₁) = if μ = 0 then v₀ else v₁ :=
      proj2_eq_self_of_mem_g2 hcompl (by fin_cases μ <;> assumption)
    have hconst_J : ∀ μ : Fin 2, afSSSMJ2 (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (fun μ (_ : Spacetime2D) ↦ if μ = 0 then j₀ else j₁)
        (fun μ (_ : Spacetime2D) ↦ if μ = 0 then v₀ else v₁) μ =
        fun _ : Spacetime2D ↦ -(if μ = 0 then j₀ else j₁) - (2 : ℂ) • (if μ = 0 then v₀ else v₁) :=
      fun μ ↦ funext fun _ ↦ by
        simp only [afSSSMJ_def, hp2_j, hp2_v, sub_eq_add_neg, neg_add_rev]
        module
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hp0_0 : proj0 (cpnCosetG0 1) (cpnCosetG2 1) hcompl j₀ = 0 := by
      have h0 := hp0 0; simpa using h0
    have hp0_1 : proj0 (cpnCosetG0 1) (cpnCosetG2 1) hcompl j₁ = 0 := by
      have h1 := hp0 1; simpa [h10] using h1
    have honshell : afSSSMOnShellEOM basis (cpnCosetG0 1) (cpnCosetG2 1) hcompl
        (fun μ _ ↦ if μ = 0 then j₀ else j₁) (fun μ _ ↦ if μ = 0 then v₀ else v₁) x := by
      rw [afSSSMOnShellEOM_iff]
      simp only [sssmCovDeriv_def, hconst_J, dirDeriv_def, ↓reduceIte, h10, hp0_0, hp0_1,
        Ring.lie_def]
      rw [show (fun _ : Spacetime2D ↦ -j₁ - (2 : ℂ) • v₁) =
          Function.const Spacetime2D (-j₁ - (2 : ℂ) • v₁) from rfl, fderiv_const,
        show (fun _ : Spacetime2D ↦ -j₀ - (2 : ℂ) • v₀) =
          Function.const Spacetime2D (-j₀ - (2 : ℂ) • v₀) from rfl, fderiv_const]
      simp
    refine ⟨honshell, (afSSSMgEOM_iff_onShellEOM basis (cpnCosetG0 1) (cpnCosetG2 1) hcompl _ _
      (fun μ ↦ if μ = 0 then cpnDeltaNu2 ((deriv E 16 : ℝ) : ℂ) v₀ v₁
        else cpnDeltaNu2 ((deriv E 16 : ℝ) : ℂ) v₁ v₀) x
      (by simpa [hp2_j, hp2_v] using hveom) ?_ ?_).mpr honshell⟩
    · simp only [↓reduceIte, cpnDeltaNu2_def, Ring.lie_def,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h)),
        proj2_eq_self_of_mem_g2 hcompl hv1_mem, Matrix.smul_mul, Matrix.mul_smul, sub_self]
    · simp only [↓reduceIte, cpnDeltaNu2_def, Ring.lie_def,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h)),
        proj2_eq_self_of_mem_g2 hcompl hv0_mem, Matrix.smul_mul, Matrix.mul_smul, sub_self]
  have hD_val : 1 - 4 * ((deriv E 16 : ℝ) : ℂ) ^ 2 * cpnNu2 v₀ v₁ = (3 / 4 : ℂ) := by
    rw [hE', hnu2]; norm_num
  have hneq : afSSSMMetricH ((deriv E 16 : ℝ) : ℂ) (v₀ ^ 2).trace (v₁ ^ 2).trace ≠
      minkowskiLightconeMetric := fun heq ↦ by
    have h00 := congrArg (fun M : Mat2 ℂ ↦ M 0 0) heq
    simp [afSSSMMetricH_apply, hE', htr_v0, htr_v1] at h00; norm_num at h00
  exact ⟨hv0_mem, hv1_mem, hj0_mem, hj1_mem, (skewAdjoint_sub_conjTranspose v₀).1,
    (skewAdjoint_sub_conjTranspose v₀).2, (skewAdjoint_sub_conjTranspose j₀).1,
    (skewAdjoint_sub_conjTranspose j₀).2, hdE, hveom, hconst_eom, htr_j0, htr_j1, hD_val,
    by rw [hD_val]; norm_num, htr_v0, by rw [htr_v0]; norm_num, htr_v1, by rw [htr_v1]; norm_num,
    hnu2, by rw [hnu2]; norm_num, hneq⟩
/-- Sharp Repair 1 for Lemma 6.2: on the non-degenerate branch where the quadratic factor does
not vanish, $\mathrm{tr}(j_\pm^2) = 0$ forces $\mathrm{tr}(v_\pm^2) = 0$, $\nu_2 = 0$, and
$h = \eta$. -/
theorem lemma_6_2_repair_nondegenerate_branch {n : ℕ} (E' : ℂ) {v₀ v₁ j₀ j₁ : Mat n}
    (hj0 : (j₀ ^ 2).trace = 0) (hj1 : (j₁ ^ 2).trace = 0)
    (hv : afSSSMvEOM (fun μ ↦ if μ = 0 then j₀ else j₁) (fun μ ↦ if μ = 0 then v₀ else v₁)
      (fun μ ↦ if μ = 0 then cpnDeltaNu2 E' v₀ v₁ else cpnDeltaNu2 E' v₁ v₀))
    (hbranch : 1 + 4 * E' * (v₀ * v₁).trace + 4 * E' ^ 2 * cpnNu2 v₀ v₁ ≠ 0) :
    (v₀ ^ 2).trace = 0 ∧ (v₁ ^ 2).trace = 0 ∧ cpnNu2 v₀ v₁ = 0 ∧
      afSSSMMetricH E' (v₀ ^ 2).trace (v₁ ^ 2).trace = minkowskiLightconeMetric := by
  have ⟨hf0, hf1⟩ := trace_sq_j_eq_factor E' hv
  have hv0 : (v₀ ^ 2).trace = 0 := (mul_eq_zero.mp (hj0 ▸ hf0).symm).resolve_right hbranch
  have hv1 : (v₁ ^ 2).trace = 0 := (mul_eq_zero.mp (hj1 ▸ hf1).symm).resolve_right hbranch
  refine ⟨hv0, hv1, by rw [cpnNu2_def, hv0, zero_mul], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [afSSSMMetricH_apply, hv0, hv1]
private theorem trace_sq_skewAdjoint_re {n : ℕ} {M : Mat n} (hM : Mᴴ = -M) :
    -(M ^ 2).trace.re = ∑ i, ∑ j, ((M i j).re ^ 2 + (M i j).im ^ 2) ∧
      (M ^ 2).trace.im = 0 := by
  have hsq : M ^ 2 = -(M * Mᴴ) := by
    rw [sq]; nth_rw 2 [show M = -Mᴴ by rw [hM, neg_neg]]; rw [Matrix.mul_neg]
  have htr : (M * Mᴴ).trace = ((∑ i, ∑ j, ((M i j).re ^ 2 + (M i j).im ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring
  rw [hsq, Matrix.trace_neg, htr, ← Complex.ofReal_neg, Complex.ofReal_re, neg_neg,
    Complex.ofReal_im]; exact ⟨rfl, rfl⟩
/-- Quadratic Cauchy–Schwarz inequality for skew-adjoint complex matrices. -/
theorem abs_trace_mul_sq_le_of_skewAdjoint {n : ℕ} {v₀ v₁ : Mat n}
    (hv0 : v₀ᴴ = -v₀) (hv1 : v₁ᴴ = -v₁) :
    |(v₀ * v₁).trace.re| ^ 2 ≤ (-(v₀ ^ 2).trace.re) * (-(v₁ ^ 2).trace.re) ∧
      (v₀ * v₁).trace.im = 0 := by
  have h1 := trace_sq_skewAdjoint_re hv1
  have him : (v₀ * v₁).trace.im = 0 := by
    have hconj : starRingEnd ℂ (v₀ * v₁).trace = (v₀ * v₁).trace := by
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hv0, hv1,
        neg_mul_neg, Matrix.trace_mul_comm]
    linarith [Complex.conj_im (v₀ * v₁).trace ▸ congrArg Complex.im hconj]
  refine ⟨?_, him⟩; rw [sq_abs]
  set a : ℝ := -(v₀ ^ 2).trace.re; set b : ℝ := -(v₁ ^ 2).trace.re
  set c : ℝ := (v₀ * v₁).trace.re
  have hnonneg : ∀ t : ℝ, 0 ≤ a - 2 * c * t + b * t ^ 2 := fun t ↦ by
    have hMt : (v₀ + (t : ℂ) • v₁)ᴴ = -(v₀ + (t : ℂ) • v₁) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hv0, hv1, Complex.star_def,
        Complex.conj_ofReal, smul_neg]; abel
    have hpos : 0 ≤ -((v₀ + (t : ℂ) • v₁) ^ 2).trace.re :=
      (trace_sq_skewAdjoint_re hMt).1 ▸
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hre := congrArg Complex.re (trace_add_smul_sq v₀ v₁ (t : ℂ))
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring,
      show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
    linarith
  have hb : 0 ≤ b := h1.1 ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hb0 : b = 0
  · have hc0 : c = 0 := by
      by_contra hcne; have hbad := hnonneg ((a + 1) / (2 * c))
      rw [hb0, zero_mul, add_zero,
        show 2 * c * ((a + 1) / (2 * c)) = a + 1 by field_simp [hcne]] at hbad; linarith
    rw [hb0, hc0]; simp
  · have hcalc : b * (a - 2 * c * (c / b) + b * (c / b) ^ 2) = a * b - c ^ 2 := by
      field_simp [hb0]; ring
    nlinarith [hnonneg (c / b)]
/-- Sharp Repair 2 for Lemma 6.2: in Lorentzian skew-adjoint reality ($v_\pm^\dagger = -v_\pm$,
real $E'$), $1 - 4 (E')^2 \nu_2 \neq 0$ automatically rules out the spurious branch and forces
$\mathrm{tr}(v_\pm^2) = 0$, $\nu_2 = 0$, and $h = \eta$. -/
theorem lemma_6_2_repair_lorentzian_skewAdjoint {n : ℕ} (E' : ℝ) {v₀ v₁ j₀ j₁ : Mat n}
    (hv0_skew : v₀ᴴ = -v₀) (hv1_skew : v₁ᴴ = -v₁) (hj0 : (j₀ ^ 2).trace = 0)
    (hj1 : (j₁ ^ 2).trace = 0)
    (hv : afSSSMvEOM (fun μ ↦ if μ = 0 then j₀ else j₁) (fun μ ↦ if μ = 0 then v₀ else v₁)
      (fun μ ↦ if μ = 0 then cpnDeltaNu2 (E' : ℂ) v₀ v₁ else cpnDeltaNu2 (E' : ℂ) v₁ v₀))
    (hD : 1 - 4 * (E' : ℂ) ^ 2 * cpnNu2 v₀ v₁ ≠ 0) :
    (v₀ ^ 2).trace = 0 ∧ (v₁ ^ 2).trace = 0 ∧ cpnNu2 v₀ v₁ = 0 ∧
      afSSSMMetricH (E' : ℂ) (v₀ ^ 2).trace (v₁ ^ 2).trace = minkowskiLightconeMetric := by
  have h0 := trace_sq_skewAdjoint_re hv0_skew; have h1 := trace_sq_skewAdjoint_re hv1_skew
  have hcs := abs_trace_mul_sq_le_of_skewAdjoint hv0_skew hv1_skew
  set a : ℝ := -(v₀ ^ 2).trace.re; set b : ℝ := -(v₁ ^ 2).trace.re
  set c : ℝ := (v₀ * v₁).trace.re
  have hv0_re : (v₀ ^ 2).trace = ((-a : ℝ) : ℂ) := Complex.ext (by simp [a]) h0.2
  have hv1_re : (v₁ ^ 2).trace = ((-b : ℝ) : ℂ) := Complex.ext (by simp [b]) h1.2
  have h01_re : (v₀ * v₁).trace = (c : ℂ) := Complex.ext rfl hcs.2
  have hnu_re : cpnNu2 v₀ v₁ = ((a * b : ℝ) : ℂ) := by
    rw [cpnNu2_def, hv0_re, hv1_re]; push_cast; ring
  have hD_real : 1 - 4 * E' ^ 2 * (a * b) ≠ 0 := fun hz ↦ hD (by rw [hnu_re]; exact_mod_cast hz)
  have hbranch : 1 + 4 * (E' : ℂ) * (v₀ * v₁).trace + 4 * (E' : ℂ) ^ 2 * cpnNu2 v₀ v₁ ≠ 0 := by
    intro hf; rw [h01_re, hnu_re] at hf
    have hfr : 1 + 4 * E' * c + 4 * E' ^ 2 * (a * b) = 0 := by exact_mod_cast hf
    have hcs' : c ^ 2 ≤ a * b := by simpa [sq_abs] using hcs.1
    have hDsq : (1 - 4 * E' ^ 2 * (a * b)) ^ 2 = (-(4 * E' * c)) ^ 2 - 16 * E' ^ 2 * (a * b) := by
      rw [show -(4 * E' * c) = 1 + 4 * E' ^ 2 * (a * b) by linarith]; ring
    exact hD_real (sq_eq_zero_iff.mp (le_antisymm (by rw [hDsq]; nlinarith [sq_nonneg E'])
      (sq_nonneg _)))
  exact lemma_6_2_repair_nondegenerate_branch (E' : ℂ) hj0 hj1 hv hbranch
end Lemma62

/-! ### 3. Moving frame $\widetilde{\Lambda}$ and Eq. (2561) counterexample -/
section MovingFrame
/-- Fixed-body tangent vectors $t_\pm^{\text{AF-SSSM}} = \partial_z L_\pm^{\text{AF-SSSM}}$. -/
def fixedBodyTangentAfSSSM {n : ℕ} (j2p j2m J2p J2m : Mat n) (z : ℂ) : Fin 2 → Mat n :=
  fun μ ↦ if μ = 0 then (-(2 / (z ^ 2 - 1) ^ 2)) • ((1 + z ^ 2) • J2p - (2 * z) • j2p) else
    (2 / (z ^ 2 - 1) ^ 2) • ((1 + z ^ 2) • J2m + (2 * z) • j2m)
theorem fixedBodyTangent_afSSSM_def {n : ℕ} (j2p j2m J2p J2m : Mat n) (z : ℂ) :
    fixedBodyTangentAfSSSM j2p j2m J2p J2m z = fun μ ↦ if μ = 0 then
      (-(2 / (z ^ 2 - 1) ^ 2)) • ((1 + z ^ 2) • J2p - (2 * z) • j2p)
    else (2 / (z ^ 2 - 1) ^ 2) • ((1 + z ^ 2) • J2m + (2 * z) • j2m) := by rfl
@[simp] theorem fixedBodyTangent_afSSSM_apply {n : ℕ} (j2p j2m J2p J2m : Mat n) (z : ℂ)
    (μ : Fin 2) : fixedBodyTangentAfSSSM j2p j2m J2p J2m z μ = if μ = 0 then
      (-(2 / (z ^ 2 - 1) ^ 2)) • ((1 + z ^ 2) • J2p - (2 * z) • j2p)
    else (2 / (z ^ 2 - 1) ^ 2) • ((1 + z ^ 2) • J2m + (2 * z) • j2m) := by rfl
/-- Undeformed SSSM fixed-body tangent vectors $t_\pm^{\text{SSSM}}$. -/
def fixedBodyTangentSssm {n : ℕ} (j2p j2m : Mat n) (z : ℂ) : Fin 2 → Mat n :=
  fun μ ↦ if μ = 0 then (-(2 / (z + 1) ^ 2)) • j2p else (2 / (z - 1) ^ 2) • j2m
theorem fixedBodyTangent_sssm_def {n : ℕ} (j2p j2m : Mat n) (z : ℂ) :
    fixedBodyTangentSssm j2p j2m z =
      fun μ ↦ if μ = 0 then (-(2 / (z + 1) ^ 2)) • j2p else (2 / (z - 1) ^ 2) • j2m := by rfl
@[simp] theorem fixedBodyTangent_sssm_apply {n : ℕ} (j2p j2m : Mat n) (z : ℂ) (μ : Fin 2) :
    fixedBodyTangentSssm j2p j2m z μ =
      if μ = 0 then (-(2 / (z + 1) ^ 2)) • j2p else (2 / (z - 1) ^ 2) • j2m := by rfl
/-- Spectral derivative $\partial_z L_\pm^{\text{AF-SSSM}}(z) = t_\pm^{\text{AF-SSSM}}$. -/
theorem matDerivZ_afSSSMLax {n : ℕ} {E : Type*}
    (hcompl : IsCompl (cpnCosetG0 n) (cpnCosetG2 n)) (j v : Fin 2 → E → Mat n) {z : ℂ}
    (hz1 : z ^ 2 - 1 ≠ 0) (μ : Fin 2) (x : E) :
    matDerivZ (fun w ↦ afSSSMLax (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v w μ x) z =
      fixedBodyTangentAfSSSM (cpnProj2 hcompl (j 0 x)) (cpnProj2 hcompl (j 1 x))
        (afSSSMJ2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v 0 x)
        (afSSSMJ2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v 1 x) z μ := by
  have hd_den : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).sub_const (1 : ℂ)
  have hdA : HasDerivAt (fun w : ℂ ↦ (w ^ 2 + 1) / (w ^ 2 - 1)) (-(4 * z) / (z ^ 2 - 1) ^ 2) z :=
    by convert ((hasDerivAt_pow 2 z).add_const (1 : ℂ)).div hd_den hz1 using 1; ring
  have hdB : HasDerivAt (fun w : ℂ ↦ (2 * w) / (w ^ 2 - 1))
      (-(2 * (1 + z ^ 2)) / (z ^ 2 - 1) ^ 2) z := by
    have h2id : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    convert h2id.div hd_den hz1 using 1; ring
  ext a b; rw [matDerivZ_apply]
  set p0μ := proj0 (cpnCosetG0 n) (cpnCosetG2 n) hcompl (j μ x) a b
  set p2μ := proj2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl (j μ x) a b
  set J2μ := afSSSMJ2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v μ x a b
  set s : ℂ := if μ = 0 then 1 else -1
  have hfn : (fun w ↦ afSSSMLax (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v w μ x a b) =
      fun w ↦ -p0μ - ((w ^ 2 + 1) / (w ^ 2 - 1)) * p2μ + s * ((2 * w) / (w ^ 2 - 1)) * J2μ :=
    funext fun w ↦ by simp only [afSSSMLax_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, p0μ, p2μ, J2μ, s]; ring
  have hd_entry : HasDerivAt
      (fun w ↦ afSSSMLax (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v w μ x a b)
      ((4 * z / (z ^ 2 - 1) ^ 2) * p2μ + s * (-(2 * (1 + z ^ 2)) / (z ^ 2 - 1) ^ 2) * J2μ) z := by
    rw [hfn]; convert ((hasDerivAt_const z (-p0μ)).sub (hdA.mul_const p2μ)).add
      ((hdB.const_mul s).mul_const J2μ) using 1; ring
  rw [hd_entry.deriv]; fin_cases μ <;> simp [s, p2μ, J2μ] <;> ring
/-- At $v_\pm^{(2)} = -j_\pm^{(2)}$, the AF-SSSM fixed-body tangent reduces to
`fixedBodyTangentSssm`. -/
theorem matDerivZ_afSSSMLax_undeformed {n : ℕ} {E : Type*}
    (hcompl : IsCompl (cpnCosetG0 n) (cpnCosetG2 n))
    (j v : Fin 2 → E → Mat n) {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) (x : E)
    (hv0 : cpnProj2 hcompl (v 0 x) = -cpnProj2 hcompl (j 0 x))
    (hv1 : cpnProj2 hcompl (v 1 x) = -cpnProj2 hcompl (j 1 x)) (μ : Fin 2) :
    matDerivZ (fun w ↦ afSSSMLax (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v w μ x) z =
      fixedBodyTangentSssm (cpnProj2 hcompl (j 0 x)) (cpnProj2 hcompl (j 1 x)) z μ := by
  have hzp : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination (z - 1) * h)
  have hzm : z - 1 ≠ 0 := fun h ↦ hz1 (by linear_combination (z + 1) * h)
  have hJ (α : Fin 2) (hα : cpnProj2 hcompl (v α x) = -cpnProj2 hcompl (j α x)) :
      afSSSMJ2 (cpnCosetG0 n) (cpnCosetG2 n) hcompl j v α x = cpnProj2 hcompl (j α x) := by
    change afSSSMJ _ _ = _
    rw [afSSSMJ_def]
    change -(cpnProj2 hcompl (j α x) + 2 • cpnProj2 hcompl (v α x)) = _
    rw [hα, two_smul]; abel
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [matDerivZ_afSSSMLax hcompl j v hz1 μ x, hJ 0 hv0, hJ 1 hv1]
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl
  · simp only [fixedBodyTangent_afSSSM_apply, fixedBodyTangent_sssm_apply, ↓reduceIte]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]; field_simp [hzp, hzm]; ring
  · simp only [fixedBodyTangent_afSSSM_apply, h10, ↓reduceIte, fixedBodyTangent_sssm_apply]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]; field_simp [hzp, hzm]; ring
/-- Moving-frame matrix $\widetilde{\Lambda}(E', \mathrm{tr}(v_+^2), \mathrm{tr}(v_-^2), z)$. -/
def movingFrameLambda (E' tpp tmm z : ℂ) : Mat2 ℂ := (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) •
  !![1 + 4 * E' ^ 2 * (tpp * tmm) * ((1 + z) ^ 2 / (1 - z) ^ 2),
     4 * E' * tpp * ((1 + z ^ 2) / (1 + z) ^ 2); 4 * E' * tmm * ((1 + z ^ 2) / (1 - z) ^ 2),
     1 + 4 * E' ^ 2 * (tpp * tmm) * ((1 - z) ^ 2 / (1 + z) ^ 2)]
theorem movingFrameLambda_def (E' tpp tmm z : ℂ) : movingFrameLambda E' tpp tmm z =
    (1 / (1 - 4 * E' ^ 2 * (tpp * tmm))) •
      !![1 + 4 * E' ^ 2 * (tpp * tmm) * ((1 + z) ^ 2 / (1 - z) ^ 2),
         4 * E' * tpp * ((1 + z ^ 2) / (1 + z) ^ 2); 4 * E' * tmm * ((1 + z ^ 2) / (1 - z) ^ 2),
         1 + 4 * E' ^ 2 * (tpp * tmm) * ((1 - z) ^ 2 / (1 + z) ^ 2)] := by rfl
@[simp] theorem movingFrameLambda_apply (E' tpp tmm z : ℂ) (i j : Fin 2) :
    movingFrameLambda E' tpp tmm z i j = (1 - 4 * E' ^ 2 * (tpp * tmm))⁻¹ *
      ![![1 + 4 * E' ^ 2 * (tpp * tmm) * ((1 + z) ^ 2 / (1 - z) ^ 2),
          4 * E' * tpp * ((1 + z ^ 2) / (1 + z) ^ 2)],
        ![4 * E' * tmm * ((1 + z ^ 2) / (1 - z) ^ 2),
          1 + 4 * E' ^ 2 * (tpp * tmm) * ((1 - z) ^ 2 / (1 + z) ^ 2)]] i j := by
  simp [movingFrameLambda_def, one_div, smul_eq_mul]
/-- Fixed-body tangent transformation $t_\mu^{\text{AF-SSSM}} = \widetilde{\Lambda}_\mu{}^\nu
t_\nu^{\text{SSSM}}$. -/
theorem fixedBodyTangent_afSSSM_eq_movingFrameLambda_mul {n : ℕ} (E' tpp tmm z : ℂ)
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) (hz1 : z ^ 2 - 1 ≠ 0) {j2p j2m v2p v2m : Mat n}
    (hv : afSSSMvEOM (fun μ ↦ if μ = 0 then j2p else j2m) (fun μ ↦ if μ = 0 then v2p else v2m)
      (fun μ ↦ if μ = 0 then (2 * E' * tpp) • v2m else (2 * E' * tmm) • v2p)) (μ : Fin 2) :
    fixedBodyTangentAfSSSM j2p j2m (afSSSMJ j2p v2p) (afSSSMJ j2m v2m) z μ =
      ∑ ν : Fin 2, movingFrameLambda E' tpp tmm z μ ν • fixedBodyTangentSssm j2p j2m z ν := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hR := afSSSM_J_eq_R_mul_j hD hv
  dsimp only at hR; simp only [↓reduceIte, h10] at hR
  have hzp : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination (z - 1) * h)
  have hzm : z - 1 ≠ 0 := fun h ↦ hz1 (by linear_combination (z + 1) * h)
  have h1mz : 1 - z = -(z - 1) := by ring
  have h1pz : 1 + z = z + 1 := add_comm 1 z
  have hz2 : z ^ 2 - 1 = (z + 1) * (z - 1) := by ring
  set d := 1 - 4 * E' ^ 2 * (tpp * tmm); have hd : d ≠ 0 := hD
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl
  · simp only [fixedBodyTangent_afSSSM_apply, ↓reduceIte, hR.1, Fin.sum_univ_two]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      fixedBodyTangent_sssm_apply, ↓reduceIte, h10, afSSSMMetricR_apply, movingFrameLambda_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h1mz, h1pz, hz2, neg_sq]
    rw [show 1 - 4 * E' ^ 2 * (tpp * tmm) = d from rfl]; field_simp [hd, hzp, hzm]; ring
  · simp only [fixedBodyTangent_afSSSM_apply, h10, ↓reduceIte, hR.2, Fin.sum_univ_two]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      fixedBodyTangent_sssm_apply, ↓reduceIte, h10, afSSSMMetricR_apply, movingFrameLambda_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h1mz, h1pz, hz2, neg_sq]
    rw [show 1 - 4 * E' ^ 2 * (tpp * tmm) = d from rfl]; field_simp [hd, hzp, hzm]; ring
/-- General pullback metric conjugation under a moving-frame change of tangents. -/
theorem solitonMetric_eq_movingFrameLambda_conj_of_tangent {n : ℕ}
    (t_AF t_0 : Fin 2 → Mat n) (Λ : Mat2 ℂ)
    (ht : ∀ μ : Fin 2, t_AF μ = ∑ ν : Fin 2, Λ μ ν • t_0 ν) :
    Matrix.of (fun μ ν : Fin 2 ↦ -(t_AF μ * t_AF ν).trace) =
      Λ * Matrix.of (fun μ ν : Fin 2 ↦ -(t_0 μ * t_0 ν).trace) * Λᵀ := by
  ext μ ν; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [ht μ, ht ν, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
/-- Soliton surface metric conjugation $G_{\text{AF}} = \widetilde{\Lambda} G_0
\widetilde{\Lambda}^T$. -/
theorem solitonMetric_afSSSM_eq_movingFrameLambda_conj {n : ℕ} (E' tpp tmm z : ℂ)
    (hD : 1 - 4 * E' ^ 2 * (tpp * tmm) ≠ 0) (hz1 : z ^ 2 - 1 ≠ 0) {j2p j2m v2p v2m : Mat n}
    (hv : afSSSMvEOM (fun μ ↦ if μ = 0 then j2p else j2m) (fun μ ↦ if μ = 0 then v2p else v2m)
      (fun μ ↦ if μ = 0 then (2 * E' * tpp) • v2m else (2 * E' * tmm) • v2p)) :
    let t_AF := fixedBodyTangentAfSSSM j2p j2m (afSSSMJ j2p v2p) (afSSSMJ j2m v2m) z
    let t_0 := fixedBodyTangentSssm j2p j2m z; let Λ := movingFrameLambda E' tpp tmm z
    Matrix.of (fun μ ν : Fin 2 ↦ -(t_AF μ * t_AF ν).trace) =
      Λ * Matrix.of (fun μ ν : Fin 2 ↦ -(t_0 μ * t_0 ν).trace) * Λᵀ :=
  solitonMetric_eq_movingFrameLambda_conj_of_tangent _ _ _
    (fixedBodyTangent_afSSSM_eq_movingFrameLambda_mul E' tpp tmm z hD hz1 hv)
/-- Adjoint conjugation $\mathrm{Ad}_\Phi(X) = \Phi X \Phi^{-1}$. -/
def adMat {n : ℕ} (Φ X : Mat n) : Mat n := Φ * X * Φ⁻¹
theorem adMat_def {n : ℕ} (Φ X : Mat n) : adMat Φ X = Φ * X * Φ⁻¹ := by rfl
@[simp] theorem adMat_apply {n : ℕ} (Φ X : Mat n) (i j : Fin (n + 1)) :
    adMat Φ X i j = (Φ * X * Φ⁻¹) i j := by rfl
/-- Inverse adjoint conjugation $\mathrm{Ad}_\Phi^{-1}(X) = \Phi^{-1} X \Phi$. -/
def adInvMat {n : ℕ} (Φ X : Mat n) : Mat n := Φ⁻¹ * X * Φ
theorem adInvMat_def {n : ℕ} (Φ X : Mat n) : adInvMat Φ X = Φ⁻¹ * X * Φ := by rfl
@[simp] theorem adInvMat_apply {n : ℕ} (Φ X : Mat n) (i j : Fin (n + 1)) :
    adInvMat Φ X i j = (Φ⁻¹ * X * Φ) i j := by rfl
theorem adInvMat_adMat {n : ℕ} {Φ : Mat n} (hΦ : IsUnit Φ.det) (X : Mat n) :
    adInvMat Φ (adMat Φ X) = X := by
  simp only [adInvMat_def, adMat_def, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul Φ hΦ, Matrix.mul_one, ← Matrix.mul_assoc Φ⁻¹ Φ X,
    Matrix.nonsing_inv_mul Φ hΦ, Matrix.one_mul]
theorem adMat_adInvMat {n : ℕ} {Φ : Mat n} (hΦ : IsUnit Φ.det) (X : Mat n) :
    adMat Φ (adInvMat Φ X) = X := by
  simp only [adMat_def, adInvMat_def, Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv Φ hΦ, Matrix.mul_one, ← Matrix.mul_assoc Φ Φ⁻¹ X,
    Matrix.mul_nonsing_inv Φ hΦ, Matrix.one_mul]
/-- Repaired Eq. (2561): $r_\mu^{\text{AF-SSSM}} = \mathrm{Ad}_{\Phi^{\text{AF-SSSM}}}^{-1}
(\sum_\nu \widetilde{\Lambda}_\mu{}^\nu \mathrm{Ad}_{\Phi^{\text{SSSM}}}(r_\nu^{\text{SSSM}}))$.
-/
theorem symTafelTangent_afSSSM_repaired {n : ℕ} (Φ_AF Φ_0 : Mat n) (hAF : IsUnit Φ_AF.det)
    (r_AF r_0 t_AF t_0 : Fin 2 → Mat n) (Λ : Mat2 ℂ)
    (htAF : ∀ μ : Fin 2, t_AF μ = adMat Φ_AF (r_AF μ))
    (ht0 : ∀ ν : Fin 2, t_0 ν = adMat Φ_0 (r_0 ν))
    (ht : ∀ μ : Fin 2, t_AF μ = ∑ ν : Fin 2, Λ μ ν • t_0 ν) (μ : Fin 2) :
    r_AF μ = adInvMat Φ_AF (∑ ν : Fin 2, Λ μ ν • adMat Φ_0 (r_0 ν)) := by
  have h1 : adMat Φ_AF (r_AF μ) = ∑ ν : Fin 2, Λ μ ν • adMat Φ_0 (r_0 ν) := by
    rw [← htAF μ, ht μ]; exact Finset.sum_congr rfl fun ν _ ↦ by rw [ht0 ν]
  have h2 := congrArg (adInvMat Φ_AF) h1; rwa [adInvMat_adMat hAF] at h2
/-- Repaired Eq. (2561) starting directly from Sym-Tafel $r_\mu = \mathrm{Ad}_\Phi^{-1}(t_\mu)$.
-/
theorem symTafelTangent_afSSSM_of_symTafel {n : ℕ} (Φ_AF Φ_0 : Mat n) (hAF : IsUnit Φ_AF.det)
    (h0 : IsUnit Φ_0.det) (r_AF r_0 t_AF t_0 : Fin 2 → Mat n) (Λ : Mat2 ℂ)
    (hrAF : ∀ μ : Fin 2, r_AF μ = adInvMat Φ_AF (t_AF μ))
    (hr0 : ∀ ν : Fin 2, r_0 ν = adInvMat Φ_0 (t_0 ν))
    (ht : ∀ μ : Fin 2, t_AF μ = ∑ ν : Fin 2, Λ μ ν • t_0 ν) (μ : Fin 2) :
    r_AF μ = adInvMat Φ_AF (∑ ν : Fin 2, Λ μ ν • adMat Φ_0 (r_0 ν)) :=
  symTafelTangent_afSSSM_repaired Φ_AF Φ_0 hAF r_AF r_0 t_AF t_0 Λ
    (fun α ↦ by rw [hrAF α, adMat_adInvMat hAF]) (fun ν ↦ by rw [hr0 ν, adMat_adInvMat h0]) ht μ
private theorem diag2_inv (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (!![a, 0; 0, b])⁻¹ = !![a⁻¹, 0; 0, b⁻¹] := by
  have hdet : (!![a, 0; 0, b]).det = a * b := by rw [Matrix.det_fin_two]; simp
  rw [Matrix.inv_def, hdet, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha, hb]
/-- Counterexample for Eq. (2561): explicit diagonal $2 \times 2$ invertible $\Phi^{\text{AF}},
\Phi^{\text{SSSM}}$ and moving frame $\widetilde{\Lambda}(1, 1, 0, 0)$ satisfying every hypothesis
of `symTafelTangent_afSSSM_repaired`, for which the literal paper formula and partially-corrected
variants fail. -/
theorem erratum_eq_2561_counterexample :
    let Φ_AF : Mat2 ℂ := !![1, 0; 0, 2]; let Φ_0 : Mat2 ℂ := !![1, 0; 0, 3]
    let r_0 : Fin 2 → Mat2 ℂ := fun μ ↦ if μ = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0]
    let Λ : Mat2 ℂ := movingFrameLambda 1 1 0 0
    let t_0 : Fin 2 → Mat2 ℂ := fun ν ↦ adMat Φ_0 (r_0 ν)
    let t_AF : Fin 2 → Mat2 ℂ := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • t_0 ν
    let r_AF : Fin 2 → Mat2 ℂ := fun μ ↦ adInvMat Φ_AF (t_AF μ)
    IsUnit Φ_AF.det ∧ IsUnit Φ_0.det ∧
      (∀ μ : Fin 2, t_AF μ = adMat Φ_AF (r_AF μ)) ∧
      (∀ ν : Fin 2, t_0 ν = adMat Φ_0 (r_0 ν)) ∧
      (∀ μ : Fin 2, t_AF μ = ∑ ν : Fin 2, Λ μ ν • t_0 ν) ∧
      r_AF 0 = adInvMat Φ_AF (∑ ν : Fin 2, Λ 0 ν • adMat Φ_0 (r_0 ν)) ∧
      adMat Φ_AF (∑ ν : Fin 2, Λ 0 ν • adInvMat Φ_0 (r_0 0)) ≠ r_AF 0 ∧
      adMat Φ_AF (∑ ν : Fin 2, Λ 0 ν • adInvMat Φ_0 (r_0 ν)) ≠ r_AF 0 ∧
      adInvMat Φ_AF (∑ ν : Fin 2, Λ 0 ν • adMat Φ_0 (r_0 0)) ≠ r_AF 0 := by
  dsimp only
  set Φ_AF : Mat2 ℂ := !![1, 0; 0, 2]; set Φ_0 : Mat2 ℂ := !![1, 0; 0, 3]
  set r_0 : Fin 2 → Mat2 ℂ := fun μ ↦ if μ = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0]
  set Λ : Mat2 ℂ := movingFrameLambda 1 1 0 0
  set t_0 : Fin 2 → Mat2 ℂ := fun ν ↦ adMat Φ_0 (r_0 ν)
  set t_AF : Fin 2 → Mat2 ℂ := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • t_0 ν
  set r_AF : Fin 2 → Mat2 ℂ := fun μ ↦ adInvMat Φ_AF (t_AF μ)
  have hu_AF : IsUnit Φ_AF.det := by rw [Matrix.det_fin_two]; simp [Φ_AF]
  have hu_0 : IsUnit Φ_0.det := by rw [Matrix.det_fin_two]; simp [Φ_0]
  have hinv_AF : Φ_AF⁻¹ = !![(1 : ℂ), 0; 0, (2 : ℂ)⁻¹] := by
    simpa [Φ_AF] using diag2_inv 1 2 one_ne_zero (by norm_num)
  have hinv_0 : Φ_0⁻¹ = !![(1 : ℂ), 0; 0, (3 : ℂ)⁻¹] := by
    simpa [Φ_0] using diag2_inv 1 3 one_ne_zero (by norm_num)
  have hΛ : Λ = !![(1 : ℂ), 4; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Λ, movingFrameLambda_apply]
  have htAF : ∀ μ : Fin 2, t_AF μ = adMat Φ_AF (r_AF μ) :=
    fun μ ↦ (adMat_adInvMat hu_AF (t_AF μ)).symm
  have hrep := symTafelTangent_afSSSM_repaired Φ_AF Φ_0 hu_AF r_AF r_0 t_AF t_0 Λ htAF
    (fun _ ↦ rfl) (fun _ ↦ rfl) 0
  have hrAF0_01 : r_AF 0 0 1 = 2 / 3 := by
    simp [r_AF, t_AF, t_0, adInvMat_def, adMat_def, hΛ, hinv_AF, hinv_0, Φ_AF, Φ_0, r_0,
      Fin.sum_univ_two]; norm_num
  have hbad : ∀ M : Mat2 ℂ, M 0 1 ≠ 2 / 3 → M ≠ r_AF 0 :=
    fun M hM heq ↦ hM (by rw [heq, hrAF0_01])
  refine ⟨hu_AF, hu_0, htAF, fun _ ↦ rfl, fun _ ↦ rfl, hrep, hbad _ ?_, hbad _ ?_, hbad _ ?_⟩ <;>
    (simp [adMat_def, adInvMat_def, hΛ, hinv_AF, hinv_0, Φ_AF, Φ_0, Fin.sum_univ_two]; norm_num)
end MovingFrame
end
end Papers.arxiv_2509_05081
