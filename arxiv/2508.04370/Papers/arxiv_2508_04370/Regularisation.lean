module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "A
   factorisation-based regularised interior point method using the augmented system",
   arXiv:2508.04370 (v1), https://arxiv.org/abs/2508.04370. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04370.InteriorPoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Predictor–Corrector Superposition and Primal–Dual Regularisation

This module formalizes under standard Lean axioms the predictor–corrector residual contraction laws
and primal–dual diagonal regularisation theory of the HiPO interior-point solver (split from
`Papers.«arxiv-2508.04370».InteriorPoint`):

1. **Predictor–corrector superposition (`section PredictorCorrector`)**: affine-scaling
   complementarity (`affineCompRes`), predictor (`IsPredictorSol`) and centrality corrector
   (`IsCentralityCorrectorSol`) predicates, linearity and finite superposition
   (`IsBigSystemSol.add`, `IsBigSystemSol.zero`, `isCentralityCorrectorSol_sum`,
   `isBigSystemSol_predictor_add_correctors`), exact `(1 - α)` residual scaling
   (`primalEqRes_step_predictor_correctors`, `lowerBoundRes_step_predictor_correctors`,
   `upperBoundRes_step_predictor_correctors`, `dualRes_step_predictor_correctors`), and
   fraction-to-the-boundary step-size positivity (`pos_add_smul_of_step_lt`,
   `pos_add_smul_predictor_correctors`).
2. **Primal–dual static and dynamic regularisation (`section PrimalDualRegularisation`)**:
   regularisation diagonal `totalRegDiag`, regularised augmented and normal-equations matrices
   (`regAugMatrix`, `regNormEqMatrix`), unconditional quasi-definiteness
   (`isQuasiDefiniteBlock_regAugMatrix`), Schur complement identity
   (`schur₂₂_regAugMatrix_eq_regNormEqMatrix`), positive definiteness (`posDef_regNormEqMatrix`),
   invertibility without full row rank (`isUnit_regAugMatrix`, `isUnit_regNormEqMatrix`),
   Haynsworth inertia `(m, n, 0)` (`inertia_regAugMatrix`), bidirectional equivalence
   (`regAugMatrix_mulVec_iff_regNormEq`), and unique solvability
   (`existsUnique_regAug_and_regNormEq_sol`).
3. **Witnesses (`section EndToEndWitness`)**: strictly infeasible predictor–corrector scaling
   witness (`exists_infeasible_predictor_corrector_witness`) and end-to-end interior-point
   solvability and inertia witness (`exists_end_to_end_ipm_witness`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`): Section 3 (lines 236–243, predictor–corrector
composition) and Subsection 3.2 (Equation (8), lines 261–275, primal–dual diagonal regularisation).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### 1. Predictor–corrector superposition -/

section PredictorCorrector

/-- Affine-scaling complementarity right-hand side $-X^B Z^B e$ obtained at $\sigma = 0$. -/
@[nolint defsWithUnderscore]
def affineCompRes {n : Type*} (xB zB : n → ℝ) : n → ℝ := fun j ↦ -(xB j * zB j)

lemma affineCompRes_def {n : Type*} (xB zB : n → ℝ) :
    affineCompRes xB zB = fun j ↦ -(xB j * zB j) := by rfl

@[simp, grind =]
lemma barrierCompRes_zero_sigma {n : Type*} (μ : ℝ) (xB zB : n → ℝ) :
    barrierCompRes 0 μ xB zB = affineCompRes xB zB := by
  ext j; rw [barrierCompRes_apply, affineCompRes_def]; simp

/-- Fraction-to-the-boundary step-size positivity guarantee: for a strictly positive iterate `xB`,
step direction `dxB`, and step size `α ≥ 0` satisfying `α * (-dxB j) < xB j` componentwise, the
damped iterate `xB + α • dxB` remains strictly positive componentwise. -/
theorem pos_add_smul_of_step_lt {n : Type*} {xB dxB : n → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hx : ∀ j, 0 < xB j) (hstep : ∀ j, α * (-dxB j) < xB j) (j : n) :
    0 < (xB + α • dxB) j := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hneg : dxB j < 0
  · have h := hstep j
    linarith
  · push Not at hneg
    have h1 := hx j
    have h2 : 0 ≤ α * dxB j := mul_nonneg hα hneg
    linarith

section FinitePredictorCorrector
variable {κ m n : Type*} [Fintype m] [Fintype n]

/-- Affine-scaling predictor direction predicate: solves `IsBigSystemSol` at `σ = 0` with primal
and dual feasibility residuals `(primalEqRes, lowerBoundRes, upperBoundRes, dualRes)` and
`affineCompRes`. -/
@[nolint defsWithUnderscore]
def IsPredictorSol (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ)
    (y : m → ℝ) (zl zu dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) : Prop :=
  IsBigSystemSol A xl xu zl zu
    (primalEqRes A b x) (lowerBoundRes l x xl) (upperBoundRes u x xu) (dualRes A c y zl zu)
    (affineCompRes xl zl) (affineCompRes xu zu) dx dy dxl dxu dzl dzu

/-- Centrality corrector direction predicate: solves `IsBigSystemSol` with zero primal and dual
feasibility right-hand sides `r₁ = 0, r₂ = 0, r₃ = 0, r₄ = 0` and complementarity target
`(r₅, r₆)`. -/
@[nolint defsWithUnderscore]
def IsCentralityCorrectorSol (A : Matrix m n ℝ) (xl xu zl zu r5 r6 dx : n → ℝ)
    (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) : Prop :=
  IsBigSystemSol A xl xu zl zu 0 0 0 0 r5 r6 dx dy dxl dxu dzl dzu

/-- Linearity (superposition) of `IsBigSystemSol` under addition of right-hand sides and steps. -/
theorem IsBigSystemSol.add {A : Matrix m n ℝ} {xl xu zl zu : n → ℝ}
    {r1 r1' : m → ℝ} {r2 r2' r3 r3' r4 r4' r5 r5' r6 r6' : n → ℝ}
    {dx dx' : n → ℝ} {dy dy' : m → ℝ} {dxl dxl' dxu dxu' dzl dzl' dzu dzu' : n → ℝ}
    (h : IsBigSystemSol A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu)
    (h' : IsBigSystemSol A xl xu zl zu r1' r2' r3' r4' r5' r6' dx' dy' dxl' dxu' dzl' dzu') :
    IsBigSystemSol A xl xu zl zu (r1 + r1') (r2 + r2') (r3 + r3') (r4 + r4') (r5 + r5') (r6 + r6')
      (dx + dx') (dy + dy') (dxl + dxl') (dxu + dxu') (dzl + dzl') (dzu + dzu') := by
  rw [isBigSystemSol_def] at h h' ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h' with ⟨h1', h2', h3', h4', h5', h6'⟩
  refine ⟨by rw [Matrix.mulVec_add, h1, h1'], ?_, ?_, ?_, ?_, ?_⟩
  · ext j; have a := congr_fun h2 j; have b := congr_fun h2' j
    simp only [Pi.add_apply, Pi.sub_apply] at a b ⊢; linarith
  · ext j; have a := congr_fun h3 j; have b := congr_fun h3' j
    simp only [Pi.add_apply] at a b ⊢; linarith
  · ext j; have a := congr_fun h4 j; have b := congr_fun h4' j
    rw [Matrix.mulVec_add]; simp only [Pi.add_apply, Pi.sub_apply] at a b ⊢; linarith
  · ext j; have a := congr_fun h5 j; have b := congr_fun h5' j
    simp only [Pi.add_apply] at a b ⊢; linarith
  · ext j; have a := congr_fun h6 j; have b := congr_fun h6' j
    simp only [Pi.add_apply] at a b ⊢; linarith

/-- Zero vector solves `IsBigSystemSol` with zero right-hand sides. -/
theorem IsBigSystemSol.zero (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ) :
    IsBigSystemSol A xl xu zl zu 0 0 0 0 0 0 0 0 0 0 0 0 := by
  rw [isBigSystemSol_def]
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;> (ext j; simp)

/-- Finite sum of centrality correctors is itself a centrality corrector with summed `(r₅, r₆)`. -/
theorem isCentralityCorrectorSol_sum (K : Finset κ) {A : Matrix m n ℝ} {xl xu zl zu : n → ℝ}
    {r5C r6C dxC dxlC dxuC dzlC dzuC : κ → n → ℝ} {dyC : κ → m → ℝ}
    (hC : ∀ k ∈ K, IsCentralityCorrectorSol A xl xu zl zu (r5C k) (r6C k)
      (dxC k) (dyC k) (dxlC k) (dxuC k) (dzlC k) (dzuC k)) :
    IsCentralityCorrectorSol A xl xu zl zu (∑ k ∈ K, r5C k) (∑ k ∈ K, r6C k)
      (∑ k ∈ K, dxC k) (∑ k ∈ K, dyC k) (∑ k ∈ K, dxlC k) (∑ k ∈ K, dxuC k)
      (∑ k ∈ K, dzlC k) (∑ k ∈ K, dzuC k) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa [IsCentralityCorrectorSol] using IsBigSystemSol.zero A xl xu zl zu
  | @insert k₀ s hk₀ ih =>
    simp only [Finset.sum_insert hk₀]
    have h1 := hC k₀ (Finset.mem_insert_self k₀ s)
    have h2 := ih fun k hk ↦ hC k (Finset.mem_insert_of_mem hk)
    simpa [IsCentralityCorrectorSol] using h1.add h2

/-- Superposition of an affine-scaling predictor with any finite family of centrality correctors
preserves all four primal and dual feasibility equations of `IsBigSystemSol`. -/
theorem isBigSystemSol_predictor_add_correctors (K : Finset κ)
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    {dxP : n → ℝ} {dyP : m → ℝ} {dxlP dxuP dzlP dzuP : n → ℝ}
    {r5C r6C dxC dxlC dxuC dzlC dzuC : κ → n → ℝ} {dyC : κ → m → ℝ}
    (hP : IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP)
    (hC : ∀ k ∈ K, IsCentralityCorrectorSol A xl xu zl zu (r5C k) (r6C k)
      (dxC k) (dyC k) (dxlC k) (dxuC k) (dzlC k) (dzuC k)) :
    IsBigSystemSol A xl xu zl zu
      (primalEqRes A b x) (lowerBoundRes l x xl) (upperBoundRes u x xu) (dualRes A c y zl zu)
      (affineCompRes xl zl + ∑ k ∈ K, r5C k) (affineCompRes xu zu + ∑ k ∈ K, r6C k)
      (dxP + ∑ k ∈ K, dxC k) (dyP + ∑ k ∈ K, dyC k)
      (dxlP + ∑ k ∈ K, dxlC k) (dxuP + ∑ k ∈ K, dxuC k)
      (dzlP + ∑ k ∈ K, dzlC k) (dzuP + ∑ k ∈ K, dzuC k) := by
  simpa using hP.add (isCentralityCorrectorSol_sum K hC)

/-- Exact `(1 - α)` scaling of `primalEqRes` along a combined predictor plus multi-corrector step,
independent of the number of centrality correctors. -/
theorem primalEqRes_step_predictor_correctors (K : Finset κ)
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    {dxP : n → ℝ} {dyP : m → ℝ} {dxlP dxuP dzlP dzuP : n → ℝ}
    {r5C r6C dxC dxlC dxuC dzlC dzuC : κ → n → ℝ} {dyC : κ → m → ℝ}
    (hP : IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP)
    (hC : ∀ k ∈ K, IsCentralityCorrectorSol A xl xu zl zu (r5C k) (r6C k)
      (dxC k) (dyC k) (dxlC k) (dxuC k) (dzlC k) (dzuC k)) (α : ℝ) :
    primalEqRes A b (x + α • (dxP + ∑ k ∈ K, dxC k)) = (1 - α) • primalEqRes A b x := by
  have hcomb := isBigSystemSol_predictor_add_correctors K hP hC
  rw [isBigSystemSol_def] at hcomb
  ext i; have hi := congr_fun hcomb.1 i
  simp only [primalEqRes_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi]; ring

/-- Exact `(1 - α)` scaling of `lowerBoundRes` along a combined predictor plus multi-corrector
step, independent of the number of centrality correctors. -/
theorem lowerBoundRes_step_predictor_correctors (K : Finset κ)
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    {dxP : n → ℝ} {dyP : m → ℝ} {dxlP dxuP dzlP dzuP : n → ℝ}
    {r5C r6C dxC dxlC dxuC dzlC dzuC : κ → n → ℝ} {dyC : κ → m → ℝ}
    (hP : IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP)
    (hC : ∀ k ∈ K, IsCentralityCorrectorSol A xl xu zl zu (r5C k) (r6C k)
      (dxC k) (dyC k) (dxlC k) (dxuC k) (dzlC k) (dzuC k)) (α : ℝ) :
    lowerBoundRes l (x + α • (dxP + ∑ k ∈ K, dxC k)) (xl + α • (dxlP + ∑ k ∈ K, dxlC k)) =
      (1 - α) • lowerBoundRes l x xl := by
  have hcomb := isBigSystemSol_predictor_add_correctors K hP hC
  rw [isBigSystemSol_def] at hcomb
  ext j; have hj := congr_fun hcomb.2.1 j
  simp only [lowerBoundRes_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  have hrew : dxP j + (∑ k ∈ K, dxC k) j =
      l j - x j + xl j + (dxlP j + (∑ k ∈ K, dxlC k) j) := by linarith
  rw [hrew]; ring

/-- Exact `(1 - α)` scaling of `upperBoundRes` along a combined predictor plus multi-corrector
step, independent of the number of centrality correctors. -/
theorem upperBoundRes_step_predictor_correctors (K : Finset κ)
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    {dxP : n → ℝ} {dyP : m → ℝ} {dxlP dxuP dzlP dzuP : n → ℝ}
    {r5C r6C dxC dxlC dxuC dzlC dzuC : κ → n → ℝ} {dyC : κ → m → ℝ}
    (hP : IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP)
    (hC : ∀ k ∈ K, IsCentralityCorrectorSol A xl xu zl zu (r5C k) (r6C k)
      (dxC k) (dyC k) (dxlC k) (dxuC k) (dzlC k) (dzuC k)) (α : ℝ) :
    upperBoundRes u (x + α • (dxP + ∑ k ∈ K, dxC k)) (xu + α • (dxuP + ∑ k ∈ K, dxuC k)) =
      (1 - α) • upperBoundRes u x xu := by
  have hcomb := isBigSystemSol_predictor_add_correctors K hP hC
  rw [isBigSystemSol_def] at hcomb
  ext j; have hj := congr_fun hcomb.2.2.1 j
  simp only [upperBoundRes_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  have hrew : dxP j + (∑ k ∈ K, dxC k) j =
      u j - x j - xu j - (dxuP j + (∑ k ∈ K, dxuC k) j) := by linarith
  rw [hrew]; ring

/-- Exact `(1 - α)` scaling of `dualRes` along a combined predictor plus multi-corrector step,
independent of the number of centrality correctors. -/
theorem dualRes_step_predictor_correctors (K : Finset κ)
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    {dxP : n → ℝ} {dyP : m → ℝ} {dxlP dxuP dzlP dzuP : n → ℝ}
    {r5C r6C dxC dxlC dxuC dzlC dzuC : κ → n → ℝ} {dyC : κ → m → ℝ}
    (hP : IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP)
    (hC : ∀ k ∈ K, IsCentralityCorrectorSol A xl xu zl zu (r5C k) (r6C k)
      (dxC k) (dyC k) (dxlC k) (dxuC k) (dzlC k) (dzuC k)) (α : ℝ) :
    dualRes A c (y + α • (dyP + ∑ k ∈ K, dyC k)) (zl + α • (dzlP + ∑ k ∈ K, dzlC k))
      (zu + α • (dzuP + ∑ k ∈ K, dzuC k)) = (1 - α) • dualRes A c y zl zu := by
  have hcomb := isBigSystemSol_predictor_add_correctors K hP hC
  rw [isBigSystemSol_def] at hcomb
  ext j; have hj := congr_fun hcomb.2.2.2.1 j
  simp only [dualRes_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hj ⊢
  have hrew : (Aᵀ *ᵥ dyP) j + (Aᵀ *ᵥ ∑ k ∈ K, dyC k) j =
      c j - (Aᵀ *ᵥ y) j - zl j + zu j - (dzlP j + (∑ k ∈ K, dzlC k) j) +
      (dzuP j + (∑ k ∈ K, dzuC k) j) := by linarith
  rw [hrew]; ring

end FinitePredictorCorrector

/-- Fraction-to-the-boundary step-size positivity guarantee for a combined predictor plus
multi-corrector direction `dxBP + ∑ k ∈ K, dxBC k`. -/
theorem pos_add_smul_predictor_correctors {κ n : Type*} (K : Finset κ) {xB dxBP : n → ℝ}
    {dxBC : κ → n → ℝ} {α : ℝ} (hα : 0 ≤ α) (hx : ∀ j, 0 < xB j)
    (hstep : ∀ j, α * (-(dxBP + ∑ k ∈ K, dxBC k) j) < xB j) (j : n) :
    0 < (xB + α • (dxBP + ∑ k ∈ K, dxBC k)) j :=
  pos_add_smul_of_step_lt hα hx hstep j

end PredictorCorrector

/-! ### 2. Primal–dual static and dynamic regularisation -/

section PrimalDualRegularisation

/-- Static plus dynamic diagonal regularisation vector `i mapsto rStat + rDyn i`. -/
@[nolint defsWithUnderscore]
def totalRegDiag {ι : Type*} (rStat : ℝ) (rDyn : ι → ℝ) : ι → ℝ := (fun _ ↦ rStat) + rDyn

@[simp, grind =]
lemma totalRegDiag_apply {ι : Type*} (rStat : ℝ) (rDyn : ι → ℝ) (i : ι) :
    totalRegDiag rStat rDyn i = rStat + rDyn i := by rfl

/-- Strictly positive static regularisation combined with nonnegative dynamic perturbations produces
a strictly positive regularisation diagonal. -/
theorem totalRegDiag_pos {ι : Type*} {rStat : ℝ} {rDyn : ι → ℝ}
    (hStat : 0 < rStat) (hDyn : ∀ i, 0 ≤ rDyn i) (i : ι) : 0 < totalRegDiag rStat rDyn i :=
  add_pos_of_pos_of_nonneg hStat (hDyn i)

/-- Primal–dual regularised `(n + m) × (n + m)` augmented-system matrix
`[[-diagonal (θInv + rp), Aᵀ], [A, diagonal rd]]`. -/
@[nolint defsWithUnderscore]
def regAugMatrix {m n : Type*} [DecidableEq m] [DecidableEq n]
    (θInv rp : n → ℝ) (rd : m → ℝ) (A : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  quasiDefBlock (-Matrix.diagonal (θInv + rp)) A (Matrix.diagonal rd)

lemma regAugMatrix_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (θInv rp : n → ℝ) (rd : m → ℝ) (A : Matrix m n ℝ) :
    regAugMatrix θInv rp rd A =
      quasiDefBlock (-Matrix.diagonal (θInv + rp)) A (Matrix.diagonal rd) := by rfl

@[simp, grind =]
lemma regAugMatrix_mulVec_elim {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (θInv rp : n → ℝ) (rd : m → ℝ) (A : Matrix m n ℝ) (dx : n → ℝ) (dy : m → ℝ) :
    regAugMatrix θInv rp rd A *ᵥ Sum.elim dx dy =
      Sum.elim (fun j ↦ -(θInv j + rp j) * dx j + (Aᵀ *ᵥ dy) j)
        (fun i ↦ (A *ᵥ dx) i + rd i * dy i) := by
  rw [regAugMatrix, quasiDefBlock_def, Matrix.fromBlocks_mulVec]
  congr 1 <;> (ext k; simp [Matrix.mulVec_diagonal])

/-- Primal–dual regularised `m × m` normal-equations matrix
$A (\Theta^{-1} + R_p)^{-1} A^\top + R_d$. -/
@[nolint defsWithUnderscore]
noncomputable def regNormEqMatrix {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    (θInv rp : n → ℝ) (rd : m → ℝ) (A : Matrix m n ℝ) : Matrix m m ℝ :=
  A.normalMatrix (fun j ↦ (θInv j + rp j)⁻¹) + Matrix.diagonal rd

lemma regNormEqMatrix_def {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    (θInv rp : n → ℝ) (rd : m → ℝ) (A : Matrix m n ℝ) :
    regNormEqMatrix θInv rp rd A =
      A.normalMatrix (fun j ↦ (θInv j + rp j)⁻¹) + Matrix.diagonal rd := by rfl

private theorem posDef_diagonal_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  cases nonempty_fintype ι
  have hsymm : (Matrix.diagonal d).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v hv ↦ ?_
  rw [star_trivial]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_pos' (fun i _ ↦ by
      calc 0 ≤ d i * (v i * v i) := mul_nonneg (hd i).le (mul_self_nonneg (v i))
        _ = v i * (d i * v i) := by ring)
    ⟨i₀, Finset.mem_univ i₀, by
      calc 0 < d i₀ * (v i₀ * v i₀) := mul_pos (hd i₀) (mul_self_pos.mpr hi₀)
        _ = v i₀ * (d i₀ * v i₀) := by ring⟩

private theorem inv_neg_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    (-Matrix.diagonal d)⁻¹ = -Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [neg_mul_neg, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext j; exact mul_inv_cancel₀ (hd j)

private theorem existsUnique_mulVec_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : IsUnit M) (rhs : k → ℝ) :
    ∃! z : k → ℝ, M *ᵥ z = rhs := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨M⁻¹ *ᵥ rhs, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · rw [← Matrix.one_mulVec z, ← Matrix.nonsing_inv_mul M hdet, ← Matrix.mulVec_mulVec, hz]

/-- **Unconditional quasi-definiteness of the regularised augmented system**: whenever
`∀ j, 0 ≤ θInv j` (allowing zero entries on free variables and rank-deficient `A`), `∀ j, 0 < rp j`,
and `∀ i, 0 < rd i`, `regAugMatrix θInv rp rd A` is symmetric quasi-definite. -/
theorem isQuasiDefiniteBlock_regAugMatrix {m n : Type*} [Finite m] [DecidableEq m]
    [Finite n] [DecidableEq n] {θInv rp : n → ℝ} {rd : m → ℝ}
    (hθ : ∀ j, 0 ≤ θInv j) (hrp : ∀ j, 0 < rp j) (hrd : ∀ i, 0 < rd i) (A : Matrix m n ℝ) :
    IsQuasiDefiniteBlock (regAugMatrix θInv rp rd A) := by
  rw [regAugMatrix, isQuasiDefiniteBlock_quasiDefBlock_iff, neg_neg]
  exact ⟨posDef_diagonal_of_pos fun j ↦ add_pos_of_nonneg_of_pos (hθ j) (hrp j),
    posDef_diagonal_of_pos hrd⟩

/-- The `(2,2)` Schur complement of `regAugMatrix θInv rp rd A` equals
`regNormEqMatrix θInv rp rd A` whenever `∀ j, θInv j + rp j ≠ 0`. -/
theorem schur₂₂_regAugMatrix_eq_regNormEqMatrix {m n : Type*} [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ}
    (hsum : ∀ j, θInv j + rp j ≠ 0) (rd : m → ℝ) (A : Matrix m n ℝ) :
    let K := regAugMatrix θInv rp rd A
    K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ =
      regNormEqMatrix θInv rp rd A := by
  intro K
  dsimp only [K]
  rw [regAugMatrix_def, regNormEqMatrix_def, toBlocks₁₁_quasiDefBlock, toBlocks₁₂_quasiDefBlock,
    toBlocks₂₁_quasiDefBlock, toBlocks₂₂_quasiDefBlock,
    inv_neg_diagonal_of_ne_zero (d := θInv + rp) hsum,
    Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, add_comm]
  rfl

/-- Strict positive definiteness of `regNormEqMatrix θInv rp rd A` without any full-row-rank
hypothesis on `A`. -/
theorem posDef_regNormEqMatrix {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ} {rd : m → ℝ}
    (hθ : ∀ j, 0 ≤ θInv j) (hrp : ∀ j, 0 < rp j) (hrd : ∀ i, 0 < rd i) (A : Matrix m n ℝ) :
    (regNormEqMatrix θInv rp rd A).PosDef :=
  schur₂₂_regAugMatrix_eq_regNormEqMatrix
    (fun j ↦ (add_pos_of_nonneg_of_pos (hθ j) (hrp j)).ne') rd A ▸
    (isQuasiDefiniteBlock_regAugMatrix hθ hrp hrd A).posDef_schur₂₂

/-- Invertibility of `regAugMatrix θInv rp rd A` without any full-row-rank assumption on `A`. -/
theorem isUnit_regAugMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ} {rd : m → ℝ}
    (hθ : ∀ j, 0 ≤ θInv j) (hrp : ∀ j, 0 < rp j) (hrd : ∀ i, 0 < rd i) (A : Matrix m n ℝ) :
    IsUnit (regAugMatrix θInv rp rd A) :=
  (isQuasiDefiniteBlock_regAugMatrix hθ hrp hrd A).isUnit

/-- Invertibility of `regNormEqMatrix θInv rp rd A` without any full-row-rank assumption on `A`. -/
theorem isUnit_regNormEqMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ} {rd : m → ℝ}
    (hθ : ∀ j, 0 ≤ θInv j) (hrp : ∀ j, 0 < rp j) (hrd : ∀ i, 0 < rd i) (A : Matrix m n ℝ) :
    IsUnit (regNormEqMatrix θInv rp rd A) :=
  (posDef_regNormEqMatrix hθ hrp hrd A).isUnit

/-- Exact Haynsworth inertia `(m, n, 0)` and signature `m - n` of `regAugMatrix θInv rp rd A` for
arbitrary (possibly rank-deficient) `A`. -/
theorem inertia_regAugMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ} {rd : m → ℝ}
    (hθ : ∀ j, 0 ≤ θInv j) (hrp : ∀ j, 0 < rp j) (hrd : ∀ i, 0 < rd i) (A : Matrix m n ℝ) :
    let K := regAugMatrix θInv rp rd A
    _root_.sigPos K.toQuadraticForm' = Fintype.card m ∧
    _root_.sigNeg K.toQuadraticForm' = Fintype.card n ∧
    Module.finrank ℝ K.toQuadraticForm'.radical = 0 ∧
    K.signature = (Fintype.card m : ℤ) - (Fintype.card n : ℤ) := by
  have hqd := isQuasiDefiniteBlock_regAugMatrix hθ hrp hrd A
  exact ⟨hqd.sigPos_eq, hqd.sigNeg_eq, hqd.finrank_radical_eq_zero, hqd.signature_eq⟩

/-- Bidirectional linear-system equivalence between `regAugMatrix` and `regNormEqMatrix`. -/
theorem regAugMatrix_mulVec_iff_regNormEq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ} (hsum : ∀ j, θInv j + rp j ≠ 0)
    (rd : m → ℝ) (A : Matrix m n ℝ) (r1 : m → ℝ) (r7 dx : n → ℝ) (dy : m → ℝ) :
    regAugMatrix θInv rp rd A *ᵥ Sum.elim dx dy = Sum.elim r7 r1 ↔
      regNormEqMatrix θInv rp rd A *ᵥ dy = r1 + A *ᵥ (fun j ↦ (θInv j + rp j)⁻¹ * r7 j) ∧
      dx = fun j ↦ (θInv j + rp j)⁻¹ * ((Aᵀ *ᵥ dy) j - r7 j) := by
  rw [regAugMatrix_mulVec_elim, Sum.elim_eq_iff]
  have hAdiag : ∀ v : n → ℝ, A *ᵥ (fun j ↦ (θInv j + rp j)⁻¹ * v j) =
      (A * Matrix.diagonal (fun j ↦ (θInv j + rp j)⁻¹)) *ᵥ v := fun v ↦ by
    rw [← Matrix.mulVec_mulVec]; congr 1; ext j; simp [Matrix.mulVec_diagonal]
  have hsub : (fun j ↦ (θInv j + rp j)⁻¹ * ((Aᵀ *ᵥ dy) j - r7 j)) =
      (fun j ↦ (θInv j + rp j)⁻¹ * (Aᵀ *ᵥ dy) j) -
      (fun j ↦ (θInv j + rp j)⁻¹ * r7 j) := by ext j; simp [mul_sub]
  constructor
  · rintro ⟨h1, h2⟩
    have hdx : dx = fun j ↦ (θInv j + rp j)⁻¹ * ((Aᵀ *ᵥ dy) j - r7 j) := by
      ext j; have hj := congr_fun h1 j; have hsj := hsum j
      field_simp [hsj]; linarith
    refine ⟨?_, hdx⟩
    have h2' : (fun i ↦ (A *ᵥ dx) i + rd i * dy i) = A *ᵥ dx + Matrix.diagonal rd *ᵥ dy := by
      ext i; simp [Matrix.mulVec_diagonal]
    rw [h2', hdx, hsub, Matrix.mulVec_sub, hAdiag (Aᵀ *ᵥ dy), Matrix.mulVec_mulVec] at h2
    rw [regNormEqMatrix, Matrix.add_mulVec, Matrix.normalMatrix_def]
    ext i; have hi := congr_fun h2 i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  · rintro ⟨hnorm, rfl⟩
    refine ⟨?_, ?_⟩
    · ext j; have hsj := hsum j; field_simp [hsj]; ring
    · have h2' : (fun i ↦ (A *ᵥ fun j ↦ (θInv j + rp j)⁻¹ * ((Aᵀ *ᵥ dy) j - r7 j)) i +
          rd i * dy i) = A *ᵥ (fun j ↦ (θInv j + rp j)⁻¹ * ((Aᵀ *ᵥ dy) j - r7 j)) +
          Matrix.diagonal rd *ᵥ dy := by ext i; simp [Matrix.mulVec_diagonal]
      rw [h2', hsub, Matrix.mulVec_sub, hAdiag (Aᵀ *ᵥ dy), Matrix.mulVec_mulVec]
      rw [regNormEqMatrix, Matrix.add_mulVec, Matrix.normalMatrix_def] at hnorm
      ext i; have hi := congr_fun hnorm i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

/-- Unique solvability of the regularised augmented system and regularised normal equations for
every right-hand side without any full-row-rank hypothesis on `A`. -/
theorem existsUnique_regAug_and_regNormEq_sol {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv rp : n → ℝ} {rd : m → ℝ}
    (hθ : ∀ j, 0 ≤ θInv j) (hrp : ∀ j, 0 < rp j) (hrd : ∀ i, 0 < rd i)
    (A : Matrix m n ℝ) (rhsAug : n ⊕ m → ℝ) (rhsNorm : m → ℝ) :
    (∃! z : n ⊕ m → ℝ, regAugMatrix θInv rp rd A *ᵥ z = rhsAug) ∧
    (∃! dy : m → ℝ, regNormEqMatrix θInv rp rd A *ᵥ dy = rhsNorm) :=
  ⟨existsUnique_mulVec_of_isUnit (isUnit_regAugMatrix hθ hrp hrd A) rhsAug,
    existsUnique_mulVec_of_isUnit (isUnit_regNormEqMatrix hθ hrp hrd A) rhsNorm⟩

end PrimalDualRegularisation

/-! ### 3. Strictly infeasible predictor–corrector and end-to-end witnesses -/

section EndToEndWitness

private lemma surjective_mulVec_witness2x3 :
    Function.Surjective
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then (1 : ℝ) else 0).mulVec := by
  intro w
  refine ⟨fun j ↦ if j = 0 then w 0 else if j = 1 then w 1 else 0, ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Non-degenerate strictly infeasible predictor–corrector witness on `Fin 2 × Fin 3`**:
explicit full-row-rank matrix `A`, finite box bounds `l < x < u`, strictly positive interior
slacks and multipliers with all four feasibility residuals simultaneously nonzero
(`r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧ r₄ ≠ 0`), an affine-scaling predictor solution (`IsPredictorSol`),
a nontrivial centrality corrector (`IsCentralityCorrectorSol` with `r₅^C ≠ 0`, `r₆^C ≠ 0`), and
exact `(1 - α)` residual contraction along the combined predictor–corrector step at `α = 1 / 2`. -/
theorem exists_infeasible_predictor_corrector_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (c l u x xl xu : Fin 3 → ℝ)
      (y : Fin 2 → ℝ) (zl zu : Fin 3 → ℝ)
      (dxP : Fin 3 → ℝ) (dyP : Fin 2 → ℝ) (dxlP dxuP dzlP dzuP : Fin 3 → ℝ)
      (r5C r6C dxC : Fin 3 → ℝ) (dyC : Fin 2 → ℝ) (dxlC dxuC dzlC dzuC : Fin 3 → ℝ),
      let α : ℝ := 1 / 2
      Function.Surjective A.mulVec ∧
      (∀ j, l j < x j ∧ x j < u j) ∧
      (∀ j, 0 < xl j ∧ 0 < xu j ∧ 0 < zl j ∧ 0 < zu j) ∧
      primalEqRes A b x ≠ 0 ∧
      lowerBoundRes l x xl ≠ 0 ∧
      upperBoundRes u x xu ≠ 0 ∧
      dualRes A c y zl zu ≠ 0 ∧
      IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP ∧
      r5C ≠ 0 ∧ r6C ≠ 0 ∧ dxC ≠ 0 ∧
      IsCentralityCorrectorSol A xl xu zl zu r5C r6C dxC dyC dxlC dxuC dzlC dzuC ∧
      primalEqRes A b (x + α • (dxP + dxC)) = (1 - α) • primalEqRes A b x ∧
      lowerBoundRes l (x + α • (dxP + dxC)) (xl + α • (dxlP + dxlC)) =
        (1 - α) • lowerBoundRes l x xl ∧
      upperBoundRes u (x + α • (dxP + dxC)) (xu + α • (dxuP + dxuC)) =
        (1 - α) • upperBoundRes u x xu ∧
      dualRes A c (y + α • (dyP + dyC)) (zl + α • (dzlP + dzlC)) (zu + α • (dzuP + dzuC)) =
        (1 - α) • dualRes A c y zl zu := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1 else 0
  let b : Fin 2 → ℝ := ![3, 2]; let c : Fin 3 → ℝ := fun _ ↦ 3
  let l : Fin 3 → ℝ := fun _ ↦ 0; let u : Fin 3 → ℝ := fun _ ↦ 4
  let x : Fin 3 → ℝ := fun _ ↦ 1; let xl : Fin 3 → ℝ := fun _ ↦ 2
  let xu : Fin 3 → ℝ := fun _ ↦ 2; let y : Fin 2 → ℝ := fun _ ↦ 1
  let zl : Fin 3 → ℝ := fun _ ↦ 2; let zu : Fin 3 → ℝ := fun _ ↦ 1
  let dxP : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]; let dyP : Fin 2 → ℝ := ![5 / 4, 2]
  let dxlP : Fin 3 → ℝ := ![-1 / 2, 0, -1 / 2]; let dxuP : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  let dzlP : Fin 3 → ℝ := ![-3 / 2, -2, -3 / 2]; let dzuP : Fin 3 → ℝ := ![-5 / 4, -1, -5 / 4]
  let r5C : Fin 3 → ℝ := ![2, 0, -2]; let r6C : Fin 3 → ℝ := ![1, 0, 3]
  let dxC : Fin 3 → ℝ := ![1, 0, -1]; let dyC : Fin 2 → ℝ := ![1, 0]
  let dxlC : Fin 3 → ℝ := ![1, 0, -1]; let dxuC : Fin 3 → ℝ := ![-1, 0, 1]
  let dzlC : Fin 3 → ℝ := 0; let dzuC : Fin 3 → ℝ := ![1, 0, 1]
  have hr1 : primalEqRes A b x ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [primalEqRes_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
      at h0
    norm_num [A, b, x] at h0
  have hr2 : lowerBoundRes l x xl ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [lowerBoundRes_apply, Pi.zero_apply] at h0; norm_num [l, x, xl] at h0
  have hr3 : upperBoundRes u x xu ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [upperBoundRes_apply, Pi.zero_apply] at h0; norm_num [u, x, xu] at h0
  have hr4 : dualRes A c y zl zu ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [dualRes_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Pi.zero_apply] at h0
    norm_num [A, c, y, zl, zu] at h0
  have hP : IsPredictorSol A b c l u x xl xu y zl zu dxP dyP dxlP dxuP dzlP dzuP := by
    rw [IsPredictorSol, isBigSystemSol_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        (simp only [primalEqRes_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
         norm_num [A, b, x, dxP])
    · ext j; fin_cases j <;>
        (simp only [Pi.sub_apply, lowerBoundRes_apply]; norm_num [dxP, dxlP, l, x, xl])
    · ext j; fin_cases j <;>
        (simp only [Pi.add_apply, upperBoundRes_apply]; norm_num [dxP, dxuP, u, x, xu])
    · ext j; fin_cases j <;>
        (simp only [Pi.add_apply, Pi.sub_apply, dualRes_apply, Matrix.mulVec, dotProduct,
           Fin.sum_univ_two, Matrix.transpose_apply]; norm_num [A, dyP, dzlP, dzuP, c, y, zl, zu])
    · ext j; fin_cases j <;> (simp only [affineCompRes]; norm_num [zl, dxlP, xl, dzlP])
    · ext j; fin_cases j <;> (simp only [affineCompRes]; norm_num [zu, dxuP, xu, dzuP])
  have hC : IsCentralityCorrectorSol A xl xu zl zu r5C r6C dxC dyC dxlC dxuC dzlC dzuC := by
    rw [IsCentralityCorrectorSol, isBigSystemSol_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
         norm_num [A, dxC])
    · ext j; fin_cases j <;> (simp only [Pi.sub_apply, Pi.zero_apply]; norm_num [dxC, dxlC])
    · ext j; fin_cases j <;> (simp only [Pi.add_apply, Pi.zero_apply]; norm_num [dxC, dxuC])
    · ext j; fin_cases j <;>
        (simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
           Fin.sum_univ_two, Matrix.transpose_apply]; norm_num [A, dyC, dzlC, dzuC])
    · ext j; fin_cases j <;> norm_num [zl, dxlC, xl, dzlC, r5C]
    · ext j; fin_cases j <;> norm_num [zu, dxuC, xu, dzuC, r6C]
  have hCK : ∀ _k ∈ (Finset.univ : Finset (Fin 1)),
      IsCentralityCorrectorSol A xl xu zl zu r5C r6C dxC dyC dxlC dxuC dzlC dzuC := fun _ _ ↦ hC
  have hs1 := primalEqRes_step_predictor_correctors Finset.univ hP hCK (1 / 2)
  have hs2 := lowerBoundRes_step_predictor_correctors Finset.univ hP hCK (1 / 2)
  have hs3 := upperBoundRes_step_predictor_correctors Finset.univ hP hCK (1 / 2)
  have hs4 := dualRes_step_predictor_correctors Finset.univ hP hCK (1 / 2)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs1 hs2 hs3 hs4
  refine ⟨A, b, c, l, u, x, xl, xu, y, zl, zu, dxP, dyP, dxlP, dxuP, dzlP, dzuP,
    r5C, r6C, dxC, dyC, dxlC, dxuC, dzlC, dzuC, surjective_mulVec_witness2x3,
    fun _ ↦ ⟨by norm_num [l, x], by norm_num [x, u]⟩,
    fun _ ↦ ⟨by norm_num [xl], by norm_num [xu], by norm_num [zl], by norm_num [zu]⟩,
    hr1, hr2, hr3, hr4, hP,
    fun h ↦ by have h0 := congr_fun h 0; norm_num [r5C] at h0,
    fun h ↦ by have h0 := congr_fun h 0; norm_num [r6C] at h0,
    fun h ↦ by have h0 := congr_fun h 0; norm_num [dxC] at h0,
    hC, hs1, hs2, hs3, hs4⟩

/-- **End-to-end intended-domain witness on `Fin 2 × Fin 3`**: an explicit full-row-rank constraint
matrix `A : Matrix (Fin 2) (Fin 3) ℝ`, finite box bounds `l < x < u`, and strictly positive interior
slacks and multipliers certifying joint satisfiability of internal primal–dual feasibility, no free
variables, strictly positive complementarity `μ > 0`, unique solvability of the unreduced,
augmented, and normal-equations Newton systems, and quasi-definiteness of the regularised augmented
matrix with exact Haynsworth inertia `(2, 3, 0)`. -/
theorem exists_end_to_end_ipm_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b y rd : Fin 2 → ℝ)
      (c l u x xl xu zl zu rp : Fin 3 → ℝ),
      Function.Surjective A.mulVec ∧
      (∀ j, l j < x j ∧ x j < u j) ∧
      (∀ j, 0 < xl j ∧ 0 < xu j ∧ 0 < zl j ∧ 0 < zu j) ∧
      IsInternalPrimalFeasible A b l u x xl xu ∧
      IsInternalDualFeasible A c y zl zu ∧
      HasNoFreeVars (Finset.univ : Finset (Fin 3)) Finset.univ ∧
      0 < boxedComplementarityMu xl xu zl zu ∧
      (∀ rhs, ∃! v, bigSystemMatrix A xl xu zl zu *ᵥ v = rhs) ∧
      (∀ rhs, ∃! z, augSysMatrix (thetaInv xl xu zl zu) A *ᵥ z = rhs) ∧
      (∀ rhs, ∃! dy, normEqMatrix (thetaInv xl xu zl zu) A *ᵥ dy = rhs) ∧
      IsQuasiDefiniteBlock (regAugMatrix (thetaInv xl xu zl zu) rp rd A) ∧
      _root_.sigPos (regAugMatrix (thetaInv xl xu zl zu) rp rd A).toQuadraticForm' = 2 ∧
      _root_.sigNeg (regAugMatrix (thetaInv xl xu zl zu) rp rd A).toQuadraticForm' = 3 ∧
      Module.finrank ℝ
        (regAugMatrix (thetaInv xl xu zl zu) rp rd A).toQuadraticForm'.radical = 0 := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1 else 0
  let l : Fin 3 → ℝ := fun _ ↦ 0; let u : Fin 3 → ℝ := fun _ ↦ 2
  let x : Fin 3 → ℝ := fun _ ↦ 1; let xl : Fin 3 → ℝ := fun _ ↦ 1
  let xu : Fin 3 → ℝ := fun _ ↦ 1; let b : Fin 2 → ℝ := A *ᵥ x
  let y : Fin 2 → ℝ := fun _ ↦ 1; let zl : Fin 3 → ℝ := fun _ ↦ 1
  let zu : Fin 3 → ℝ := fun _ ↦ 1; let c : Fin 3 → ℝ := Aᵀ *ᵥ y + zl - zu
  let rp : Fin 3 → ℝ := fun _ ↦ 1; let rd : Fin 2 → ℝ := fun _ ↦ 1
  have hθpos : ∀ j, 0 < thetaInv xl xu zl zu j :=
    fun _ ↦ thetaInv_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  have hinert := inertia_regAugMatrix (θInv := thetaInv xl xu zl zu)
    (fun j ↦ (hθpos j).le) (rp := rp) (fun _ ↦ zero_lt_one) (rd := rd) (fun _ ↦ zero_lt_one) A
  refine ⟨A, b, y, rd, c, l, u, x, xl, xu, zl, zu, rp, surjective_mulVec_witness2x3,
    fun _ ↦ ⟨by norm_num [l, x], by norm_num [x, u]⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩,
    isInternalPrimalFeasible_iff.mpr
      ⟨rfl, by ext j; norm_num [x, xl, l], by ext j; norm_num [x, xu, u],
        fun _ ↦ zero_le_one, fun _ ↦ zero_le_one⟩,
    isInternalDualFeasible_iff.mpr ⟨rfl, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one⟩,
    hasNoFreeVars_univ_left Finset.univ,
    boxedComplementarityMu_pos (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one),
    existsUnique_bigSystem_sol surjective_mulVec_witness2x3 (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one),
    existsUnique_augSys_sol hθpos surjective_mulVec_witness2x3,
    existsUnique_normEq_sol hθpos surjective_mulVec_witness2x3,
    isQuasiDefiniteBlock_regAugMatrix (fun j ↦ (hθpos j).le)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) A,
    ?_, ?_, hinert.2.2.1⟩
  · simpa using hinert.1
  · simpa using hinert.2.1

end EndToEndWitness

end Papers.arxiv_2508_04370
