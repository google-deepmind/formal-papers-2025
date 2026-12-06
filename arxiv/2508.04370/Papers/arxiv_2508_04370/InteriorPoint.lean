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

public import Papers.arxiv_2508_04370.Formulation
public import Papers.arxiv_2508_04370.QuasiDefinite
public import PaperLib.Optimization.LinearProgramming.NormalEquations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interior-Point Newton Systems, Reductions, and Dense-Column Sparsity

This module formalizes under standard Lean axioms the interior-point linear systems, exact
algebraic block reductions, and normal-versus-augmented sparsity comparison of the HiPO
interior-point solver (with predictor–corrector superposition and primal–dual regularisation
formalized in `Papers.«arxiv-2508.04370».Regularisation`):

1. **Complementarity measure and active-bound residual masking**: active-bound and boxed
   complementarity averages (`activeComplementarityMu`, `boxedComplementarityMu`), strict
   positivity under no free variables (`activeComplementarityMu_pos`, `boxedComplementarityMu_pos`),
   exact duality-gap identity for active-bound feasible iterates
   (`card_mul_activeComplementarityMu_eq_gap`), coordinatewise active-set masking (`maskVec`), and
   perturbed barrier complementarity residuals (`barrierCompRes`).
2. **Unreduced `(5n + m) × (5n + m)` Newton system**: six-block index sum (`BigSysIdx`,
   `card_bigSysIdx`), explicit `6 × 6` block Newton operator (`bigSystemMatrix`), six-component
   vector packing (`packBigVec`), structured six-equation solution predicate (`IsBigSystemSol`),
   and exact equivalence with the full matrix-vector equation
   (`bigSystemMatrix_mulVec_packBigVec_eq_iff`).
3. **Augmented system and exact slack/multiplier elimination**: barrier scaling diagonals
   (`thetaInv`, `activeThetaInv`, `thetaDiag`), symmetric `2 × 2` block augmented matrix
   (`augSysMatrix`), reduced primal-dual right-hand side (`augRhs7`, `activeAugRhs7`), explicit
   recovery maps (`recoverDxl`, `recoverDxu`, `recoverDzl`, `recoverDzu`, `activeRecoverDxl`,
   `activeRecoverDxu`, `activeRecoverDzl`, `activeRecoverDzu`), and the exact bidirectional
   equivalences (`isBigSystemSol_iff_augSys` and active-bound `IsActiveBigSystemSol` /
   `isActiveBigSystemSol_iff_augSys`).
4. **Normal equations, unique solvability, and dense-column sparsity separation**: Schur-reduced
   normal-equations operator (`normEqMatrix`), reduced right-hand side (`normEqRhs8`), primal step
   recovery (`recoverDx`), exact bidirectional equivalence (`augSysMatrix_mulVec_iff_normEq`),
   strict positive definiteness (`posDef_normEqMatrix`), invertibility and unique solvability of
   all three Newton formulations under full row rank, singular kernel characterization when `A` is
   rank-deficient (`not_isUnit_augSysMatrix_of_not_injective`), upper bound
   `(augSysMatrix θInv A).nnz ≤ Fintype.card n + 2 * A.nnz`, and the explicit full-row-rank
   `m × (m + 1)` arrow matrix family `arrowDenseColMatrix m = [I_m | e]` proving surjectivity
   (`surjective_mulVec_arrowDenseColMatrix`), invertibility
   (`isUnit_augSysMatrix_arrowDenseColMatrix`), positive definiteness
   (`posDef_normEqMatrix_arrowDenseColMatrix`), `(arrowDenseColMatrix m).nnz = 2 * m`, and strict
   sparsity separation `(augSysMatrix θInv A).nnz ≤ 5 * m + 1 < m ^ 2 =
   (normEqMatrix θInv A).nnz` for all `m ≥ 6`.

## Main declarations

- `Papers.«arxiv-2508.04370».activeComplementarityMu`,
  `Papers.«arxiv-2508.04370».boxedComplementarityMu`,
  `Papers.«arxiv-2508.04370».activeComplementarityMu_pos`,
  `Papers.«arxiv-2508.04370».card_mul_activeComplementarityMu_eq_gap`,
  `Papers.«arxiv-2508.04370».maskVec`, `Papers.«arxiv-2508.04370».barrierCompRes`.
- `Papers.«arxiv-2508.04370».BigSysIdx`, `Papers.«arxiv-2508.04370».bigSystemMatrix`,
  `Papers.«arxiv-2508.04370».packBigVec`, `Papers.«arxiv-2508.04370».IsBigSystemSol`,
  `Papers.«arxiv-2508.04370».bigSystemMatrix_mulVec_packBigVec_eq_iff`.
- `Papers.«arxiv-2508.04370».thetaInv`, `Papers.«arxiv-2508.04370».activeThetaInv`,
  `Papers.«arxiv-2508.04370».thetaDiag`, `Papers.«arxiv-2508.04370».augSysMatrix`,
  `Papers.«arxiv-2508.04370».augRhs7`, `Papers.«arxiv-2508.04370».isBigSystemSol_iff_augSys`,
  `Papers.«arxiv-2508.04370».IsActiveBigSystemSol`,
  `Papers.«arxiv-2508.04370».activeAugRhs7`, `Papers.«arxiv-2508.04370».activeRecoverDxl`,
  `Papers.«arxiv-2508.04370».activeRecoverDxu`, `Papers.«arxiv-2508.04370».activeRecoverDzl`,
  `Papers.«arxiv-2508.04370».activeRecoverDzu`,
  `Papers.«arxiv-2508.04370».isActiveBigSystemSol_iff_augSys`.
- `Papers.«arxiv-2508.04370».normEqMatrix`, `Papers.«arxiv-2508.04370».normEqRhs8`,
  `Papers.«arxiv-2508.04370».recoverDx`, `Papers.«arxiv-2508.04370».augSysMatrix_mulVec_iff_normEq`,
  `Papers.«arxiv-2508.04370».posDef_normEqMatrix`, `Papers.«arxiv-2508.04370».isUnit_augSysMatrix`,
  `Papers.«arxiv-2508.04370».not_isUnit_augSysMatrix_of_not_injective`,
  `Papers.«arxiv-2508.04370».nnz_augSysMatrix_le`,
  `Papers.«arxiv-2508.04370».arrowDenseColMatrix`,
  `Papers.«arxiv-2508.04370».surjective_mulVec_arrowDenseColMatrix`,
  `Papers.«arxiv-2508.04370».posDef_normEqMatrix_arrowDenseColMatrix`,
  `Papers.«arxiv-2508.04370».isUnit_augSysMatrix_arrowDenseColMatrix`,
  `Papers.«arxiv-2508.04370».nnz_arrowDenseColMatrix`,
  `Papers.«arxiv-2508.04370».nnz_augSysMatrix_lt_nnz_normEqMatrix_arrowDenseCol`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`):
- Section 1 (Introduction, line 95) and Subsection 4.2 (Ordering and symbolic factorisation,
  line 311): dense-column fill-in in normal equations versus sparsity preservation in the augmented
  system.
- Section 3 (Interior point method, lines 166–235): unreduced `(5n + m) × (5n + m)` Newton system
  (Equation (5)), complementarity measure $\mu$, infinite-bound residual masking, reduction to the
  augmented system (Equation (6)), and further reduction to the normal equations (Equation (7)).
  Predictor–corrector superposition and Subsection 3.2 regularisation (Equation (8)) are formalized
  in `Papers.arxiv_2508_04370.Regularisation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### 1. Complementarity measure and active-bound residual masking -/

section ComplementarityAndMasking

/-- Active-bound complementarity measure
$\mu = \bigl(\sum_{i \in \mathcal{L}} x^l_i z^l_i + \sum_{i \in \mathcal{U}} x^u_i z^u_i\bigr) /
(|\mathcal{L}| + |\mathcal{U}|)$. -/
@[nolint defsWithUnderscore]
noncomputable def activeComplementarityMu {n : Type*}
    (L U : Finset n) (xl xu zl zu : n → ℝ) : ℝ :=
  ((∑ i ∈ L, xl i * zl i) + (∑ i ∈ U, xu i * zu i)) / ((L.card + U.card : ℕ) : ℝ)

lemma activeComplementarityMu_def {n : Type*} (L U : Finset n) (xl xu zl zu : n → ℝ) :
    activeComplementarityMu L U xl xu zl zu =
      ((∑ i ∈ L, xl i * zl i) + (∑ i ∈ U, xu i * zu i)) / ((L.card + U.card : ℕ) : ℝ) := by rfl

/-- Boxed complementarity measure $\mu = (x^{l\top} z^l + x^{u\top} z^u) / (2n)$ when all lower and
upper bounds are finite. -/
@[nolint defsWithUnderscore]
noncomputable def boxedComplementarityMu {n : Type*} [Fintype n] (xl xu zl zu : n → ℝ) : ℝ :=
  (xl ⬝ᵥ zl + xu ⬝ᵥ zu) / ((2 * Fintype.card n : ℕ) : ℝ)

lemma boxedComplementarityMu_def {n : Type*} [Fintype n] (xl xu zl zu : n → ℝ) :
    boxedComplementarityMu xl xu zl zu =
      (xl ⬝ᵥ zl + xu ⬝ᵥ zu) / ((2 * Fintype.card n : ℕ) : ℝ) := by rfl

/-- When all lower and upper bounds are active (`Finset.univ`), `activeComplementarityMu` coincides
with `boxedComplementarityMu`. -/
@[simp, grind =]
theorem activeComplementarityMu_univ_eq_boxed {n : Type*} [Fintype n] (xl xu zl zu : n → ℝ) :
    activeComplementarityMu Finset.univ Finset.univ xl xu zl zu =
      boxedComplementarityMu xl xu zl zu := by
  simp only [activeComplementarityMu, boxedComplementarityMu, dotProduct, Finset.card_univ, two_mul]

/-- Nonnegativity of `activeComplementarityMu` for nonnegative slacks and dual multipliers on the
active bound sets. -/
theorem activeComplementarityMu_nonneg {n : Type*} {L U : Finset n} {xl xu zl zu : n → ℝ}
    (hL : ∀ i ∈ L, 0 ≤ xl i ∧ 0 ≤ zl i) (hU : ∀ i ∈ U, 0 ≤ xu i ∧ 0 ≤ zu i) :
    0 ≤ activeComplementarityMu L U xl xu zl zu :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hL i hi).1 (hL i hi).2)
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hU i hi).1 (hU i hi).2)) (Nat.cast_nonneg _)

/-- Strict positivity of `activeComplementarityMu` on a nonempty variable set without free
variables whenever the active primal slacks and dual multipliers lie strictly in the interior. -/
theorem activeComplementarityMu_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {L U : Finset n} {xl xu zl zu : n → ℝ} (hfree : HasNoFreeVars L U)
    (hL : ∀ i ∈ L, 0 < xl i ∧ 0 < zl i) (hU : ∀ i ∈ U, 0 < xu i ∧ 0 < zu i) :
    0 < activeComplementarityMu L U xl xu zl zu := by
  have hden : (0 : ℝ) < ((L.card + U.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_hasNoFreeVars hfree)
  have hsumL : 0 ≤ ∑ i ∈ L, xl i * zl i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hL i hi).1.le (hL i hi).2.le
  have hsumU : 0 ≤ ∑ i ∈ U, xu i * zu i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hU i hi).1.le (hU i hi).2.le
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hnum : 0 < (∑ i ∈ L, xl i * zl i) + (∑ i ∈ U, xu i * zu i) := by
    rcases hasNoFreeVars_iff.mp hfree j₀ with hjL | hjU
    · have hp : 0 < ∑ i ∈ L, xl i * zl i :=
        Finset.sum_pos' (fun i hi ↦ mul_nonneg (hL i hi).1.le (hL i hi).2.le)
          ⟨j₀, hjL, mul_pos (hL j₀ hjL).1 (hL j₀ hjL).2⟩
      linarith
    · have hp : 0 < ∑ i ∈ U, xu i * zu i :=
        Finset.sum_pos' (fun i hi ↦ mul_nonneg (hU i hi).1.le (hU i hi).2.le)
          ⟨j₀, hjU, mul_pos (hU j₀ hjU).1 (hU j₀ hjU).2⟩
      linarith
  exact div_pos hnum hden

/-- Strict positivity of `boxedComplementarityMu` on a nonempty variable set when all slacks and
multipliers are strictly positive. -/
theorem boxedComplementarityMu_pos {n : Type*} [Fintype n] [Nonempty n] {xl xu zl zu : n → ℝ}
    (hxl : ∀ j, 0 < xl j) (hxu : ∀ j, 0 < xu j) (hzl : ∀ j, 0 < zl j) (hzu : ∀ j, 0 < zu j) :
    0 < boxedComplementarityMu xl xu zl zu := by
  classical
  rw [← activeComplementarityMu_univ_eq_boxed]
  exact activeComplementarityMu_pos (hasNoFreeVars_univ_left Finset.univ)
    (fun i _ ↦ ⟨hxl i, hzl i⟩) (fun i _ ↦ ⟨hxu i, hzu i⟩)

/-- Exact feasible duality-gap relation: on a nonempty variable set with no free variables,
$(|\mathcal{L}| + |\mathcal{U}|) \mu = c^\top x - f_{d,\mathrm{active}}$ for active-bound primal
and dual feasible points. -/
theorem card_mul_activeComplementarityMu_eq_gap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} (hfree : HasNoFreeVars L U)
    (hp : IsActivePrimalFeasible L U A b l u x xl xu)
    (hd : IsActiveDualFeasible L U A c y zl zu) :
    ((L.card + U.card : ℕ) : ℝ) * activeComplementarityMu L U xl xu zl zu =
      primalObj c x - activeDualObj L U b l u y zl zu := by
  have hden : ((L.card + U.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos_of_hasNoFreeVars hfree).ne'
  rw [activeComplementarityMu, mul_div_cancel₀ _ hden,
    primalObj_sub_activeDualObj_eq_of_feasible hp hd]

/-- Boxed feasible duality-gap relation: $2n \mu = c^\top x - (b^\top y + l^\top z^l - u^\top z^u)$
on a nonempty variable set. -/
theorem card_mul_boxedComplementarityMu_eq_gap {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu) (hd : IsInternalDualFeasible A c y zl zu) :
    ((2 * Fintype.card n : ℕ) : ℝ) * boxedComplementarityMu xl xu zl zu =
      primalObj c x - dualObj b l u y zl zu := by
  have hden : ((2 * Fintype.card n : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Fintype.card_ne_zero
  rw [boxedComplementarityMu, mul_div_cancel₀ _ hden,
    primalObj_sub_dualObj_eq_of_feasible hp hd]

/-- Active-set vector masking operator setting entries outside `S` to zero, modeling the zeroing of
bound and complementarity residuals at infinite bounds. -/
@[nolint defsWithUnderscore]
noncomputable def maskVec {n : Type*} (S : Finset n) (v : n → ℝ) : n → ℝ :=
  fun j ↦ @ite ℝ (j ∈ S) (Classical.propDecidable (j ∈ S)) (v j) 0

lemma maskVec_def {n : Type*} (S : Finset n) (v : n → ℝ) (j : n) :
    maskVec S v j = @ite ℝ (j ∈ S) (Classical.propDecidable (j ∈ S)) (v j) 0 := by rfl

@[simp, grind =]
lemma maskVec_apply_of_mem {n : Type*} {S : Finset n} {v : n → ℝ} {j : n} (hj : j ∈ S) :
    maskVec S v j = v j := by simp [maskVec, hj]

@[simp, grind =]
lemma maskVec_apply_of_notMem {n : Type*} {S : Finset n} {v : n → ℝ} {j : n} (hj : j ∉ S) :
    maskVec S v j = 0 := by simp [maskVec, hj]

@[simp, grind =]
lemma maskVec_univ {n : Type*} [Fintype n] (v : n → ℝ) : maskVec Finset.univ v = v := by
  ext j; simp [maskVec]

@[simp, grind =]
lemma maskVec_empty {n : Type*} (v : n → ℝ) : maskVec ∅ v = 0 := by
  ext j; simp [maskVec]

@[simp, grind =]
lemma maskVec_idem {n : Type*} (S : Finset n) (v : n → ℝ) :
    maskVec S (maskVec S v) = maskVec S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

/-- Perturbed barrier complementarity residual $\sigma \mu e - X^B Z^B e$ with coordinatewise form
$j \mapsto \sigma \mu - x^B_j z^B_j$. -/
@[nolint defsWithUnderscore]
def barrierCompRes {n : Type*} (σ μ : ℝ) (xB zB : n → ℝ) : n → ℝ :=
  fun j ↦ σ * μ - xB j * zB j

lemma barrierCompRes_def {n : Type*} (σ μ : ℝ) (xB zB : n → ℝ) :
    barrierCompRes σ μ xB zB = fun j ↦ σ * μ - xB j * zB j := by rfl

@[simp, grind =]
lemma barrierCompRes_apply {n : Type*} (σ μ : ℝ) (xB zB : n → ℝ) (j : n) :
    barrierCompRes σ μ xB zB j = σ * μ - xB j * zB j := by rfl

/-- Masked lower/upper bound and barrier complementarity residuals vanish outside `L` / `U` and
reduce to unmasked residuals at `Finset.univ`. -/
theorem masked_residuals_outside_and_univ {n : Type*} [Fintype n] {L U : Finset n}
    (σ μ : ℝ) (l u x xl xu zl zu : n → ℝ) :
    (∀ j ∉ L, maskVec L (lowerBoundRes l x xl) j = 0 ∧
      maskVec L (barrierCompRes σ μ xl zl) j = 0) ∧
    (∀ j ∉ U, maskVec U (upperBoundRes u x xu) j = 0 ∧
      maskVec U (barrierCompRes σ μ xu zu) j = 0) ∧
    maskVec Finset.univ (lowerBoundRes l x xl) = lowerBoundRes l x xl ∧
    maskVec Finset.univ (upperBoundRes u x xu) = upperBoundRes u x xu ∧
    maskVec Finset.univ (barrierCompRes σ μ xl zl) = barrierCompRes σ μ xl zl ∧
    maskVec Finset.univ (barrierCompRes σ μ xu zu) = barrierCompRes σ μ xu zu :=
  ⟨fun _ hj ↦ ⟨maskVec_apply_of_notMem hj, maskVec_apply_of_notMem hj⟩,
    fun _ hj ↦ ⟨maskVec_apply_of_notMem hj, maskVec_apply_of_notMem hj⟩,
    maskVec_univ _, maskVec_univ _, maskVec_univ _, maskVec_univ _⟩

/-- Active-bound primal feasibility is equivalent to vanishing of `primalEqRes`, masked
`lowerBoundRes` on `L`, and masked `upperBoundRes` on `U`, together with nonnegativity of active
slacks. -/
theorem isActivePrimalFeasible_iff_masked_residuals {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ} :
    IsActivePrimalFeasible L U A b l u x xl xu ↔
      primalEqRes A b x = 0 ∧ maskVec L (lowerBoundRes l x xl) = 0 ∧
      maskVec U (upperBoundRes u x xu) = 0 ∧ (∀ j ∈ L, 0 ≤ xl j) ∧ (∀ j ∈ U, 0 ≤ xu j) := by
  constructor
  · intro hp
    rw [primalEqRes_def]
    refine ⟨sub_eq_zero.mpr hp.mulVec_eq.symm, ?_, ?_, fun j hj ↦ hp.xl_nonneg hj,
      fun j hj ↦ hp.xu_nonneg hj⟩
    · ext j; by_cases hj : j ∈ L
      · simp [hj, lowerBoundRes_apply]; linarith [hp.sub_eq hj]
      · simp [hj]
    · ext j; by_cases hj : j ∈ U
      · simp [hj, upperBoundRes_apply]; linarith [hp.add_eq hj]
      · simp [hj]
  · rintro ⟨hr1, hr2, hr3, hxl, hxu⟩
    rw [primalEqRes_def] at hr1
    rw [isActivePrimalFeasible_iff]
    refine ⟨(sub_eq_zero.mp hr1).symm, fun j hj ↦ ⟨?_, hxl j hj⟩, fun j hj ↦ ⟨?_, hxu j hj⟩⟩
    · have h2 := congr_fun hr2 j
      simp only [maskVec_apply_of_mem hj, lowerBoundRes_apply, Pi.zero_apply] at h2; linarith
    · have h3 := congr_fun hr3 j
      simp only [maskVec_apply_of_mem hj, upperBoundRes_apply, Pi.zero_apply] at h3; linarith

end ComplementarityAndMasking

/-! ### 2. Unreduced `(5n + m) × (5n + m)` Newton system -/

section BigSystem

/-- Six-block index sum `m ⊕ (n ⊕ (n ⊕ (n ⊕ (n ⊕ n))))` of cardinality `5n + m` for the unreduced
interior-point Newton system. -/
@[nolint defsWithUnderscore]
abbrev BigSysIdx (m n : Type*) : Type _ :=
  m ⊕ (n ⊕ (n ⊕ (n ⊕ (n ⊕ n))))

/-- Cardinality of `BigSysIdx m n` equals `5 * Fintype.card n + Fintype.card m`. -/
theorem card_bigSysIdx (m n : Type*) [Fintype m] [Fintype n] :
    Fintype.card (BigSysIdx m n) = 5 * Fintype.card n + Fintype.card m := by
  simp only [BigSysIdx, Fintype.card_sum]
  omega

/-- Pack one `m`-vector and five `n`-vectors into `BigSysIdx m n → ℝ` (used for right-hand side
`(r₁, r₂, r₃, r₄, r₅, r₆)` and Newton step `(Δy, Δx, Δx^l, Δx^u, Δz^l, Δz^u)`). -/
@[nolint defsWithUnderscore]
def packBigVec {m n : Type*}
    (v0 : m → ℝ) (v1 v2 v3 v4 v5 : n → ℝ) : BigSysIdx m n → ℝ :=
  Sum.elim v0 (Sum.elim v1 (Sum.elim v2 (Sum.elim v3 (Sum.elim v4 v5))))

lemma packBigVec_def {m n : Type*}
    (v0 : m → ℝ) (v1 v2 v3 v4 v5 : n → ℝ) :
    packBigVec v0 v1 v2 v3 v4 v5 =
      Sum.elim v0 (Sum.elim v1 (Sum.elim v2 (Sum.elim v3 (Sum.elim v4 v5)))) := by rfl

@[simp, grind =]
lemma packBigVec_eq_iff {m n : Type*}
    {v0 v0' : m → ℝ} {v1 v1' v2 v2' v3 v3' v4 v4' v5 v5' : n → ℝ} :
    packBigVec v0 v1 v2 v3 v4 v5 = packBigVec v0' v1' v2' v3' v4' v5' ↔
      v0 = v0' ∧ v1 = v1' ∧ v2 = v2' ∧ v3 = v3' ∧ v4 = v4' ∧ v5 = v5' := by
  simp only [packBigVec, Sum.elim_eq_iff]

/-- Unreduced `(5n + m) × (5n + m)` Newton matrix on `BigSysIdx m n`. Because `BigSysIdx`
orders its first two blocks `(m, n)`, `packBigVec dy dx dxl dxu dzl dzu` swaps the first two
column blocks relative to Eq. (5)'s `(Δx, Δy, Δx^l, Δx^u, Δz^l, Δz^u)` display order while
representing the exact same linear system, mapping `packBigVec dy dx dxl dxu dzl dzu` to
`packBigVec (A *ᵥ dx) (dx - dxl) (dx + dxu) (Aᵀ *ᵥ dy + dzl - dzu) (Z^l dxl + X^l dzl)
  (Z^u dxu + X^u dzu)`, as certified by `bigSystemMatrix_mulVec_packBigVec_eq_iff`. -/
@[nolint defsWithUnderscore]
def bigSystemMatrix {m n : Type*} [DecidableEq n]
    (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ) :
    Matrix (BigSysIdx m n) (BigSysIdx m n) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl i, Sum.inr (Sum.inl j) => A i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
        if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), Sum.inl i => A i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) => if i = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))),
      Sum.inr (Sum.inr (Sum.inl j)) => if i = j then zl i else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => if i = j then xl i else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => if i = j then zu i else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) => if i = j then xu i else 0
    | _, _ => 0

/-- Exact action of `bigSystemMatrix` on a packed Newton direction `packBigVec`. -/
theorem bigSystemMatrix_mulVec_packBigVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    bigSystemMatrix A xl xu zl zu *ᵥ packBigVec dy dx dxl dxu dzl dzu =
      packBigVec
        (A *ᵥ dx)
        (dx - dxl)
        (dx + dxu)
        (Aᵀ *ᵥ dy + dzl - dzu)
        (fun j ↦ zl j * dxl j + xl j * dzl j)
        (fun j ↦ zu j * dxu j + xu j * dzu j) := by
  ext row
  rcases row with i | (j | (j | (j | (j | j))))
  · simp [bigSystemMatrix, packBigVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp only [bigSystemMatrix, packBigVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero, ite_mul, one_mul, neg_one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.sub_apply]
    ring
  · simp only [bigSystemMatrix, packBigVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply]
  · simp only [bigSystemMatrix, packBigVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      ite_mul, one_mul, neg_one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply,
      Pi.sub_apply, Matrix.transpose_apply]
    ring
  · simp only [bigSystemMatrix, packBigVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [bigSystemMatrix, packBigVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Structured six-equation solution predicate for the unreduced `(5n + m) × (5n + m)`
interior-point Newton system with right-hand side blocks `(r₁, r₂, r₃, r₄, r₅, r₆)`. -/
@[nolint defsWithUnderscore]
def IsBigSystemSol {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) : Prop :=
  A *ᵥ dx = r1 ∧
  dx - dxl = r2 ∧
  dx + dxu = r3 ∧
  Aᵀ *ᵥ dy + dzl - dzu = r4 ∧
  (fun j ↦ zl j * dxl j + xl j * dzl j) = r5 ∧
  (fun j ↦ zu j * dxu j + xu j * dzu j) = r6

lemma isBigSystemSol_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    IsBigSystemSol A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu ↔
      A *ᵥ dx = r1 ∧ dx - dxl = r2 ∧ dx + dxu = r3 ∧ Aᵀ *ᵥ dy + dzl - dzu = r4 ∧
      (fun j ↦ zl j * dxl j + xl j * dzl j) = r5 ∧
      (fun j ↦ zu j * dxu j + xu j * dzu j) = r6 := Iff.rfl

/-- Exact equivalence between the `(5n + m) × (5n + m)` matrix-vector Newton equation and the
six-block linear system `IsBigSystemSol`. -/
theorem bigSystemMatrix_mulVec_packBigVec_eq_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n]
    (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    bigSystemMatrix A xl xu zl zu *ᵥ packBigVec dy dx dxl dxu dzl dzu =
      packBigVec r1 r2 r3 r4 r5 r6 ↔
      IsBigSystemSol A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu := by
  rw [bigSystemMatrix_mulVec_packBigVec, packBigVec_eq_iff, isBigSystemSol_def]

end BigSystem

/-! ### 3. Augmented system and exact slack/multiplier elimination -/

section AugmentedSystem

/-- Inverse barrier scaling vector $\Theta_{jj}^{-1} = z^l_j / x^l_j + z^u_j / x^u_j$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaInv {n : Type*} (xl xu zl zu : n → ℝ) : n → ℝ :=
  fun j ↦ zl j / xl j + zu j / xu j

lemma thetaInv_def {n : Type*} (xl xu zl zu : n → ℝ) :
    thetaInv xl xu zl zu = fun j ↦ zl j / xl j + zu j / xu j := by rfl

@[simp, grind =]
lemma thetaInv_apply {n : Type*} (xl xu zl zu : n → ℝ) (j : n) :
    thetaInv xl xu zl zu j = zl j / xl j + zu j / xu j := by rfl

/-- Coordinatewise nonnegativity of `thetaInv` for nonnegative slacks and multipliers. -/
theorem thetaInv_nonneg {n : Type*} {xl xu zl zu : n → ℝ} {j : n}
    (hxl : 0 ≤ xl j) (hxu : 0 ≤ xu j) (hzl : 0 ≤ zl j) (hzu : 0 ≤ zu j) :
    0 ≤ thetaInv xl xu zl zu j :=
  add_nonneg (div_nonneg hzl hxl) (div_nonneg hzu hxu)

/-- Coordinatewise strict positivity of `thetaInv` for strictly positive interior slacks and
multipliers. -/
theorem thetaInv_pos {n : Type*} {xl xu zl zu : n → ℝ} {j : n}
    (hxl : 0 < xl j) (hxu : 0 < xu j) (hzl : 0 < zl j) (hzu : 0 < zu j) :
    0 < thetaInv xl xu zl zu j :=
  add_pos (div_pos hzl hxl) (div_pos hzu hxu)

/-- Active-bound inverse barrier scaling vector setting lower contributions outside `L` and upper
contributions outside `U` to zero. -/
@[nolint defsWithUnderscore]
noncomputable def activeThetaInv {n : Type*}
    (L U : Finset n) (xl xu zl zu : n → ℝ) : n → ℝ :=
  fun j ↦ maskVec L (fun i ↦ zl i / xl i) j + maskVec U (fun i ↦ zu i / xu i) j

lemma activeThetaInv_def {n : Type*} (L U : Finset n) (xl xu zl zu : n → ℝ) :
    activeThetaInv L U xl xu zl zu =
      fun j ↦ maskVec L (fun i ↦ zl i / xl i) j + maskVec U (fun i ↦ zu i / xu i) j := by rfl

@[simp, grind =]
lemma activeThetaInv_univ_eq_thetaInv {n : Type*} [Fintype n] (xl xu zl zu : n → ℝ) :
    activeThetaInv Finset.univ Finset.univ xl xu zl zu = thetaInv xl xu zl zu := by
  ext j; simp [activeThetaInv, thetaInv]

/-- When $z^l$ vanishes outside `L` and $z^u$ vanishes outside `U`, `activeThetaInv` coincides
identically with `thetaInv`. -/
theorem activeThetaInv_eq_thetaInv_of_zero_outside {n : Type*}
    {L U : Finset n} {xl xu zl zu : n → ℝ}
    (hzl : ∀ j, j ∉ L → zl j = 0) (hzu : ∀ j, j ∉ U → zu j = 0) :
    activeThetaInv L U xl xu zl zu = thetaInv xl xu zl zu := by
  ext j
  by_cases hjL : j ∈ L <;> by_cases hjU : j ∈ U <;>
    simp [activeThetaInv, thetaInv, hjL, hjU, hzl j, hzu j]

/-- Under `HasNoFreeVars L U` and strict interiority on the active bound sets `L` and `U`,
`activeThetaInv` is strictly positive at every variable `j`. -/
theorem activeThetaInv_pos {n : Type*} [Fintype n] [DecidableEq n]
    {L U : Finset n} {xl xu zl zu : n → ℝ}
    (hfree : HasNoFreeVars L U)
    (hL : ∀ j ∈ L, 0 < xl j ∧ 0 < zl j)
    (hU : ∀ j ∈ U, 0 < xu j ∧ 0 < zu j) (j : n) :
    0 < activeThetaInv L U xl xu zl zu j := by
  have h1 : 0 ≤ maskVec L (fun i ↦ zl i / xl i) j := by
    by_cases hjL : j ∈ L
    · simp [hjL, div_nonneg (hL j hjL).2.le (hL j hjL).1.le]
    · simp [hjL]
  have h2 : 0 ≤ maskVec U (fun i ↦ zu i / xu i) j := by
    by_cases hjU : j ∈ U
    · simp [hjU, div_nonneg (hU j hjU).2.le (hU j hjU).1.le]
    · simp [hjU]
  rcases hasNoFreeVars_iff.mp hfree j with hjL | hjU
  · have hp1 : 0 < maskVec L (fun i ↦ zl i / xl i) j := by
      rw [maskVec_apply_of_mem hjL]; exact div_pos (hL j hjL).2 (hL j hjL).1
    simp only [activeThetaInv]; linarith
  · have hp2 : 0 < maskVec U (fun i ↦ zu i / xu i) j := by
      rw [maskVec_apply_of_mem hjU]; exact div_pos (hU j hjU).2 (hU j hjU).1
    simp only [activeThetaInv]; linarith

/-- Primal barrier scaling vector $\Theta_{jj} = (\Theta_{jj}^{-1})^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaDiag {n : Type*} (θInv : n → ℝ) : n → ℝ :=
  fun j ↦ (θInv j)⁻¹

lemma thetaDiag_def {n : Type*} (θInv : n → ℝ) : thetaDiag θInv = fun j ↦ (θInv j)⁻¹ := by rfl

@[simp, grind =]
lemma thetaDiag_apply {n : Type*} (θInv : n → ℝ) (j : n) : thetaDiag θInv j = (θInv j)⁻¹ := by rfl

/-- Strict positivity of `thetaDiag` when `θInv` is strictly positive. -/
theorem thetaDiag_pos {n : Type*} {θInv : n → ℝ} {j : n} (h : 0 < θInv j) :
    0 < thetaDiag θInv j := inv_pos.mpr h

/-- Symmetric `(n + m) × (n + m)` augmented-system matrix `[[-diagonal θInv, Aᵀ], [A, 0]]`. -/
@[nolint defsWithUnderscore]
def augSysMatrix {m n : Type*} [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (-Matrix.diagonal θInv) Aᵀ A 0

lemma augSysMatrix_def {m n : Type*} [DecidableEq n] (θInv : n → ℝ) (A : Matrix m n ℝ) :
    augSysMatrix θInv A = Matrix.fromBlocks (-Matrix.diagonal θInv) Aᵀ A 0 := by rfl

lemma augSysMatrix_eq_quasiDefBlock {m n : Type*} [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) :
    augSysMatrix θInv A = quasiDefBlock (-Matrix.diagonal θInv) A 0 := by
  rw [augSysMatrix_def, quasiDefBlock_def]

/-- Symmetry of `augSysMatrix θInv A`. -/
theorem isSymm_augSysMatrix {m n : Type*} [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) : (augSysMatrix θInv A).IsSymm := by
  rw [augSysMatrix_eq_quasiDefBlock, isSymm_quasiDefBlock_iff]
  exact ⟨Matrix.IsSymm.ext fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm],
    Matrix.isSymm_zero⟩

@[simp, grind =]
lemma augSysMatrix_mulVec_elim {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (dx : n → ℝ) (dy : m → ℝ) :
    augSysMatrix θInv A *ᵥ Sum.elim dx dy =
      Sum.elim (fun j ↦ -θInv j * dx j + (Aᵀ *ᵥ dy) j) (A *ᵥ dx) := by
  rw [augSysMatrix, Matrix.fromBlocks_mulVec]
  congr 1
  · ext j; simp [Matrix.mulVec_diagonal]
  · simp

/-- Reduced right-hand side vector
$r_7 = r_4 - (X^l)^{-1}(r_5 + Z^l r_2) + (X^u)^{-1}(r_6 - Z^u r_3)$ for the augmented system. -/
@[nolint defsWithUnderscore]
noncomputable def augRhs7 {n : Type*} (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) : n → ℝ :=
  fun j ↦ r4 j - (xl j)⁻¹ * (r5 j + zl j * r2 j) + (xu j)⁻¹ * (r6 j - zu j * r3 j)

lemma augRhs7_def {n : Type*} (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) :
    augRhs7 xl xu zl zu r2 r3 r4 r5 r6 =
      fun j ↦ r4 j - (xl j)⁻¹ * (r5 j + zl j * r2 j) + (xu j)⁻¹ * (r6 j - zu j * r3 j) := by rfl

@[simp, grind =]
lemma augRhs7_apply {n : Type*} (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) (j : n) :
    augRhs7 xl xu zl zu r2 r3 r4 r5 r6 j =
      r4 j - (xl j)⁻¹ * (r5 j + zl j * r2 j) + (xu j)⁻¹ * (r6 j - zu j * r3 j) := by rfl

/-- Lower primal slack step recovery $\Delta x^l = \Delta x - r_2$. -/
@[nolint defsWithUnderscore]
def recoverDxl {n : Type*} (dx r2 : n → ℝ) : n → ℝ := dx - r2

lemma recoverDxl_def {n : Type*} (dx r2 : n → ℝ) : recoverDxl dx r2 = dx - r2 := by rfl

@[simp, grind =]
lemma recoverDxl_apply {n : Type*} (dx r2 : n → ℝ) (j : n) :
    recoverDxl dx r2 j = dx j - r2 j := by rfl

/-- Upper primal slack step recovery $\Delta x^u = r_3 - \Delta x$. -/
@[nolint defsWithUnderscore]
def recoverDxu {n : Type*} (dx r3 : n → ℝ) : n → ℝ := r3 - dx

lemma recoverDxu_def {n : Type*} (dx r3 : n → ℝ) : recoverDxu dx r3 = r3 - dx := by rfl

@[simp, grind =]
lemma recoverDxu_apply {n : Type*} (dx r3 : n → ℝ) (j : n) :
    recoverDxu dx r3 j = r3 j - dx j := by rfl

/-- Lower dual multiplier step recovery $\Delta z^l = (X^l)^{-1}(r_5 - Z^l \Delta x^l)$. -/
@[nolint defsWithUnderscore]
noncomputable def recoverDzl {n : Type*} (xl zl dxl r5 : n → ℝ) : n → ℝ :=
  fun j ↦ (xl j)⁻¹ * (r5 j - zl j * dxl j)

lemma recoverDzl_def {n : Type*} (xl zl dxl r5 : n → ℝ) :
    recoverDzl xl zl dxl r5 = fun j ↦ (xl j)⁻¹ * (r5 j - zl j * dxl j) := by rfl

@[simp, grind =]
lemma recoverDzl_apply {n : Type*} (xl zl dxl r5 : n → ℝ) (j : n) :
    recoverDzl xl zl dxl r5 j = (xl j)⁻¹ * (r5 j - zl j * dxl j) := by rfl

/-- Upper dual multiplier step recovery $\Delta z^u = (X^u)^{-1}(r_6 - Z^u \Delta x^u)$. -/
@[nolint defsWithUnderscore]
noncomputable def recoverDzu {n : Type*} (xu zu dxu r6 : n → ℝ) : n → ℝ :=
  fun j ↦ (xu j)⁻¹ * (r6 j - zu j * dxu j)

lemma recoverDzu_def {n : Type*} (xu zu dxu r6 : n → ℝ) :
    recoverDzu xu zu dxu r6 = fun j ↦ (xu j)⁻¹ * (r6 j - zu j * dxu j) := by rfl

@[simp, grind =]
lemma recoverDzu_apply {n : Type*} (xu zu dxu r6 : n → ℝ) (j : n) :
    recoverDzu xu zu dxu r6 j = (xu j)⁻¹ * (r6 j - zu j * dxu j) := by rfl

/-- **Exact bidirectional reduction to the augmented system**: whenever all primal slacks are
nonzero (`∀ j, xl j ≠ 0` and `∀ j, xu j ≠ 0`), solving `IsBigSystemSol` is equivalent to solving
the `(n + m) × (n + m)` augmented system together with the four closed-form recovery equations. -/
theorem isBigSystemSol_iff_augSys {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {xl xu zl zu : n → ℝ}
    (hxl : ∀ j, xl j ≠ 0) (hxu : ∀ j, xu j ≠ 0)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    IsBigSystemSol A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu ↔
      augSysMatrix (thetaInv xl xu zl zu) A *ᵥ Sum.elim dx dy =
        Sum.elim (augRhs7 xl xu zl zu r2 r3 r4 r5 r6) r1 ∧
      dxl = recoverDxl dx r2 ∧
      dxu = recoverDxu dx r3 ∧
      dzl = recoverDzl xl zl dxl r5 ∧
      dzu = recoverDzu xu zu dxu r6 := by
  rw [isBigSystemSol_def, augSysMatrix_mulVec_elim, Sum.elim_eq_iff]
  constructor
  · rintro ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩
    have hdxl : dxl = recoverDxl dx r2 := by
      ext j; have h := congr_fun hr2 j
      simp only [Pi.sub_apply, recoverDxl_apply] at h ⊢; linarith
    have hdxu : dxu = recoverDxu dx r3 := by
      ext j; have h := congr_fun hr3 j
      simp only [Pi.add_apply, recoverDxu_apply] at h ⊢; linarith
    have hdzl : dzl = recoverDzl xl zl dxl r5 := by
      ext j; have h := congr_fun hr5 j; have hxlj := hxl j
      simp only [recoverDzl_apply]; field_simp [hxlj]; linarith
    have hdzu : dzu = recoverDzu xu zu dxu r6 := by
      ext j; have h := congr_fun hr6 j; have hxuj := hxu j
      simp only [recoverDzu_apply]; field_simp [hxuj]; linarith
    refine ⟨⟨?_, hr1⟩, hdxl, hdxu, hdzl, hdzu⟩
    ext j
    have h4 := congr_fun hr4 j
    simp only [Pi.add_apply, Pi.sub_apply] at h4
    have hlj : dzl j = (xl j)⁻¹ * (r5 j - zl j * (dx j - r2 j)) := by simp [hdzl, hdxl]
    have huj : dzu j = (xu j)⁻¹ * (r6 j - zu j * (r3 j - dx j)) := by simp [hdzu, hdxu]
    have hxlj := hxl j; have hxuj := hxu j
    simp only [thetaInv_apply, augRhs7_apply]
    rw [hlj, huj] at h4
    field_simp [hxlj, hxuj] at h4 ⊢
    linarith
  · rintro ⟨⟨haug1, hr1⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨hr1, by ext j; simp, by ext j; simp, ?_, ?_, ?_⟩
    · ext j
      have h1 := congr_fun haug1 j
      have hxlj := hxl j; have hxuj := hxu j
      simp only [thetaInv_apply, augRhs7_apply] at h1
      simp only [Pi.add_apply, Pi.sub_apply, recoverDzl_apply, recoverDxl_apply,
        recoverDzu_apply, recoverDxu_apply]
      field_simp [hxlj, hxuj] at h1 ⊢
      linarith
    · ext j; have hxlj := hxl j; simp only [recoverDzl_apply, recoverDxl_apply]
      field_simp [hxlj]; ring
    · ext j; have hxuj := hxu j; simp only [recoverDzu_apply, recoverDxu_apply]
      field_simp [hxuj]; ring

/-- Active-bound masked solution predicate for the unreduced `(5n + m) × (5n + m)` Newton system:
entries of `r2`, `r5`, `zl`, `dzl` outside `L` (infinite lower bounds) and of `r3`, `r6`, `zu`,
`dzu` outside `U` (infinite upper bounds) are ignored and treated as zero (`dxl j = dx j` and
`dzl j = 0` for `j ∉ L`; `dxu j = -dx j` and `dzu j = 0` for `j ∉ U`). -/
@[nolint defsWithUnderscore]
def IsActiveBigSystemSol {m n : Type*} [Fintype m] [Fintype n]
    (L U : Finset n) (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) : Prop :=
  A *ᵥ dx = r1 ∧
  dx - dxl = maskVec L r2 ∧
  dx + dxu = maskVec U r3 ∧
  Aᵀ *ᵥ dy + dzl - dzu = r4 ∧
  (∀ j, @ite Prop (j ∈ L) (Classical.propDecidable (j ∈ L))
    (zl j * dxl j + xl j * dzl j = r5 j) (dzl j = 0)) ∧
  (∀ j, @ite Prop (j ∈ U) (Classical.propDecidable (j ∈ U))
    (zu j * dxu j + xu j * dzu j = r6 j) (dzu j = 0))

lemma isActiveBigSystemSol_def {m n : Type*} [Fintype m] [Fintype n]
    (L U : Finset n) (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    IsActiveBigSystemSol L U A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu ↔
      A *ᵥ dx = r1 ∧
      dx - dxl = maskVec L r2 ∧
      dx + dxu = maskVec U r3 ∧
      Aᵀ *ᵥ dy + dzl - dzu = r4 ∧
      (∀ j, @ite Prop (j ∈ L) (Classical.propDecidable (j ∈ L))
        (zl j * dxl j + xl j * dzl j = r5 j) (dzl j = 0)) ∧
      (∀ j, @ite Prop (j ∈ U) (Classical.propDecidable (j ∈ U))
        (zu j * dxu j + xu j * dzu j = r6 j) (dzu j = 0)) := Iff.rfl

/-- When all lower and upper bounds are active (`Finset.univ`), `IsActiveBigSystemSol` coincides
with `IsBigSystemSol`. -/
@[simp, grind =]
theorem isActiveBigSystemSol_univ_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (xl xu zl zu : n → ℝ)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    IsActiveBigSystemSol Finset.univ Finset.univ A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl
        dzu ↔
      IsBigSystemSol A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu := by
  simp [isActiveBigSystemSol_def, isBigSystemSol_def, funext_iff]

/-- Active-bound reduced right-hand side vector `r_7` zeroing lower bound/complementarity terms
outside `L` and upper bound/complementarity terms outside `U`. -/
@[nolint defsWithUnderscore]
noncomputable def activeAugRhs7 {n : Type*}
    (L U : Finset n) (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) : n → ℝ :=
  fun j ↦
    r4 j - maskVec L (fun i ↦ (xl i)⁻¹ * (r5 i + zl i * r2 i)) j +
      maskVec U (fun i ↦ (xu i)⁻¹ * (r6 i - zu i * r3 i)) j

lemma activeAugRhs7_def {n : Type*}
    (L U : Finset n) (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) :
    activeAugRhs7 L U xl xu zl zu r2 r3 r4 r5 r6 =
      fun j ↦
        r4 j - maskVec L (fun i ↦ (xl i)⁻¹ * (r5 i + zl i * r2 i)) j +
          maskVec U (fun i ↦ (xu i)⁻¹ * (r6 i - zu i * r3 i)) j := by rfl

@[simp, grind =]
lemma activeAugRhs7_apply {n : Type*}
    (L U : Finset n) (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) (j : n) :
    activeAugRhs7 L U xl xu zl zu r2 r3 r4 r5 r6 j =
      r4 j - maskVec L (fun i ↦ (xl i)⁻¹ * (r5 i + zl i * r2 i)) j +
        maskVec U (fun i ↦ (xu i)⁻¹ * (r6 i - zu i * r3 i)) j := by rfl

@[simp, grind =]
lemma activeAugRhs7_univ_eq_augRhs7 {n : Type*} [Fintype n]
    (xl xu zl zu r2 r3 r4 r5 r6 : n → ℝ) :
    activeAugRhs7 Finset.univ Finset.univ xl xu zl zu r2 r3 r4 r5 r6 =
      augRhs7 xl xu zl zu r2 r3 r4 r5 r6 := by
  ext j; simp [activeAugRhs7, augRhs7]

/-- Active-bound lower primal slack step recovery (`dx - r2` on `L`, `dx` outside `L`). -/
@[nolint defsWithUnderscore]
noncomputable def activeRecoverDxl {n : Type*} (L : Finset n) (dx r2 : n → ℝ) : n → ℝ :=
  recoverDxl dx (maskVec L r2)

lemma activeRecoverDxl_def {n : Type*} (L : Finset n) (dx r2 : n → ℝ) :
    activeRecoverDxl L dx r2 = recoverDxl dx (maskVec L r2) := by rfl

@[simp, grind =]
lemma activeRecoverDxl_apply {n : Type*} (L : Finset n) (dx r2 : n → ℝ) (j : n) :
    activeRecoverDxl L dx r2 j = dx j - maskVec L r2 j := by rfl

/-- Active-bound upper primal slack step recovery (`r3 - dx` on `U`, `-dx` outside `U`). -/
@[nolint defsWithUnderscore]
noncomputable def activeRecoverDxu {n : Type*} (U : Finset n) (dx r3 : n → ℝ) : n → ℝ :=
  recoverDxu dx (maskVec U r3)

lemma activeRecoverDxu_def {n : Type*} (U : Finset n) (dx r3 : n → ℝ) :
    activeRecoverDxu U dx r3 = recoverDxu dx (maskVec U r3) := by rfl

@[simp, grind =]
lemma activeRecoverDxu_apply {n : Type*} (U : Finset n) (dx r3 : n → ℝ) (j : n) :
    activeRecoverDxu U dx r3 j = maskVec U r3 j - dx j := by rfl

/-- Active-bound lower dual multiplier step recovery (`(xl j)⁻¹ * (r5 j - zl j * dxl j)` on `L`,
and `0` outside `L`). -/
@[nolint defsWithUnderscore]
noncomputable def activeRecoverDzl {n : Type*}
    (L : Finset n) (xl zl dxl r5 : n → ℝ) : n → ℝ :=
  maskVec L (recoverDzl xl zl dxl r5)

lemma activeRecoverDzl_def {n : Type*} (L : Finset n) (xl zl dxl r5 : n → ℝ) :
    activeRecoverDzl L xl zl dxl r5 = maskVec L (recoverDzl xl zl dxl r5) := by rfl

@[simp, grind =]
lemma activeRecoverDzl_apply {n : Type*} (L : Finset n) (xl zl dxl r5 : n → ℝ) (j : n) :
    activeRecoverDzl L xl zl dxl r5 j =
      maskVec L (fun i ↦ (xl i)⁻¹ * (r5 i - zl i * dxl i)) j := by rfl

/-- Active-bound upper dual multiplier step recovery (`(xu j)⁻¹ * (r6 j - zu j * dxu j)` on `U`,
and `0` outside `U`). -/
@[nolint defsWithUnderscore]
noncomputable def activeRecoverDzu {n : Type*}
    (U : Finset n) (xu zu dxu r6 : n → ℝ) : n → ℝ :=
  maskVec U (recoverDzu xu zu dxu r6)

lemma activeRecoverDzu_def {n : Type*} (U : Finset n) (xu zu dxu r6 : n → ℝ) :
    activeRecoverDzu U xu zu dxu r6 = maskVec U (recoverDzu xu zu dxu r6) := by rfl

@[simp, grind =]
lemma activeRecoverDzu_apply {n : Type*} (U : Finset n) (xu zu dxu r6 : n → ℝ) (j : n) :
    activeRecoverDzu U xu zu dxu r6 j =
      maskVec U (fun i ↦ (xu i)⁻¹ * (r6 i - zu i * dxu i)) j := by rfl

/-- **Exact bidirectional reduction from the active-bound Newton system to the augmented system**:
whenever active primal slacks are nonzero (`∀ j ∈ L, xl j ≠ 0` and `∀ j ∈ U, xu j ≠ 0`), solving
`IsActiveBigSystemSol` is equivalent to solving the `(n + m) × (n + m)` augmented system with
`activeThetaInv` and `activeAugRhs7` together with the four active-bound recovery equations. -/
theorem isActiveBigSystemSol_iff_augSys {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {L U : Finset n} {A : Matrix m n ℝ} {xl xu zl zu : n → ℝ}
    (hxl : ∀ j ∈ L, xl j ≠ 0) (hxu : ∀ j ∈ U, xu j ≠ 0)
    (r1 : m → ℝ) (r2 r3 r4 r5 r6 : n → ℝ)
    (dx : n → ℝ) (dy : m → ℝ) (dxl dxu dzl dzu : n → ℝ) :
    IsActiveBigSystemSol L U A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu ↔
      augSysMatrix (activeThetaInv L U xl xu zl zu) A *ᵥ Sum.elim dx dy =
        Sum.elim (activeAugRhs7 L U xl xu zl zu r2 r3 r4 r5 r6) r1 ∧
      dxl = activeRecoverDxl L dx r2 ∧
      dxu = activeRecoverDxu U dx r3 ∧
      dzl = activeRecoverDzl L xl zl dxl r5 ∧
      dzu = activeRecoverDzu U xu zu dxu r6 := by
  rw [isActiveBigSystemSol_def, augSysMatrix_mulVec_elim, Sum.elim_eq_iff]
  constructor
  · rintro ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩
    have hdxl : dxl = activeRecoverDxl L dx r2 := by
      ext j; have h := congr_fun hr2 j
      simp only [Pi.sub_apply, activeRecoverDxl_apply] at h ⊢; linarith
    have hdxu : dxu = activeRecoverDxu U dx r3 := by
      ext j; have h := congr_fun hr3 j
      simp only [Pi.add_apply, activeRecoverDxu_apply] at h ⊢; linarith
    have hdzl : dzl = activeRecoverDzl L xl zl dxl r5 := by
      ext j; have h := hr5 j
      by_cases hjL : j ∈ L
      · simp only [hjL, ↓reduceIte] at h
        have hxlj := hxl j hjL
        simp only [activeRecoverDzl_apply, maskVec_apply_of_mem hjL]
        field_simp [hxlj]; linarith
      · simp only [hjL, ↓reduceIte] at h
        simp only [activeRecoverDzl_apply, maskVec_apply_of_notMem hjL, h]
    have hdzu : dzu = activeRecoverDzu U xu zu dxu r6 := by
      ext j; have h := hr6 j
      by_cases hjU : j ∈ U
      · simp only [hjU, ↓reduceIte] at h
        have hxuj := hxu j hjU
        simp only [activeRecoverDzu_apply, maskVec_apply_of_mem hjU]
        field_simp [hxuj]; linarith
      · simp only [hjU, ↓reduceIte] at h
        simp only [activeRecoverDzu_apply, maskVec_apply_of_notMem hjU, h]
    refine ⟨⟨?_, hr1⟩, hdxl, hdxu, hdzl, hdzu⟩
    ext j
    have h4 := congr_fun hr4 j
    simp only [Pi.add_apply, Pi.sub_apply] at h4
    have hlj : dzl j = maskVec L (fun i ↦ (xl i)⁻¹ * (r5 i - zl i * (dx i - r2 i))) j := by
      by_cases hj : j ∈ L <;> simp [hdzl, hdxl, hj]
    have huj : dzu j = maskVec U (fun i ↦ (xu i)⁻¹ * (r6 i - zu i * (r3 i - dx i))) j := by
      by_cases hj : j ∈ U <;> simp [hdzu, hdxu, hj]
    simp only [activeThetaInv, activeAugRhs7_apply]
    rw [hlj, huj] at h4
    by_cases hjL : j ∈ L <;> by_cases hjU : j ∈ U
    · have hxlj := hxl j hjL; have hxuj := hxu j hjU
      simp only [maskVec_apply_of_mem hjL, maskVec_apply_of_mem hjU] at h4 ⊢
      field_simp [hxlj, hxuj] at h4 ⊢; linarith
    · have hxlj := hxl j hjL
      simp only [maskVec_apply_of_mem hjL, maskVec_apply_of_notMem hjU] at h4 ⊢
      field_simp [hxlj] at h4 ⊢; linarith
    · have hxuj := hxu j hjU
      simp only [maskVec_apply_of_notMem hjL, maskVec_apply_of_mem hjU] at h4 ⊢
      field_simp [hxuj] at h4 ⊢; linarith
    · simp only [maskVec_apply_of_notMem hjL, maskVec_apply_of_notMem hjU] at h4 ⊢
      linarith
  · rintro ⟨⟨haug1, hr1⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨hr1, by ext j; simp, by ext j; simp, ?_, ?_, ?_⟩
    · ext j
      have h1 := congr_fun haug1 j
      simp only [activeThetaInv, activeAugRhs7_apply] at h1
      simp only [Pi.add_apply, Pi.sub_apply, activeRecoverDzl_apply, activeRecoverDxl_apply,
        activeRecoverDzu_apply, activeRecoverDxu_apply]
      by_cases hjL : j ∈ L <;> by_cases hjU : j ∈ U
      · have hxlj := hxl j hjL; have hxuj := hxu j hjU
        simp only [maskVec_apply_of_mem hjL, maskVec_apply_of_mem hjU] at h1 ⊢
        field_simp [hxlj, hxuj] at h1 ⊢; linarith
      · have hxlj := hxl j hjL
        simp only [maskVec_apply_of_mem hjL, maskVec_apply_of_notMem hjU] at h1 ⊢
        field_simp [hxlj] at h1 ⊢; linarith
      · have hxuj := hxu j hjU
        simp only [maskVec_apply_of_notMem hjL, maskVec_apply_of_mem hjU] at h1 ⊢
        field_simp [hxuj] at h1 ⊢; linarith
      · simp only [maskVec_apply_of_notMem hjL, maskVec_apply_of_notMem hjU] at h1 ⊢
        linarith
    · intro j
      by_cases hjL : j ∈ L
      · have hxlj := hxl j hjL
        simp only [hjL, ↓reduceIte, activeRecoverDzl_apply, maskVec_apply_of_mem hjL,
          activeRecoverDxl_apply]
        field_simp [hxlj]; ring
      · simp [hjL]
    · intro j
      by_cases hjU : j ∈ U
      · have hxuj := hxu j hjU
        simp only [hjU, ↓reduceIte, activeRecoverDzu_apply, maskVec_apply_of_mem hjU,
          activeRecoverDxu_apply]
        field_simp [hxuj]; ring
      · simp [hjU]

end AugmentedSystem

/-! ### 4. Normal equations, unique solvability, and dense-column sparsity separation -/

section NormalEquationsAndSparsity

/-- Schur-reduced `m × m` normal-equations matrix $A \Theta A^\top$, defined via
`Matrix.normalMatrix A (thetaDiag θInv)`. -/
@[nolint defsWithUnderscore]
noncomputable def normEqMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) : Matrix m m ℝ :=
  A.normalMatrix (thetaDiag θInv)

lemma normEqMatrix_def {m n : Type*} [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) :
    normEqMatrix θInv A = A.normalMatrix (thetaDiag θInv) := by rfl

/-- Explicit product form $A \mathrm{diag}(\Theta) A^\top$ of `normEqMatrix`. -/
theorem normEqMatrix_eq_mul_diagonal_mul_transpose {m n : Type*} [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) :
    normEqMatrix θInv A = A * Matrix.diagonal (thetaDiag θInv) * Aᵀ := by rfl

/-- Symmetry of `normEqMatrix θInv A`. -/
theorem isSymm_normEqMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) : (normEqMatrix θInv A).IsSymm :=
  Matrix.isSymm_normalMatrix A (thetaDiag θInv)

/-- Reduced normal-equations right-hand side $r_8 = r_1 + A \Theta r_7$. -/
@[nolint defsWithUnderscore]
noncomputable def normEqRhs8 {m n : Type*} [Fintype n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (r1 : m → ℝ) (r7 : n → ℝ) : m → ℝ :=
  r1 + A *ᵥ (fun j ↦ thetaDiag θInv j * r7 j)

lemma normEqRhs8_def {m n : Type*} [Fintype n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (r1 : m → ℝ) (r7 : n → ℝ) :
    normEqRhs8 θInv A r1 r7 = r1 + A *ᵥ (fun j ↦ thetaDiag θInv j * r7 j) := by rfl

/-- Primal Newton step recovery $\Delta x = \Theta (A^\top \Delta y - r_7)$ from the dual step. -/
@[nolint defsWithUnderscore]
noncomputable def recoverDx {m n : Type*} [Fintype m]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (dy : m → ℝ) (r7 : n → ℝ) : n → ℝ :=
  fun j ↦ thetaDiag θInv j * ((Aᵀ *ᵥ dy) j - r7 j)

lemma recoverDx_def {m n : Type*} [Fintype m]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (dy : m → ℝ) (r7 : n → ℝ) :
    recoverDx θInv A dy r7 = fun j ↦ thetaDiag θInv j * ((Aᵀ *ᵥ dy) j - r7 j) := by rfl

@[simp, grind =]
lemma recoverDx_apply {m n : Type*} [Fintype m]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (dy : m → ℝ) (r7 : n → ℝ) (j : n) :
    recoverDx θInv A dy r7 j = thetaDiag θInv j * ((Aᵀ *ᵥ dy) j - r7 j) := by rfl

/-- **Exact bidirectional reduction from the augmented system to the normal equations**: whenever
`∀ j, θInv j ≠ 0`, solving the `(n + m) × (n + m)` augmented system is equivalent to solving the
`m × m` normal equations together with primal step recovery `dx = recoverDx θInv A dy r7`. -/
theorem augSysMatrix_mulVec_iff_normEq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, θInv j ≠ 0)
    (A : Matrix m n ℝ) (r1 : m → ℝ) (r7 : n → ℝ) (dx : n → ℝ) (dy : m → ℝ) :
    augSysMatrix θInv A *ᵥ Sum.elim dx dy = Sum.elim r7 r1 ↔
      normEqMatrix θInv A *ᵥ dy = normEqRhs8 θInv A r1 r7 ∧
      dx = recoverDx θInv A dy r7 := by
  rw [augSysMatrix_mulVec_elim, Sum.elim_eq_iff]
  have hAdiag : ∀ v : n → ℝ, A *ᵥ (fun j ↦ thetaDiag θInv j * v j) =
      (A * Matrix.diagonal (thetaDiag θInv)) *ᵥ v := fun v ↦ by
    rw [← Matrix.mulVec_mulVec]; congr 1; ext j; simp [Matrix.mulVec_diagonal]
  have hsub : (fun j ↦ thetaDiag θInv j * ((Aᵀ *ᵥ dy) j - r7 j)) =
      (fun j ↦ thetaDiag θInv j * (Aᵀ *ᵥ dy) j) -
      (fun j ↦ thetaDiag θInv j * r7 j) := by ext j; simp [mul_sub]
  constructor
  · rintro ⟨h1, h2⟩
    have hdx : dx = recoverDx θInv A dy r7 := by
      ext j; have hj := congr_fun h1 j; have hθj := hθ j
      simp only [recoverDx_apply, thetaDiag_apply]; field_simp [hθj]; linarith
    refine ⟨?_, hdx⟩
    have h2' : A *ᵥ recoverDx θInv A dy r7 = r1 := hdx ▸ h2
    rw [recoverDx_def, hsub, Matrix.mulVec_sub, hAdiag (Aᵀ *ᵥ dy), Matrix.mulVec_mulVec] at h2'
    rw [normEqMatrix_eq_mul_diagonal_mul_transpose, normEqRhs8_def]
    ext i; have hi := congr_fun h2' i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  · rintro ⟨hnorm, rfl⟩
    refine ⟨?_, ?_⟩
    · ext j; have hθj := hθ j; simp only [recoverDx_apply, thetaDiag_apply]
      field_simp [hθj]; ring
    · rw [recoverDx_def, hsub, Matrix.mulVec_sub, hAdiag (Aᵀ *ᵥ dy), Matrix.mulVec_mulVec]
      rw [normEqMatrix_eq_mul_diagonal_mul_transpose, normEqRhs8_def] at hnorm
      ext i; have hi := congr_fun hnorm i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith

/-- Quadratic form identity $y^\top (A \Theta A^\top y) = \sum_j \Theta_{jj} (A^\top y)_j^2$. -/
theorem dotProduct_normEqMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) (y : m → ℝ) :
    y ⬝ᵥ (normEqMatrix θInv A *ᵥ y) =
      ∑ j : n, thetaDiag θInv j * ((Aᵀ *ᵥ y) j) ^ 2 := by
  have hmul : normEqMatrix θInv A *ᵥ y =
      A *ᵥ (Matrix.diagonal (thetaDiag θInv) *ᵥ (Aᵀ *ᵥ y)) := by
    rw [normEqMatrix_eq_mul_diagonal_mul_transpose, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Strict positive definiteness of `normEqMatrix θInv A` when `∀ j, 0 < θInv j` and `Aᵀ.mulVec` is
injective. -/
theorem posDef_normEqMatrix_of_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hinj : Function.Injective Aᵀ.mulVec) :
    (normEqMatrix θInv A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_normEqMatrix θInv A)) fun y hy ↦ ?_
  rw [star_trivial, dotProduct_normEqMatrix_mulVec]
  have hAty_ne : Aᵀ *ᵥ y ≠ 0 := fun h0 ↦ hy (hinj (by simpa using h0))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, (Aᵀ *ᵥ y) j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hAty_ne (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (thetaDiag_pos (hθ j)).le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (thetaDiag_pos (hθ j₀)) (sq_pos_of_ne_zero hj₀)⟩

private theorem existsUnique_mulVec_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : IsUnit M) (rhs : k → ℝ) :
    ∃! z : k → ℝ, M *ᵥ z = rhs := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨M⁻¹ *ᵥ rhs, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · rw [← Matrix.one_mulVec z, ← Matrix.nonsing_inv_mul M hdet, ← Matrix.mulVec_mulVec, hz]

/-- Over `ℝ`, full row rank of `A` (`Function.Surjective A.mulVec`) is equivalent to injectivity of
`Aᵀ.mulVec`. -/
theorem surjective_mulVec_iff_injective_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    Function.Surjective A.mulVec ↔ Function.Injective Aᵀ.mulVec := by
  classical
  constructor
  · intro hsurj y₁ y₂ heq
    have h0 : Aᵀ *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    obtain ⟨x, hx⟩ := hsurj (y₁ - y₂)
    have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
      calc
        (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = (y₁ - y₂) ⬝ᵥ (A *ᵥ x) := by rw [hx]
        _ = (Aᵀ *ᵥ (y₁ - y₂)) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [h0, zero_dotProduct]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg ((y₁ - y₂) i)).mp hdot
    ext i
    have hi : (y₁ - y₂) i = 0 := mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
    simp only [Pi.sub_apply] at hi; linarith
  · intro hinj b
    have hpd : (normEqMatrix (fun _ : n ↦ (1 : ℝ)) A).PosDef :=
      posDef_normEqMatrix_of_injective (fun _ ↦ zero_lt_one) hinj
    obtain ⟨y, hy, _⟩ := existsUnique_mulVec_of_isUnit hpd.isUnit b
    refine ⟨Aᵀ *ᵥ y, ?_⟩
    have hdiag1 : Matrix.diagonal (thetaDiag (fun _ : n ↦ (1 : ℝ))) = (1 : Matrix n n ℝ) := by
      convert Matrix.diagonal_one using 2
      ext; simp [thetaDiag]
    rwa [normEqMatrix_eq_mul_diagonal_mul_transpose, hdiag1, Matrix.mul_one,
      ← Matrix.mulVec_mulVec] at hy

/-- Strict positive definiteness of `normEqMatrix θInv A` under `∀ j, 0 < θInv j` and full row rank
`Function.Surjective A.mulVec`. -/
theorem posDef_normEqMatrix {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hsurj : Function.Surjective A.mulVec) :
    (normEqMatrix θInv A).PosDef := by
  cases nonempty_fintype m
  exact posDef_normEqMatrix_of_injective hθ
    ((surjective_mulVec_iff_injective_transpose_mulVec A).mp hsurj)

private theorem inv_neg_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    (-Matrix.diagonal d)⁻¹ = -Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [neg_mul_neg, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext j; exact mul_inv_cancel₀ (hd j)

private theorem isUnit_neg_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    IsUnit (-Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, Matrix.det_diagonal]
  exact IsUnit.mul (isUnit_one.neg.pow _) (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hd j)).isUnit

/-- When `∀ j, θInv j ≠ 0`, the `(2,2)` Schur complement of `augSysMatrix θInv A` equals
`normEqMatrix θInv A`. -/
theorem schur₂₂_augSysMatrix_eq_normEqMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, θInv j ≠ 0) (A : Matrix m n ℝ) :
    let K := augSysMatrix θInv A
    K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ =
      normEqMatrix θInv A := by
  intro K
  change (0 : Matrix m m ℝ) - A * (-Matrix.diagonal θInv)⁻¹ * Aᵀ =
    A * Matrix.diagonal (thetaDiag θInv) * Aᵀ
  rw [inv_neg_diagonal_of_ne_zero hθ, Matrix.mul_neg, Matrix.neg_mul, zero_sub, neg_neg]; rfl

/-- When `∀ j, θInv j ≠ 0`, `augSysMatrix θInv A` is invertible if and only if
`normEqMatrix θInv A` is invertible. -/
theorem isUnit_augSysMatrix_iff_isUnit_normEqMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {θInv : n → ℝ} (hθ : ∀ j, θInv j ≠ 0) (A : Matrix m n ℝ) :
    IsUnit (augSysMatrix θInv A) ↔ IsUnit (normEqMatrix θInv A) := by
  have h11 : IsUnit (-Matrix.diagonal θInv) := isUnit_neg_diagonal_of_ne_zero hθ
  let _ : Invertible (-Matrix.diagonal θInv) := h11.invertible
  rw [augSysMatrix, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]
  simpa [augSysMatrix] using congrArg IsUnit (schur₂₂_augSysMatrix_eq_normEqMatrix hθ A)

/-- Invertibility of `normEqMatrix θInv A` under `∀ j, 0 < θInv j` and full row rank of `A`. -/
theorem isUnit_normEqMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hsurj : Function.Surjective A.mulVec) :
    IsUnit (normEqMatrix θInv A) :=
  (posDef_normEqMatrix hθ hsurj).isUnit

/-- Invertibility of `augSysMatrix θInv A` under `∀ j, 0 < θInv j` and full row rank of `A`. -/
theorem isUnit_augSysMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hsurj : Function.Surjective A.mulVec) :
    IsUnit (augSysMatrix θInv A) :=
  (isUnit_augSysMatrix_iff_isUnit_normEqMatrix (fun j ↦ (hθ j).ne') A).mpr
    (isUnit_normEqMatrix hθ hsurj)

/-- Unique solvability of the normal equations `normEqMatrix θInv A *ᵥ dy = r8` under
`∀ j, 0 < θInv j` and full row rank of `A`. -/
theorem existsUnique_normEq_sol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hsurj : Function.Surjective A.mulVec) (r8 : m → ℝ) :
    ∃! dy : m → ℝ, normEqMatrix θInv A *ᵥ dy = r8 := by
  classical
  exact existsUnique_mulVec_of_isUnit (isUnit_normEqMatrix hθ hsurj) r8

/-- Unique solvability of the augmented system `augSysMatrix θInv A *ᵥ z = rhs` under
`∀ j, 0 < θInv j` and full row rank of `A`. -/
theorem existsUnique_augSys_sol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hsurj : Function.Surjective A.mulVec) (rhs : n ⊕ m → ℝ) :
    ∃! z : n ⊕ m → ℝ, augSysMatrix θInv A *ᵥ z = rhs := by
  classical
  exact existsUnique_mulVec_of_isUnit (isUnit_augSysMatrix hθ hsurj) rhs

/-- Unique solvability of the `(5n + m) × (5n + m)` unreduced Newton system under strictly positive
interior slacks and multipliers and full row rank of `A`. -/
theorem existsUnique_bigSystem_sol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hsurj : Function.Surjective A.mulVec)
    {xl xu zl zu : n → ℝ}
    (hxl : ∀ j, 0 < xl j) (hxu : ∀ j, 0 < xu j)
    (hzl : ∀ j, 0 < zl j) (hzu : ∀ j, 0 < zu j)
    (rhs : BigSysIdx m n → ℝ) :
    ∃! v : BigSysIdx m n → ℝ, bigSystemMatrix A xl xu zl zu *ᵥ v = rhs := by
  let r1 : m → ℝ := rhs ∘ Sum.inl
  let r2 : n → ℝ := rhs ∘ Sum.inr ∘ Sum.inl
  let r3 : n → ℝ := rhs ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let r4 : n → ℝ := rhs ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let r5 : n → ℝ := rhs ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let r6 : n → ℝ := rhs ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  have hrhs : rhs = packBigVec r1 r2 r3 r4 r5 r6 := by
    ext (i | (j | (j | (j | (j | j))))) <;> rfl
  have hθ : ∀ j, 0 < thetaInv xl xu zl zu j :=
    fun j ↦ thetaInv_pos (hxl j) (hxu j) (hzl j) (hzu j)
  obtain ⟨z, hz, huniq⟩ := existsUnique_augSys_sol hθ hsurj
    (Sum.elim (augRhs7 xl xu zl zu r2 r3 r4 r5 r6) r1)
  let dx : n → ℝ := z ∘ Sum.inl
  let dy : m → ℝ := z ∘ Sum.inr
  have hz_eq : Sum.elim dx dy = z := by ext (j | i) <;> rfl
  let dxl := recoverDxl dx r2
  let dxu := recoverDxu dx r3
  let dzl := recoverDzl xl zl dxl r5
  let dzu := recoverDzu xu zu dxu r6
  have hsol : IsBigSystemSol A xl xu zl zu r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu :=
    (isBigSystemSol_iff_augSys (fun j ↦ (hxl j).ne') (fun j ↦ (hxu j).ne')
      r1 r2 r3 r4 r5 r6 dx dy dxl dxu dzl dzu).mpr ⟨hz_eq.symm ▸ hz, rfl, rfl, rfl, rfl⟩
  refine ⟨packBigVec dy dx dxl dxu dzl dzu, ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rwa [hrhs, bigSystemMatrix_mulVec_packBigVec_eq_iff]
  · let dy' : m → ℝ := v ∘ Sum.inl
    let dx' : n → ℝ := v ∘ Sum.inr ∘ Sum.inl
    let dxl' : n → ℝ := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
    let dxu' : n → ℝ := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
    let dzl' : n → ℝ := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
    let dzu' : n → ℝ := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
    have hv_eq : v = packBigVec dy' dx' dxl' dxu' dzl' dzu' := by
      ext (i | (j | (j | (j | (j | j))))) <;> rfl
    rw [hv_eq, hrhs, bigSystemMatrix_mulVec_packBigVec_eq_iff,
      isBigSystemSol_iff_augSys (fun j ↦ (hxl j).ne') (fun j ↦ (hxu j).ne')] at hv
    obtain ⟨haug', hdxl', hdxu', hdzl', hdzu'⟩ := hv
    have hz' : Sum.elim dx' dy' = z := huniq (Sum.elim dx' dy') haug'
    have hdx_eq : dx' = dx := funext fun j ↦ congr_fun hz' (Sum.inl j)
    have hdy_eq : dy' = dy := funext fun i ↦ congr_fun hz' (Sum.inr i)
    rw [hv_eq, hdy_eq, hdzl', hdzu', hdxl', hdxu', hdx_eq]

/-- Conversely, when `A` lacks full row rank (`¬ Function.Injective Aᵀ.mulVec`), `augSysMatrix` has
a nontrivial kernel vector `Sum.elim 0 y` and is therefore singular (`¬ IsUnit`). -/
theorem exists_nontrivial_ker_and_not_isUnit_augSysMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) {A : Matrix m n ℝ} (hnot : ¬ Function.Injective Aᵀ.mulVec) :
    (∃ y : m → ℝ, y ≠ 0 ∧ augSysMatrix θInv A *ᵥ Sum.elim 0 y = 0) ∧
      ¬ IsUnit (augSysMatrix θInv A) := by
  have hex : ∃ y : m → ℝ, y ≠ 0 ∧ Aᵀ *ᵥ y = 0 := by
    by_contra h; push Not at h; apply hnot
    intro y₁ y₂ heq; by_contra hne
    exact h (y₁ - y₂) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, heq, sub_self])
  obtain ⟨y, hy, hAy⟩ := hex
  have hker : augSysMatrix θInv A *ᵥ Sum.elim 0 y = 0 := by
    rw [augSysMatrix_mulVec_elim, hAy]; ext (j | i) <;> simp
  refine ⟨⟨y, hy, hker⟩, fun hunit ↦ ?_⟩
  have h0 : Sum.elim (0 : n → ℝ) y = 0 :=
    Matrix.mulVec_injective_of_isUnit hunit (by simpa using hker)
  exact hy (funext fun i ↦ congr_fun h0 (Sum.inr i))

/-- Direct singularity corollary: when `¬ Function.Injective Aᵀ.mulVec`, `augSysMatrix θInv A` is
not a unit. -/
theorem not_isUnit_augSysMatrix_of_not_injective {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) {A : Matrix m n ℝ} (hnot : ¬ Function.Injective Aᵀ.mulVec) :
    ¬ IsUnit (augSysMatrix θInv A) :=
  (exists_nontrivial_ker_and_not_isUnit_augSysMatrix θInv hnot).2

/-- **Sparsity bound for the augmented system**: `(augSysMatrix θInv A).nnz` is at most
`Fintype.card n + 2 * A.nnz`. -/
theorem nnz_augSysMatrix_le {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (θInv : n → ℝ) (A : Matrix m n ℝ) :
    (augSysMatrix θInv A).nnz ≤ Fintype.card n + 2 * A.nnz := by
  cases nonempty_fintype m
  let S₁ : Set ((n ⊕ m) × (n ⊕ m)) := (fun j : n ↦ (Sum.inl j, Sum.inl j)) '' Set.univ
  let S₂ : Set ((n ⊕ m) × (n ⊕ m)) :=
    (fun p : m × n ↦ (Sum.inl p.2, Sum.inr p.1)) '' A.supportPattern
  let S₃ : Set ((n ⊕ m) × (n ⊕ m)) :=
    (fun p : m × n ↦ (Sum.inr p.1, Sum.inl p.2)) '' A.supportPattern
  have hsub : (augSysMatrix θInv A).supportPattern ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    rintro ⟨j₁ | i₁, j₂ | i₂⟩ hne
    · simp only [Matrix.mem_supportPattern_iff, augSysMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.neg_apply, neg_ne_zero] at hne
      by_cases hjj : j₁ = j₂
      · subst hjj; exact Or.inl ⟨j₁, Set.mem_univ j₁, rfl⟩
      · exact False.elim (hne (Matrix.diagonal_apply_ne _ hjj))
    · exact Or.inr (Or.inl ⟨(i₂, j₁), hne, rfl⟩)
    · exact Or.inr (Or.inr ⟨(i₁, j₂), hne, rfl⟩)
    · exact False.elim (hne rfl)
  have hcard1 : S₁.ncard = Fintype.card n := by
    have hinj1 : Function.Injective (fun j : n ↦ ((Sum.inl j : n ⊕ m), (Sum.inl j : n ⊕ m))) :=
      fun _ _ h ↦ Sum.inl.inj (Prod.ext_iff.mp h).1
    rw [Set.ncard_image_of_injective _ hinj1, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcard2 : S₂.ncard = A.nnz := by
    have hinj2 : Function.Injective
        (fun p : m × n ↦ ((Sum.inl p.2 : n ⊕ m), (Sum.inr p.1 : n ⊕ m))) := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      exact Prod.ext (Sum.inr.inj (Prod.ext_iff.mp h).2) (Sum.inl.inj (Prod.ext_iff.mp h).1)
    rw [Set.ncard_image_of_injective _ hinj2, Matrix.nnz_def]
  have hcard3 : S₃.ncard = A.nnz := by
    have hinj3 : Function.Injective
        (fun p : m × n ↦ ((Sum.inr p.1 : n ⊕ m), (Sum.inl p.2 : n ⊕ m))) := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      exact Prod.ext (Sum.inr.inj (Prod.ext_iff.mp h).1) (Sum.inl.inj (Prod.ext_iff.mp h).2)
    rw [Set.ncard_image_of_injective _ hinj3, Matrix.nnz_def]
  calc
    (augSysMatrix θInv A).nnz
        ≤ (S₁ ∪ (S₂ ∪ S₃)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ S₁.ncard + (S₂ ∪ S₃).ncard := Set.ncard_union_le S₁ (S₂ ∪ S₃)
    _ ≤ S₁.ncard + (S₂.ncard + S₃.ncard) := Nat.add_le_add_left (Set.ncard_union_le S₂ S₃) _
    _ = Fintype.card n + 2 * A.nnz := by rw [hcard1, hcard2, hcard3]; omega

/-- Dense-column fill-in for `normEqMatrix`: if `∀ j, 0 < θInv j`, `A ≥ 0`, and column `j₀` of `A`
has all entries nonzero, then `(normEqMatrix θInv A).nnz = Fintype.card m ^ 2`. -/
theorem nnz_normEqMatrix_eq_card_sq_of_dense_col {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {θInv : n → ℝ} (hθ : ∀ j, 0 < θInv j) {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {j₀ : n} (hcol : ∀ i, A i j₀ ≠ 0) :
    (normEqMatrix θInv A).nnz = Fintype.card m ^ 2 :=
  Matrix.nnz_normalMatrix_eq_card_sq_of_forall_ne_zero (fun j ↦ thetaDiag_pos (hθ j)) hA hcol

/-- Explicit `m × (m + 1)` full-row-rank arrow matrix `[I_m | e]` whose first `m` columns
form the `m × m` identity matrix and whose final column `Fin.last m` is all ones. -/
@[nolint defsWithUnderscore]
def arrowDenseColMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = m then 1 else 0

lemma arrowDenseColMatrix_def (m : ℕ) :
    arrowDenseColMatrix m = Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = m then 1 else 0 := by rfl

@[simp, grind =]
lemma arrowDenseColMatrix_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    arrowDenseColMatrix m i j = if j.1 = i.1 ∨ j.1 = m then 1 else 0 := by rfl

/-- Full row rank of `arrowDenseColMatrix m`: for every `y : Fin m → ℝ`, setting
`x (Fin.castSucc i) = y i` and `x (Fin.last m) = 0` yields `arrowDenseColMatrix m *ᵥ x = y`. -/
theorem surjective_mulVec_arrowDenseColMatrix (m : ℕ) :
    Function.Surjective (arrowDenseColMatrix m).mulVec := by
  intro y
  refine ⟨fun j ↦ if h : j.1 < m then y ⟨j.1, h⟩ else 0, ?_⟩
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hlast : arrowDenseColMatrix m i (Fin.last m) *
      (if h : (Fin.last m).1 < m then y ⟨(Fin.last m).1, h⟩ else 0) = 0 := by
    simp
  rw [hlast, add_zero]
  have hcast : ∀ k : Fin m, arrowDenseColMatrix m i (Fin.castSucc k) *
      (if h : (Fin.castSucc k).1 < m then y ⟨(Fin.castSucc k).1, h⟩ else 0) =
      if k = i then y k else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp
    · have hk1 : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
      have hk2 : k.1 ≠ m := k.isLt.ne
      simp [hki, hk1, hk2]
  simp_rw [hcast]
  simp

/-- Strict positive definiteness of `normEqMatrix θInv (arrowDenseColMatrix m)` for every
`m : ℕ` and strictly positive diagonal scaling `θInv : Fin (m + 1) → ℝ`. -/
theorem posDef_normEqMatrix_arrowDenseColMatrix {m : ℕ}
    {θInv : Fin (m + 1) → ℝ} (hθ : ∀ j, 0 < θInv j) :
    (normEqMatrix θInv (arrowDenseColMatrix m)).PosDef :=
  posDef_normEqMatrix hθ (surjective_mulVec_arrowDenseColMatrix m)

/-- Invertibility of `augSysMatrix θInv (arrowDenseColMatrix m)` for every `m : ℕ` and strictly
positive diagonal scaling `θInv : Fin (m + 1) → ℝ`. -/
theorem isUnit_augSysMatrix_arrowDenseColMatrix {m : ℕ}
    {θInv : Fin (m + 1) → ℝ} (hθ : ∀ j, 0 < θInv j) :
    IsUnit (augSysMatrix θInv (arrowDenseColMatrix m)) :=
  isUnit_augSysMatrix hθ (surjective_mulVec_arrowDenseColMatrix m)

/-- Exact nonzero count `(arrowDenseColMatrix m).nnz = 2 * m` for the `m × (m + 1)` arrow matrix
`[I_m | e]`. -/
theorem nnz_arrowDenseColMatrix (m : ℕ) :
    (arrowDenseColMatrix m).nnz = 2 * m := by
  let S₁ : Set (Fin m × Fin (m + 1)) := (fun i : Fin m ↦ (i, Fin.castSucc i)) '' Set.univ
  let S₂ : Set (Fin m × Fin (m + 1)) := (fun i : Fin m ↦ (i, Fin.last m)) '' Set.univ
  have hsupp : (arrowDenseColMatrix m).supportPattern = S₁ ∪ S₂ := by
    ext ⟨i, j⟩
    simp only [Matrix.mem_supportPattern_iff, arrowDenseColMatrix_apply, Set.mem_union,
      Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq, S₁, S₂]
    constructor
    · intro hne
      by_cases hj : j.1 = i.1 ∨ j.1 = m
      · rcases hj with hji | hjm
        · exact Or.inl ⟨i, rfl, Fin.ext hji.symm⟩
        · exact Or.inr ⟨i, rfl, Fin.ext hjm.symm⟩
      · simp [hj] at hne
    · rintro (⟨i', rfl, rfl⟩ | ⟨i', rfl, rfl⟩)
      · simp
      · simp
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨i, j⟩ ⟨i₁, _, h₁⟩ ⟨i₂, _, h₂⟩
    have hj₁ : Fin.castSucc i₁ = j := (Prod.ext_iff.mp h₁).2
    have hj₂ : Fin.last m = j := (Prod.ext_iff.mp h₂).2
    have hval : (Fin.castSucc i₁).1 = (Fin.last m).1 := congrArg Fin.val (hj₁.trans hj₂.symm)
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    exact i₁.isLt.ne hval
  have hinj1 : Function.Injective (fun i : Fin m ↦ (i, Fin.castSucc i)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hinj2 : Function.Injective (fun i : Fin m ↦ (i, Fin.last m)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hcard1 : S₁.ncard = m := by
    rw [Set.ncard_image_of_injective _ hinj1, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hcard2 : S₂.ncard = m := by
    rw [Set.ncard_image_of_injective _ hinj2, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [Matrix.nnz_def, hsupp, Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂),
    hcard1, hcard2, two_mul]

/-- **Strict augmented-vs-normal sparsity separation on `Fin m × Fin (m + 1)` (`m ≥ 6`)**:
for every `m ≥ 6` and every strictly positive scaling `θInv : Fin (m + 1) → ℝ`, the full-row-rank
arrow matrix `A = arrowDenseColMatrix m` satisfies
`(augSysMatrix θInv A).nnz ≤ 5 * m + 1 < m ^ 2 = (normEqMatrix θInv A).nnz`. -/
theorem nnz_augSysMatrix_lt_nnz_normEqMatrix_arrowDenseCol {m : ℕ} (hm : 6 ≤ m)
    {θInv : Fin (m + 1) → ℝ} (hθ : ∀ j, 0 < θInv j) :
    (augSysMatrix θInv (arrowDenseColMatrix m)).nnz <
      (normEqMatrix θInv (arrowDenseColMatrix m)).nnz := by
  let j₀ : Fin (m + 1) := Fin.last m
  have hA_nonneg : ∀ i j, 0 ≤ arrowDenseColMatrix m i j := fun i j ↦ by
    by_cases hj : j.1 = i.1 ∨ j.1 = m <;> simp [arrowDenseColMatrix, hj]
  have hcol : ∀ i, arrowDenseColMatrix m i j₀ ≠ 0 := fun _ ↦ by
    simp [arrowDenseColMatrix, j₀]
  have hnorm : (normEqMatrix θInv (arrowDenseColMatrix m)).nnz = m ^ 2 := by
    simpa using nnz_normEqMatrix_eq_card_sq_of_dense_col hθ hA_nonneg hcol
  have haug : (augSysMatrix θInv (arrowDenseColMatrix m)).nnz ≤ 5 * m + 1 := by
    have hle := nnz_augSysMatrix_le θInv (arrowDenseColMatrix m)
    rw [Fintype.card_fin, nnz_arrowDenseColMatrix m] at hle
    omega
  rw [hnorm]
  nlinarith

end NormalEquationsAndSparsity

end Papers.arxiv_2508_04370
