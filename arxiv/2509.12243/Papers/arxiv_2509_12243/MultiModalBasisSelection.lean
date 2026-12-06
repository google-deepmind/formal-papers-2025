module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Cutforth, Tiffany Fan, Tony Zahtila,
   Alireza Doostan, Eric Darve, "Bi-fidelity Interpolative Decomposition for Multimodal Data",
   arXiv:2509.12243 (v1), https://arxiv.org/abs/2509.12243. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2509_12243.DeterministicID

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Multi-Modal Bi-Fidelity ID: Basis Selection, SAA, Bootstrapping & Acceptance

This module formalizes under standard Lean axioms the stochastic multi-modal bi-fidelity
interpolative decomposition (ID) basis selection, sample average approximation (SAA), column
bootstrapping, vertical stacking, and Metropolis acceptance probabilities from Cutforth, Fan,
Zahtila, Doostan, and Darve (`arXiv:2509.12243v1`, `sections/3-method.tex`, §3.2–§3.3,
Eqs. (12)–(16)):

- Least-squares coefficients `leastSquaresInterpMatrix` and optimality properties;
- Projection loss `basisSelectionLoss`, expected loss `expectedBasisLoss`, and Eq. (12) minimizer
  attainment `exists_minimizer_expectedBasisLoss`;
- SAA cost `saaBasisLoss` with minimizer attainment `exists_minimizer_saaBasisLoss`,
  column-bootstrapped synthetic matrices `bootstrapColMatrix` and ensembles `bootstrapColEnsemble`,
  and Eq. (16) minimizer attainment `exists_minimizer_saaBasisLoss_bootstrap`;
- Vertically stacked matrix `verticalStackMatrix` sum-of-squares decomposition and SAA dominance;
- Simulated annealing Metropolis acceptance probability `metropolisAcceptProb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12243

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

private lemma frobenius_sq_eq_sum_entries {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Moore–Penrose least-squares optimal interpolation matrix `(skeletonMatrix L J)⁺ * L` minimizing
`‖L - idApprox L J C‖_F` for matrix `L` and basis column map `J`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leastSquaresInterpMatrix {mL n r : Type*} [Fintype mL] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) : Matrix r n ℝ :=
  (skeletonMatrix L J).pinv * L

/-- Definitional formula for `leastSquaresInterpMatrix`. -/
theorem leastSquaresInterpMatrix_def {mL n r : Type*} [Fintype mL] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) :
    leastSquaresInterpMatrix L J = (skeletonMatrix L J).pinv * L := rfl

/-- Evaluating `leastSquaresInterpMatrix` on the zero matrix yields zero. -/
@[simp, grind =]
theorem leastSquaresInterpMatrix_zero_left {mL n r : Type*} [Fintype mL] [Fintype r]
    (J : r → n) : leastSquaresInterpMatrix (0 : Matrix mL n ℝ) J = 0 := by
  rw [leastSquaresInterpMatrix_def, Matrix.mul_zero]

/-- `leastSquaresInterpMatrix L J` solves the Frobenius matrix least-squares problem for
`(skeletonMatrix L J, L)`. -/
theorem isMatrixLeastSquaresSol_leastSquaresInterpMatrix {mL n r : Type*} [Fintype mL]
    [Fintype n] [Fintype r] (L : Matrix mL n ℝ) (J : r → n) :
    (skeletonMatrix L J).IsMatrixLeastSquaresSol L (leastSquaresInterpMatrix L J) := by
  rw [leastSquaresInterpMatrix_def]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul (skeletonMatrix L J) L

/-- For every `C : Matrix r n ℝ`, `leastSquaresInterpMatrix L J` achieves minimal Frobenius
reconstruction error `‖L - idApprox L J C‖_F`. -/
theorem frobenius_sub_leastSquaresInterpMatrix_le {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] (L : Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    ‖L - idApprox L J (leastSquaresInterpMatrix L J)‖ ≤ ‖L - idApprox L J C‖ := by
  rw [norm_sub_rev L, norm_sub_rev L, idApprox_def, idApprox_def]
  exact Matrix.isMatrixLeastSquaresSol_iff.mp
    (isMatrixLeastSquaresSol_leastSquaresInterpMatrix L J) C

/-- When `skeletonMatrix L J` has injective `mulVec` and `IsExactID L J C`,
`leastSquaresInterpMatrix L J` equals `C`. -/
theorem leastSquaresInterpMatrix_eq_of_isExactID_full_col_rank {mL n r : Type*} [Fintype mL]
    [Finite n] [Fintype r] {L : Matrix mL n ℝ} {J : r → n} {C : Matrix r n ℝ}
    (hinj : Function.Injective (skeletonMatrix L J).mulVec) (hC : IsExactID L J C) :
    leastSquaresInterpMatrix L J = C := by
  let _ := Fintype.ofFinite n
  have hsol : (skeletonMatrix L J).IsMatrixLeastSquaresSol L C :=
    Matrix.isMatrixLeastSquaresSol_of_mul_eq (isExactID_iff.mp hC)
  exact ((Matrix.isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective hinj).mp hsol).symm

/-- Squared Frobenius projection residual `‖L - idApprox L J (leastSquaresInterpMatrix L J)‖_F^2`
associated with basis column map `J` on realization `L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def basisSelectionLoss {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) : ℝ :=
  ‖L - idApprox L J (leastSquaresInterpMatrix L J)‖ ^ 2

/-- Definitional formula for `basisSelectionLoss`. -/
theorem basisSelectionLoss_def {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) :
    basisSelectionLoss L J = ‖L - idApprox L J (leastSquaresInterpMatrix L J)‖ ^ 2 := rfl

/-- `basisSelectionLoss` is always nonnegative. -/
theorem basisSelectionLoss_nonneg {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) : 0 ≤ basisSelectionLoss L J := sq_nonneg _

/-- The basis selection loss of the zero matrix is zero. -/
@[simp, grind =]
theorem basisSelectionLoss_zero_left {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (J : r → n) : basisSelectionLoss (0 : Matrix mL n ℝ) J = 0 := by
  rw [basisSelectionLoss_def, leastSquaresInterpMatrix_zero_left, idApprox_def,
    skeletonMatrix_zero, Matrix.mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]

/-- `basisSelectionLoss L J` bounds from below `‖L - idApprox L J C‖_F^2` for every `C`. -/
theorem basisSelectionLoss_le_frobenius_sub_sq {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] (L : Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    basisSelectionLoss L J ≤ ‖L - idApprox L J C‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (frobenius_sub_leastSquaresInterpMatrix_le L J C) 2

/-- `basisSelectionLoss L J = 0` holds if and only if `L` admits an exact ID on basis `J`. -/
theorem basisSelectionLoss_eq_zero_iff {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (L : Matrix mL n ℝ) (J : r → n) :
    basisSelectionLoss L J = 0 ↔ ∃ C : Matrix r n ℝ, IsExactID L J C := by
  refine ⟨fun h0 ↦ ⟨leastSquaresInterpMatrix L J, ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · rw [basisSelectionLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact (isExactID_def L J _).mpr h0.symm
  · refine le_antisymm ?_ (basisSelectionLoss_nonneg L J)
    have hle := basisSelectionLoss_le_frobenius_sub_sq L J C
    rwa [(isExactID_def L J C).mp hC, sub_self, norm_zero, zero_pow two_ne_zero] at hle

private lemma basisSelectionLoss_le_comp_equiv {mL n a b : Type*} [Fintype mL] [Fintype n]
    [Fintype a] [Fintype b] (L : Matrix mL n ℝ) (Ja : a → n) (τ : b ≃ a) :
    basisSelectionLoss L Ja ≤ basisSelectionLoss L (Ja ∘ τ) := by
  let C' : Matrix a n ℝ :=
    Matrix.of fun l j ↦ leastSquaresInterpMatrix L (Ja ∘ τ) (τ.symm l) j
  have hrew : idApprox L (Ja ∘ τ) (leastSquaresInterpMatrix L (Ja ∘ τ)) = idApprox L Ja C' := by
    ext i j
    rw [idApprox_apply, idApprox_apply]
    have hsum := Equiv.sum_comp τ
      (fun l : a ↦ L i (Ja l) * leastSquaresInterpMatrix L (Ja ∘ τ) (τ.symm l) j)
    refine Eq.trans ?_ hsum
    exact Finset.sum_congr rfl fun l _ ↦ by simp
  rw [basisSelectionLoss_def L (Ja ∘ τ), hrew]
  exact basisSelectionLoss_le_frobenius_sub_sq L Ja C'

/-- Reordering selected basis columns by `σ : r' ≃ r` leaves `basisSelectionLoss` invariant. -/
theorem basisSelectionLoss_comp_equiv {mL n r r' : Type*} [Fintype mL] [Fintype n] [Fintype r]
    [Fintype r'] (L : Matrix mL n ℝ) (J : r → n) (σ : r' ≃ r) :
    basisSelectionLoss L (J ∘ σ) = basisSelectionLoss L J := by
  refine le_antisymm ?_ (basisSelectionLoss_le_comp_equiv L J σ)
  have hback := basisSelectionLoss_le_comp_equiv L (J ∘ σ) σ.symm
  have hcomp : (J ∘ σ) ∘ σ.symm = J := funext fun x ↦ by simp
  rwa [hcomp] at hback

/-- Expected basis selection objective `∫ ω, basisSelectionLoss (L ω) J ∂μ` over a random
low-fidelity matrix `L : Ω → Matrix mL n ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expectedBasisLoss {Ω mL n r : Type*} [MeasurableSpace Ω] [Fintype mL]
    [Fintype n] [Fintype r] (μ : Measure Ω) (L : Ω → Matrix mL n ℝ) (J : r → n) : ℝ :=
  ∫ ω, basisSelectionLoss (L ω) J ∂μ

/-- Definitional formula for `expectedBasisLoss`. -/
theorem expectedBasisLoss_def {Ω mL n r : Type*} [MeasurableSpace Ω] [Fintype mL] [Fintype n]
    [Fintype r] (μ : Measure Ω) (L : Ω → Matrix mL n ℝ) (J : r → n) :
    expectedBasisLoss μ L J = ∫ ω, basisSelectionLoss (L ω) J ∂μ := rfl

/-- Nonnegativity of `expectedBasisLoss`. -/
theorem expectedBasisLoss_nonneg {Ω mL n r : Type*} [MeasurableSpace Ω] [Fintype mL]
    [Fintype n] [Fintype r] (μ : Measure Ω) (L : Ω → Matrix mL n ℝ) (J : r → n) :
    0 ≤ expectedBasisLoss μ L J :=
  integral_nonneg fun ω ↦ basisSelectionLoss_nonneg (L ω) J

/-- `expectedBasisLoss μ L J` never exceeds the expected squared residual of any integrable
realization-wise interpolation rule `C : Ω → Matrix r n ℝ`. -/
theorem expectedBasisLoss_le_integral_frobenius_sub_sq {Ω mL n r : Type*} [MeasurableSpace Ω]
    [Fintype mL] [Fintype n] [Fintype r] {μ : Measure Ω} {L : Ω → Matrix mL n ℝ} {J : r → n}
    {C : Ω → Matrix r n ℝ} (hInt₀ : Integrable (fun ω ↦ basisSelectionLoss (L ω) J) μ)
    (hIntC : Integrable (fun ω ↦ ‖L ω - idApprox (L ω) J (C ω)‖ ^ 2) μ) :
    expectedBasisLoss μ L J ≤ ∫ ω, ‖L ω - idApprox (L ω) J (C ω)‖ ^ 2 ∂μ :=
  integral_mono hInt₀ hIntC fun ω ↦ basisSelectionLoss_le_frobenius_sub_sq (L ω) J (C ω)

/-- Whenever `r ≤ N`, the finite space `Fin r ↪ Fin N` of `r`-column basis selections admits a
global minimizer of `expectedBasisLoss μ L` (`sections/3-method.tex`, Eq. (12)). -/
theorem exists_minimizer_expectedBasisLoss {Ω mL : Type*} [MeasurableSpace Ω] [Fintype mL]
    {r N : ℕ} (hr : r ≤ N) (μ : Measure Ω) (L : Ω → Matrix mL (Fin N) ℝ) :
    ∃ J_opt : Fin r ↪ Fin N, ∀ J : Fin r ↪ Fin N,
      expectedBasisLoss μ L J_opt ≤ expectedBasisLoss μ L J := by
  have hne : (Finset.univ : Finset (Fin r ↪ Fin N)).Nonempty :=
    ⟨Fin.castLEEmb hr, Finset.mem_univ _⟩
  obtain ⟨J_opt, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun J : Fin r ↪ Fin N ↦ expectedBasisLoss μ L J) hne
  exact ⟨J_opt, fun J ↦ hmin J (Finset.mem_univ J)⟩

/-- Sample average approximation (SAA) cost `(1 / N_S) * ∑ i, basisSelectionLoss (samples i) J`
over `N_S` low-fidelity realizations. -/
@[expose, nolint defsWithUnderscore]
noncomputable def saaBasisLoss {N_S : ℕ} {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) : ℝ :=
  (1 / (N_S : ℝ)) * ∑ i : Fin N_S, basisSelectionLoss (samples i) J

/-- Definitional formula for `saaBasisLoss`. -/
theorem saaBasisLoss_def {N_S : ℕ} {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) :
    saaBasisLoss samples J = (1 / (N_S : ℝ)) * ∑ i : Fin N_S, basisSelectionLoss (samples i) J :=
  rfl

/-- `saaBasisLoss` is nonnegative for every sample ensemble and basis map `J`. -/
theorem saaBasisLoss_nonneg {N_S : ℕ} {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) : 0 ≤ saaBasisLoss samples J :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ basisSelectionLoss_nonneg (samples i) J)

/-- At `N_S = 0` samples, `saaBasisLoss` evaluates to `0`. -/
@[simp, grind =]
theorem saaBasisLoss_zero_samples {mL n r : Type*} [Fintype mL] [Fintype n] [Fintype r]
    (samples : Fin 0 → Matrix mL n ℝ) (J : r → n) : saaBasisLoss samples J = 0 := by
  simp [saaBasisLoss_def]

/-- On a constant ensemble `fun _ : Fin N_S ↦ L` with `1 ≤ N_S`, `saaBasisLoss` equals
`basisSelectionLoss L J`. -/
theorem saaBasisLoss_const {N_S : ℕ} (hN : 1 ≤ N_S) {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] (L : Matrix mL n ℝ) (J : r → n) :
    saaBasisLoss (fun _ : Fin N_S ↦ L) J = basisSelectionLoss L J := by
  have hne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [saaBasisLoss_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hne, one_mul]

/-- Reordering the selected basis columns by `σ : r' ≃ r` preserves `saaBasisLoss`. -/
theorem saaBasisLoss_comp_equiv {N_S : ℕ} {mL n r r' : Type*} [Fintype mL] [Fintype n]
    [Fintype r] [Fintype r'] (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) (σ : r' ≃ r) :
    saaBasisLoss samples (J ∘ σ) = saaBasisLoss samples J := by
  simp_rw [saaBasisLoss_def, basisSelectionLoss_comp_equiv _ J σ]

/-- Whenever `r ≤ N`, the finite space `Fin r ↪ Fin N` of `r`-column basis selections admits a
global minimizer of `saaBasisLoss samples`. -/
theorem exists_minimizer_saaBasisLoss {N_S r N : ℕ} {mL : Type*} [Fintype mL] (hr : r ≤ N)
    (samples : Fin N_S → Matrix mL (Fin N) ℝ) :
    ∃ J_opt : Fin r ↪ Fin N, ∀ J : Fin r ↪ Fin N,
      saaBasisLoss samples J_opt ≤ saaBasisLoss samples J := by
  have hne : (Finset.univ : Finset (Fin r ↪ Fin N)).Nonempty :=
    ⟨Fin.castLEEmb hr, Finset.mem_univ _⟩
  obtain ⟨J_opt, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun J : Fin r ↪ Fin N ↦ saaBasisLoss samples J) hne
  exact ⟨J_opt, fun J ↦ hmin J (Finset.mem_univ J)⟩

/-- Column-bootstrapped synthetic low-fidelity matrix combining columns from `samples` according
to `colChoice : n → Fin N_S` (`sections/3-method.tex`, lines 152–156). -/
@[expose, nolint defsWithUnderscore]
def bootstrapColMatrix {N_S : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : n → Fin N_S) : Matrix mL n ℝ :=
  Matrix.of fun i j ↦ samples (colChoice j) i j

/-- Definitional formula for `bootstrapColMatrix`. -/
theorem bootstrapColMatrix_def {N_S : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : n → Fin N_S) :
    bootstrapColMatrix samples colChoice = Matrix.of fun i j ↦ samples (colChoice j) i j := rfl

/-- Entrywise evaluation of `bootstrapColMatrix`. -/
@[simp, grind =]
theorem bootstrapColMatrix_apply {N_S : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : n → Fin N_S) (i : mL) (j : n) :
    bootstrapColMatrix samples colChoice i j = samples (colChoice j) i j := rfl

/-- Column `j` of `bootstrapColMatrix samples colChoice` agrees with column `j` of
`samples (colChoice j)`. -/
@[simp, grind =]
theorem col_bootstrapColMatrix {N_S : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : n → Fin N_S) (j : n) :
    (bootstrapColMatrix samples colChoice).col j = (samples (colChoice j)).col j := rfl

/-- Column-bootstrapping a constant ensemble `fun _ : Fin N_S ↦ L` returns `L`. -/
theorem bootstrapColMatrix_const {N_S : ℕ} {mL n : Type*} (L : Matrix mL n ℝ)
    (colChoice : n → Fin N_S) :
    bootstrapColMatrix (fun _ : Fin N_S ↦ L) colChoice = L := by
  ext i j; rfl

/-- Ensemble of `N_b` column-bootstrapped synthetic low-fidelity matrices
(`sections/3-method.tex`, Eq. (16)). -/
@[expose, nolint defsWithUnderscore]
def bootstrapColEnsemble {N_S N_b : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : Fin N_b → n → Fin N_S) :
    Fin N_b → Matrix mL n ℝ :=
  fun b ↦ bootstrapColMatrix samples (colChoice b)

/-- Definitional formula for `bootstrapColEnsemble`. -/
theorem bootstrapColEnsemble_def {N_S N_b : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : Fin N_b → n → Fin N_S) :
    bootstrapColEnsemble samples colChoice =
      fun b ↦ bootstrapColMatrix samples (colChoice b) := rfl

/-- Entrywise evaluation of `bootstrapColEnsemble`. -/
@[simp, grind =]
theorem bootstrapColEnsemble_apply {N_S N_b : ℕ} {mL n : Type*}
    (samples : Fin N_S → Matrix mL n ℝ) (colChoice : Fin N_b → n → Fin N_S)
    (b : Fin N_b) (i : mL) (j : n) :
    bootstrapColEnsemble samples colChoice b i j = samples (colChoice b j) i j := rfl

/-- Nonnegativity of the column-bootstrapped SAA basis selection loss. -/
theorem saaBasisLoss_bootstrap_nonneg {N_S N_b : ℕ} {mL n r : Type*} [Fintype mL] [Fintype n]
    [Fintype r] (samples : Fin N_S → Matrix mL n ℝ) (colChoice : Fin N_b → n → Fin N_S)
    (J : r → n) :
    0 ≤ saaBasisLoss (bootstrapColEnsemble samples colChoice) J :=
  saaBasisLoss_nonneg _ J

/-- On a constant original ensemble `fun _ : Fin N_S ↦ L` with `1 ≤ N_b`, the column-bootstrapped
SAA basis selection loss equals `basisSelectionLoss L J`. -/
theorem saaBasisLoss_bootstrap_const {N_S N_b : ℕ} (hNb : 1 ≤ N_b) {mL n r : Type*}
    [Fintype mL] [Fintype n] [Fintype r] (L : Matrix mL n ℝ)
    (colChoice : Fin N_b → n → Fin N_S) (J : r → n) :
    saaBasisLoss (bootstrapColEnsemble (fun _ : Fin N_S ↦ L) colChoice) J =
      basisSelectionLoss L J := by
  have hensemble :
      bootstrapColEnsemble (fun _ : Fin N_S ↦ L) colChoice = fun _ : Fin N_b ↦ L := by
    ext b i j; rfl
  rw [hensemble, saaBasisLoss_const hNb L J]

/-- Whenever `r ≤ N`, the finite space `Fin r ↪ Fin N` of `r`-column basis selections admits a
global minimizer of the column-bootstrapped SAA basis selection loss
(`sections/3-method.tex`, Eq. (16)). -/
theorem exists_minimizer_saaBasisLoss_bootstrap {N_S N_b r N : ℕ} {mL : Type*} [Fintype mL]
    (hr : r ≤ N) (samples : Fin N_S → Matrix mL (Fin N) ℝ)
    (colChoice : Fin N_b → Fin N → Fin N_S) :
    ∃ J_opt : Fin r ↪ Fin N, ∀ J : Fin r ↪ Fin N,
      saaBasisLoss (bootstrapColEnsemble samples colChoice) J_opt ≤
        saaBasisLoss (bootstrapColEnsemble samples colChoice) J :=
  exists_minimizer_saaBasisLoss hr (bootstrapColEnsemble samples colChoice)

/-- Vertically-stacked sample matrix assembling `N_S` realizations into a `(Fin N_S × mL) × n`
matrix. -/
@[expose, nolint defsWithUnderscore]
def verticalStackMatrix {N_S : ℕ} {mL n : Type*} (samples : Fin N_S → Matrix mL n ℝ) :
    Matrix (Fin N_S × mL) n ℝ :=
  Matrix.of fun p j ↦ samples p.1 p.2 j

/-- Definitional formula for `verticalStackMatrix`. -/
theorem verticalStackMatrix_def {N_S : ℕ} {mL n : Type*} (samples : Fin N_S → Matrix mL n ℝ) :
    verticalStackMatrix samples = Matrix.of fun p j ↦ samples p.1 p.2 j := rfl

/-- Entrywise evaluation of `verticalStackMatrix`. -/
@[simp, grind =]
theorem verticalStackMatrix_apply {N_S : ℕ} {mL n : Type*} (samples : Fin N_S → Matrix mL n ℝ)
    (p : Fin N_S × mL) (j : n) :
    verticalStackMatrix samples p j = samples p.1 p.2 j := rfl

/-- Blockwise evaluation of `idApprox` on `verticalStackMatrix samples` with shared weights `C`. -/
@[simp, grind =]
theorem idApprox_verticalStackMatrix_apply {N_S : ℕ} {mL n r : Type*} [Fintype r]
    (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) (p : Fin N_S × mL)
    (j : n) :
    idApprox (verticalStackMatrix samples) J C p j = idApprox (samples p.1) J C p.2 j := by
  simp

/-- Squared Frobenius residual decomposition for `verticalStackMatrix` across all `N_S` blocks. -/
theorem frobenius_sub_verticalStackMatrix_sq {N_S : ℕ} {mL n r : Type*} [Fintype mL]
    [Fintype n] [Fintype r] (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    ‖verticalStackMatrix samples - idApprox (verticalStackMatrix samples) J C‖ ^ 2 =
      ∑ i : Fin N_S, ‖samples i - idApprox (samples i) J C‖ ^ 2 := by
  rw [frobenius_sq_eq_sum_entries, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_sq_eq_sum_entries]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

/-- `saaBasisLoss samples J` never exceeds `(1 / N_S)` times the squared Frobenius residual of
`verticalStackMatrix samples` with any single shared weight matrix `C`. -/
theorem saaBasisLoss_le_verticalStackMatrix_error {N_S : ℕ} {mL n r : Type*} [Fintype mL]
    [Fintype n] [Fintype r] (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    saaBasisLoss samples J ≤
      (1 / (N_S : ℝ)) *
        ‖verticalStackMatrix samples - idApprox (verticalStackMatrix samples) J C‖ ^ 2 := by
  rw [saaBasisLoss_def, frobenius_sub_verticalStackMatrix_sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ basisSelectionLoss_le_frobenius_sub_sq (samples i) J C)
    (by positivity)

/-- `saaBasisLoss samples J` is bounded above by `(1 / N_S)` times the optimal stacked projection
loss `basisSelectionLoss (verticalStackMatrix samples) J`. -/
theorem saaBasisLoss_le_div_basisSelectionLoss_verticalStackMatrix {N_S : ℕ} {mL n r : Type*}
    [Fintype mL] [Fintype n] [Fintype r] (samples : Fin N_S → Matrix mL n ℝ) (J : r → n) :
    saaBasisLoss samples J ≤
      (1 / (N_S : ℝ)) * basisSelectionLoss (verticalStackMatrix samples) J :=
  saaBasisLoss_le_verticalStackMatrix_error samples J
    (leastSquaresInterpMatrix (verticalStackMatrix samples) J)

/-- Simulated annealing Metropolis acceptance probability from `lossCurr` to `lossNext` at
temperature `temp`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def metropolisAcceptProb (lossCurr lossNext temp : ℝ) : ℝ :=
  if lossNext < lossCurr then 1 else Real.exp (-(lossNext - lossCurr) / temp)

/-- Definitional formula for `metropolisAcceptProb`. -/
theorem metropolisAcceptProb_def (lossCurr lossNext temp : ℝ) :
    metropolisAcceptProb lossCurr lossNext temp =
      if lossNext < lossCurr then 1 else Real.exp (-(lossNext - lossCurr) / temp) := rfl

/-- Strictly improving candidate moves (`lossNext < lossCurr`) have acceptance probability `1`. -/
theorem metropolisAcceptProb_of_lt {lossCurr lossNext : ℝ} (h : lossNext < lossCurr) (temp : ℝ) :
    metropolisAcceptProb lossCurr lossNext temp = 1 := by
  rw [metropolisAcceptProb_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- On non-improving moves (`lossCurr ≤ lossNext`), `metropolisAcceptProb` equals the Boltzmann
factor `Real.exp (-(lossNext - lossCurr) / temp)`. -/
theorem metropolisAcceptProb_of_le {lossCurr lossNext : ℝ} (h : lossCurr ≤ lossNext) (temp : ℝ) :
    metropolisAcceptProb lossCurr lossNext temp = Real.exp (-(lossNext - lossCurr) / temp) := by
  rw [metropolisAcceptProb_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- Every non-worsening move (`lossNext ≤ lossCurr`) has Metropolis acceptance probability `1`. -/
theorem metropolisAcceptProb_eq_one_of_le {lossCurr lossNext : ℝ} (hle : lossNext ≤ lossCurr)
    (temp : ℝ) : metropolisAcceptProb lossCurr lossNext temp = 1 := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact metropolisAcceptProb_of_lt hlt temp
  · rw [metropolisAcceptProb_of_le le_rfl, sub_self, neg_zero, zero_div, Real.exp_zero]

/-- For `0 < temp`, `metropolisAcceptProb lossCurr lossNext temp` lies strictly in `(0, 1]`. -/
theorem metropolisAcceptProb_pos_and_le_one {lossCurr lossNext temp : ℝ} (ht : 0 < temp) :
    0 < metropolisAcceptProb lossCurr lossNext temp ∧
      metropolisAcceptProb lossCurr lossNext temp ≤ 1 := by
  rw [metropolisAcceptProb_def]
  split_ifs with hlt
  · exact ⟨zero_lt_one, le_rfl⟩
  · have hexp_nonpos : -(lossNext - lossCurr) / temp ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (not_lt.mp hlt))) ht.le
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hexp_nonpos⟩

/-- For `0 < temp`, `metropolisAcceptProb lossCurr · temp` is strictly decreasing on
`Set.Ici lossCurr`. -/
theorem metropolisAcceptProb_strictAntiOn {lossCurr temp : ℝ} (ht : 0 < temp) :
    StrictAntiOn (fun lossNext ↦ metropolisAcceptProb lossCurr lossNext temp)
      (Set.Ici lossCurr) := by
  intro a ha b hb hab
  dsimp only
  rw [metropolisAcceptProb_of_le ha temp, metropolisAcceptProb_of_le hb temp]
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) ht)

/-- As `temp → 0⁺`, `metropolisAcceptProb` on any worsening move (`lossCurr < lossNext`) tends to
`0`. -/
theorem tendsto_metropolisAcceptProb_temp_zero_of_gt {lossCurr lossNext : ℝ}
    (hgt : lossCurr < lossNext) :
    Tendsto (fun temp : ℝ ↦ metropolisAcceptProb lossCurr lossNext temp) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [metropolisAcceptProb_of_le hgt.le, div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_inv_nhdsGT_zero)

end Papers.arxiv_2509_12243
