module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Meyer, "Sign and signed rank tests
   for paired functions", arXiv:2509.24170 (v2), https://arxiv.org/abs/2509.24170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2509_24170.FunctionalSignTests
public import Papers.arxiv_2509_24170.SignedDoublyRanked

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Empirical Study Data-Generating Process and Shift Alternatives

This module formalizes Section 5 of Mark J. Meyer, *Sign and signed rank tests for paired
functions* (`arXiv:2509.24170v2`, `signed_drt.tex`, lines 271–371)
under standard Lean axioms:

1. **Karhunen–Loève basis, expansion, and correlation structure (lines 275–284)**:
   the orthonormal sine basis $\phi_k(s) = \sqrt{2}\sin[(k + \tfrac{1}{2})\pi s]$ on $[0, 1]$
   (`klBasisFun`, `klBasisFun_orthonormal`), decay weights
   $\lambda_k^{1/2} = [(k + \tfrac{1}{2})\pi]^{-1}$ (`klScale`, `klScale_pos`), finite-rank
   expansion $X_{ij}(s)$ (`klExpansion`, `klExpansion_inner_klBasisFun`), and the $2 \times 2$
   within-subject correlation matrix $\Sigma(\rho)$ (`corrMatrix2`, `corrMatrix2_isSymm`,
   `corrMatrix2_det`, `corrMatrix2_posSemidef_iff`, `corrMatrix2_posDef_iff`,
   `corrMatrix2_posSemidef_study_rhos`).
2. **Noisy paired-curve data-generating process (lines 274–284)**:
   the additive shift-plus-KL-plus-noise model (`noisyPairedCurves`), null condition-swap
   antisymmetry (`noisyPairedCurves_null_swap`), and null reflection symmetry and exact Wilcoxon /
   binomial distributions under condition-exchangeable subject inputs
   (`noisyPairedCurves_null_diff_symm`, `noisyPairedCurves_null_trapezoidal_hasLaw`,
   `noisyPairedCurves_null_sdrt_hasLaw`).
3. **Shift alternatives, uniform trapezoidal quadrature, and grid parity (lines 274, 345–352)**:
   linear and quadratic alternative shift profiles $\Delta_1(s) = \xi s$ and
   $\Delta_2(s) = \xi \cdot 4s(1 - s)$ (`shiftLinear`, `shiftQuadratic`, `integral_shiftLinear`,
   `integral_shiftQuadratic`, `shiftLinear_pos`, `shiftQuadratic_pos`, `shiftQuadratic_half`,
   `shiftQuadratic_le`), exact uniform-grid trapezoidal quadrature (`uniformUnitGrid`,
   `trapezoidal_shiftLinear_uniform`, `trapezoidal_shiftQuadratic_uniform`), and grid-parity
   analysis of the four simulation grid densities $S \in \{40, 80, 120, 360\}$
   (`simGridCounts_even`, `evenGridPosProb_lt_half_of_even`,
   `simGridCounts_evenGridPosProb_lt_half`).

## Main declarations

- **Karhunen–Loève expansion & correlation matrix**: `klBasisFun`, `klBasisFun_def`,
  `continuous_klBasisFun`, `klScale`, `klScale_def`, `klScale_pos`, `klExpansion`,
  `klExpansion_def`, `continuous_klExpansion`, `klBasisFun_orthonormal`,
  `klExpansion_inner_klBasisFun`, `corrMatrix2`, `corrMatrix2_def`, `corrMatrix2_isSymm`,
  `corrMatrix2_det`, `corrMatrix2_dotProduct_mulVec`, `corrMatrix2_posSemidef_iff`,
  `corrMatrix2_posDef_iff`, `corrMatrix2_posSemidef_study_rhos`.
- **Noisy paired curves & shift alternatives**: `noisyPairedCurves`, `noisyPairedCurves_def`,
  `pairedDiff_noisyPairedCurves`, `noisyPairedCurves_null_swap`,
  `noisyPairedCurves_null_diff_symm`, `noisyPairedCurves_null_trapezoidal_hasLaw`,
  `noisyPairedCurves_null_sdrt_hasLaw`, `shiftLinear`, `shiftLinear_def`, `shiftQuadratic`,
  `shiftQuadratic_def`, `integral_shiftLinear`, `integral_shiftQuadratic`, `shiftLinear_pos`,
  `shiftQuadratic_pos`, `shiftQuadratic_half`, `shiftQuadratic_le`, `uniformUnitGrid`,
  `uniformUnitGrid_def`, `trapezoidal_shiftLinear_uniform`, `trapezoidal_shiftQuadratic_uniform`,
  `simGridCounts_even`, `evenGridPosProb_lt_half_of_even`,
  `simGridCounts_evenGridPosProb_lt_half`.

## Source correspondence

From `signed_drt.tex` (`arXiv:2509.24170v2`, lines 271–371):

- Section 5 (`\label{s:sim}`, lines 271–284): `klBasisFun`, `klScale`, `klExpansion`,
  `klBasisFun_orthonormal`, `klExpansion_inner_klBasisFun`, `corrMatrix2`,
  `corrMatrix2_posSemidef_iff`, `corrMatrix2_posSemidef_study_rhos`.
- Simulation grid sizes and Table 1 / Table 2 (`\label{t:fdr}`, `\label{t:fdrdb}`, lines 274,
  285–371): `simGridCounts_even`, `evenGridPosProb_lt_half_of_even`,
  `simGridCounts_evenGridPosProb_lt_half`.
- Data-generating process and shift alternatives $\Delta_1(s), \Delta_2(s)$ (lines 345–352):
  `noisyPairedCurves`, `noisyPairedCurves_null_swap`, `noisyPairedCurves_null_diff_symm`,
  `noisyPairedCurves_null_trapezoidal_hasLaw`, `noisyPairedCurves_null_sdrt_hasLaw`,
  `shiftLinear`, `shiftQuadratic`, `integral_shiftLinear`, `integral_shiftQuadratic`,
  `shiftLinear_pos`, `shiftQuadratic_pos`, `shiftQuadratic_half`, `shiftQuadratic_le`,
  `uniformUnitGrid`, `trapezoidal_shiftLinear_uniform`, `trapezoidal_shiftQuadratic_uniform`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2509_24170

/-! ### Section 5: Karhunen–Loève Expansion and Within-Subject Correlation -/

section KarhunenLoeve

/-- The `k`-th (0-indexed) Karhunen–Loève eigenfunction
$\phi_k(s) = \sqrt{2}\sin[(k + \tfrac{1}{2})\pi s]$ on $[0, 1]$. -/
def klBasisFun (k : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * s)

/-- Definitional unfolding of `klBasisFun`. -/
lemma klBasisFun_def (k : ℕ) (s : ℝ) :
    klBasisFun k s = Real.sqrt 2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * s) :=
  rfl

/-- Each Karhunen–Loève basis function `klBasisFun k` is continuous on `ℝ`. -/
theorem continuous_klBasisFun (k : ℕ) : Continuous (klBasisFun k) := by
  have heq : klBasisFun k = fun s : ℝ ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1 / 2) * Real.pi * s) :=
    rfl
  rw [heq]
  fun_prop

/-- The `k`-th (0-indexed) Karhunen–Loève singular-value weight
$[(k + \tfrac{1}{2})\pi]^{-1}$. -/
def klScale (k : ℕ) : ℝ :=
  (((k : ℝ) + 1 / 2) * Real.pi)⁻¹

/-- Definitional unfolding of `klScale`. -/
lemma klScale_def (k : ℕ) :
    klScale k = (((k : ℝ) + 1 / 2) * Real.pi)⁻¹ :=
  rfl

/-- Every Karhunen–Loève scale factor `klScale k` is strictly positive. -/
theorem klScale_pos (k : ℕ) : 0 < klScale k := by
  rw [klScale_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Truncated `K`-term Karhunen–Loève expansion
$\sum_{k=0}^{K-1} \lambda_k^{1/2} z_k \phi_k(s)$. -/
def klExpansion (K : ℕ) (z : Fin K → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin K, klScale k.1 * z k * klBasisFun k.1 s

/-- Definitional unfolding of `klExpansion`. -/
lemma klExpansion_def (K : ℕ) (z : Fin K → ℝ) (s : ℝ) :
    klExpansion K z s = ∑ k : Fin K, klScale k.1 * z k * klBasisFun k.1 s :=
  rfl

/-- Every finite-rank Karhunen–Loève expansion `klExpansion K z` is continuous on `ℝ`. -/
theorem continuous_klExpansion (K : ℕ) (z : Fin K → ℝ) :
    Continuous (klExpansion K z) := by
  classical
  have hsum : ∀ s : Finset (Fin K),
      Continuous (fun x : ℝ ↦ ∑ k ∈ s, klScale k.1 * z k * klBasisFun k.1 x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_klBasisFun a.1).const_mul _).add ih
  exact hsum Finset.univ

private lemma integral_cos_mul_zero_one {c : ℝ} (hc : c ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (c * s) = Real.sin c / c := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * s) * c / c) s :=
      ((Real.hasDerivAt_sin (c * s)).comp s h1).div_const c
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp

private lemma integral_cos_nat_mul_pi_zero_one {m : ℕ} (hm : m ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (((m : ℝ) * Real.pi) * s) = 0 := by
  have hc : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) Real.pi_ne_zero
  rw [integral_cos_mul_zero_one hc, Real.sin_nat_mul_pi, zero_div]

private lemma integral_cos_int_mul_pi_zero_one {m : ℤ} (hm : m ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (((m : ℝ) * Real.pi) * s) = 0 := by
  have hc : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  rw [integral_cos_mul_zero_one hc, Real.sin_int_mul_pi, zero_div]

/-- Orthonormality of the Karhunen–Loève basis functions on $L^2([0, 1])$. -/
theorem klBasisFun_orthonormal (j k : ℕ) :
    ∫ s in (0 : ℝ)..1, klBasisFun j s * klBasisFun k s = if j = k then 1 else 0 := by
  let a : ℝ := ((j : ℝ) + 1 / 2) * Real.pi
  let b : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have hprod : ∀ s : ℝ, klBasisFun j s * klBasisFun k s =
      Real.cos ((((j : ℤ) - (k : ℤ) : ℝ) * Real.pi) * s) -
        Real.cos ((((j + k + 1 : ℕ) : ℝ) * Real.pi) * s) := by
    intro s
    rw [klBasisFun_def, klBasisFun_def]
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig : 2 * (Real.sin (a * s) * Real.sin (b * s)) =
        Real.cos (a * s - b * s) - Real.cos (a * s + b * s) := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    have hmul : (Real.sqrt 2 * Real.sin (a * s)) * (Real.sqrt 2 * Real.sin (b * s)) =
        (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (a * s) * Real.sin (b * s)) := by ring
    have harg1 : a * s - b * s = (((j : ℤ) - (k : ℤ) : ℝ) * Real.pi) * s := by
      dsimp only [a, b]; push_cast; ring
    have harg2 : a * s + b * s = (((j + k + 1 : ℕ) : ℝ) * Real.pi) * s := by
      dsimp only [a, b]; push_cast; ring
    change (Real.sqrt 2 * Real.sin (a * s)) * (Real.sqrt 2 * Real.sin (b * s)) = _
    rw [hmul, hsqrt, htrig, harg1, harg2]
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos ((((j : ℤ) - (k : ℤ) : ℝ) * Real.pi) * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos ((((j + k + 1 : ℕ) : ℝ) * Real.pi) * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hcongr : ∫ s in (0 : ℝ)..1, klBasisFun j s * klBasisFun k s =
      ∫ s in (0 : ℝ)..1, (Real.cos ((((j : ℤ) - (k : ℤ) : ℝ) * Real.pi) * s) -
        Real.cos ((((j + k + 1 : ℕ) : ℝ) * Real.pi) * s)) :=
    intervalIntegral.integral_congr fun s _ ↦ hprod s
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    integral_cos_nat_mul_pi_zero_one (Nat.succ_ne_zero (j + k)), sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    rw [ite_eq_right (fun h ↦ absurd h hjk)]
    simpa only [Int.cast_sub, Int.cast_natCast] using integral_cos_int_mul_pi_zero_one hne

/-- The $L^2([0, 1])$ inner product of `klExpansion K z` with `klBasisFun k.1` recovers the
weighted coefficient `klScale k.1 * z k`. -/
theorem klExpansion_inner_klBasisFun (K : ℕ) (z : Fin K → ℝ) (k : Fin K) :
    ∫ s in (0 : ℝ)..1, klExpansion K z s * klBasisFun k.1 s = klScale k.1 * z k := by
  have hsum : ∀ s : ℝ, klExpansion K z s * klBasisFun k.1 s =
      ∑ j : Fin K, (klScale j.1 * z j) * (klBasisFun j.1 s * klBasisFun k.1 s) := by
    intro s
    rw [klExpansion_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcongr : ∫ s in (0 : ℝ)..1, klExpansion K z s * klBasisFun k.1 s =
      ∫ s in (0 : ℝ)..1,
        ∑ j : Fin K, (klScale j.1 * z j) * (klBasisFun j.1 s * klBasisFun k.1 s) :=
    intervalIntegral.integral_congr fun s _ ↦ hsum s
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      IntervalIntegrable
        (fun s : ℝ ↦ (klScale j.1 * z j) * (klBasisFun j.1 s * klBasisFun k.1 s))
        volume 0 1 := fun j _ ↦
    (((continuous_klBasisFun j.1).mul (continuous_klBasisFun k.1)).const_mul
      _).intervalIntegrable 0 1
  rw [hcongr, intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul, klBasisFun_orthonormal]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    simp [hval]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

end KarhunenLoeve

section CorrelationMatrix

/-- Within-subject $2 \times 2$ correlation matrix $\Sigma(\rho)$ with unit diagonal and
off-diagonal correlation $\rho$. -/
def corrMatrix2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, ρ], ![ρ, 1]]

/-- Definitional unfolding of `corrMatrix2`. -/
lemma corrMatrix2_def (ρ : ℝ) :
    corrMatrix2 ρ = Matrix.of ![![1, ρ], ![ρ, 1]] :=
  rfl

/-- `corrMatrix2 ρ` is symmetric for every `ρ : ℝ`. -/
theorem corrMatrix2_isSymm (ρ : ℝ) : (corrMatrix2 ρ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `corrMatrix2 ρ` equals `1 - ρ ^ 2`. -/
theorem corrMatrix2_det (ρ : ℝ) : (corrMatrix2 ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two, corrMatrix2_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Quadratic form identity for `corrMatrix2 ρ`:
$v^\top \Sigma(\rho) v = (v_0 + \rho v_1)^2 + (1 - \rho^2) v_1^2$. -/
theorem corrMatrix2_dotProduct_mulVec (ρ : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (corrMatrix2 ρ *ᵥ v) = (v 0 + ρ * v 1) ^ 2 + (1 - ρ ^ 2) * (v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, corrMatrix2_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `corrMatrix2 ρ` is positive semidefinite if and only if `-1 ≤ ρ ∧ ρ ≤ 1`. -/
theorem corrMatrix2_posSemidef_iff (ρ : ℝ) :
    (corrMatrix2 ρ).PosSemidef ↔ -1 ≤ ρ ∧ ρ ≤ 1 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have h := hquad ![-ρ, 1]
    simp only [star_trivial] at h
    rw [corrMatrix2_dotProduct_mulVec] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hsq : ρ ^ 2 ≤ 1 := by linarith
    constructor <;> nlinarith
  · refine ⟨Matrix.isHermitian_iff_isSymm.mpr (corrMatrix2_isSymm ρ), fun v ↦ ?_⟩
    simp only [star_trivial]
    rw [corrMatrix2_dotProduct_mulVec]
    have h1 : 0 ≤ (v 0 + ρ * v 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have h3 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
    positivity

/-- `corrMatrix2 ρ` is positive definite if and only if `-1 < ρ ∧ ρ < 1`. -/
theorem corrMatrix2_posDef_iff (ρ : ℝ) :
    (corrMatrix2 ρ).PosDef ↔ -1 < ρ ∧ ρ < 1 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hne : (![-ρ, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      simp at h1
    have h := hquad hne
    simp only [star_trivial] at h
    rw [corrMatrix2_dotProduct_mulVec] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hsq : ρ ^ 2 < 1 := by linarith
    constructor <;> nlinarith
  · refine ⟨Matrix.isHermitian_iff_isSymm.mpr (corrMatrix2_isSymm ρ), fun v hv ↦ ?_⟩
    simp only [star_trivial]
    rw [corrMatrix2_dotProduct_mulVec]
    have hdet : 0 < 1 - ρ ^ 2 := by nlinarith
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i <;> simp [h0, hv1]
      rw [hv1]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hpos : 0 < (1 - ρ ^ 2) * (v 1) ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hv1)
      linarith [sq_nonneg (v 0 + ρ * v 1)]

/-- All three within-subject correlation parameters $\rho \in \{1/2, 3/4, 2/3\}$ used in the
empirical study satisfy $0 < 1 - \rho^2$ and yield positive definite (hence positive
semidefinite) correlation matrices $\Sigma(\rho)$. -/
theorem corrMatrix2_posSemidef_study_rhos :
    ∀ ρ ∈ ({1 / 2, 3 / 4, 2 / 3} : Set ℝ),
      0 < 1 - ρ ^ 2 ∧ (corrMatrix2 ρ).PosDef ∧ (corrMatrix2 ρ).PosSemidef := by
  intro ρ hρ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl <;>
    exact ⟨by norm_num, (corrMatrix2_posDef_iff _).mpr (by norm_num),
      (corrMatrix2_posSemidef_iff _).mpr (by norm_num)⟩

end CorrelationMatrix

/-! ### Section 5: Noisy Paired-Curve Process, Null Symmetry, and Shift Alternatives -/

section NoisyPairedCurves

/-- Noisy paired-curve data-generating model:
$Y_{i0}(s) = X_{i0}(s) + \varepsilon_{i0}(s)$ and
$Y_{i1}(s) = \Delta(s) + X_{i1}(s) + \varepsilon_{i1}(s)$, where $X_{ij}(s)$ is the `K`-term
Karhunen–Loève expansion with coefficients `Z i j`. -/
def noisyPairedCurves {n : ℕ} (K : ℕ) (Δ : ℝ → ℝ)
    (Z : Fin n → Fin 2 → Fin K → ℝ) (ε : Fin n → Fin 2 → ℝ → ℝ)
    (i : Fin n) (j : Fin 2) (s : ℝ) : ℝ :=
  (if j = 1 then Δ s else 0) + klExpansion K (Z i j) s + ε i j s

/-- Definitional unfolding of `noisyPairedCurves`. -/
lemma noisyPairedCurves_def {n : ℕ} (K : ℕ) (Δ : ℝ → ℝ)
    (Z : Fin n → Fin 2 → Fin K → ℝ) (ε : Fin n → Fin 2 → ℝ → ℝ)
    (i : Fin n) (j : Fin 2) (s : ℝ) :
    noisyPairedCurves K Δ Z ε i j s =
      (if j = 1 then Δ s else 0) + klExpansion K (Z i j) s + ε i j s :=
  rfl

/-- Pointwise paired difference curve under `noisyPairedCurves K Δ Z ε`:
$D_i(s) = \Delta(s) + (X_{i1}(s) - X_{i0}(s)) + (\varepsilon_{i1}(s) - \varepsilon_{i0}(s))$. -/
theorem pairedDiff_noisyPairedCurves {n : ℕ} (K : ℕ) (Δ : ℝ → ℝ)
    (Z : Fin n → Fin 2 → Fin K → ℝ) (ε : Fin n → Fin 2 → ℝ → ℝ)
    (i : Fin n) (s : ℝ) :
    pairedDiff (noisyPairedCurves K Δ Z ε) i s =
      Δ s + (klExpansion K (Z i 1) s - klExpansion K (Z i 0) s) + (ε i 1 s - ε i 0 s) := by
  rw [pairedDiff_apply, noisyPairedCurves_def, noisyPairedCurves_def]
  have h0 : (0 : Fin 2) ≠ 1 := by decide
  rw [ite_eq_left (rfl : (1 : Fin 2) = 1), ite_eq_right (fun h ↦ absurd h h0)]
  ring

/-- Under the null shift $\Delta = 0$, swapping conditions `0` and `1` in `(Z, ε)` negates the
paired difference curve `pairedDiff (noisyPairedCurves K 0 Z ε) i`. -/
theorem noisyPairedCurves_null_swap {n : ℕ} (K : ℕ)
    (Z : Fin n → Fin 2 → Fin K → ℝ) (ε : Fin n → Fin 2 → ℝ → ℝ) (i : Fin n) :
    pairedDiff
        (noisyPairedCurves K 0
          (fun i' j ↦ Z i' (Equiv.swap 0 1 j))
          (fun i' j ↦ ε i' (Equiv.swap 0 1 j))) i =
      -pairedDiff (noisyPairedCurves K 0 Z ε) i := by
  ext s
  rw [Pi.neg_apply, pairedDiff_noisyPairedCurves, pairedDiff_noisyPairedCurves]
  have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
  rw [hs1, hs0]
  change 0 + (klExpansion K (Z i 0) s - klExpansion K (Z i 1) s) + (ε i 0 s - ε i 1 s) =
    -(0 + (klExpansion K (Z i 1) s - klExpansion K (Z i 0) s) + (ε i 1 s - ε i 0 s))
  ring

private def diffCurveOfPair (K : ℕ) (p : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ)) (s : ℝ) : ℝ :=
  (klExpansion K (p.1 1) s + p.2 1 s) - (klExpansion K (p.1 0) s + p.2 0 s)

private lemma measurable_diffCurveOfPair (K : ℕ) :
    Measurable (diffCurveOfPair K) := by
  refine Measurable.of_eval fun s ↦ ?_
  have hkl (j : Fin 2) :
      Measurable (fun p : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) ↦ klExpansion K (p.1 j) s) := by
    have heq : (fun p : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) ↦ klExpansion K (p.1 j) s) =
        fun p ↦ ∑ k : Fin K, klScale k.1 * p.1 j k * klBasisFun k.1 s := by
      ext p
      exact klExpansion_def K (p.1 j) s
    rw [heq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hp1 : Measurable (fun p : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) ↦ p.1 j k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
    exact (hp1.const_mul (klScale k.1)).mul_const (klBasisFun k.1 s)
  have heps (j : Fin 2) :
      Measurable (fun p : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) ↦ p.2 j s) :=
    (measurable_pi_apply s).comp ((measurable_pi_apply j).comp measurable_snd)
  exact ((hkl 1).add (heps 1)).sub ((hkl 0).add (heps 0))

private lemma diffCurveOfPair_swap (K : ℕ) (p : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ)) :
    diffCurveOfPair K (fun j ↦ p.1 (Equiv.swap 0 1 j), fun j ↦ p.2 (Equiv.swap 0 1 j)) =
      -diffCurveOfPair K p := by
  ext s
  dsimp [diffCurveOfPair]
  have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
  rw [hs1, hs0]
  ring

private lemma pairedDiff_noisyPairedCurves_zero_eq {n : ℕ} (K : ℕ)
    (Z : Fin n → Fin 2 → Fin K → ℝ) (ε : Fin n → Fin 2 → ℝ → ℝ) (i : Fin n) :
    pairedDiff (noisyPairedCurves K 0 Z ε) i = diffCurveOfPair K (Z i, ε i) := by
  ext s
  rw [pairedDiff_noisyPairedCurves]
  dsimp [diffCurveOfPair]
  ring

private lemma iIndepFun_and_symm_of_pair {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Neg α] {n K : ℕ} {Z : Ω → Fin n → Fin 2 → Fin K → ℝ} {ε : Ω → Fin n → Fin 2 → ℝ → ℝ}
    {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ (Z ω i, ε ω i)) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ (Z ω i, ε ω i)))
    (hexch : ∀ i,
      P.map (fun ω ↦ (fun j ↦ Z ω i (Equiv.swap 0 1 j), fun j ↦ ε ω i (Equiv.swap 0 1 j))) =
        P.map (fun ω ↦ (Z ω i, ε ω i)))
    (g : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) → α) (hg : Measurable g)
    (hswap : ∀ p, g (fun j ↦ p.1 (Equiv.swap 0 1 j), fun j ↦ p.2 (Equiv.swap 0 1 j)) = -g p) :
    iIndepFun (fun i ω ↦ g (Z ω i, ε ω i)) P ∧
      (∀ i, Measurable (fun ω ↦ g (Z ω i, ε ω i))) ∧
      (∀ i, P.map (fun ω ↦ -g (Z ω i, ε ω i)) = P.map (fun ω ↦ g (Z ω i, ε ω i))) := by
  refine ⟨hindep.comp (fun _ ↦ g) (fun _ ↦ hg), fun i ↦ hg.comp (hmeas i), fun i ↦ ?_⟩
  let swapPair : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) →
      (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) :=
    fun p ↦ (fun j ↦ p.1 (Equiv.swap 0 1 j), fun j ↦ p.2 (Equiv.swap 0 1 j))
  have hswap_meas : Measurable swapPair :=
    Measurable.prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (Equiv.swap 0 1 j)).comp measurable_fst)
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (Equiv.swap 0 1 j)).comp measurable_snd)
  have hneg : (fun ω ↦ -g (Z ω i, ε ω i)) = g ∘ (swapPair ∘ fun ω ↦ (Z ω i, ε ω i)) := by
    ext ω
    exact (hswap (Z ω i, ε ω i)).symm
  have hpos : (fun ω ↦ g (Z ω i, ε ω i)) = g ∘ (fun ω ↦ (Z ω i, ε ω i)) := rfl
  rw [hneg, hpos, ← Measure.map_map hg (hswap_meas.comp (hmeas i)),
    ← Measure.map_map hg (hmeas i)]
  congr 1
  exact hexch i

/-- Under null shift $\Delta = 0$, if the subject-level random inputs `(Z ω i, ε ω i)` are
independent across `i : Fin n`, measurable, and condition-exchangeable, then for any sampling
grid `grid : Fin S → ℝ`, the grid difference matrix
`D_grid ω := pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid` has independent,
measurable, reflection-symmetric subject trajectories, and `sdrtStatNoZero (D_grid ω)` is
reflection-symmetric around `0` with expectation `0`. -/
theorem noisyPairedCurves_null_diff_symm {Ω : Type*} [MeasurableSpace Ω] {n S : ℕ} (K : ℕ)
    {Z : Ω → Fin n → Fin 2 → Fin K → ℝ} {ε : Ω → Fin n → Fin 2 → ℝ → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ (Z ω i, ε ω i)) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ (Z ω i, ε ω i)))
    (hexch : ∀ i,
      P.map (fun ω ↦ (fun j ↦ Z ω i (Equiv.swap 0 1 j), fun j ↦ ε ω i (Equiv.swap 0 1 j))) =
        P.map (fun ω ↦ (Z ω i, ε ω i)))
    (grid : Fin S → ℝ) :
    let D_grid : Ω → Fin n → Fin S → ℝ :=
      fun ω ↦ pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid
    iIndepFun (fun i ω ↦ D_grid ω i) P ∧
      (∀ i, Measurable (fun ω ↦ D_grid ω i)) ∧
      (∀ i, P.map (fun ω ↦ -D_grid ω i) = P.map (fun ω ↦ D_grid ω i)) ∧
      (P.map (fun ω ↦ -sdrtStatNoZero (D_grid ω)) = P.map (fun ω ↦ sdrtStatNoZero (D_grid ω)) ∧
        ∫ ω, sdrtStatNoZero (D_grid ω) ∂P = 0) := by
  dsimp only
  let evalGrid : (ℝ → ℝ) → (Fin S → ℝ) := fun f k ↦ f (grid k)
  let Φ : (Fin 2 → Fin K → ℝ) × (Fin 2 → ℝ → ℝ) → (Fin S → ℝ) :=
    evalGrid ∘ diffCurveOfPair K
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun k ↦ measurable_pi_apply (grid k)).comp (measurable_diffCurveOfPair K)
  have hswap : ∀ p, Φ (fun j ↦ p.1 (Equiv.swap 0 1 j), fun j ↦ p.2 (Equiv.swap 0 1 j)) = -Φ p := by
    intro p
    ext k
    change diffCurveOfPair K _ (grid k) = -diffCurveOfPair K p (grid k)
    rw [diffCurveOfPair_swap]
    rfl
  obtain ⟨hi, hm, hs⟩ := iIndepFun_and_symm_of_pair hindep hmeas hexch Φ hΦ hswap
  have hD_eq : (fun i ω ↦ pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) =
      fun i ω ↦ Φ (Z ω i, ε ω i) := by
    ext i ω k
    rw [pairedGridDiff_def, pairedDiff_noisyPairedCurves_zero_eq]
    rfl
  have hD_i (i : Fin n) :
      (fun ω ↦ pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) =
        fun ω ↦ Φ (Z ω i, ε ω i) :=
    congrFun hD_eq i
  have hD_neg (i : Fin n) :
      (fun ω ↦ -pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) =
        fun ω ↦ -Φ (Z ω i, ε ω i) :=
    funext fun ω ↦ congrArg Neg.neg (congrFun (hD_i i) ω)
  have hm' : ∀ i, Measurable (fun ω ↦ pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) :=
    fun i ↦ by rw [hD_i i]; exact hm i
  have hs' : ∀ i, P.map (fun ω ↦ -pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) =
      P.map (fun ω ↦ pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) :=
    fun i ↦ by rw [hD_neg i, hD_i i]; exact hs i
  have hi' : iIndepFun (fun i ω ↦ pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid i) P := by
    simpa only [hD_eq] using hi
  exact ⟨hi', hm', hs', sdrtStatNoZero_symmetric_and_mean_zero hi' hm' hs'⟩

/-- Under the null hypotheses of `noisyPairedCurves_null_diff_symm`, if `grid : Fin (m + 1) → ℝ`
and the trapezoidal scores
`trapezoidalDiffStat (pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) grid`
are almost surely nonzero, then `fstIntStat` follows $\mathrm{Bin}(n, 1/2)$. -/
theorem noisyPairedCurves_null_trapezoidal_hasLaw {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (K : ℕ) {Z : Ω → Fin n → Fin 2 → Fin K → ℝ} {ε : Ω → Fin n → Fin 2 → ℝ → ℝ}
    {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ (Z ω i, ε ω i)) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ (Z ω i, ε ω i)))
    (hexch : ∀ i,
      P.map (fun ω ↦ (fun j ↦ Z ω i (Equiv.swap 0 1 j), fun j ↦ ε ω i (Equiv.swap 0 1 j))) =
        P.map (fun ω ↦ (Z ω i, ε ω i)))
    (grid : Fin (m + 1) → ℝ)
    (hzero : ∀ i, ∀ᵐ ω ∂P,
      trapezoidalDiffStat (pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) grid ≠ 0) :
    HasLaw
      (fun ω ↦ fstIntStat (fun i ↦
        trapezoidalDiffStat (pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) grid))
      Bin(n, ⟨1 / 2, by norm_num⟩) P := by
  obtain ⟨hi, hm, hs⟩ := iIndepFun_and_symm_of_pair hindep hmeas hexch (diffCurveOfPair K)
    (measurable_diffCurveOfPair K) (diffCurveOfPair_swap K)
  have hD_eq : (fun i ω ↦ pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) =
      fun i ω ↦ diffCurveOfPair K (Z ω i, ε ω i) := by
    ext i ω s
    exact congrFun (pairedDiff_noisyPairedCurves_zero_eq K (Z ω) (ε ω) i) s
  have hD_i (i : Fin n) :
      (fun ω ↦ pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) =
        fun ω ↦ diffCurveOfPair K (Z ω i, ε ω i) :=
    congrFun hD_eq i
  have hD_neg (i : Fin n) :
      (fun ω ↦ -pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) =
        fun ω ↦ -diffCurveOfPair K (Z ω i, ε ω i) :=
    funext fun ω ↦ congrArg Neg.neg (congrFun (hD_i i) ω)
  have hi' : iIndepFun (fun i ω ↦ pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) P := by
    simpa only [hD_eq] using hi
  have hm' : ∀ i, Measurable (fun ω ↦ pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) :=
    fun i ↦ by rw [hD_i i]; exact hm i
  have hs' : ∀ i, P.map (fun ω ↦ -pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) =
      P.map (fun ω ↦ pairedDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) i) :=
    fun i ↦ by rw [hD_neg i, hD_i i]; exact hs i
  exact fstIntStat_trapezoidal_hasLaw_binomial grid hi' hm' hs' hzero

/-- Under the null hypotheses of `noisyPairedCurves_null_diff_symm`, if the signed-rank grid
summaries `sdrtSummaryNoZero (pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid)` are
almost surely nonzero with distinct magnitudes, then `sdrtStatNoZero` and `sdrtStatPlusNoZero`
follow the exact finite-sample Wilcoxon signed-rank null laws. -/
theorem noisyPairedCurves_null_sdrt_hasLaw {Ω : Type*} [MeasurableSpace Ω] {n S : ℕ} (K : ℕ)
    {Z : Ω → Fin n → Fin 2 → Fin K → ℝ} {ε : Ω → Fin n → Fin 2 → ℝ → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ (Z ω i, ε ω i)) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ (Z ω i, ε ω i)))
    (hexch : ∀ i,
      P.map (fun ω ↦ (fun j ↦ Z ω i (Equiv.swap 0 1 j), fun j ↦ ε ω i (Equiv.swap 0 1 j))) =
        P.map (fun ω ↦ (Z ω i, ε ω i)))
    (grid : Fin S → ℝ)
    (hzero : ∀ᵐ ω ∂P,
      ∀ i, sdrtSummaryNoZero (pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid) i ≠ 0)
    (habs : ∀ᵐ ω ∂P,
      ∀ i j, i ≠ j →
        |sdrtSummaryNoZero (pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid) i| ≠
          |sdrtSummaryNoZero (pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid) j|) :
    HasLaw (fun ω ↦ sdrtStatNoZero (pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid))
        (ProbabilityTheory.wilcoxonNullLaw n) P ∧
      HasLaw (fun ω ↦ sdrtStatPlusNoZero (pairedGridDiff (noisyPairedCurves K 0 (Z ω) (ε ω)) grid))
        (ProbabilityTheory.wilcoxonPlusNullLaw n) P := by
  obtain ⟨hindep_D, hmeas_D, hsym_D, _⟩ :=
    noisyPairedCurves_null_diff_symm K hindep hmeas hexch grid
  exact ⟨sdrtStatNoZero_hasLaw_wilcoxonNullLaw hindep_D hmeas_D hsym_D hzero habs,
    sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw hindep_D hmeas_D hsym_D hzero habs⟩

end NoisyPairedCurves

section ShiftAlternatives

/-- Linear alternative shift function $\Delta_1(s) = \xi s$. -/
def shiftLinear (ξ s : ℝ) : ℝ :=
  ξ * s

/-- Definitional unfolding of `shiftLinear`. -/
lemma shiftLinear_def (ξ s : ℝ) : shiftLinear ξ s = ξ * s :=
  rfl

/-- Evaluation of `shiftLinear`. -/
@[simp]
lemma shiftLinear_apply (ξ s : ℝ) : shiftLinear ξ s = ξ * s :=
  rfl

/-- Quadratic alternative shift function $\Delta_2(s) = \xi \cdot 4s(1 - s)$. -/
def shiftQuadratic (ξ s : ℝ) : ℝ :=
  ξ * (4 * s * (1 - s))

/-- Definitional unfolding of `shiftQuadratic`. -/
lemma shiftQuadratic_def (ξ s : ℝ) : shiftQuadratic ξ s = ξ * (4 * s * (1 - s)) :=
  rfl

/-- Evaluation of `shiftQuadratic`. -/
@[simp]
lemma shiftQuadratic_apply (ξ s : ℝ) : shiftQuadratic ξ s = ξ * (4 * s * (1 - s)) :=
  rfl

/-- Exact integral of $\Delta_1(s) = \xi s$ over $[0, 1]$: $\int_0^1 \Delta_1(s)\,ds = \xi / 2$. -/
theorem integral_shiftLinear (ξ : ℝ) :
    integralDiffStat 0 1 (shiftLinear ξ) = ξ / 2 := by
  rw [integralDiffStat_def]
  have heq : shiftLinear ξ = fun s : ℝ ↦ ξ * s := rfl
  rw [heq, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Exact integral of $\Delta_2(s) = \xi \cdot 4s(1 - s)$ over $[0, 1]$:
$\int_0^1 \Delta_2(s)\,ds = 2\xi / 3$. -/
theorem integral_shiftQuadratic (ξ : ℝ) :
    integralDiffStat 0 1 (shiftQuadratic ξ) = 2 * ξ / 3 := by
  rw [integralDiffStat_def]
  have heq : shiftQuadratic ξ = fun s : ℝ ↦ ξ * (4 * s - 4 * s ^ 2) := by
    ext s
    rw [shiftQuadratic_def]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * s).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * s ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

/-- For `0 < ξ`, `shiftLinear ξ s` is strictly positive on `(0, 1)`. -/
theorem shiftLinear_pos {ξ s : ℝ} (hξ : 0 < ξ) (hs : s ∈ Set.Ioo 0 1) :
    0 < shiftLinear ξ s := by
  rw [shiftLinear_def]
  exact mul_pos hξ hs.1

/-- For `0 < ξ`, `shiftQuadratic ξ s` is strictly positive on `(0, 1)`. -/
theorem shiftQuadratic_pos {ξ s : ℝ} (hξ : 0 < ξ) (hs : s ∈ Set.Ioo 0 1) :
    0 < shiftQuadratic ξ s := by
  rw [shiftQuadratic_def]
  have h1 : 0 < 1 - s := sub_pos.mpr hs.2
  have h2 : 0 < s := hs.1
  positivity

/-- At the midpoint $s = 1/2$, `shiftQuadratic ξ` attains its peak value $\xi$. -/
lemma shiftQuadratic_half (ξ : ℝ) : shiftQuadratic ξ (1 / 2) = ξ := by
  rw [shiftQuadratic_def]
  norm_num

/-- For `0 ≤ ξ` and every `s : ℝ`, `shiftQuadratic ξ s ≤ ξ` (with equality at `s = 1 / 2`). -/
theorem shiftQuadratic_le {ξ : ℝ} (hξ : 0 ≤ ξ) (s : ℝ) :
    shiftQuadratic ξ s ≤ ξ := by
  rw [shiftQuadratic_def]
  have h1 : 4 * s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (2 * s - 1)]
  nlinarith

/-- Uniform grid $s_k = k / N$ ($k = 0, \dots, N$) on $[0, 1]$. -/
def uniformUnitGrid (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k : ℝ) / (N : ℝ)

/-- Definitional unfolding of `uniformUnitGrid`. -/
lemma uniformUnitGrid_def (N : ℕ) (k : Fin (N + 1)) :
    uniformUnitGrid N k = (k : ℝ) / (N : ℝ) :=
  rfl

/-- Evaluation of `uniformUnitGrid`. -/
@[simp]
lemma uniformUnitGrid_apply (N : ℕ) (k : Fin (N + 1)) :
    uniformUnitGrid N k = (k : ℝ) / (N : ℝ) :=
  rfl

private lemma sum_fin_nat_cast (N : ℕ) :
    ∑ k : Fin N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) N]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_fin_nat_cast_sq (N : ℕ) :
    ∑ k : Fin N, (k : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) N]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact trapezoidal quadrature of $\Delta_1(s) = \xi s$ on the uniform grid of $[0, 1]$ with
$N \ge 1$ panels: the trapezoidal rule is exact and equals $\xi / 2$. -/
theorem trapezoidal_shiftLinear_uniform {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ) :
    trapezoidalDiffStat (shiftLinear ξ) (uniformUnitGrid N) = ξ / 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trapezoidalDiffStat_def]
  have hterm : ∀ k : Fin N,
      ((uniformUnitGrid N k.succ - uniformUnitGrid N k.castSucc) / 2) *
          (shiftLinear ξ (uniformUnitGrid N k.castSucc) +
            shiftLinear ξ (uniformUnitGrid N k.succ)) =
        (ξ / (2 * (N : ℝ) ^ 2)) * (2 * (k : ℝ) + 1) := by
    intro k
    rw [uniformUnitGrid_def, uniformUnitGrid_def, shiftLinear_def, shiftLinear_def,
      Fin.val_succ, Fin.val_castSucc]
    push_cast
    field_simp
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fin_nat_cast N]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- Exact trapezoidal quadrature of $\Delta_2(s) = \xi \cdot 4s(1 - s)$ on the uniform grid of
$[0, 1]$ with $N \ge 1$ panels:
$t_n[\Delta_2] = \frac{2\xi}{3}\left(1 - \frac{1}{N^2}\right)$. -/
theorem trapezoidal_shiftQuadratic_uniform {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ) :
    trapezoidalDiffStat (shiftQuadratic ξ) (uniformUnitGrid N) =
      (2 * ξ / 3) * (1 - 1 / (N : ℝ) ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trapezoidalDiffStat_def]
  have hterm : ∀ k : Fin N,
      ((uniformUnitGrid N k.succ - uniformUnitGrid N k.castSucc) / 2) *
          (shiftQuadratic ξ (uniformUnitGrid N k.castSucc) +
            shiftQuadratic ξ (uniformUnitGrid N k.succ)) =
        (2 * ξ / (N : ℝ) ^ 3) *
          ((2 * (N : ℝ) - 2) * (k : ℝ) - 2 * (k : ℝ) ^ 2 + ((N : ℝ) - 1)) := by
    intro k
    rw [uniformUnitGrid_def, uniformUnitGrid_def, shiftQuadratic_def, shiftQuadratic_def,
      Fin.val_succ, Fin.val_castSucc]
    push_cast
    field_simp
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_fin_nat_cast N, sum_fin_nat_cast_sq N]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- All four simulation grid densities $S \in \{40, 80, 120, 360\}$ in Section 5 are even. -/
theorem simGridCounts_even :
    Even 40 ∧ Even 80 ∧ Even 120 ∧ Even 360 :=
  ⟨⟨20, rfl⟩, ⟨40, rfl⟩, ⟨60, rfl⟩, ⟨180, rfl⟩⟩

/-- For any even grid size $S$, the null positive-sum probability `evenGridPosProb S` is
strictly less than $1 / 2$. -/
theorem evenGridPosProb_lt_half_of_even {S : ℕ} (hEven : Even S) :
    evenGridPosProb S < 1 / 2 := by
  have hNotOdd : ¬ Odd S := Nat.not_odd_iff_even.mpr hEven
  rw [evenGridPosProb_def, ite_eq_right (fun h ↦ absurd h hNotOdd)]
  have hchoose_pos : (0 : ℝ) < (S.choose (S / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self S 2))
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ S := by positivity
  have hprod_pos : 0 < (S.choose (S / 2) : ℝ) * (1 / 2 : ℝ) ^ S := mul_pos hchoose_pos hpow_pos
  linarith

/-- Every simulation grid density $S \in \{40, 80, 120, 360\}$ is even and has
`evenGridPosProb S < 1 / 2`. -/
theorem simGridCounts_evenGridPosProb_lt_half :
    ∀ S ∈ ({40, 80, 120, 360} : Set ℕ), Even S ∧ evenGridPosProb S < 1 / 2 := by
  intro S hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · exact ⟨⟨20, rfl⟩, evenGridPosProb_lt_half_of_even ⟨20, rfl⟩⟩
  · exact ⟨⟨40, rfl⟩, evenGridPosProb_lt_half_of_even ⟨40, rfl⟩⟩
  · exact ⟨⟨60, rfl⟩, evenGridPosProb_lt_half_of_even ⟨60, rfl⟩⟩
  · exact ⟨⟨180, rfl⟩, evenGridPosProb_lt_half_of_even ⟨180, rfl⟩⟩

end ShiftAlternatives

end Papers.arxiv_2509_24170
