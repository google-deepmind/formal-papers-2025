module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Title: Linearly Stable Generalizations of ESFR Schemes
  Authors / Creators: Mathias Dufresne-Piché, Siva Nadarajah
  Copyright: Copyright © 2025 Mathias Dufresne-Piché and Siva Nadarajah
  Source: https://arxiv.org/abs/2510.15043 (arXiv:2510.15043v1)
  License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    Canonical URL: https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided "as is" without warranties or conditions of any kind
    (see CC BY 4.0 Section 5).
  Adaptation Notice: AI-generated Lean 4 formalization and companion documentation
    adapted from the source preprint.
  Non-Endorsement: The licensors do not endorse this adapted work or its use.
-/

public import Papers.arxiv_2510_15043.StabilityAndConservation
public import Papers.arxiv_2510_15043.VonNeumann
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Linear Instability Counterexample for Generalized Sobolev Stable FR (GSFR) Schemes

This module formalizes Section 3.3 and Appendix B of Dufresne-Piché and Nadarajah
(`arXiv:2510.15043v1`):

1. **GSFR Filtering Matrix (`gsfrMatrix`, Eq. 36)**:
   $$\mathbf{Q}_{GSFR} = \sum_{k=1}^p b_k (\mathbf{D}^k)^T \mathbf{M} \mathbf{D}^k,$$
   which is symmetric (`gsfrMatrix_isSymm`), satisfies $(\hat{\mathbf{e}}^0)^T \mathbf{Q}_{GSFR} =
   \mathbf{Q}_{GSFR} \hat{\mathbf{e}}^0 = 0$ in the Legendre basis (`gsfrMatrix_row_zero`,
   `gsfrMatrix_col_zero`), and satisfies $\mathbf{M} + \mathbf{Q}_{GSFR} \succ 0$ whenever
   $b_k \ge 0$ (`gsfrMatrix_massAdd_posDef_of_nonneg`).
2. **Global Periodic System Matrix (`frPeriodicSystemMatrix`, Eq. 44)**:
   Constructs the global semi-discrete operator $\mathbf{A}_{sys} \in
   \mathbb{R}^{(p+1)N \times (p+1)N}$ on a uniform periodic mesh of $N$ elements on $[-1, 1]$
   and proves that discrete Bloch modes $\hat{\mathbf{u}}_k^h = e^{ik\theta}\hat{\mathbf{v}}$
   with $\theta = 2\pi m / N$ lift eigenvalues $\mu$ of $\mathbf{H}_{FR}(\theta)$ to
   eigenvalues $\lambda = -a N \mu$ of $\mathbf{A}_{sys}$
   (`hasEigenvalue_frPeriodicSystemMatrix_of_bloch`).
3. **Explicit Instability for $p = 3$ (`gsfr_p3_unstable_eigenvalue`)**:
   For $p = 3$, pure upwind flux ($\alpha = 0$), $b_1 = 0.03$, $b_2 = 0.03$, $b_3 = 0.0075$,
   advection speed $a = 2$, and $N = 10$ periodic elements on $[-1, 1]$, we evaluate the exact
   $4 \times 4$ characteristic polynomial at mode $m = 7$ ($\theta = 7\pi/5$) and prove via
   continuous $\arctan$-argument monotonicity along the imaginary axis that $\mathbf{A}_{sys}$
   possesses an eigenvalue $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > 0$.

## Source correspondence

* `paper.tex`, Section 3.3 (`eq:GSFR`, lines 457–463).
* `paper.tex`, Appendix B (`app2`, Eq. (44), lines 960–983).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2510_15043

/-! ## Generalized Sobolev Stable FR (GSFR) Matrix (Section 3.3, Equation (36)) -/

/-- The Generalized Sobolev Stable FR (GSFR) matrix
$\mathbf{Q}_{GSFR} = \sum_{k=1}^p b_k (\mathbf{D}^k)^T \mathbf{M} \mathbf{D}^k$ (Eq. 36),
indexed by $k \in \mathrm{Fin}\,p$ corresponding to derivative order $k + 1 \in \{1, \dots, p\}$. -/
@[expose, nolint defsWithUnderscore]
def gsfrMatrix (p : ℕ) (B : PolyBasis p) (b : Fin p → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  ∑ k : Fin p, b k • ((B.derivMatrix ^ (k.1 + 1))ᵀ * B.massMatrix * B.derivMatrix ^ (k.1 + 1))

lemma gsfrMatrix_def (p : ℕ) (B : PolyBasis p) (b : Fin p → ℝ) :
    gsfrMatrix p B b =
      ∑ k : Fin p,
        b k • ((B.derivMatrix ^ (k.1 + 1))ᵀ * B.massMatrix * B.derivMatrix ^ (k.1 + 1)) := rfl

theorem gsfrMatrix_apply (p : ℕ) (B : PolyBasis p) (b : Fin p → ℝ) (i j : Fin (p + 1)) :
    gsfrMatrix p B b i j =
      ∑ k : Fin p,
        b k * ((B.derivMatrix ^ (k.1 + 1))ᵀ * B.massMatrix * B.derivMatrix ^ (k.1 + 1)) i j := by
  rw [gsfrMatrix_def p B b, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- $\mathbf{Q}_{GSFR}$ is symmetric whenever $\mathbf{M}$ is symmetric. -/
theorem gsfrMatrix_isSymm (p : ℕ) (B : PolyBasis p) (b : Fin p → ℝ) :
    (gsfrMatrix p B b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gsfrMatrix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hterm :
      (((B.derivMatrix ^ (k.1 + 1))ᵀ * B.massMatrix * B.derivMatrix ^ (k.1 + 1))ᵀ) i j =
        ((B.derivMatrix ^ (k.1 + 1))ᵀ * B.massMatrix * B.derivMatrix ^ (k.1 + 1)) i j := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      B.massMatrix_isSymm.eq, Matrix.mul_assoc]
  simpa only [Matrix.transpose_apply] using hterm

/-- In the Legendre basis, column $0$ of $\mathbf{D}^{m+1}$ vanishes because $P_0' = 0$. -/
private lemma legendreDiffMatrix_pow_succ_col_zero (p m : ℕ) (i : Fin (p + 1)) :
    (legendreDiffMatrix p ^ (m + 1)) i 0 = 0 := by
  have hcol0 : ∀ r : Fin (p + 1), legendreDiffMatrix p r 0 = 0 := by
    intro r
    simp only [legendreDiffMatrix_apply, Fin.val_zero]
    simp
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [hcol0 r, mul_zero]

/-- In the Legendre basis, $\mathbf{Q}_{GSFR} \hat{\mathbf{e}}^0 = 0$ (conservative column). -/
theorem gsfrMatrix_col_zero (p : ℕ) (b : Fin p → ℝ) (i : Fin (p + 1)) :
    gsfrMatrix p (legendrePolyBasis p) b i 0 = 0 := by
  rw [gsfrMatrix_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hD : (legendrePolyBasis p).derivMatrix = legendreDiffMatrix p := rfl
  rw [hD, Matrix.mul_apply]
  have hsum :
      (∑ r : Fin (p + 1),
        ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * (legendrePolyBasis p).massMatrix) i r *
          (legendreDiffMatrix p ^ (k.1 + 1)) r 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [legendreDiffMatrix_pow_succ_col_zero p k.1 r, mul_zero]
  rw [hsum, mul_zero]

/-- In the Legendre basis, $(\hat{\mathbf{e}}^0)^T \mathbf{Q}_{GSFR} = 0$ (conservative row). -/
theorem gsfrMatrix_row_zero (p : ℕ) (b : Fin p → ℝ) (j : Fin (p + 1)) :
    gsfrMatrix p (legendrePolyBasis p) b 0 j = 0 := by
  have hsym := congr_fun (congr_fun (gsfrMatrix_isSymm p (legendrePolyBasis p) b) 0) j
  simp only [Matrix.transpose_apply] at hsym
  rw [← hsym, gsfrMatrix_col_zero]

/-- For non-negative weights $b_k \ge 0$, $\mathbf{M} + \mathbf{Q}_{GSFR}$ is symmetric positive
definite (satisfying the local stability condition of Trojak et al. 2019). -/
theorem gsfrMatrix_massAdd_posDef_of_nonneg (p : ℕ) (B : PolyBasis p) {b : Fin p → ℝ}
    (hb : ∀ k : Fin p, 0 ≤ b k) :
    (B.massMatrix + gsfrMatrix p B b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨B.massMatrix_isSymm.add (gsfrMatrix_isSymm p B b), fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, star_trivial]
  have hM : 0 < x ⬝ᵥ B.massMatrix.mulVec x :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp B.massMatrix_posDef).2 hx
  have hQ : 0 ≤ x ⬝ᵥ (gsfrMatrix p B b).mulVec x := by
    rw [gsfrMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    refine mul_nonneg (hb k) ?_
    set y := (B.derivMatrix ^ (k.1 + 1)).mulVec x
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < y ⬝ᵥ B.massMatrix.mulVec y := by
        simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp B.massMatrix_posDef).2 hy
      simpa [y] using hy_pos.le
  linarith

/-! ## Global Periodic System Matrix $\mathbf{A}_{sys}$ and Bloch Eigenvalue Lifting (Appendix B) -/

/-- Diagonal element block of the global periodic FR system matrix $\mathbf{A}_{sys}$ for
normalized advection speed $\hat{a} = a N$ and flux upwinding parameter $\alpha$. -/
@[nolint defsWithUnderscore]
def frDiagBlock (p : ℕ) (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (aHat α : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  -(aHat • B.derivMatrix) +
    (B.massMatrix + Q)⁻¹ *
      ((aHat / 2 - (1 - α) * |aHat| / 2) • Matrix.vecMulVec B.rightVec B.rightVec -
        (aHat / 2 + (1 - α) * |aHat| / 2) • Matrix.vecMulVec B.leftVec B.leftVec)

/-- Right-neighbor ($k + 1 \bmod N$) off-diagonal block of $\mathbf{A}_{sys}$. -/
@[nolint defsWithUnderscore]
def frNextBlock (p : ℕ) (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (aHat α : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  -((B.massMatrix + Q)⁻¹ *
    ((aHat / 2 - (1 - α) * |aHat| / 2) • Matrix.vecMulVec B.rightVec B.leftVec))

/-- Left-neighbor ($k - 1 \bmod N$) off-diagonal block of $\mathbf{A}_{sys}$. -/
@[nolint defsWithUnderscore]
def frPrevBlock (p : ℕ) (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (aHat α : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (B.massMatrix + Q)⁻¹ *
    ((aHat / 2 + (1 - α) * |aHat| / 2) • Matrix.vecMulVec B.leftVec B.rightVec)

/-- Global periodic system matrix $\mathbf{A}_{sys} \in \mathbb{R}^{(N(p+1)) \times (N(p+1))}$
(Eq. 44) for $N > 0$ uniform elements on $[-1, 1]$ with advection speed $a$ and flux parameter
$\alpha$ (normalized speed $\hat{a} = a N$). -/
@[nolint defsWithUnderscore]
def frPeriodicSystemMatrix {N : ℕ} (hN : 0 < N) (p : ℕ) (B : PolyBasis p)
    (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (a α : ℝ) :
    Matrix (Fin N × Fin (p + 1)) (Fin N × Fin (p + 1)) ℝ :=
  let aHat := a * (N : ℝ)
  Matrix.of fun ⟨k, i⟩ ⟨k', j⟩ =>
    (if k' = k then frDiagBlock p B Q aHat α i j else 0) +
    (if k' = nextElem hN k then frNextBlock p B Q aHat α i j else 0) +
    (if k' = prevElem hN k then frPrevBlock p B Q aHat α i j else 0)

/-- Flat-indexed $\mathbf{A}_{sys} \in \mathbb{R}^{(p+1)N \times (p+1)N}$ obtained via
`finProdFinEquiv : Fin N × Fin (p + 1) ≃ Fin (N * (p + 1))`. -/
@[nolint defsWithUnderscore]
def frPeriodicSystemMatrixFlat {N : ℕ} (hN : 0 < N) (p : ℕ) (B : PolyBasis p)
    (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (a α : ℝ) :
    Matrix (Fin (N * (p + 1))) (Fin (N * (p + 1))) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (frPeriodicSystemMatrix hN p B Q a α)

/-- Action of $\mathbf{A}_{sys}$ on a global state $U : \mathrm{Fin}\,N \to \mathrm{Fin}\,(p+1)
\to \mathbb{R}$ reproduces $\mathrm{frRhs}_k$ on every element $k$
of a uniform periodic grid on $[-1, 1]$ (with element length $2/N$ and normalized speed $aN$). -/
theorem frPeriodicSystemMatrix_mulVec_eq_frRhs {N : ℕ} (hN : 0 < N) (p : ℕ) (B : PolyBasis p)
    (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (a α : ℝ)
    (U : Fin N → Fin (p + 1) → ℝ) (k : Fin N) (i : Fin (p + 1)) :
    (frPeriodicSystemMatrix hN p B Q a α).mulVec (Function.uncurry U) (k, i) =
      frRhs B Q ((a * (N : ℝ)) • U k)
        ((N : ℝ) * numFlux a α (B.leftVec ⬝ᵥ U (nextElem hN k)) (B.rightVec ⬝ᵥ U k))
        ((N : ℝ) * numFlux a α (B.leftVec ⬝ᵥ U k) (B.rightVec ⬝ᵥ U (prevElem hN k))) i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set aHat := a * (N : ℝ)
  have hnumR :
      (N : ℝ) * numFlux a α (B.leftVec ⬝ᵥ U (nextElem hN k)) (B.rightVec ⬝ᵥ U k) =
        (aHat / 2 - (1 - α) * |aHat| / 2) * (B.leftVec ⬝ᵥ U (nextElem hN k)) +
          (aHat / 2 + (1 - α) * |aHat| / 2) * (B.rightVec ⬝ᵥ U k) := by
    rw [numFlux_apply, abs_mul, abs_of_pos hNpos]
    dsimp [aHat]; ring
  have hnumL :
      (N : ℝ) * numFlux a α (B.leftVec ⬝ᵥ U k) (B.rightVec ⬝ᵥ U (prevElem hN k)) =
        (aHat / 2 - (1 - α) * |aHat| / 2) * (B.leftVec ⬝ᵥ U k) +
          (aHat / 2 + (1 - α) * |aHat| / 2) * (B.rightVec ⬝ᵥ U (prevElem hN k)) := by
    rw [numFlux_apply, abs_mul, abs_of_pos hNpos]
    dsimp [aHat]; ring
  have hlhs :
      (frPeriodicSystemMatrix hN p B Q a α).mulVec (Function.uncurry U) (k, i) =
        (frDiagBlock p B Q aHat α).mulVec (U k) i +
          (frNextBlock p B Q aHat α).mulVec (U (nextElem hN k)) i +
          (frPrevBlock p B Q aHat α).mulVec (U (prevElem hN k)) i := by
    simp only [Matrix.mulVec, dotProduct, frPeriodicSystemMatrix, Matrix.of_apply,
      Function.uncurry_apply_pair, Fintype.sum_prod_type]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single (nextElem hN k),
      Finset.sum_eq_single (prevElem hN k)]
    · dsimp [aHat]; simp
    · intro k' _ hk'; simp [hk']
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k' _ hk'; simp [hk']
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k' _ hk'; simp [hk']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hlhs, hnumR, hnumL]
  have hvec :
      (frDiagBlock p B Q aHat α).mulVec (U k) +
        (frNextBlock p B Q aHat α).mulVec (U (nextElem hN k)) +
        (frPrevBlock p B Q aHat α).mulVec (U (prevElem hN k)) =
      frRhs B Q (aHat • U k)
        ((aHat / 2 - (1 - α) * |aHat| / 2) * (B.leftVec ⬝ᵥ U (nextElem hN k)) +
          (aHat / 2 + (1 - α) * |aHat| / 2) * (B.rightVec ⬝ᵥ U k))
        ((aHat / 2 - (1 - α) * |aHat| / 2) * (B.leftVec ⬝ᵥ U k) +
          (aHat / 2 + (1 - α) * |aHat| / 2) * (B.rightVec ⬝ᵥ U (prevElem hN k))) := by
    simp only [frDiagBlock, frNextBlock, frPrevBlock, frRhs_def, Matrix.add_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, add_assoc]
    congr 1
    · ext r; simp [Matrix.mulVec_smul]
    · have hcomb : ∀ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, ∀ x y z : Fin (p + 1) → ℝ,
          A.mulVec x + (-(A.mulVec y) + A.mulVec z) = A.mulVec (x + (-y + z)) := fun A x y z => by
        simp only [Matrix.mulVec_add, Matrix.mulVec_neg]
      rw [hcomb]
      congr 1
      ext r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      have hvmv : ∀ (u w x : Fin (p + 1) → ℝ),
          ((Matrix.vecMulVec u w).mulVec x) r = u r * (w ⬝ᵥ x) := fun u w x => by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      rw [hvmv, hvmv, hvmv, hvmv, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm B.rightVec (U k), dotProduct_comm B.leftVec (U k),
        dotProduct_comm B.leftVec (U (nextElem hN k)),
        dotProduct_comm B.rightVec (U (prevElem hN k))]
      ring
  have hi := congr_fun hvec i
  simpa only [Pi.add_apply, aHat] using hi

/-- **Bloch Eigenvalue Lifting**: For a uniform periodic grid of $N > 0$ elements on $[-1, 1]$
and advection speed $a > 0$, if $\mu \in \mathbb{C}$ is an eigenvalue of the spatial Bloch
operator $\mathbf{H}_{FR}(\theta)$ at discrete wavenumber $\theta = \frac{2\pi m}{N}$
($m \in \mathbb{Z}$), then $\lambda = -a N \mu$ is an eigenvalue of the global periodic
system matrix $\mathbf{A}_{sys}$. -/
theorem hasEigenvalue_frPeriodicSystemMatrix_of_bloch {N : ℕ} (hN : 0 < N) (p : ℕ)
    (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hDet : IsUnit (B.massMatrix + Q).det) {a : ℝ} (ha : 0 < a) (α : ℝ) (m : ℤ)
    {v : Fin (p + 1) → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (hEig : (frBlochOp B Q α (2 * Real.pi * (m : ℝ) / (N : ℝ))).mulVec v = μ • v) :
    ∃ V : Fin N × Fin (p + 1) → ℂ,
      V ≠ 0 ∧
      (realMatToComplex (frPeriodicSystemMatrix hN p B Q a α)).mulVec V =
        (-(a * (N : ℝ) : ℂ) * μ) • V := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_pow : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * (θ : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [θ]; push_cast; field_simp [hNneC]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hζ_next : ∀ k : Fin N, ζ ^ (nextElem hN k).1 = ζ ^ k.1 * ζ := by
    intro k
    rw [nextElem_val]
    by_cases hk : k.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hk, pow_succ]
    · have hk_eq : k.1 + 1 = N := by have := k.2; omega
      have hmod : (k.1 + 1) % N = 0 := by rw [hk_eq, Nat.mod_self]
      have hpowN : ζ ^ N = ζ ^ (k.1 + 1) := congrArg (ζ ^ ·) hk_eq.symm
      rw [hmod, pow_zero, ← hζ_pow, hpowN, pow_succ]
  have hζ_prev : ∀ k : Fin N, ζ ^ (prevElem hN k).1 = ζ ^ k.1 * ζ⁻¹ := by
    intro k
    have hnp : nextElem hN (prevElem hN k) = k := nextElem_prevElem hN k
    have hmul := hζ_next (prevElem hN k)
    rw [hnp] at hmul
    rw [hmul, mul_assoc, mul_inv_cancel₀ hζ_ne, mul_one]
  let V : Fin N × Fin (p + 1) → ℂ := fun ⟨k, i⟩ => ζ ^ k.1 * v i
  refine ⟨V, ?_, ?_⟩
  · intro hV0
    apply hv
    ext i
    have h0 := congr_fun hV0 (⟨0, hN⟩, i)
    dsimp [V] at h0
    simpa using h0
  · set aHat := a * (N : ℝ)
    have haHat_pos : 0 < aHat := mul_pos ha hNpos
    have habs : |aHat| = aHat := abs_of_pos haHat_pos
    ext ⟨k, i⟩
    have hrow :
        (realMatToComplex (frPeriodicSystemMatrix hN p B Q a α)).mulVec V (k, i) =
          ζ ^ k.1 *
            ((realMatToComplex (frDiagBlock p B Q aHat α)).mulVec v i +
              ζ * (realMatToComplex (frNextBlock p B Q aHat α)).mulVec v i +
              ζ⁻¹ * (realMatToComplex (frPrevBlock p B Q aHat α)).mulVec v i) := by
      simp only [Matrix.mulVec, dotProduct, realMatToComplex_apply, frPeriodicSystemMatrix,
        Matrix.of_apply, Fintype.sum_prod_type, V]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single (nextElem hN k),
        Finset.sum_eq_single (prevElem hN k)]
      · simp only [↓reduceIte, hζ_next, hζ_prev]
        dsimp [aHat]
        have hsum_term : ∀ x : Fin (p + 1),
            (frDiagBlock p B Q (a * (N : ℝ)) α i x : ℂ) * (ζ ^ k.1 * v x) +
                (frNextBlock p B Q (a * (N : ℝ)) α i x : ℂ) * (ζ ^ k.1 * ζ * v x) +
                (frPrevBlock p B Q (a * (N : ℝ)) α i x : ℂ) * (ζ ^ k.1 * ζ⁻¹ * v x) =
              ζ ^ k.1 *
                ((frDiagBlock p B Q (a * (N : ℝ)) α i x : ℂ) * v x +
                  ζ * ((frNextBlock p B Q (a * (N : ℝ)) α i x : ℂ) * v x) +
                  ζ⁻¹ * ((frPrevBlock p B Q (a * (N : ℝ)) α i x : ℂ) * v x)) := by
          intro x; ring
        calc
          (∑ x : Fin (p + 1), ↑(frDiagBlock p B Q (a * ↑N) α i x) * (ζ ^ k.1 * v x)) +
              (∑ x : Fin (p + 1), ↑(frNextBlock p B Q (a * ↑N) α i x) * (ζ ^ k.1 * ζ * v x)) +
              (∑ x : Fin (p + 1), ↑(frPrevBlock p B Q (a * ↑N) α i x) * (ζ ^ k.1 * ζ⁻¹ * v x)) =
            ∑ x : Fin (p + 1),
              (↑(frDiagBlock p B Q (a * ↑N) α i x) * (ζ ^ k.1 * v x) +
                ↑(frNextBlock p B Q (a * ↑N) α i x) * (ζ ^ k.1 * ζ * v x) +
                ↑(frPrevBlock p B Q (a * ↑N) α i x) * (ζ ^ k.1 * ζ⁻¹ * v x)) := by
                  simp only [Finset.sum_add_distrib]
          _ = ∑ x : Fin (p + 1),
                ζ ^ k.1 *
                  (↑(frDiagBlock p B Q (a * ↑N) α i x) * v x +
                    ζ * (↑(frNextBlock p B Q (a * ↑N) α i x) * v x) +
                    ζ⁻¹ * (↑(frPrevBlock p B Q (a * ↑N) α i x) * v x)) :=
              Finset.sum_congr rfl fun x _ => hsum_term x
          _ = ζ ^ k.1 *
                ((∑ x : Fin (p + 1), ↑(frDiagBlock p B Q (a * ↑N) α i x) * v x) +
                  ζ * (∑ x : Fin (p + 1), ↑(frNextBlock p B Q (a * ↑N) α i x) * v x) +
                  ζ⁻¹ * (∑ x : Fin (p + 1), ↑(frPrevBlock p B Q (a * ↑N) α i x) * v x)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
      · intro k' _ hk'; simp [hk']
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k' _ hk'; simp [hk']
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k' _ hk'; simp [hk']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrow]
    have hbloch_eq :
        (realMatToComplex (frDiagBlock p B Q aHat α)).mulVec v +
          ζ • (realMatToComplex (frNextBlock p B Q aHat α)).mulVec v +
          ζ⁻¹ • (realMatToComplex (frPrevBlock p B Q aHat α)).mulVec v =
        -(aHat : ℂ) • (frBlochOp B Q α θ).mulVec v := by
      have hinvC :
          realMatToComplex (B.massMatrix + Q)⁻¹ = (realMatToComplex (B.massMatrix + Q))⁻¹ := by
        symm
        apply Matrix.inv_eq_right_inv
        have hmulR : (B.massMatrix + Q) * (B.massMatrix + Q)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ hDet
        have hmulC :
            realMatToComplex ((B.massMatrix + Q) * (B.massMatrix + Q)⁻¹) =
              realMatToComplex (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
          congr_arg realMatToComplex hmulR
        ext r s
        have hent := congr_fun (congr_fun hmulC r) s
        simp only [realMatToComplex_apply, Matrix.mul_apply, Matrix.one_apply] at hent ⊢
        push_cast at hent
        split_ifs at hent ⊢ <;> simp_all
      have hζ_inv : ζ⁻¹ = Complex.exp (-(Complex.I * (θ : ℂ))) := by
        dsimp [ζ]; rw [Complex.exp_neg]
      have hmat_eq :
          realMatToComplex (frDiagBlock p B Q aHat α) +
            ζ • realMatToComplex (frNextBlock p B Q aHat α) +
            ζ⁻¹ • realMatToComplex (frPrevBlock p B Q aHat α) =
          -(aHat : ℂ) • frBlochOp B Q α θ := by
        have hM_to_C : ∀ A B' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
            realMatToComplex (A * B') = realMatToComplex A * realMatToComplex B' := by
          intro A B'; ext r s; simp [realMatToComplex_apply, Matrix.mul_apply]
        have hvec_to_C : ∀ u w : Fin (p + 1) → ℝ,
            realMatToComplex (Matrix.vecMulVec u w) =
              Matrix.vecMulVec (realVecToComplex u) (realVecToComplex w) := by
          intro u w; ext r s; simp [realMatToComplex_apply, Matrix.vecMulVec_apply]
        have haddC : ∀ A B' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
            realMatToComplex (A + B') = realMatToComplex A + realMatToComplex B' := by
          intro A B'; ext r s; simp [realMatToComplex_apply]
        have hsubC : ∀ A B' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
            realMatToComplex (A - B') = realMatToComplex A - realMatToComplex B' := by
          intro A B'; ext r s; simp [realMatToComplex_apply]
        have hnegC : ∀ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
            realMatToComplex (-A) = -realMatToComplex A := by
          intro A; ext r s; simp [realMatToComplex_apply]
        have hsmulC : ∀ (c' : ℝ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ),
            realMatToComplex (c' • A) = (c' : ℂ) • realMatToComplex A := by
          intro c' A; ext r s; simp [realMatToComplex_apply]
        simp only [frDiagBlock, frNextBlock, frPrevBlock, frBlochOp_def, habs, hζ_inv,
          hnegC, hM_to_C, haddC, hsubC, hsmulC, hvec_to_C]
        rw [← haddC B.massMatrix Q, hinvC]
        simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_add, smul_neg, smul_smul]
        ext r s
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul]
        push_cast
        dsimp [ζ]
        rw [show -(Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) from (neg_mul _ _).symm]
        ring
      have hmv := congr_arg (fun M' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ => M'.mulVec v) hmat_eq
      simpa only [Matrix.add_mulVec, Matrix.smul_mulVec] using hmv
    have hcomp := congr_fun hbloch_eq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomp
    rw [hcomp, hEig]
    dsimp [V, aHat]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring

/-! ## Explicit $p = 3$ GSFR Counterexample (Appendix B) -/

/-- Parameter vector $b = (0.03, 0.03, 0.0075)$ for the $p = 3$ GSFR scheme of Appendix B. -/
@[nolint defsWithUnderscore]
def gsfrP3Params : Fin 3 → ℝ :=
  ![3 / 100, 3 / 100, 3 / 400]

/-- Explicit $4 \times 4$ matrix for $\mathbf{Q}_{GSFR}$ at $p = 3$, $b = (0.03, 0.03, 0.0075)$. -/
private def gsfrP3QExplicit : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 3 / 50, 0, 3 / 50;
     0, 0, 18 / 25, 0;
     0, 3 / 50, 0, 1647 / 200]

/-- Explicit $4 \times 4$ inverse matrix $(\mathbf{M} + \mathbf{Q}_{GSFR})^{-1}$ at $p = 3$,
$b = (0.03, 0.03, 0.0075)$ (common denominator $1819307$). -/
private def gsfrP3MassAddInvExplicit : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 0;
     0, 2505090 / 1819307, 0, -17640 / 1819307;
     0, 0, 25 / 28, 0;
     0, -17640 / 1819307, 0, 213640 / 1819307]

private lemma legendreDiffMatrix3_sq_eq :
    legendreDiffMatrix 3 ^ 2 =
      !![0, 0, 3, 0;
         0, 0, 0, 15;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext i j
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [legendreDiffMatrix_apply, Nat.odd_iff] <;> norm_num

private lemma legendreDiffMatrix3_cube_eq :
    legendreDiffMatrix 3 ^ 3 =
      !![0, 0, 0, 15;
         0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext i j
  rw [pow_succ, legendreDiffMatrix3_sq_eq, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [legendreDiffMatrix_apply, Nat.odd_iff]
  norm_num

private lemma gsfrMatrix_p3_eq :
    gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params = gsfrP3QExplicit := by
  have hD : (legendrePolyBasis 3).derivMatrix = legendreDiffMatrix 3 := rfl
  have hM : (legendrePolyBasis 3).massMatrix = legendreMassMatrix 3 := rfl
  have hsum :
      gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params =
        gsfrP3Params 0 •
            ((legendreDiffMatrix 3)ᵀ * legendreMassMatrix 3 * legendreDiffMatrix 3) +
          gsfrP3Params 1 •
            ((!![0, 0, 3, 0; 0, 0, 0, 15; 0, 0, 0, 0; 0, 0, 0, 0] :
                Matrix (Fin 4) (Fin 4) ℝ)ᵀ * legendreMassMatrix 3 *
              !![0, 0, 3, 0; 0, 0, 0, 15; 0, 0, 0, 0; 0, 0, 0, 0]) +
          gsfrP3Params 2 •
            ((!![0, 0, 0, 15; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
                Matrix (Fin 4) (Fin 4) ℝ)ᵀ * legendreMassMatrix 3 *
              !![0, 0, 0, 15; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]) := by
    rw [gsfrMatrix_def, hD, hM, Fin.sum_univ_three]
    have hp0 : (0 : Fin 3).1 + 1 = 1 := rfl
    have hp1 : (1 : Fin 3).1 + 1 = 2 := rfl
    have hp2 : (2 : Fin 3).1 + 1 = 3 := rfl
    rw [hp0, hp1, hp2, pow_one, legendreDiffMatrix3_sq_eq, legendreDiffMatrix3_cube_eq,
      add_assoc]
  rw [hsum]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gsfrP3Params, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, legendreDiffMatrix_apply,
      legendreMassMatrix_apply, gsfrP3QExplicit, smul_eq_mul, Nat.odd_iff] <;>
    norm_num

private lemma gsfrP3_massAdd_inv_eq :
    ((legendrePolyBasis 3).massMatrix + gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params)⁻¹ =
      gsfrP3MassAddInvExplicit := by
  have hM : (legendrePolyBasis 3).massMatrix = legendreMassMatrix 3 := rfl
  rw [hM, gsfrMatrix_p3_eq]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four,
      legendreMassMatrix_apply, gsfrP3QExplicit, gsfrP3MassAddInvExplicit] <;>
    norm_num

private lemma gsfrP3_massAdd_isUnit_det :
    IsUnit ((legendrePolyBasis 3).massMatrix +
      gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params).det :=
  (gsfrMatrix_massAdd_posDef_of_nonneg 3 (legendrePolyBasis 3) (fun k => by
    fin_cases k <;> norm_num [gsfrP3Params])).det_pos.ne'.isUnit

/-- Constant matrix part $\mathbf{A}_0$ of $-20\,\mathbf{H}_{FR}(\theta)$
for $p = 3, \alpha = 0$. -/
private def gsfrP3A0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-10, -10, -10, -10;
     7107000 / 259901, -7107000 / 259901, -8487060 / 259901, -7107000 / 259901;
     -125 / 7, 125 / 7, -125 / 7, -575 / 7;
     560000 / 259901, -560000 / 259901, 560000 / 259901, -560000 / 259901]

/-- Oscillatory matrix part $\mathbf{A}_1$ of $-20\,\mathbf{H}_{FR}(\theta) =
\mathbf{A}_0 + e^{-i\theta}\mathbf{A}_1$ for $p = 3, \alpha = 0$. -/
private def gsfrP3A1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![10, 10, 10, 10;
     -7107000 / 259901, -7107000 / 259901, -7107000 / 259901, -7107000 / 259901;
     125 / 7, 125 / 7, 125 / 7, 125 / 7;
     -560000 / 259901, -560000 / 259901, -560000 / 259901, -560000 / 259901]

private lemma neg_twenty_smul_frBlochOp_p3 (θ : ℝ) :
    (-(20 : ℂ)) • frBlochOp (legendrePolyBasis 3)
        (gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params) 0 θ =
      realMatToComplex gsfrP3A0 +
        Complex.exp (-(Complex.I * (θ : ℂ))) • realMatToComplex gsfrP3A1 := by
  have hD : (legendrePolyBasis 3).derivMatrix = legendreDiffMatrix 3 := rfl
  have hM : (legendrePolyBasis 3).massMatrix = legendreMassMatrix 3 := rfl
  have hr : (legendrePolyBasis 3).rightVec = legendreRightVec 3 := rfl
  have hl : (legendrePolyBasis 3).leftVec = legendreLeftVec 3 := rfl
  have hinv :
      (realMatToComplex (legendreMassMatrix 3 + gsfrP3QExplicit))⁻¹ =
        realMatToComplex gsfrP3MassAddInvExplicit := by
    apply Matrix.inv_eq_right_inv
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, realMatToComplex_apply,
        gsfrP3MassAddInvExplicit, legendreMassMatrix_apply, gsfrP3QExplicit] <;>
      norm_num
  rw [frBlochOp_def, hD, hM, hr, hl, gsfrMatrix_p3_eq, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.vecMulVec_apply, realMatToComplex_apply, realVecToComplex_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      legendreDiffMatrix_apply, legendreRightVec_apply, legendreLeftVec_apply,
      gsfrP3MassAddInvExplicit, gsfrP3A0, gsfrP3A1, smul_eq_mul, Nat.odd_iff]
     norm_num
     ring)

/-- Exact $4 \times 4$ complex characteristic polynomial
$1819307 \cdot \det(\lambda I_4 - (\mathbf{A}_0 + z\,\mathbf{A}_1))$ evaluated along row $0$
via its four $3 \times 3$ cofactors. -/
private lemma det_sub_gsfrP3_charpoly (z lam : ℂ) :
    (1819307 : ℂ) *
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (realMatToComplex gsfrP3A0 + z • realMatToComplex gsfrP3A1)).det =
      1819307 * lam ^ 4 + (104349695 + 2988305 * z) * lam ^ 3 +
        (3414637500 + 483877500 * z) * lam ^ 2 +
        (62505150000 - 15465150000 * z) * lam + (470400000000 - 470400000000 * z) := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (realMatToComplex gsfrP3A0 + z • realMatToComplex gsfrP3A1)
  have hexp :
      M.det =
        M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
          M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
          M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
          M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.succAbove_zero]
    norm_num
    ring
  have hc0 :
      (1819307 : ℂ) * (M 0 0 * (M.submatrix Fin.succ Fin.succ).det) =
        1819307 * lam ^ 4 + (104349695 + 2988305 * z) * lam ^ 3 +
          (3202823750 + 907505000 * z - 211813750 * z ^ 2) * lam ^ 2 +
          (46932575000 + 15680000000 * z - 15572575000 * z ^ 2) * lam +
          (235200000000 - 235200000000 * z ^ 2) := by
    dsimp only [M]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, realMatToComplex_apply, gsfrP3A0, gsfrP3A1,
      smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    norm_num
    ring
  have hc1 :
      (1819307 : ℂ) * (M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det) =
        (-497490000 + 994980000 * z - 497490000 * z ^ 2) * lam ^ 2 +
          (-19492575000 + 38985150000 * z - 19492575000 * z ^ 2) * lam +
          (-235200000000 + 470400000000 * z - 235200000000 * z ^ 2) := by
    dsimp only [M]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, realMatToComplex_apply, gsfrP3A0, gsfrP3A1,
      smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
    norm_num
    ring
  have hc2 :
      (1819307 : ℂ) * (M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det) =
        (-324876250 + 649752500 * z - 324876250 * z ^ 2) * lam ^ 2 +
          (-3920000000 + 7840000000 * z - 3920000000 * z ^ 2) * lam := by
    dsimp only [M]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, realMatToComplex_apply, gsfrP3A0, gsfrP3A1,
      smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
    norm_num
    ring
  have hc3 :
      (1819307 : ℂ) * (M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det) =
        (-39200000 + 78400000 * z - 39200000 * z ^ 2) * lam ^ 2 := by
    dsimp only [M]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, realMatToComplex_apply, gsfrP3A0, gsfrP3A1,
      smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
    norm_num
    ring
  dsimp only [M] at hexp
  rw [hexp, mul_sub, mul_add, mul_sub, hc0, hc1, hc2, hc3]
  ring

/-- Tight rational bounds on $\cos(7\pi/5)$ and $\sin(7\pi/5)$ derived from
$\cos(3 \cdot \frac{2\pi}{5}) = \cos(2 \cdot \frac{2\pi}{5})$. -/
private lemma cos_sin_seven_pi_div_five_bounds :
    (-(3091 / 10000 : ℝ) ≤ Real.cos (7 * Real.pi / 5) ∧
      Real.cos (7 * Real.pi / 5) ≤ -(3090 / 10000 : ℝ)) ∧
    (-(9511 / 10000 : ℝ) ≤ Real.sin (7 * Real.pi / 5) ∧
      Real.sin (7 * Real.pi / 5) ≤ -(9510 / 10000 : ℝ)) := by
  set φ : ℝ := 2 * Real.pi / 5
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_lt_half : φ < Real.pi / 2 := by
    dsimp [φ]; linarith [Real.pi_pos]
  have hφ_lt_pi : φ < Real.pi := by linarith [Real.pi_pos]
  have hc0_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt_half⟩
  have hs0_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  have hc0_lt_one : Real.cos φ < 1 := by
    have hsq : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    nlinarith [sq_pos_of_pos hs0_pos]
  have hcos_eq : Real.cos (3 * φ) = Real.cos (2 * φ) := by
    have harg : 3 * φ = 2 * Real.pi - 2 * φ := by dsimp [φ]; ring
    rw [harg, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at hcos_eq
  have hquad : 4 * Real.cos φ ^ 2 + 2 * Real.cos φ - 1 = 0 := by
    have hfac : (Real.cos φ - 1) * (4 * Real.cos φ ^ 2 + 2 * Real.cos φ - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hc0_lt_one.ne)
  have hc0_lo : (3090 / 10000 : ℝ) ≤ Real.cos φ := by nlinarith
  have hc0_hi : Real.cos φ ≤ (3091 / 10000 : ℝ) := by nlinarith
  have hpyth : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hs0_lo : (9510 / 10000 : ℝ) ≤ Real.sin φ := by nlinarith
  have hs0_hi : Real.sin φ ≤ (9511 / 10000 : ℝ) := by nlinarith
  have h7 : 7 * Real.pi / 5 = φ + Real.pi := by dsimp [φ]; ring
  rw [h7, Real.cos_add_pi, Real.sin_add_pi]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Polar representation $(x + iy) = \sqrt{x^2 + y^2} \exp(i \arctan(y/x))$ for $x > 0$. -/
private lemma polar_of_re_pos (x y : ℝ) (hx : 0 < x) :
    (x : ℂ) + (y : ℂ) * Complex.I =
      (((x ^ 2 + y ^ 2).sqrt : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.arctan (y / x) : ℂ)) := by
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  have hsq_pos : 0 < 1 + (y / x) ^ 2 := by positivity
  have hden_ne : (1 + (y / x) ^ 2).sqrt ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hrad : (x ^ 2 + y ^ 2).sqrt = x * (1 + (y / x) ^ 2).sqrt := by
    have hid : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by
      field_simp [hx.ne']
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero]
    rw [hrad]
    field_simp [hden_ne]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, zero_add]
    rw [hrad]
    field_simp [hden_ne, hx.ne']

/-- Real part of $1819307 \cdot \det(iy I_4 - (\mathbf{A}_0 + (c - i s)\mathbf{A}_1))$. -/
private def gsfrP3ReP (c s y : ℝ) : ℝ :=
  -483877500 * c * y ^ 2 - 470400000000 * c - 2988305 * s * y ^ 3 -
    15465150000 * s * y + 1819307 * y ^ 4 - 3414637500 * y ^ 2 + 470400000000

/-- Imaginary part of $1819307 \cdot \det(iy I_4 - (\mathbf{A}_0 + (c - i s)\mathbf{A}_1))$. -/
private def gsfrP3ImP (c s y : ℝ) : ℝ :=
  -2988305 * c * y ^ 3 - 15465150000 * c * y + 483877500 * s * y ^ 2 +
    470400000000 * s - 104349695 * y ^ 3 + 62505150000 * y

private lemma gsfrP3ReP_pos_on_Icc {c s : ℝ}
    (hc_hi : c ≤ -(3090 / 10000 : ℝ)) (hs_hi : s ≤ -(9510 / 10000 : ℝ))
    {y : ℝ} (hy : y ∈ Set.Icc (91 / 5 : ℝ) (92 / 5 : ℝ)) :
    0 < gsfrP3ReP c s y := by
  have hy_lo : (91 / 5 : ℝ) ≤ y := hy.1
  have hy_hi : y ≤ (92 / 5 : ℝ) := hy.2
  have hy_pos : 0 < y := by linarith
  have hy2_lo : (91 / 5 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
  have hy2_hi : y ^ 2 ≤ (92 / 5 : ℝ) ^ 2 := by nlinarith
  have hy3_lo : (91 / 5 : ℝ) ^ 3 ≤ y ^ 3 := by nlinarith
  have h1 : -483877500 * (-(3090 / 10000 : ℝ)) * (91 / 5 : ℝ) ^ 2 ≤
      -483877500 * c * y ^ 2 := by nlinarith
  have h2 : -470400000000 * (-(3090 / 10000 : ℝ)) ≤ -470400000000 * c := by nlinarith
  have h3 : -2988305 * (-(9510 / 10000 : ℝ)) * (91 / 5 : ℝ) ^ 3 ≤
      -2988305 * s * y ^ 3 := by nlinarith
  have h4 : -15465150000 * (-(9510 / 10000 : ℝ)) * (91 / 5 : ℝ) ≤
      -15465150000 * s * y := by nlinarith
  have h5 : (1819307 * (92 / 5 : ℝ) ^ 2 - 3414637500) * (92 / 5 : ℝ) ^ 2 ≤
      1819307 * y ^ 4 - 3414637500 * y ^ 2 := by
    have hfac : 1819307 * y ^ 4 - 3414637500 * y ^ 2 =
        (1819307 * y ^ 2 - 3414637500) * y ^ 2 := by ring
    rw [hfac]
    nlinarith
  dsimp [gsfrP3ReP]
  linarith

private lemma gsfrP3ImP_y0_pos {c s : ℝ}
    (hc_hi : c ≤ -(3090 / 10000 : ℝ)) (hs_lo : -(9511 / 10000 : ℝ) ≤ s) :
    0 < gsfrP3ImP c s (91 / 5) := by
  dsimp [gsfrP3ImP]
  nlinarith

private lemma gsfrP3ImP_y1_neg {c s : ℝ}
    (hc_lo : -(3091 / 10000 : ℝ) ≤ c) (hs_hi : s ≤ -(9510 / 10000 : ℝ)) :
    gsfrP3ImP c s (92 / 5) < 0 := by
  dsimp [gsfrP3ImP]
  nlinarith

private lemma gsfrP3_no_common_real_root {c s : ℝ}
    (hc_lo : -(3091 / 10000 : ℝ) ≤ c) (hc_hi : c ≤ -(3090 / 10000 : ℝ))
    (hs_lo : -(9511 / 10000 : ℝ) ≤ s) (hs_hi : s ≤ -(9510 / 10000 : ℝ))
    (y : ℝ) (hre0 : gsfrP3ReP c s y = 0) (him0 : gsfrP3ImP c s y = 0) : False := by
  have hy_bdd : -50 ≤ y ∧ y ≤ 50 := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hy2 : (2500 : ℝ) < y ^ 2 := by nlinarith
      have hy3 : y ^ 3 < -50 * y ^ 2 := by nlinarith
      have hpos : 0 < gsfrP3ReP c s y := by
        dsimp [gsfrP3ReP]
        nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
      linarith
    · by_contra hgt
      push Not at hgt
      have hy2 : (2500 : ℝ) < y ^ 2 := by nlinarith
      have hy3 : 50 * y ^ 2 < y ^ 3 := by nlinarith
      have hpos : 0 < gsfrP3ReP c s y := by
        dsimp [gsfrP3ReP]
        nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
      linarith
  have hcomb0 :
      (302875 * y ^ 2 + 7054890 * y - 68195571) * gsfrP3ReP c s y +
        (5328 * y ^ 3 + 108716 * y ^ 2 - 7585043 * y - 100090587) * gsfrP3ImP c s y = 0 := by
    rw [hre0, him0]; ring
  have hid :
      (302875 * y ^ 2 + 7054890 * y - 68195571) * gsfrP3ReP c s y +
        (5328 * y ^ 3 + 108716 * y ^ 2 - 7585043 * y - 100090587) * gsfrP3ImP c s y =
      -15921689040 * c * y ^ 6 - 324876566380 * c * y ^ 5 - 206286295090385 * c * y ^ 4 -
        4795910581789965 * c * y ^ 3 + 7829730158002500 * c * y ^ 2 -
        1770704314456950000 * c * y + 32079196598400000000 * c +
        1673016443125 * s * y ^ 5 + 31523063228550 * s * y ^ 4 -
        5644158584685345 * s * y ^ 3 - 106396508694592500 * s * y ^ 2 -
        2513349492349350000 * s * y - 47082612124800000000 * s -
        4952567335 * y ^ 6 + 1490529319610 * y ^ 5 - 33752649689912 * y ^ 4 -
        6850159839154035 * y ^ 3 - 98768696400937500 * y ^ 2 -
        2937556898023050000 * y - 32079196598400000000 := by
    dsimp [gsfrP3ReP, gsfrP3ImP]; ring
  have hy2_le : y ^ 2 ≤ 2500 := by nlinarith
  have hy3_lo : -125000 ≤ y ^ 3 := by nlinarith
  have hy3_hi : y ^ 3 ≤ 125000 := by nlinarith
  have hy4_le : y ^ 4 ≤ 6250000 := by nlinarith
  have hy5_lo : -312500000 ≤ y ^ 5 := by nlinarith
  have hy5_hi : y ^ 5 ≤ 312500000 := by nlinarith
  have hy6_le : y ^ 6 ≤ 15625000000 := by nlinarith
  have hpos :
      0 < -15921689040 * c * y ^ 6 - 324876566380 * c * y ^ 5 - 206286295090385 * c * y ^ 4 -
        4795910581789965 * c * y ^ 3 + 7829730158002500 * c * y ^ 2 -
        1770704314456950000 * c * y + 32079196598400000000 * c +
        1673016443125 * s * y ^ 5 + 31523063228550 * s * y ^ 4 -
        5644158584685345 * s * y ^ 3 - 106396508694592500 * s * y ^ 2 -
        2513349492349350000 * s * y - 47082612124800000000 * s -
        4952567335 * y ^ 6 + 1490529319610 * y ^ 5 - 33752649689912 * y ^ 4 -
        6850159839154035 * y ^ 3 - 98768696400937500 * y ^ 2 -
        2937556898023050000 * y - 32079196598400000000 := by
    have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg _
    have hy4_nn : 0 ≤ y ^ 4 := by positivity
    have hy6_nn : 0 ≤ y ^ 6 := by positivity
    nlinarith
  linarith

/-- Continuous $\arctan$-argument monotonicity proof that the $p = 3$ GSFR characteristic
polynomial at mode $m = 7$ ($\theta = 7\pi/5$) possesses a root $\lambda \in \mathbb{C}$ with
$\mathrm{Re}(\lambda) > 0$. -/
private lemma gsfrP3CharPoly_has_pos_re_root :
    ∃ lam : ℂ,
      0 < lam.re ∧
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (realMatToComplex gsfrP3A0 +
          Complex.exp (-(Complex.I * ((7 * Real.pi / 5 : ℝ) : ℂ))) •
            realMatToComplex gsfrP3A1)).det = 0 := by
  set θ : ℝ := 7 * Real.pi / 5
  set c : ℝ := Real.cos θ
  set s : ℝ := Real.sin θ
  set z : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  have hz_eq : z = (c : ℂ) - (s : ℂ) * Complex.I := by
    dsimp [z, c, s]
    rw [Complex.exp_neg, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply inv_eq_of_mul_eq_one_right
    have hpyth : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
          linear_combination -((Real.sin θ : ℂ) ^ 2) * Complex.I_sq
      _ = 1 := hpyth
  let P : Polynomial ℂ :=
    Polynomial.C 1819307 * Polynomial.X ^ 4 +
      Polynomial.C (104349695 + 2988305 * z) * Polynomial.X ^ 3 +
      Polynomial.C (3414637500 + 483877500 * z) * Polynomial.X ^ 2 +
      Polynomial.C (62505150000 - 15465150000 * z) * Polynomial.X +
      Polynomial.C (470400000000 - 470400000000 * z)
  have hP_eval : ∀ lam : ℂ,
      P.eval lam =
        (1819307 : ℂ) *
          (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (realMatToComplex gsfrP3A0 + z • realMatToComplex gsfrP3A1)).det := by
    intro lam
    rw [det_sub_gsfrP3_charpoly]
    dsimp [P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hP_deg : P.natDegree = 4 := by
    have hlead :
        (Polynomial.C (1819307 : ℂ) * Polynomial.X ^ 4).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul_X_pow 4 (1819307 : ℂ) (by norm_num)]
    have hrest :
        (Polynomial.C (104349695 + 2988305 * z) * Polynomial.X ^ 3 +
          Polynomial.C (3414637500 + 483877500 * z) * Polynomial.X ^ 2 +
          Polynomial.C (62505150000 - 15465150000 * z) * Polynomial.X +
          Polynomial.C (470400000000 - 470400000000 * z)).natDegree < 4 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, ?_⟩
      · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
        rw [max_lt_iff]
        refine ⟨?_, ?_⟩
        · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [max_lt_iff]
          refine ⟨?_, ?_⟩
          · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 3) (by decide)
          · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 2) (by decide)
        · rw [← pow_one Polynomial.X]
          exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 1) (by decide)
      · rw [Polynomial.natDegree_C]
        decide
    have hsum :
        P = Polynomial.C 1819307 * Polynomial.X ^ 4 +
          (Polynomial.C (104349695 + 2988305 * z) * Polynomial.X ^ 3 +
            Polynomial.C (3414637500 + 483877500 * z) * Polynomial.X ^ 2 +
            Polynomial.C (62505150000 - 15465150000 * z) * Polynomial.X +
            Polynomial.C (470400000000 - 470400000000 * z)) := by
      dsimp [P]; ring
    rw [hsum, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hlead
    · rw [hlead]; exact hrest
  have hP_lead : P.leadingCoeff = 1819307 := by
    rw [Polynomial.leadingCoeff, hP_deg]
    dsimp [P]
    simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hP_monic : (Polynomial.C ((1819307 : ℂ)⁻¹) * P).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP_lead]
    norm_num
  have hP_splits : (Polynomial.C ((1819307 : ℂ)⁻¹) * P).Splits :=
    IsAlgClosed.splits _
  have hP_fac :
      ∀ lam : ℂ,
        P.eval lam =
          (1819307 : ℂ) * ((Polynomial.C ((1819307 : ℂ)⁻¹) * P).roots.map
            (fun r => lam - r)).prod := by
    intro lam
    have heval := hP_splits.eval_eq_prod_roots_of_monic hP_monic lam
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at heval
    calc
      P.eval lam = (1819307 : ℂ) * ((1819307 : ℂ)⁻¹ * P.eval lam) := by ring
      _ = (1819307 : ℂ) * ((Polynomial.C ((1819307 : ℂ)⁻¹) * P).roots.map
            (fun r => lam - r)).prod := by rw [heval]
  by_contra hNoPos
  push Not at hNoPos
  have hRoots_nonpos :
      ∀ r ∈ (Polynomial.C ((1819307 : ℂ)⁻¹) * P).roots, r.re ≤ 0 := by
    intro r hr
    by_contra hgt0
    push Not at hgt0
    apply hNoPos r hgt0
    have hroot : (Polynomial.C ((1819307 : ℂ)⁻¹) * P).IsRoot r :=
      Polynomial.isRoot_of_mem_roots hr
    have hP0 : P.eval r = 0 := by
      have h0 : (1819307 : ℂ)⁻¹ * P.eval r = 0 := by
        simpa [Polynomial.IsRoot] using hroot
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [hP_eval] at hP0
    exact (mul_eq_zero.mp hP0).resolve_left (by norm_num)
  obtain ⟨⟨hc_lo, hc_hi⟩, ⟨hs_lo, hs_hi⟩⟩ := cos_sin_seven_pi_div_five_bounds
  let reP : ℝ → ℝ := gsfrP3ReP c s
  let imP : ℝ → ℝ := gsfrP3ImP c s
  have hP_iy : ∀ y : ℝ,
      P.eval ((y : ℂ) * Complex.I) = (reP y : ℂ) + (imP y : ℂ) * Complex.I := by
    intro y
    have hi2 : ((y : ℂ) * Complex.I) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hi3 : ((y : ℂ) * Complex.I) ^ 3 = -((y ^ 3 : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, hi2]; push_cast; ring
    have hi4 : ((y : ℂ) * Complex.I) ^ 4 = ((y ^ 4 : ℝ) : ℂ) := by
      rw [pow_succ, hi3]; push_cast; linear_combination -(y : ℂ) ^ 4 * Complex.I_sq
    dsimp [P, reP, imP, gsfrP3ReP, gsfrP3ImP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [hz_eq, hi4, hi3, hi2]
    norm_num [Complex.ext_iff]
    constructor <;> ring
  set y0 : ℝ := 91 / 5
  set y1 : ℝ := 92 / 5
  have hy0_lt_y1 : y0 < y1 := by dsimp [y0, y1]; norm_num
  have hre_pos : ∀ y ∈ Set.Icc y0 y1, 0 < reP y :=
    fun y hy => gsfrP3ReP_pos_on_Icc hc_hi hs_hi hy
  have him_y0_pos : 0 < imP y0 := gsfrP3ImP_y0_pos hc_hi hs_lo
  have him_y1_neg : imP y1 < 0 := gsfrP3ImP_y1_neg hc_lo hs_hi
  have hRoots_ne_zero :
      ∀ r ∈ (Polynomial.C ((1819307 : ℂ)⁻¹) * P).roots, r.re < 0 := by
    intro r hr
    refine lt_of_le_of_ne (hRoots_nonpos r hr) ?_
    intro hre0
    have hroot : (Polynomial.C ((1819307 : ℂ)⁻¹) * P).IsRoot r :=
      Polynomial.isRoot_of_mem_roots hr
    have hP0 : P.eval r = 0 := by
      have h0 : (1819307 : ℂ)⁻¹ * P.eval r = 0 := by
        simpa [Polynomial.IsRoot] using hroot
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hr_eq : r = (r.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre0]
    rw [hr_eq, hP_iy] at hP0
    have hre_zero : reP r.im = 0 := by
      have h := congr_arg Complex.re hP0
      simpa using h
    have him_zero : imP r.im = 0 := by
      have h := congr_arg Complex.im hP0
      simpa using h
    exact gsfrP3_no_common_real_root hc_lo hc_hi hs_lo hs_hi r.im hre_zero him_zero
  let R := (Polynomial.C ((1819307 : ℂ)⁻¹) * P).roots
  have hR_nonempty : R ≠ 0 := by
    intro h0
    have hdeg := Polynomial.Splits.natDegree_eq_card_roots hP_splits
    rw [show (Polynomial.C ((1819307 : ℂ)⁻¹) * P).roots = R from rfl, h0,
      Multiset.card_zero] at hdeg
    have hdeg1 : (Polynomial.C ((1819307 : ℂ)⁻¹) * P).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul (by norm_num), hP_deg]
    omega
  let Θ : ℝ → ℝ := fun y =>
    (R.map (fun r => Real.arctan ((y - r.im) / (-r.re)))).sum
  have hΘ_strictMono : StrictMono Θ := by
    intro a b hab
    dsimp [Θ]
    have hsub : ∀ r ∈ R,
        Real.arctan ((a - r.im) / (-r.re)) < Real.arctan ((b - r.im) / (-r.re)) := by
      intro r hrR
      have hneg_re : 0 < -r.re := neg_pos.mpr (hRoots_ne_zero r hrR)
      exact Real.arctan_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right hab _) hneg_re)
    revert hR_nonempty hsub
    refine Multiset.induction_on R ?_ ?_
    · intro hne _; exact absurd rfl hne
    · intro r s ih _ hsub
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hr_lt := hsub r (Multiset.mem_cons_self r s)
      by_cases hs0 : s = 0
      · subst hs0; simp [hr_lt]
      · have hs_lt := ih hs0 fun x hx => hsub x (Multiset.mem_cons_of_mem hx)
        linarith
  have hexp_eq : ∀ y ∈ Set.Icc y0 y1,
      Complex.exp (Complex.I * (Θ y : ℂ)) =
        Complex.exp (Complex.I * (Real.arctan (imP y / reP y) : ℂ)) := by
    intro y hy
    have hre_y : 0 < reP y := hre_pos y hy
    have hP_val :
        P.eval ((y : ℂ) * Complex.I) =
          (((reP y ^ 2 + imP y ^ 2).sqrt : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.arctan (imP y / reP y) : ℂ)) := by
      rw [hP_iy]
      exact polar_of_re_pos (reP y) (imP y) hre_y
    have hprod_val :
        (R.map (fun r => (y : ℂ) * Complex.I - r)).prod =
          (((R.map (fun r => ((-r.re) ^ 2 + (y - r.im) ^ 2).sqrt)).prod : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Θ y : ℂ)) := by
      dsimp [Θ]
      have hsub : ∀ r ∈ R, 0 < -r.re := fun r hrR => neg_pos.mpr (hRoots_ne_zero r hrR)
      revert hsub
      refine Multiset.induction_on R ?_ ?_
      · intro _; simp
      · intro r s ih hsub
        have hneg_re : 0 < -r.re := hsub r (Multiset.mem_cons_self r s)
        have hfac1 :
            (y : ℂ) * Complex.I - r =
              ((((-r.re) ^ 2 + (y - r.im) ^ 2).sqrt : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.arctan ((y - r.im) / (-r.re)) : ℂ)) := by
          have hdecomp :
              (y : ℂ) * Complex.I - r = ((-r.re : ℝ) : ℂ) + ((y - r.im : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [hdecomp]
          exact polar_of_re_pos (-r.re) (y - r.im) hneg_re
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
          Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
        rw [hfac1, ih fun x hx => hsub x (Multiset.mem_cons_of_mem hx)]
        ring
    have hfac_eq := hP_fac ((y : ℂ) * Complex.I)
    rw [hP_val, hprod_val] at hfac_eq
    have hmag_lhs : 0 < (reP y ^ 2 + imP y ^ 2).sqrt :=
      Real.sqrt_pos.mpr (by positivity)
    have hprod_pos :
        0 < (R.map (fun r => ((-r.re) ^ 2 + (y - r.im) ^ 2).sqrt)).prod := by
      have hsub : ∀ r ∈ R, 0 < -r.re := fun r hrR => neg_pos.mpr (hRoots_ne_zero r hrR)
      revert hsub
      refine Multiset.induction_on R ?_ ?_
      · intro _; simp
      · intro r s ih hsub
        have hneg_re : 0 < -r.re := hsub r (Multiset.mem_cons_self r s)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact mul_pos (Real.sqrt_pos.mpr (by positivity))
          (ih fun x hx => hsub x (Multiset.mem_cons_of_mem hx))
    have hexp_norm1 : ‖Complex.exp (Complex.I * (Θ y : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hexp_norm2 :
        ‖Complex.exp (Complex.I * (Real.arctan (imP y / reP y) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hnorm_eq :
        (reP y ^ 2 + imP y ^ 2).sqrt =
          (1819307 : ℝ) * (R.map (fun r => ((-r.re) ^ 2 + (y - r.im) ^ 2).sqrt)).prod := by
      have hn := congr_arg norm hfac_eq
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hmag_lhs, abs_of_pos hprod_pos, hexp_norm1, hexp_norm2, mul_one] at hn
      exact hn
    have hne_mag : (((reP y ^ 2 + imP y ^ 2).sqrt : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hmag_lhs.ne'
    have hcancel :
        (((reP y ^ 2 + imP y ^ 2).sqrt : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.arctan (imP y / reP y) : ℂ)) =
          (((reP y ^ 2 + imP y ^ 2).sqrt : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Θ y : ℂ)) := by
      calc
        (((reP y ^ 2 + imP y ^ 2).sqrt : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.arctan (imP y / reP y) : ℂ)) =
          (1819307 : ℂ) *
            ((((R.map (fun r => ((-r.re) ^ 2 + (y - r.im) ^ 2).sqrt)).prod : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Θ y : ℂ))) := hfac_eq
        _ = ((((1819307 : ℝ) *
              (R.map (fun r => ((-r.re) ^ 2 + (y - r.im) ^ 2).sqrt)).prod : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Θ y : ℂ)) := by push_cast; ring
        _ = (((reP y ^ 2 + imP y ^ 2).sqrt : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Θ y : ℂ)) := by rw [← hnorm_eq]
    exact (mul_left_cancel₀ hne_mag hcancel).symm
  let g : ℝ → ℝ := fun y => Θ y - Real.arctan (imP y / reP y)
  have hg_cont : ContinuousOn g (Set.Icc y0 y1) := by
    have hΘ_cont : Continuous Θ := by
      dsimp [Θ]
      refine Multiset.induction_on R ?_ ?_
      · simp only [Multiset.map_zero, Multiset.sum_zero]; exact continuous_const
      · intro r s ih
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have hr_cont : Continuous (fun y : ℝ => Real.arctan ((y - r.im) / (-r.re))) :=
          Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _)
        exact Continuous.add hr_cont ih
    have hre_cont : Continuous (fun y => gsfrP3ReP c s y) := by
      dsimp [gsfrP3ReP]; fun_prop
    have him_cont : Continuous (fun y => gsfrP3ImP c s y) := by
      dsimp [gsfrP3ImP]; fun_prop
    refine hΘ_cont.continuousOn.sub
      (Real.continuous_arctan.continuousOn.comp ?_ (Set.mapsTo_univ _ _))
    exact him_cont.continuousOn.div hre_cont.continuousOn fun y hy => (hre_pos y hy).ne'
  have hg_two_pi : ∀ y ∈ Set.Icc y0 y1, ∃ n : ℤ, g y = n * (2 * Real.pi) := by
    intro y hy
    have hexp1 : Complex.exp (Complex.I * (g y : ℂ)) = 1 := by
      dsimp [g]
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp_eq y hy,
        div_self (Complex.exp_ne_zero _)]
    have hexp1' : Complex.exp ((g y : ℂ) * Complex.I) = 1 := by
      simpa [mul_comm] using hexp1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1'
    refine ⟨n, ?_⟩
    have hn' : ((g y : ℝ) : ℂ) * Complex.I = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_assoc] using hn
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hn')
  have hg_eq : g y1 = g y0 := by
    by_contra hne
    obtain ⟨n0, hn0⟩ := hg_two_pi y0 ⟨le_rfl, hy0_lt_y1.le⟩
    obtain ⟨n1, hn1⟩ := hg_two_pi y1 ⟨hy0_lt_y1.le, le_rfl⟩
    have hn_ne : n0 ≠ n1 := by
      intro heq
      apply hne
      rw [hn0, hn1, heq]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rcases lt_or_gt_of_ne hn_ne with hlt | hgt
    · have hmid_mem : ((n0 : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Set.Icc (g y0) (g y1) := by
        rw [hn0, hn1]
        have hn_le : (n0 : ℝ) + 1 ≤ (n1 : ℝ) := by exact_mod_cast hlt
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨ym, hym_mem, hym_eq⟩ :=
        intermediate_value_Icc hy0_lt_y1.le hg_cont hmid_mem
      obtain ⟨nm, hnm⟩ := hg_two_pi ym hym_mem
      rw [hnm] at hym_eq
      have hrat : (nm : ℝ) = (n0 : ℝ) + 1 / 2 := mul_right_cancel₀ hpi_pos.ne' hym_eq
      have hint : (2 * nm : ℤ) = 2 * n0 + 1 := by
        exact_mod_cast (by linarith : (2 * nm : ℝ) = 2 * n0 + 1)
      omega
    · have hmid_mem : ((n1 : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Set.Icc (g y1) (g y0) := by
        rw [hn0, hn1]
        have hn_le : (n1 : ℝ) + 1 ≤ (n0 : ℝ) := by exact_mod_cast hgt
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨ym, hym_mem, hym_eq⟩ :=
        intermediate_value_Icc' hy0_lt_y1.le hg_cont hmid_mem
      obtain ⟨nm, hnm⟩ := hg_two_pi ym hym_mem
      rw [hnm] at hym_eq
      have hrat : (nm : ℝ) = (n1 : ℝ) + 1 / 2 := mul_right_cancel₀ hpi_pos.ne' hym_eq
      have hint : (2 * nm : ℤ) = 2 * n1 + 1 := by
        exact_mod_cast (by linarith : (2 * nm : ℝ) = 2 * n1 + 1)
      omega
  have hatan0_pos : 0 < Real.arctan (imP y0 / reP y0) :=
    Real.arctan_pos.mpr (div_pos him_y0_pos (hre_pos y0 ⟨le_rfl, hy0_lt_y1.le⟩))
  have hatan1_neg : Real.arctan (imP y1 / reP y1) < 0 := by
    have hlt := Real.arctan_strictMono
      (div_neg_of_neg_of_pos him_y1_neg (hre_pos y1 ⟨hy0_lt_y1.le, le_rfl⟩))
    simpa [Real.arctan_zero] using hlt
  have hΘ_lt : Θ y0 < Θ y1 := hΘ_strictMono hy0_lt_y1
  dsimp [g] at hg_eq
  linarith

/-- **Appendix B (Linear Instability of GSFR Schemes)**:
For $p = 3$, pure upwind numerical flux ($\alpha = 0$), GSFR parameters $b_1 = 0.03$,
$b_2 = 0.03$, $b_3 = 0.0075$, advection speed $a = 2$, and $N = 10$ uniform periodic elements
on $[-1, 1]$, the global periodic system matrix $\mathbf{A}_{sys} \in \mathbb{R}^{40 \times 40}$
possesses an eigenvalue $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > 0$. -/
theorem gsfr_p3_unstable_eigenvalue :
    ∃ (V : Fin 10 × Fin 4 → ℂ) (lam : ℂ),
      V ≠ 0 ∧
      0 < lam.re ∧
      (realMatToComplex
        (frPeriodicSystemMatrix (by decide : 0 < 10) 3 (legendrePolyBasis 3)
          (gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params) 2 0)).mulVec V =
        lam • V := by
  obtain ⟨lam, hRePos, hdet0⟩ := gsfrP3CharPoly_has_pos_re_root
  have harg7 :
      (2 * Real.pi * ((7 : ℤ) : ℝ) / (10 : ℝ)) = 7 * Real.pi / 5 := by
    push_cast; ring
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hH_eig :
      (frBlochOp (legendrePolyBasis 3)
        (gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params) 0
        (2 * Real.pi * ((7 : ℤ) : ℝ) / (10 : ℝ))).mulVec v =
        (-lam / 20) • v := by
    have h20 :
        ((-(20 : ℂ)) • frBlochOp (legendrePolyBasis 3)
          (gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params) 0
          (2 * Real.pi * ((7 : ℤ) : ℝ) / (10 : ℝ))).mulVec v =
          lam • v := by
      rw [neg_twenty_smul_frBlochOp_p3, harg7]
      ext i
      have hi := congr_fun hv_eq i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact (sub_eq_zero.mp hi).symm
    ext i
    have hi := congr_fun h20 i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -(1 / 20 : ℂ) * hi
  obtain ⟨V, hV_ne, hV_eig⟩ :=
    hasEigenvalue_frPeriodicSystemMatrix_of_bloch (by decide : 0 < 10) 3
      (legendrePolyBasis 3) (gsfrMatrix 3 (legendrePolyBasis 3) gsfrP3Params)
      gsfrP3_massAdd_isUnit_det (by norm_num : (0 : ℝ) < 2) 0 7 hv_ne hH_eig
  have hlam_eq : (-((2 : ℝ) * ((10 : ℕ) : ℝ) : ℂ) * (-lam / 20)) = lam := by
    push_cast; ring
  rw [hlam_eq] at hV_eig
  exact ⟨V, lam, hV_ne, hRePos, hV_eig⟩

end Papers.arxiv_2510_15043
