module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Calero-Sanz, Luis Felipe
   Prieto-Martínez, "Roots in the substitution group and in the group of Riordan matrices with
   ones in the main diagonal", arXiv:2509.25972, https://arxiv.org/abs/2509.25972v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jorge Calero-Sanz and Luis Felipe
Prieto-Martínez, "Roots in the substitution group and in the group of Riordan matrices with
ones in the main diagonal", arXiv:2509.25972 (v1), https://arxiv.org/abs/2509.25972v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25972.Truncations
import Mathlib.Algebra.Ring.GeomSum

/-!
# Block-Matrix Characterization of Roots in the Substitution Group

This module formalizes Section 2 (Theorem 1 `\label{theo.bf}` and the accompanying Remark) of
`arXiv:2509.25972v1`, characterizing $n$-th compositional roots $\omega^{[n]} = g$ in the
substitution group $\mathcal{J}(Z)$ via finite principal submatrices of Lagrange Riordan arrays
$R(1, \omega)$, using standard Lean axioms:

1. **Degree-two formulas in $\mathcal{J}(Z)$**: composition adds quadratic coefficients
   (`coeff_two_mul_substitutionSubgroup`), inversion negates them, and taking $n$-th powers scales
   them by $(n : Z)$ (`coeff_two_pow_substitutionSubgroup`).
2. **Block-matrix decomposition and degree-dependence**: for $\omega \in \mathcal{J}(Z)$ and
   $k \ge 3$, the principal submatrix $R_k(1, \omega)$ decomposes into its initial $2 \times 2$
   identity block, the column vector $\bm{c}_k = [\omega_2, \dots, \omega_{k-1}]^T$ (`colVec`),
   the row vector $\bm{r}_k = [(R(1, \omega))_{k, 2}, \dots, (R(1, \omega))_{k, k-1}]$
   (`rowVec`), and the $(k - 2) \times (k - 2)$ core submatrix $\bm{M}_k$ (`coreSubmatrix`),
   which agrees with the principal submatrix $R_{k-3}((\omega / X)^2, \omega)$ of
   `shiftedLagrangeSq ω`. All three objects depend exclusively on $\omega_2, \dots, \omega_{k-1}$.
3. **Block-matrix power formula and recursive root equations**: raising $R_k(1, \omega)$ to the
   $n$-th power expresses $[X^k](\omega^{[n]})$ as
   $n \omega_k + \bm{r}_k \left(\sum_{j=0}^{n-2} (n - 1 - j) \bm{M}_k^j\right) \bm{c}_k$,
   yielding equivalent coefficient-level characterizations for $\omega^2 = g$, $\omega^n = g$, and
   finite principal-submatrix equations $(R_m(1, \omega))^n = R_m(1, g)$.

## Main declarations

* `coeff_two_mul_substitutionSubgroup`, `coeff_two_inv_substitutionSubgroup`,
  `coeff_two_pow_substitutionSubgroup`.
* `colVec`, `colVec_def`, `colVec_apply`, `rowVec`, `rowVec_def`, `rowVec_apply`,
  `rowVec_apply_eq_coeff`.
* `constantCoeff_divXUnit_sq`, `shiftedLagrangeSq`, `shiftedLagrangeSq_def`,
  `d_shiftedLagrangeSq`, `h_shiftedLagrangeSq`, `shiftedLagrangeSq_mem_unitDiagSubgroup`,
  `entry_lagrangeStrict_add_two`.
* `coreSubmatrix`, `coreSubmatrix_def`, `coreSubmatrix_apply`,
  `coreSubmatrix_apply_eq_principalSubmatrix_shiftedLagrangeSq`,
  `coreSubmatrix_eq_reindex_principalSubmatrix_shiftedLagrangeSq`, `coreSubmatrix_add_three`.
* `colVec_congr`, `rowVec_congr`, `coreSubmatrix_congr`.
* `iterPolyMatrix`, `iterPolyMatrix_def`, `iterPolyMatrix_zero`, `iterPolyMatrix_one`,
  `iterPolyMatrix_two`, `iterPolyMatrix_succ`, `iterPolyMatrix_congr`.
* `principalSubmatrix_lagrangeStrict_pow_core`, `principalSubmatrix_lagrangeStrict_pow_col_one`,
  `principalSubmatrix_lagrangeStrict_pow_row_last`, `coeff_pow_substitutionSubgroup`,
  `principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations`,
  `pow_eq_iff_coeff_equations_of_pos`, `pow_eq_iff_coeff_equations`, `sq_eq_iff_coeff_equations`,
  `erratum_eq_hell_off_by_one_int`.

## Source correspondence

`arXiv:2509.25972v1`, Section 2:
* Block vectors $\bm{c}_k, \bm{r}_k$, shifted Riordan array $R((\omega / x)^2, \omega)$, submatrix
  identity $\bm{M}_k = R_{k-3}((\omega / x)^2, \omega)$, and degree-dependence Remark (line 471):
  `colVec`, `rowVec`, `shiftedLagrangeSq`, `coreSubmatrix`,
  `coreSubmatrix_apply_eq_principalSubmatrix_shiftedLagrangeSq`,
  `coreSubmatrix_eq_reindex_principalSubmatrix_shiftedLagrangeSq`, `colVec_congr`, `rowVec_congr`,
  `coreSubmatrix_congr`, `iterPolyMatrix_congr`.
* Theorem 1 (`\label{theo.bf}`, Equations `\label{eq.heaven2}`): `iterPolyMatrix`,
  `coeff_pow_substitutionSubgroup`,
  `coeff_two_pow_substitutionSubgroup`, `sq_eq_iff_coeff_equations`,
  `pow_eq_iff_coeff_equations`, `pow_eq_iff_coeff_equations_of_pos`,
  `principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations`,
  `erratum_eq_hell_off_by_one_int`.

## Formalization Notes

* In `arXiv:2509.25972v1`, Section 2, Theorem 1, Equation (2.1d)
  (`\label{eq.hell}`, line 378), the matrix polynomial multiplying $\bm{c}_k$ is printed as
  $\bm{M}_k^{n-2} + 2\bm{M}_k^{n-3} + \dots + (n - 3)\bm{M}_k + (n - 2)\bm{I}$ with lower-degree
  coefficients $(n - 3)$ and $(n - 2)$. As shown by the authors' own block-matrix calculation in
  the proof on line 459, the $n - 1$ powers $\bm{M}_k^{n-2}, \dots, \bm{M}_k, \bm{I}$ carry the
  ascending coefficients $1, 2, \dots, n - 2, n - 1$, i.e.,
  $\sum_{j=0}^{n-2} (n - 1 - j)\bm{M}_k^j =
  \bm{M}_k^{n-2} + 2\bm{M}_k^{n-3} + \dots + (n - 2)\bm{M}_k + (n - 1)\bm{I}$
  (`iterPolyMatrix`). `pow_eq_iff_coeff_equations` proves the repaired equivalence, while
  `erratum_eq_hell_off_by_one_int` exhibits $\omega(X) = X + X^2$ in $\mathcal{J}(\mathbb{Z})$
  showing that the $(n - 2 - j)$-weighted formula fails at $k = 3$ for every $n \ge 3$.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries TauCeti TauCeti.FormalCoordinate RiordanArray
open scoped BigOperators

/-! ### Degree-Two Coefficient Formulas in $\mathcal{J}(Z)$ -/

section CoeffTwo

variable {Z : Type*} [CommRing Z]

/-- Composing two elements of `substitutionSubgroup Z` adds their quadratic (`X^2`) coefficients. -/
theorem coeff_two_mul_substitutionSubgroup (ω ψ : substitutionSubgroup Z) :
    coeff 2 ((ω * ψ).1.toPowerSeries) =
      coeff 2 ω.1.toPowerSeries + coeff 2 ψ.1.toPowerSeries := by
  rw [← entry_lagrangeStrict_col_one, ← lagrangeStrict_mul, entry_mul_Icc]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
  rw [hIcc, Finset.sum_pair (by decide),
    (mem_unitDiagSubgroup_iff_entry_diag.mp (lagrangeStrict_mem_unitDiagSubgroup ω)) 1,
    (mem_unitDiagSubgroup_iff_entry_diag.mp (lagrangeStrict_mem_unitDiagSubgroup ψ)) 2,
    entry_lagrangeStrict_col_one, entry_lagrangeStrict_col_one]
  ring

/-- Compositional inversion in `substitutionSubgroup Z` negates the quadratic (`X^2`)
coefficient. -/
theorem coeff_two_inv_substitutionSubgroup (ω : substitutionSubgroup Z) :
    coeff 2 ((ω⁻¹).1.toPowerSeries) = -coeff 2 ω.1.toPowerSeries := by
  have h := coeff_two_mul_substitutionSubgroup ω⁻¹ ω
  have hone : coeff 2 ((1 : substitutionSubgroup Z).1.toPowerSeries) = 0 := by
    rw [toPowerSeries_coe_one, coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega]
  rw [inv_mul_cancel, hone] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Raising `ω ∈ substitutionSubgroup Z` to the `n`-th compositional power multiplies its quadratic
(`X^2`) coefficient by `(n : Z)`. -/
theorem coeff_two_pow_substitutionSubgroup (ω : substitutionSubgroup Z) (n : ℕ) :
    coeff 2 ((ω ^ n).1.toPowerSeries) = (n : Z) * coeff 2 ω.1.toPowerSeries := by
  induction n with
  | zero =>
      rw [pow_zero, toPowerSeries_coe_one, coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega,
        Nat.cast_zero, zero_mul]
  | succ n ih =>
      rw [pow_succ, coeff_two_mul_substitutionSubgroup, ih, Nat.cast_add, Nat.cast_one]
      ring

end CoeffTwo

/-! ### Block-Matrix Vectors, Shifted Riordan Array, and Degree-Dependence -/

section BlockPieces

variable {Z : Type*} [CommRing Z]

/-- The column vector $\bm{c}_k = [\omega_2, \dots, \omega_{k-1}]^T$ of length `k - 2` associated
with `ω ∈ substitutionSubgroup Z`, consisting of the column-`1` entries in rows `2, …, k - 1` of
$R_k(1, \omega)$. -/
noncomputable def colVec (ω : substitutionSubgroup Z) (k : ℕ) : Fin (k - 2) → Z :=
  fun i ↦ coeff (i.1 + 2) ω.1.toPowerSeries

/-- Unfolding identity for `colVec`. -/
theorem colVec_def (ω : substitutionSubgroup Z) (k : ℕ) :
    colVec ω k = fun i ↦ coeff (i.1 + 2) ω.1.toPowerSeries := by
  rfl

@[simp, grind =]
theorem colVec_apply (ω : substitutionSubgroup Z) (k : ℕ) (i : Fin (k - 2)) :
    colVec ω k i = coeff (i.1 + 2) ω.1.toPowerSeries := by
  rfl

/-- The row vector $\bm{r}_k$ of length `k - 2` associated with `ω ∈ substitutionSubgroup Z`,
consisting of the entries at positions `(k, 2), …, (k, k - 1)` of $R_k(1, \omega)$. -/
noncomputable def rowVec (ω : substitutionSubgroup Z) (k : ℕ) : Fin (k - 2) → Z :=
  fun j ↦ (lagrangeStrict ω).entry k (j.1 + 2)

/-- Unfolding identity for `rowVec`. -/
theorem rowVec_def (ω : substitutionSubgroup Z) (k : ℕ) :
    rowVec ω k = fun j ↦ (lagrangeStrict ω).entry k (j.1 + 2) := by
  rfl

@[simp, grind =]
theorem rowVec_apply (ω : substitutionSubgroup Z) (k : ℕ) (j : Fin (k - 2)) :
    rowVec ω k j = (lagrangeStrict ω).entry k (j.1 + 2) := by
  rfl

/-- Expresses `rowVec ω k j` directly as `[X^k](\omega(X)^{j + 2})`. -/
theorem rowVec_apply_eq_coeff (ω : substitutionSubgroup Z) (k : ℕ) (j : Fin (k - 2)) :
    rowVec ω k j = coeff k (ω.1.toPowerSeries ^ (j.1 + 2)) := by
  rw [rowVec_apply, entry_lagrangeStrict]

/-- For `ω ∈ substitutionSubgroup Z`, the shifted square `(ω(X) / X)^2` has constant coefficient
`1`. -/
theorem constantCoeff_divXUnit_sq (ω : substitutionSubgroup Z) :
    constantCoeff ((ω.1.divXUnit : Z⟦X⟧) ^ 2) = 1 := by
  rw [map_pow, constantCoeff_divXUnit, coeff_one_coe_substitutionSubgroup, one_pow]

/-- The shifted unit-diagonal Riordan array $R((\omega / X)^2, \omega)$ obtained from $R(1, \omega)$
by deleting its initial two rows and initial two columns. -/
noncomputable def shiftedLagrangeSq (ω : substitutionSubgroup Z) : RiordanArray Z :=
  ⟨(ω.1.divXUnit : Z⟦X⟧) ^ 2, (constantCoeff_divXUnit_sq ω) ▸ isUnit_one, ω.1⟩

/-- Unfolding identity for `shiftedLagrangeSq`. -/
theorem shiftedLagrangeSq_def (ω : substitutionSubgroup Z) :
    shiftedLagrangeSq ω =
      ⟨(ω.1.divXUnit : Z⟦X⟧) ^ 2, (constantCoeff_divXUnit_sq ω) ▸ isUnit_one, ω.1⟩ := by
  rfl

@[simp, grind =]
theorem d_shiftedLagrangeSq (ω : substitutionSubgroup Z) :
    (shiftedLagrangeSq ω).d = (ω.1.divXUnit : Z⟦X⟧) ^ 2 := by
  rfl

@[simp, grind =]
theorem h_shiftedLagrangeSq (ω : substitutionSubgroup Z) :
    (shiftedLagrangeSq ω).h = ω.1 := by
  rfl

/-- `shiftedLagrangeSq ω` belongs to `unitDiagSubgroup Z`. -/
theorem shiftedLagrangeSq_mem_unitDiagSubgroup (ω : substitutionSubgroup Z) :
    shiftedLagrangeSq ω ∈ unitDiagSubgroup Z :=
  mem_unitDiagSubgroup_iff.mpr
    ⟨constantCoeff_divXUnit_sq ω, coeff_one_coe_substitutionSubgroup ω⟩

/-- Deleting the initial two rows and initial two columns of $R(1, \omega)$ shifts entries to those
of `shiftedLagrangeSq ω`. -/
theorem entry_lagrangeStrict_add_two (ω : substitutionSubgroup Z) (n k : ℕ) :
    (lagrangeStrict ω).entry (n + 2) (k + 2) = (shiftedLagrangeSq ω).entry n k := by
  have hconst1 : constantCoeff (ω.1.divXUnit : Z⟦X⟧) = 1 := by
    rw [constantCoeff_divXUnit, coeff_one_coe_substitutionSubgroup]
  let D₁ : RiordanArray Z := ⟨(ω.1.divXUnit : Z⟦X⟧), hconst1 ▸ isUnit_one, ω.1⟩
  have hstep1 :
      (lagrangeStrict ω).entry ((n + 1) + 1) ((k + 1) + 1) = D₁.entry (n + 1) (k + 1) := by
    rw [entry_succ_succ, d_lagrangeStrict, h_lagrangeStrict, one_mul, entry_def]
  have hstep2 : D₁.entry (n + 1) (k + 1) = (shiftedLagrangeSq ω).entry n k := by
    rw [entry_succ_succ, entry_def, d_shiftedLagrangeSq, h_shiftedLagrangeSq, sq]
  exact hstep1.trans hstep2

/-- The `(k - 2) × (k - 2)` core submatrix $\bm{M}_k$ obtained by deleting the initial two rows and
initial two columns of $R_{k-1}(1, \omega)$. -/
noncomputable def coreSubmatrix (ω : substitutionSubgroup Z) (k : ℕ) :
    Matrix (Fin (k - 2)) (Fin (k - 2)) Z :=
  Matrix.of fun i j ↦ (lagrangeStrict ω).entry (i.1 + 2) (j.1 + 2)

/-- Unfolding identity for `coreSubmatrix`. -/
theorem coreSubmatrix_def (ω : substitutionSubgroup Z) (k : ℕ) :
    coreSubmatrix ω k = Matrix.of fun i j ↦ (lagrangeStrict ω).entry (i.1 + 2) (j.1 + 2) := by
  rfl

@[simp, grind =]
theorem coreSubmatrix_apply (ω : substitutionSubgroup Z) (k : ℕ) (i j : Fin (k - 2)) :
    coreSubmatrix ω k i j = (lagrangeStrict ω).entry (i.1 + 2) (j.1 + 2) := by
  rfl

/-- For `3 ≤ k`, `coreSubmatrix ω k` agrees entrywise with the principal submatrix
$R_{k-3}((\omega / X)^2, \omega)$. -/
theorem coreSubmatrix_apply_eq_principalSubmatrix_shiftedLagrangeSq
    (ω : substitutionSubgroup Z) {k : ℕ} (hk : 3 ≤ k) (i j : Fin (k - 2)) :
    coreSubmatrix ω k i j =
      principalSubmatrix (k - 3) (shiftedLagrangeSq ω)
        (i.cast (by omega)) (j.cast (by omega)) := by
  rw [coreSubmatrix_apply, entry_lagrangeStrict_add_two, principalSubmatrix_apply, Fin.val_cast,
    Fin.val_cast]

/-- For `3 ≤ k`, `coreSubmatrix ω k` is the reindexed `(k - 3)`-rd principal submatrix of
`shiftedLagrangeSq ω`. -/
theorem coreSubmatrix_eq_reindex_principalSubmatrix_shiftedLagrangeSq
    (ω : substitutionSubgroup Z) {k : ℕ} (hk : 3 ≤ k) :
    coreSubmatrix ω k =
      Matrix.reindex (finCongr (by omega)) (finCongr (by omega))
        (principalSubmatrix (k - 3) (shiftedLagrangeSq ω)) := by
  ext i j
  rw [coreSubmatrix_apply_eq_principalSubmatrix_shiftedLagrangeSq ω hk i j, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rfl

/-- At `k = m + 3`, `coreSubmatrix ω (m + 3)` equals `principalSubmatrix m (shiftedLagrangeSq ω)`
on the nose. -/
theorem coreSubmatrix_add_three (ω : substitutionSubgroup Z) (m : ℕ) :
    coreSubmatrix ω (m + 3) = principalSubmatrix m (shiftedLagrangeSq ω) := by
  ext i j
  rw [coreSubmatrix_apply, entry_lagrangeStrict_add_two, principalSubmatrix_apply]

/-! #### Degree-Dependence Congruence Lemmas -/

private theorem coeff_pow_congr_of_coeff_eq
    {ω₁ ω₂ : substitutionSubgroup Z} {k m r : ℕ}
    (h : ∀ i, 2 ≤ i → i < k → coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries)
    (hm : 2 ≤ m) (hr : r ≤ k) :
    coeff r (ω₁.1.toPowerSeries ^ m) = coeff r (ω₂.1.toPowerSeries ^ m) := by
  let f₁ := ω₁.1.toPowerSeries
  let f₂ := ω₂.1.toPowerSeries
  have hdvd_diff : X ^ k ∣ f₁ - f₂ := by
    rw [X_pow_dvd_iff]
    intro i hik
    rw [map_sub, sub_eq_zero]
    rcases i with _ | _ | i
    · simp [f₁, f₂]
    · simp [f₁, f₂]
    · exact h (i + 2) (by omega) hik
  have hX₁ : X ∣ f₁ := X_dvd_iff.mpr ω₁.1.constantCoeff_toPowerSeries
  have hX₂ : X ∣ f₂ := X_dvd_iff.mpr ω₂.1.constantCoeff_toPowerSeries
  have hdvd_sum : X ∣ ∑ s ∈ Finset.range m, f₁ ^ s * f₂ ^ (m - 1 - s) := by
    refine Finset.dvd_sum fun s _ ↦ ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hexp : m - 1 - 0 ≠ 0 := by omega
      exact dvd_mul_of_dvd_right (dvd_trans hX₂ (dvd_pow_self f₂ hexp)) _
    · exact dvd_mul_of_dvd_left (dvd_trans hX₁ (dvd_pow_self f₁ (by omega))) _
  have hdvd_pow : X ^ (k + 1) ∣ f₁ ^ m - f₂ ^ m := by
    rw [pow_succ', ← geom_sum₂_mul f₁ f₂ m]
    exact mul_dvd_mul hdvd_sum hdvd_diff
  have hc := (X_pow_dvd_iff.mp hdvd_pow) r (Nat.lt_succ_of_le hr)
  rwa [map_sub, sub_eq_zero] at hc

/-- `colVec ω k` depends only on the coefficients `[X^2] ω, …, [X^{k-1}] ω`. -/
theorem colVec_congr {ω₁ ω₂ : substitutionSubgroup Z} {k : ℕ}
    (h : ∀ i, 2 ≤ i → i < k → coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries) :
    colVec ω₁ k = colVec ω₂ k := by
  ext i
  rw [colVec_apply, colVec_apply]
  exact h (i.1 + 2) (by omega) (by omega)

/-- `rowVec ω k` depends only on the coefficients `[X^2] ω, …, [X^{k-1}] ω`. -/
theorem rowVec_congr {ω₁ ω₂ : substitutionSubgroup Z} {k : ℕ}
    (h : ∀ i, 2 ≤ i → i < k → coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries) :
    rowVec ω₁ k = rowVec ω₂ k := by
  ext j
  rw [rowVec_apply_eq_coeff, rowVec_apply_eq_coeff]
  exact coeff_pow_congr_of_coeff_eq h (by omega) le_rfl

/-- `coreSubmatrix ω k` depends only on the coefficients `[X^2] ω, …, [X^{k-1}] ω`. -/
theorem coreSubmatrix_congr {ω₁ ω₂ : substitutionSubgroup Z} {k : ℕ}
    (h : ∀ i, 2 ≤ i → i < k → coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries) :
    coreSubmatrix ω₁ k = coreSubmatrix ω₂ k := by
  ext i j
  rw [coreSubmatrix_apply, coreSubmatrix_apply, entry_lagrangeStrict, entry_lagrangeStrict]
  exact coeff_pow_congr_of_coeff_eq h (by omega) (by omega)

end BlockPieces

/-! ### Block-Matrix Power Formula and Characterization of $n$-th Roots -/

section BlockPowerAndCharacterization

variable {Z : Type*} [CommRing Z]

/-- The `(k - 2) × (k - 2)` matrix polynomial
$\sum_{j=0}^{n-2} (n - 1 - j)\bm{M}_k^j = \bm{M}_k^{n-2} + 2\bm{M}_k^{n-3} + \dots + (n - 1)\bm{I}$
appearing in the `(k, 1)`-entry of $(R_k(1, \omega))^n$. -/
noncomputable def iterPolyMatrix (ω : substitutionSubgroup Z) (k n : ℕ) :
    Matrix (Fin (k - 2)) (Fin (k - 2)) Z :=
  ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : Z) • (coreSubmatrix ω k) ^ j

/-- Unfolding identity for `iterPolyMatrix`. -/
theorem iterPolyMatrix_def (ω : substitutionSubgroup Z) (k n : ℕ) :
    iterPolyMatrix ω k n =
      ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : Z) • (coreSubmatrix ω k) ^ j := by
  rfl

@[simp]
theorem iterPolyMatrix_zero (ω : substitutionSubgroup Z) (k : ℕ) :
    iterPolyMatrix ω k 0 = 0 := by
  simp [iterPolyMatrix_def]

@[simp]
theorem iterPolyMatrix_one (ω : substitutionSubgroup Z) (k : ℕ) :
    iterPolyMatrix ω k 1 = 0 := by
  simp [iterPolyMatrix_def]

@[simp]
theorem iterPolyMatrix_two (ω : substitutionSubgroup Z) (k : ℕ) :
    iterPolyMatrix ω k 2 = 1 := by
  simp [iterPolyMatrix_def]

/-- Additive step identity for `iterPolyMatrix`: for `1 ≤ n`, passing from `n` to `n + 1` adds
$\sum_{j=0}^{n-1} \bm{M}_k^j$. -/
theorem iterPolyMatrix_succ (ω : substitutionSubgroup Z) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iterPolyMatrix ω k (n + 1) =
      iterPolyMatrix ω k n + ∑ j ∈ Finset.range n, (coreSubmatrix ω k) ^ j := by
  have hpad :
      iterPolyMatrix ω k n =
        ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : Z) • (coreSubmatrix ω k) ^ j := by
    rw [iterPolyMatrix_def]
    conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
    simp
  rw [iterPolyMatrix_def, Nat.add_sub_cancel, hpad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hcast : ((n - j : ℕ) : Z) = ((n - 1 - j : ℕ) : Z) + 1 := by
    rw [show n - j = (n - 1 - j) + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [hcast, add_smul, one_smul]

/-- `iterPolyMatrix ω k n` depends only on `[X^2] ω, …, [X^{k-1}] ω`. -/
theorem iterPolyMatrix_congr {ω₁ ω₂ : substitutionSubgroup Z} {k : ℕ}
    (h : ∀ i, 2 ≤ i → i < k → coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries) (n : ℕ) :
    iterPolyMatrix ω₁ k n = iterPolyMatrix ω₂ k n := by
  rw [iterPolyMatrix_def, iterPolyMatrix_def, coreSubmatrix_congr h]

private theorem sum_fin_succ_split {k : ℕ} (hk : 2 ≤ k) (f : Fin (k + 1) → Z) :
    ∑ t : Fin (k + 1), f t =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        (∑ i : Fin (k - 2), f ⟨i.1 + 2, by omega⟩) + f ⟨k, by omega⟩ := by
  let m := k - 2
  have hkm : k + 1 = m + 3 := by omega
  let g : Fin (m + 3) → Z := fun x ↦ f (x.cast hkm.symm)
  have hsum : ∑ t : Fin (k + 1), f t = ∑ x : Fin (m + 3), g x :=
    Fintype.sum_equiv (finCongr hkm) f g fun _ ↦ rfl
  rw [hsum, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : g (Fin.castSucc 0) = f ⟨0, by omega⟩ := congrArg f (Fin.ext rfl)
  have h1 : g (Fin.castSucc (Fin.succ 0)) = f ⟨1, by omega⟩ := congrArg f (Fin.ext rfl)
  have hk' : g (Fin.last (m + 2)) = f ⟨k, by omega⟩ := congrArg f (Fin.ext (by dsimp; omega))
  have hmid :
      (∑ i : Fin m, g (Fin.castSucc (Fin.succ (Fin.succ i)))) =
        ∑ i : Fin (k - 2), f ⟨i.1 + 2, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg f (Fin.ext ?_)
    simp [Fin.val_castSucc]
  rw [h0, h1, hmid, hk']
  ring

private theorem principalSubmatrix_lagrangeStrict_pow_lt (ω : substitutionSubgroup Z) {k : ℕ}
    (n : ℕ) {r s : Fin (k + 1)} (hrs : r.1 < s.1) :
    ((principalSubmatrix k (lagrangeStrict ω)) ^ n) r s = 0 := by
  rw [← principalSubmatrix_pow, lagrangeStrict_pow, principalSubmatrix_apply]
  exact entry_eq_zero_of_lt hrs

private theorem principalSubmatrix_lagrangeStrict_pow_diag (ω : substitutionSubgroup Z) {k : ℕ}
    (n : ℕ) (r : Fin (k + 1)) :
    ((principalSubmatrix k (lagrangeStrict ω)) ^ n) r r = 1 := by
  rw [← principalSubmatrix_pow, lagrangeStrict_pow, principalSubmatrix_apply]
  exact (mem_unitDiagSubgroup_iff_entry_diag.mp
    (lagrangeStrict_mem_unitDiagSubgroup (ω ^ n))) r.1

/-- For `2 ≤ k`, the core `(k - 2) × (k - 2)` block (rows and columns `2, …, k - 1`) of
$(R_k(1, \omega))^n$ equals $\bm{M}_k^n$. -/
theorem principalSubmatrix_lagrangeStrict_pow_core (ω : substitutionSubgroup Z) {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) (i j : Fin (k - 2)) :
    ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ =
      ((coreSubmatrix ω k) ^ n) i j := by
  induction n generalizing i j with
  | zero =>
      simp only [_root_.pow_zero, Matrix.one_apply, Fin.ext_iff, Nat.add_right_cancel_iff]
  | succ n ih =>
      rw [_root_.pow_succ', Matrix.mul_apply, sum_fin_succ_split hk]
      have h0 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ =
            0 :=
        principalSubmatrix_lagrangeStrict_pow_lt ω n (by dsimp; omega)
      have h1 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ =
            0 :=
        principalSubmatrix_lagrangeStrict_pow_lt ω n (by dsimp; omega)
      have hk0 :
          principalSubmatrix k (lagrangeStrict ω) ⟨i.1 + 2, by omega⟩ ⟨k, by omega⟩ = 0 := by
        rw [principalSubmatrix_apply]
        exact entry_eq_zero_of_lt (by dsimp; omega)
      rw [h0, h1, hk0, mul_zero, mul_zero, zero_mul, zero_add, zero_add, add_zero,
        _root_.pow_succ', Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ih l j, principalSubmatrix_apply, coreSubmatrix_apply]

/-- For `2 ≤ k`, the column-`1` block in rows `2, …, k - 1` of $(R_k(1, \omega))^n$ equals
$\left(\sum_{m=0}^{n-1} \bm{M}_k^m\right) \bm{c}_k$. -/
theorem principalSubmatrix_lagrangeStrict_pow_col_one (ω : substitutionSubgroup Z) {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) (i : Fin (k - 2)) :
    ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨i.1 + 2, by omega⟩ ⟨1, by omega⟩ =
      ((∑ m ∈ Finset.range n, (coreSubmatrix ω k) ^ m).mulVec (colVec ω k)) i := by
  induction n generalizing i with
  | zero =>
      simp only [_root_.pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_mulVec,
        Pi.zero_apply, Matrix.one_apply, Fin.ext_iff]
      exact ite_eq_right_iff.mpr fun _ ↦ by omega
  | succ n ih =>
      rw [_root_.pow_succ', Matrix.mul_apply, sum_fin_succ_split hk]
      have h0 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 :=
        principalSubmatrix_lagrangeStrict_pow_lt ω n Nat.zero_lt_one
      have h1 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 :=
        principalSubmatrix_lagrangeStrict_pow_diag ω n ⟨1, by omega⟩
      have hk0 :
          principalSubmatrix k (lagrangeStrict ω) ⟨i.1 + 2, by omega⟩ ⟨k, by omega⟩ = 0 := by
        rw [principalSubmatrix_apply]
        exact entry_eq_zero_of_lt (by dsimp; omega)
      have hc :
          principalSubmatrix k (lagrangeStrict ω) ⟨i.1 + 2, by omega⟩ ⟨1, by omega⟩ =
            colVec ω k i := by
        rw [principalSubmatrix_apply, entry_lagrangeStrict_col_one, colVec_apply]
      rw [h0, h1, hk0, hc, mul_zero, mul_one, zero_mul, zero_add, add_zero]
      have hmid :
          (∑ l : Fin (k - 2),
              principalSubmatrix k (lagrangeStrict ω) ⟨i.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ *
                ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨l.1 + 2, by omega⟩ ⟨1, by omega⟩) =
            ((coreSubmatrix ω k * ∑ m ∈ Finset.range n, (coreSubmatrix ω k) ^ m).mulVec
              (colVec ω k)) i := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ih l, principalSubmatrix_apply, coreSubmatrix_apply]
      rw [hmid, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Matrix.add_mulVec, Pi.add_apply, _root_.pow_zero, Matrix.one_mulVec, add_comm]
      refine congrArg (· + colVec ω k i) ?_
      refine congrArg (fun M : Matrix _ _ Z ↦ (M.mulVec (colVec ω k)) i) ?_
      exact Finset.sum_congr rfl fun m _ ↦ (_root_.pow_succ' (coreSubmatrix ω k) m).symm

/-- For `2 ≤ k`, the row-`k` block in columns `2, …, k - 1` of $(R_k(1, \omega))^n$ equals
$\bm{r}_k \left(\sum_{m=0}^{n-1} \bm{M}_k^m\right)$. -/
theorem principalSubmatrix_lagrangeStrict_pow_row_last (ω : substitutionSubgroup Z) {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) (j : Fin (k - 2)) :
    ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨k, by omega⟩ ⟨j.1 + 2, by omega⟩ =
      (Matrix.vecMul (rowVec ω k) (∑ m ∈ Finset.range n, (coreSubmatrix ω k) ^ m)) j := by
  induction n generalizing j with
  | zero =>
      simp only [_root_.pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.vecMul_zero,
        Pi.zero_apply, Matrix.one_apply, Fin.ext_iff]
      exact ite_eq_right_iff.mpr fun _ ↦ by omega
  | succ n ih =>
      rw [_root_.pow_succ', Matrix.mul_apply, sum_fin_succ_split hk]
      have h0 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ =
            0 :=
        principalSubmatrix_lagrangeStrict_pow_lt ω n (by dsimp; omega)
      have h1 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ n) ⟨1, by omega⟩ ⟨j.1 + 2, by omega⟩ =
            0 :=
        principalSubmatrix_lagrangeStrict_pow_lt ω n (by dsimp; omega)
      have hkk : principalSubmatrix k (lagrangeStrict ω) ⟨k, by omega⟩ ⟨k, by omega⟩ = 1 := by
        rw [principalSubmatrix_apply]
        exact (mem_unitDiagSubgroup_iff_entry_diag.mp (lagrangeStrict_mem_unitDiagSubgroup ω)) k
      rw [h0, h1, hkk, ih j, mul_zero, mul_zero, one_mul, zero_add, zero_add]
      have hmid :
          (∑ l : Fin (k - 2),
              principalSubmatrix k (lagrangeStrict ω) ⟨k, by omega⟩ ⟨l.1 + 2, by omega⟩ *
                ((principalSubmatrix k (lagrangeStrict ω)) ^ n)
                  ⟨l.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩) =
            (Matrix.vecMul (rowVec ω k) ((coreSubmatrix ω k) ^ n)) j := by
        rw [Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [principalSubmatrix_lagrangeStrict_pow_core ω hk n l j, principalSubmatrix_apply,
          rowVec_apply]
      rw [hmid, Finset.sum_range_succ, Matrix.vecMul_add, Pi.add_apply, add_comm]

/-- Exact `(k, 1)`-entry power formula for `3 ≤ k` and `1 ≤ n`:
$[X^k](\omega^{[n]}) = n [X^k]\omega +
\bm{r}_k \cdot \mathrm{iterPolyMatrix}(\omega, k, n) \cdot \bm{c}_k$. -/
theorem coeff_pow_substitutionSubgroup (ω : substitutionSubgroup Z) {k n : ℕ} (hk : 3 ≤ k)
    (hn : 1 ≤ n) :
    coeff k ((ω ^ n).1.toPowerSeries) =
      (n : Z) * coeff k ω.1.toPowerSeries +
        dotProduct (rowVec ω k) ((iterPolyMatrix ω k n).mulVec (colVec ω k)) := by
  induction n, hn using Nat.le_induction with
  | base =>
      simp [iterPolyMatrix_one]
  | succ m hm ih =>
      have hk2 : 2 ≤ k := by omega
      have hEntry :
          coeff k ((ω ^ (m + 1)).1.toPowerSeries) =
            ((principalSubmatrix k (lagrangeStrict ω)) ^ (m + 1)) ⟨k, by omega⟩ ⟨1, by omega⟩ := by
        rw [← principalSubmatrix_pow, lagrangeStrict_pow, principalSubmatrix_apply,
          entry_lagrangeStrict_col_one]
      have hEntry_m :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ m) ⟨k, by omega⟩ ⟨1, by omega⟩ =
            coeff k ((ω ^ m).1.toPowerSeries) := by
        rw [← principalSubmatrix_pow, lagrangeStrict_pow, principalSubmatrix_apply,
          entry_lagrangeStrict_col_one]
      rw [hEntry, _root_.pow_succ', Matrix.mul_apply, sum_fin_succ_split hk2]
      have h0 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ m) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 :=
        principalSubmatrix_lagrangeStrict_pow_lt ω m Nat.zero_lt_one
      have h1 :
          ((principalSubmatrix k (lagrangeStrict ω)) ^ m) ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 :=
        principalSubmatrix_lagrangeStrict_pow_diag ω m ⟨1, by omega⟩
      have hkk : principalSubmatrix k (lagrangeStrict ω) ⟨k, by omega⟩ ⟨k, by omega⟩ = 1 := by
        rw [principalSubmatrix_apply]
        exact (mem_unitDiagSubgroup_iff_entry_diag.mp (lagrangeStrict_mem_unitDiagSubgroup ω)) k
      have hk1 : principalSubmatrix k (lagrangeStrict ω) ⟨k, by omega⟩ ⟨1, by omega⟩ =
          coeff k ω.1.toPowerSeries := by
        rw [principalSubmatrix_apply, entry_lagrangeStrict_col_one]
      have hmid :
          (∑ l : Fin (k - 2),
              principalSubmatrix k (lagrangeStrict ω) ⟨k, by omega⟩ ⟨l.1 + 2, by omega⟩ *
                ((principalSubmatrix k (lagrangeStrict ω)) ^ m) ⟨l.1 + 2, by omega⟩ ⟨1, by omega⟩) =
            dotProduct (rowVec ω k)
              ((∑ j ∈ Finset.range m, (coreSubmatrix ω k) ^ j).mulVec (colVec ω k)) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [principalSubmatrix_lagrangeStrict_pow_col_one ω hk2 m l, principalSubmatrix_apply,
          rowVec_apply]
      rw [h0, h1, hkk, hk1, hEntry_m, hmid, ih, mul_zero, mul_one, one_mul, zero_add,
        iterPolyMatrix_succ ω k hm, Matrix.add_mulVec, dotProduct_add, Nat.cast_add, Nat.cast_one]
      ring

/-- Finite-truncation root characterization: for `2 ≤ m` and `1 ≤ n`,
$(R_m(1, \omega))^n = R_m(1, g)$ holds if and only if $n \omega_2 = g_2$ and the recursive linear
equation for $\omega_k$ holds for every `3 ≤ k ≤ m`. -/
theorem principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations
    {ω g : substitutionSubgroup Z} {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (principalSubmatrix m (lagrangeStrict ω)) ^ n = principalSubmatrix m (lagrangeStrict g) ↔
      (n : Z) * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
        ∀ k, 3 ≤ k → k ≤ m →
          (n : Z) * coeff k ω.1.toPowerSeries =
            coeff k g.1.toPowerSeries -
              dotProduct (rowVec ω k) ((iterPolyMatrix ω k n).mulVec (colVec ω k)) := by
  rw [principalSubmatrix_lagrangeStrict_pow_eq_iff (by omega)]
  refine ⟨fun h ↦ ⟨?_, fun k hk3 hkm ↦ ?_⟩, fun ⟨h2, hk⟩ i hi2 him ↦ ?_⟩
  · rw [← coeff_two_pow_substitutionSubgroup]
    exact h 2 le_rfl hm
  · have hki := h k (by omega) hkm
    rw [coeff_pow_substitutionSubgroup ω hk3 hn] at hki
    exact eq_sub_of_add_eq hki
  · rcases eq_or_lt_of_le hi2 with rfl | hi3
    · rwa [coeff_two_pow_substitutionSubgroup]
    · rw [coeff_pow_substitutionSubgroup ω hi3 hn]
      exact add_eq_of_eq_sub (hk i hi3 him)

/-- Characterization of $n$-th compositional roots $\omega^{[n]} = g$ in `substitutionSubgroup Z`
for all `1 ≤ n` via recursive coefficient equations. -/
theorem pow_eq_iff_coeff_equations_of_pos
    {ω g : substitutionSubgroup Z} {n : ℕ} (hn : 1 ≤ n) :
    ω ^ n = g ↔
      (n : Z) * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
        ∀ k, 3 ≤ k →
          (n : Z) * coeff k ω.1.toPowerSeries =
            coeff k g.1.toPowerSeries -
              dotProduct (rowVec ω k) ((iterPolyMatrix ω k n).mulVec (colVec ω k)) := by
  rw [lagrangeStrict_pow_eq_iff_forall_principalSubmatrix]
  refine ⟨fun h ↦ ?_, fun ⟨h2, hk⟩ m hm ↦ ?_⟩
  · refine ⟨(principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations le_rfl hn).mp
        (h 2 le_rfl) |>.1, fun k hk3 ↦ ?_⟩
    exact (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by omega) hn).mp
      (h k (by omega)) |>.2 k hk3 le_rfl
  · rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations hm hn]
    exact ⟨h2, fun k hk3 _ ↦ hk k hk3⟩

/-- Characterization of $n$-th compositional roots $\omega^{[n]} = g$ in `substitutionSubgroup Z`
for `3 ≤ n` via $n \omega_2 = g_2$ and
$n \omega_k = g_k - \bm{r}_k \cdot \mathrm{iterPolyMatrix}(\omega, k, n) \cdot \bm{c}_k$ for all
`k ≥ 3`. -/
theorem pow_eq_iff_coeff_equations {ω g : substitutionSubgroup Z} {n : ℕ} (hn : 3 ≤ n) :
    ω ^ n = g ↔
      (n : Z) * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
        ∀ k, 3 ≤ k →
          (n : Z) * coeff k ω.1.toPowerSeries =
            coeff k g.1.toPowerSeries -
              dotProduct (rowVec ω k) ((iterPolyMatrix ω k n).mulVec (colVec ω k)) :=
  pow_eq_iff_coeff_equations_of_pos (by omega)

/-- Characterization of iterative square roots $\omega^2 = g$ in `substitutionSubgroup Z` via
$2 \omega_2 = g_2$ and $2 \omega_k = g_k - \bm{r}_k \cdot \bm{c}_k$ for all `k ≥ 3`. -/
theorem sq_eq_iff_coeff_equations {ω g : substitutionSubgroup Z} :
    ω ^ 2 = g ↔
      2 * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
        ∀ k, 3 ≤ k →
          2 * coeff k ω.1.toPowerSeries =
            coeff k g.1.toPowerSeries - dotProduct (rowVec ω k) (colVec ω k) := by
  rw [pow_eq_iff_coeff_equations_of_pos (by decide : 1 ≤ 2), Nat.cast_ofNat]
  refine and_congr_right' (forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
  rw [iterPolyMatrix_two, Matrix.one_mulVec]

/-- Counterexample over `ℤ` witnessing the off-by-one constant term in the unedited polynomial
formula: for $\omega(X) = X + X^2 \in \mathcal{J}(\mathbb{Z})$ and every $n \ge 3$, setting
$g = \omega^n$ satisfies $\omega^n = g$, whereas replacing the `(n - 1 - j)` weights of
`iterPolyMatrix` by `(n - 2 - j)` weights fails at degree `k = 3`. -/
theorem erratum_eq_hell_off_by_one_int :
    ∃ ω : substitutionSubgroup ℤ,
      ∀ n : ℕ, 3 ≤ n →
        ∃ g : substitutionSubgroup ℤ,
          ω ^ n = g ∧
            (n : ℤ) * coeff 3 ω.1.toPowerSeries ≠
              coeff 3 g.1.toPowerSeries -
                dotProduct (rowVec ω 3)
                  ((∑ j ∈ Finset.range (n - 2),
                      ((n - 2 - j : ℕ) : ℤ) • (coreSubmatrix ω 3) ^ j).mulVec
                    (colVec ω 3)) := by
  have h0 : constantCoeff (X + X ^ 2 : ℤ⟦X⟧) = 0 := by simp
  have h1 : coeff 1 (X + X ^ 2 : ℤ⟦X⟧) = 1 := by simp [coeff_X]
  let ω := mkStrict (X + X ^ 2 : ℤ⟦X⟧) h0 h1
  refine ⟨ω, fun n hn ↦ ⟨ω ^ n, rfl, ?_⟩⟩
  have htrue := ((pow_eq_iff_coeff_equations hn).mp (rfl : ω ^ n = ω ^ n)).2 3 le_rfl
  have hmis_eq :
      (∑ j ∈ Finset.range (n - 2), ((n - 2 - j : ℕ) : ℤ) • (coreSubmatrix ω 3) ^ j) =
        iterPolyMatrix ω 3 (n - 1) := by
    rw [iterPolyMatrix_def, show n - 1 - 1 = n - 2 by omega]
  have hstep :
      iterPolyMatrix ω 3 n =
        iterPolyMatrix ω 3 (n - 1) + ∑ j ∈ Finset.range (n - 1), (coreSubmatrix ω 3) ^ j := by
    have hs := iterPolyMatrix_succ ω 3 (n := n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at hs
  have hcore : coreSubmatrix ω 3 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [coreSubmatrix_apply, Matrix.one_apply_eq]
    exact (mem_unitDiagSubgroup_iff_entry_diag.mp (lagrangeStrict_mem_unitDiagSubgroup ω)) 2
  have hcol : colVec ω 3 0 = 1 := by
    rw [colVec_apply, Fin.val_zero, zero_add, toPowerSeries_coe_mkStrict]
    have hX2 : coeff 2 (X ^ 2 : ℤ⟦X⟧) = 1 := by simp
    simp [coeff_X, hX2]
  have hrow : rowVec ω 3 0 = 2 := by
    rw [rowVec_apply_eq_coeff, Fin.val_zero, zero_add, toPowerSeries_coe_mkStrict]
    have hsq : (X + X ^ 2 : ℤ⟦X⟧) ^ 2 = X ^ 2 + 2 * X ^ 3 + X ^ 4 := by ring
    rw [hsq]
    simp [coeff_X_pow]
  have hdiff :
      dotProduct (rowVec ω 3)
          ((∑ j ∈ Finset.range (n - 1), (coreSubmatrix ω 3) ^ j).mulVec (colVec ω 3)) =
        2 * ((n - 1 : ℕ) : ℤ) := by
    rw [hcore]
    simp only [_root_.one_pow, Finset.sum_const, Finset.card_range]
    rw [dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, mul_one, hrow, hcol]
    ring
  intro hbad
  rw [hmis_eq] at hbad
  have hzero : 2 * ((n - 1 : ℕ) : ℤ) = 0 := by
    rw [← hdiff]
    have hsub := hbad.symm.trans htrue
    rw [hstep, Matrix.add_mulVec, dotProduct_add] at hsub
    linarith
  omega

end BlockPowerAndCharacterization

end Papers.arxiv_2509_25972
