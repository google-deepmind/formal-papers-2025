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

public import Papers.arxiv_2509_25972.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Lagrange Subgroup and Finite Principal Submatrix Truncations

This module develops the Lagrange subgroup $\mathcal{L}'(Z) \le \mathcal{R}'(Z)$, its covariant
isomorphism with the substitution group $\mathcal{J}(Z)$, and the finite leading principal
submatrix truncations $R_m(f, g)$, $\mathcal{R}_m'(Z)$, and $\mathcal{L}_m'(Z)$ studied in
`arXiv:2509.25972v1`, using standard Lean axioms:

1. **The Lagrange subgroup $\mathcal{L}'(Z)$**: realized inside `RiordanArray Z` as
   `unitLagrangeSubgroup Z = lagrangeSubgroup Z ⊓ unitDiagSubgroup Z`, together with the
   anti-homomorphic embedding `lagrangeStrict` ($g \mapsto R(1, g)$) and the covariant group
   isomorphism `unitLagrangeMulEquiv Z : substitutionSubgroup Z ≃* unitLagrangeSubgroup Z`
   given by $\omega \mapsto R(1, \omega)^{-1}$.
2. **Row-column shift and principal submatrices $R_m(f, g)$**: `entry_succ_succ` identifies the
   submatrix obtained by deleting row `0` and column `0` of $R(f, g)$ with
   $R(f \cdot (g / X), g)$, and `principalSubmatrix m D` extracts the invertible lower-triangular
   $(m + 1) \times (m + 1)$ leading principal submatrix, yielding the group homomorphism
   `principalGLHom m` into `Matrix.GeneralLinearGroup (Fin (m + 1)) Z`.
3. **Finite matrix subgroups $\mathcal{R}_m'(Z), \mathcal{L}_m'(Z)$ and truncation bridges**:
   `finiteUnitDiagSubgroup Z m` and `finiteUnitLagrangeSubgroup Z m` realize the
   $(m + 1)$-truncations as subgroups of $\mathrm{GL}_{m+1}(Z)$, together with the
   coefficient-level characterizations of $R_m(1, \omega) = R_m(1, g)$,
   $(R_m(1, \omega))^n = R_m(1, g)$, $\omega^n = g$, and
   $k \le \mathrm{mult}(\omega) \iff R_{k-1}(1, \omega) = I$.

## Main declarations

* `unitLagrangeSubgroup`, `unitLagrangeSubgroup_def`,
  `unitLagrangeSubgroup_le_lagrangeSubgroup`, `unitLagrangeSubgroup_le_unitDiagSubgroup`,
  `mem_unitLagrangeSubgroup_iff`.
* `lagrangeStrict`, `lagrangeStrict_def`, `d_lagrangeStrict`, `h_lagrangeStrict`,
  `entry_lagrangeStrict`, `entry_lagrangeStrict_col_one`,
  `lagrangeStrict_mem_unitLagrangeSubgroup`, `lagrangeStrict_mem_unitDiagSubgroup`,
  `lagrangeStrict_one`, `lagrangeStrict_mul`, `lagrangeStrict_inv`, `lagrangeStrict_pow`,
  `lagrangeStrict_injective`, `lagrangeStrict_inj`.
* `unitLagrangeMulEquiv`, `coe_unitLagrangeMulEquiv_apply`,
  `coe_unitLagrangeMulEquiv_symm_apply`.
* `entry_succ_succ`, `principalSubmatrix`, `principalSubmatrix_def`, `principalSubmatrix_apply`,
  `principalSubmatrix_one`, `principalSubmatrix_mul`, `principalSubmatrix_pow`,
  `ext_principalSubmatrix`, `isLowerTriangular_principalSubmatrix`, `det_principalSubmatrix`,
  `det_principalSubmatrix_of_mem_unitDiagSubgroup`, `isUnit_principalSubmatrix`,
  `principalGLHom`, `coe_principalGLHom_apply`.
* `finiteUnitDiagSubgroup`, `finiteUnitDiagSubgroup_def`, `finiteUnitLagrangeSubgroup`,
  `finiteUnitLagrangeSubgroup_def`, `finiteUnitLagrangeSubgroup_le_finiteUnitDiagSubgroup`,
  `mem_finiteUnitDiagSubgroup_iff`, `mem_finiteUnitLagrangeSubgroup_iff`.
* `principalSubmatrix_lagrangeStrict_eq_iff`,
  `principalSubmatrix_lagrangeStrict_eq_iff_two_le`,
  `principalSubmatrix_lagrangeStrict_pow_eq_iff`,
  `lagrangeStrict_pow_eq_iff_forall_principalSubmatrix`,
  `le_strictMultiplicity_iff_principalSubmatrix_eq_one`.

## Source correspondence

`arXiv:2509.25972v1`:
* Section 1.1 ($R_m(f, g)$ and $\mathcal{R}_m'(Z)$): `principalSubmatrix`, `principalGLHom`,
  `finiteUnitDiagSubgroup`.
* Section 2, Definition 4 ($\mathcal{L}'(Z)$ and $\mathcal{L}_m'(Z)$): `unitLagrangeSubgroup`,
  `finiteUnitLagrangeSubgroup`.
* Section 2, Remark and Equation `\label{eq.ass}` ($\omega \mapsto R(1, \omega)$ and
  $\omega \mapsto R(1, \omega)^{-1}$): `lagrangeStrict`, `lagrangeStrict_mul`,
  `unitLagrangeMulEquiv`.
* Section 2, Theorem 1 proof (row-`0`/column-`0` deletion shift and finite principal submatrix
  criteria) and Proposition 2 proof ($R_{k-1}(1, \omega) = I$ multiplicity bridge):
  `entry_succ_succ`, `principalSubmatrix_lagrangeStrict_pow_eq_iff`,
  `lagrangeStrict_pow_eq_iff_forall_principalSubmatrix`,
  `le_strictMultiplicity_iff_principalSubmatrix_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries
open TauCeti
open TauCeti.FormalCoordinate
open RiordanArray
open scoped BigOperators

/-! ### The Lagrange Subgroup $\mathcal{L}'(Z)$ and Anti-Homomorphic Embedding $R(1, g)$ -/

/-- The **Lagrange (associated) subgroup** $\mathcal{L}'(Z)$ of `unitDiagSubgroup Z`, consisting of
unit-diagonal Riordan matrices of the form $R(1, g)$ with $g \in \mathcal{J}(Z)$. -/
noncomputable def unitLagrangeSubgroup (Z : Type*) [CommRing Z] : Subgroup (RiordanArray Z) :=
  lagrangeSubgroup Z ⊓ unitDiagSubgroup Z

/-- Unfolding identity for `unitLagrangeSubgroup`. -/
theorem unitLagrangeSubgroup_def (Z : Type*) [CommRing Z] :
    unitLagrangeSubgroup Z = lagrangeSubgroup Z ⊓ unitDiagSubgroup Z := by
  rfl

section UnitLagrangeSubgroup

variable {Z : Type*} [CommRing Z]

/-- `unitLagrangeSubgroup Z` is contained in `lagrangeSubgroup Z`. -/
theorem unitLagrangeSubgroup_le_lagrangeSubgroup :
    unitLagrangeSubgroup Z ≤ lagrangeSubgroup Z := by
  rw [unitLagrangeSubgroup_def]
  exact inf_le_left

/-- `unitLagrangeSubgroup Z` is contained in `unitDiagSubgroup Z`. -/
theorem unitLagrangeSubgroup_le_unitDiagSubgroup :
    unitLagrangeSubgroup Z ≤ unitDiagSubgroup Z := by
  rw [unitLagrangeSubgroup_def]
  exact inf_le_right

@[simp, grind =]
theorem mem_unitLagrangeSubgroup_iff {D : RiordanArray Z} :
    D ∈ unitLagrangeSubgroup Z ↔ D.d = 1 ∧ coeff 1 D.h.toPowerSeries = 1 := by
  rw [unitLagrangeSubgroup_def, Subgroup.mem_inf, mem_lagrangeSubgroup_iff,
    mem_unitDiagSubgroup_iff]
  refine ⟨fun ⟨hd, _, hh⟩ ↦ ⟨hd, hh⟩, fun ⟨hd, hh⟩ ↦ ⟨hd, ?_, hh⟩⟩
  rw [hd, constantCoeff_one]

/-- Coercion of `1 : unitLagrangeSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitLagrangeSubgroup_one :
    ((1 : unitLagrangeSubgroup Z) : RiordanArray Z) = 1 :=
  rfl

/-- Coercion of a product in `unitLagrangeSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitLagrangeSubgroup_mul (D₁ D₂ : unitLagrangeSubgroup Z) :
    ((D₁ * D₂ : unitLagrangeSubgroup Z) : RiordanArray Z) = D₁.1 * D₂.1 :=
  rfl

/-- Coercion of an inverse in `unitLagrangeSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitLagrangeSubgroup_inv (D : unitLagrangeSubgroup Z) :
    ((D⁻¹ : unitLagrangeSubgroup Z) : RiordanArray Z) = D.1⁻¹ :=
  rfl

/-- Coercion of a power in `unitLagrangeSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitLagrangeSubgroup_pow (D : unitLagrangeSubgroup Z) (n : ℕ) :
    ((D ^ n : unitLagrangeSubgroup Z) : RiordanArray Z) = D.1 ^ n := by
  simp

/-- The unit-diagonal Lagrange Riordan matrix $R(1, g)$ associated with
`g ∈ substitutionSubgroup Z`. -/
noncomputable def lagrangeStrict (g : substitutionSubgroup Z) : RiordanArray Z :=
  ⟨1, isUnit_one, g.1⟩

/-- Unfolding identity for `lagrangeStrict`. -/
theorem lagrangeStrict_def (g : substitutionSubgroup Z) :
    lagrangeStrict g = ⟨1, isUnit_one, g.1⟩ := by
  rfl

@[simp, grind =]
theorem d_lagrangeStrict (g : substitutionSubgroup Z) :
    (lagrangeStrict g).d = 1 := by
  rfl

@[simp, grind =]
theorem h_lagrangeStrict (g : substitutionSubgroup Z) :
    (lagrangeStrict g).h = g.1 := by
  rfl

/-- The `(n, k)`-entry of $R(1, g)$ is `[X^n](g(X)^k)`. -/
@[grind =]
theorem entry_lagrangeStrict (g : substitutionSubgroup Z) (n k : ℕ) :
    (lagrangeStrict g).entry n k = coeff n (g.1.toPowerSeries ^ k) := by
  rw [entry_def, d_lagrangeStrict, h_lagrangeStrict, one_mul]

/-- Column `1` of $R(1, g)$ consists directly of the coefficients of `g(X)`. -/
@[grind =]
theorem entry_lagrangeStrict_col_one (g : substitutionSubgroup Z) (n : ℕ) :
    (lagrangeStrict g).entry n 1 = coeff n g.1.toPowerSeries := by
  rw [entry_lagrangeStrict, pow_one]

/-- Every $R(1, g)$ belongs to `unitLagrangeSubgroup Z`. -/
theorem lagrangeStrict_mem_unitLagrangeSubgroup (g : substitutionSubgroup Z) :
    lagrangeStrict g ∈ unitLagrangeSubgroup Z :=
  mem_unitLagrangeSubgroup_iff.mpr
    ⟨d_lagrangeStrict g, by rw [h_lagrangeStrict, coeff_one_coe_substitutionSubgroup]⟩

/-- Every $R(1, g)$ belongs to `unitDiagSubgroup Z`. -/
theorem lagrangeStrict_mem_unitDiagSubgroup (g : substitutionSubgroup Z) :
    lagrangeStrict g ∈ unitDiagSubgroup Z :=
  unitLagrangeSubgroup_le_unitDiagSubgroup (lagrangeStrict_mem_unitLagrangeSubgroup g)

@[simp]
theorem lagrangeStrict_one :
    lagrangeStrict (1 : substitutionSubgroup Z) = 1 := by
  ext1
  · simp [d_lagrangeStrict]
  · simp [h_lagrangeStrict]

/-- Anti-homomorphism law for $R(1, g)$: $R(1, g) \cdot R(1, h) = R(1, h \circ g)$. -/
theorem lagrangeStrict_mul (g h : substitutionSubgroup Z) :
    lagrangeStrict g * lagrangeStrict h = lagrangeStrict (h * g) := by
  ext1
  · simp only [d_mul, d_lagrangeStrict, h_lagrangeStrict, one_mul, ← g.1.substAlgEquiv_apply,
      map_one]
  · simp [h_lagrangeStrict]

/-- Inversion commutes with $R(1, -)$: $R(1, g)^{-1} = R(1, g^{-1})$. -/
theorem lagrangeStrict_inv (g : substitutionSubgroup Z) :
    (lagrangeStrict g)⁻¹ = lagrangeStrict g⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [lagrangeStrict_mul, inv_mul_cancel, lagrangeStrict_one]

/-- Powers commute with $R(1, -)$: $(R(1, \omega))^n = R(1, \omega^{[n]})$. -/
@[simp]
theorem lagrangeStrict_pow (ω : substitutionSubgroup Z) (n : ℕ) :
    (lagrangeStrict ω) ^ n = lagrangeStrict (ω ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, lagrangeStrict_mul, ← pow_succ']

/-- `lagrangeStrict` is injective. -/
theorem lagrangeStrict_injective : Function.Injective (lagrangeStrict (Z := Z)) := by
  intro g₁ g₂ h
  have hh := congrArg RiordanArray.h h
  simp only [h_lagrangeStrict] at hh
  exact Subtype.ext hh

@[simp]
theorem lagrangeStrict_inj {g₁ g₂ : substitutionSubgroup Z} :
    lagrangeStrict g₁ = lagrangeStrict g₂ ↔ g₁ = g₂ :=
  lagrangeStrict_injective.eq_iff

variable (Z) in
/-- Group isomorphism $\mathcal{J}(Z) \simeq \mathcal{L}'(Z)$ given by
$\omega \mapsto R(1, \omega)^{-1}$: combining the anti-homomorphism `lagrangeStrict` with group
inversion produces a covariant multiplicative equivalence. -/
noncomputable def unitLagrangeMulEquiv :
    substitutionSubgroup Z ≃* unitLagrangeSubgroup Z where
  toFun ω := ⟨(lagrangeStrict ω)⁻¹, inv_mem (lagrangeStrict_mem_unitLagrangeSubgroup ω)⟩
  invFun D :=
    (⟨D.1.h, mem_substitutionSubgroup_iff.mpr
      (mem_unitLagrangeSubgroup_iff.mp D.2).2⟩ :
      substitutionSubgroup Z)⁻¹
  left_inv ω := by
    apply Subtype.ext
    simp only [coe_substitutionSubgroup_inv, lagrangeStrict_inv, h_lagrangeStrict, inv_inv]
  right_inv D := by
    apply Subtype.ext
    dsimp only
    rw [lagrangeStrict_inv, inv_inv]
    ext1
    · rw [d_lagrangeStrict]
      exact (mem_unitLagrangeSubgroup_iff.mp D.2).1.symm
    · rw [h_lagrangeStrict]
  map_mul' ω₁ ω₂ := by
    apply Subtype.ext
    simp only [coe_unitLagrangeSubgroup_mul, lagrangeStrict_inv, mul_inv_rev,
      lagrangeStrict_mul]

@[simp, grind =]
theorem coe_unitLagrangeMulEquiv_apply (ω : substitutionSubgroup Z) :
    ((unitLagrangeMulEquiv Z ω : unitLagrangeSubgroup Z) : RiordanArray Z) =
      (lagrangeStrict ω)⁻¹ := by
  rfl

@[simp, grind =]
theorem coe_unitLagrangeMulEquiv_symm_apply (D : unitLagrangeSubgroup Z) :
    (((unitLagrangeMulEquiv Z).symm D : substitutionSubgroup Z) : FormalCoordinate Z) =
      D.1.h⁻¹ := by
  exact coe_substitutionSubgroup_inv _

end UnitLagrangeSubgroup

/-! ### Row-Column Shift and Finite Principal Submatrices $R_m(f, g)$ -/

section PrincipalSubmatrix

variable {Z : Type*} [CommRing Z]

/-- Deleting row `0` and column `0` of a proper Riordan array `D = (d, h)` shifts indices to those
of `(d * (h / X), h)`: `D.entry (n + 1) (k + 1) = [X^n](d(X) * (h(X) / X) * h(X)^k)`. -/
theorem entry_succ_succ (D : RiordanArray Z) (n k : ℕ) :
    D.entry (n + 1) (k + 1) =
      coeff n (D.d * (D.h.divXUnit : Z⟦X⟧) * D.h.toPowerSeries ^ k) := by
  have hX :
      D.d * (D.h.toPowerSeries * D.h.toPowerSeries ^ k) =
        X * (D.d * (D.h.divXUnit : Z⟦X⟧) * D.h.toPowerSeries ^ k) := by
    calc
      D.d * (D.h.toPowerSeries * D.h.toPowerSeries ^ k)
          = D.d * ((X * (D.h.divXUnit : Z⟦X⟧)) * D.h.toPowerSeries ^ k) := by
              rw [X_mul_divXUnit]
      _ = X * (D.d * (D.h.divXUnit : Z⟦X⟧) * D.h.toPowerSeries ^ k) := by ring
  rw [entry_def, pow_succ', hX, coeff_succ_X_mul]

/-- The $(m + 1) \times (m + 1)$ leading **principal submatrix** $R_m(f, g)$ of a Riordan array
`D`, indexed by `0, 1, …, m` (`Fin (m + 1)`). -/
noncomputable def principalSubmatrix (m : ℕ) (D : RiordanArray Z) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) Z :=
  Matrix.of fun i j ↦ D.entry i.1 j.1

/-- Unfolding identity for `principalSubmatrix`. -/
theorem principalSubmatrix_def (m : ℕ) (D : RiordanArray Z) :
    principalSubmatrix m D = Matrix.of fun i j ↦ D.entry i.1 j.1 := by
  rfl

@[simp, grind =]
theorem principalSubmatrix_apply (m : ℕ) (D : RiordanArray Z) (i j : Fin (m + 1)) :
    principalSubmatrix m D i j = D.entry i.1 j.1 := by
  rfl

@[simp]
theorem principalSubmatrix_one (m : ℕ) :
    principalSubmatrix m (1 : RiordanArray Z) = 1 := by
  ext i j
  simp only [principalSubmatrix_apply, entry_one, Matrix.one_apply, Fin.ext_iff]

/-- Leading principal submatrices respect Riordan group multiplication because proper Riordan
arrays are lower triangular. -/
@[simp]
theorem principalSubmatrix_mul (m : ℕ) (D₁ D₂ : RiordanArray Z) :
    principalSubmatrix m (D₁ * D₂) = principalSubmatrix m D₁ * principalSubmatrix m D₂ := by
  ext i j
  simp only [principalSubmatrix_apply, entry_mul, Matrix.mul_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ D₁.entry i.1 k * D₂.entry k j.1) (m + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hki ↦ ?_
  rw [Finset.mem_range, not_lt] at hki
  rw [entry_eq_zero_of_lt (Nat.lt_of_succ_le hki), zero_mul]

@[simp]
theorem principalSubmatrix_pow (m : ℕ) (D : RiordanArray Z) (n : ℕ) :
    principalSubmatrix m (D ^ n) = (principalSubmatrix m D) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, principalSubmatrix_mul, ih, _root_.pow_succ]

/-- Two Riordan arrays coincide if and only if all of their principal submatrices coincide. -/
theorem ext_principalSubmatrix {D₁ D₂ : RiordanArray Z} :
    D₁ = D₂ ↔ ∀ m : ℕ, principalSubmatrix m D₁ = principalSubmatrix m D₂ := by
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ ext_entry fun n k ↦ ?_⟩
  let m := max n k
  have hi : n < m + 1 := Nat.lt_succ_of_le (le_max_left n k)
  have hj : k < m + 1 := Nat.lt_succ_of_le (le_max_right n k)
  exact congr_fun (congr_fun (h m) ⟨n, hi⟩) ⟨k, hj⟩

/-- Every leading principal submatrix of a proper Riordan array is lower triangular. -/
theorem isLowerTriangular_principalSubmatrix (m : ℕ) (D : RiordanArray Z) :
    (principalSubmatrix m D).IsLowerTriangular :=
  fun _ _ hij ↦ entry_eq_zero_of_lt hij

/-- The determinant of `principalSubmatrix m D` is the product of its main-diagonal entries. -/
theorem det_principalSubmatrix (m : ℕ) (D : RiordanArray Z) :
    (principalSubmatrix m D).det = ∏ i : Fin (m + 1), D.entry i.1 i.1 :=
  Matrix.det_of_isLowerTriangular _ (isLowerTriangular_principalSubmatrix m D)

/-- Every principal submatrix of a unit-diagonal Riordan array has determinant `1`. -/
theorem det_principalSubmatrix_of_mem_unitDiagSubgroup (m : ℕ) {D : RiordanArray Z}
    (hD : D ∈ unitDiagSubgroup Z) :
    (principalSubmatrix m D).det = 1 := by
  rw [det_principalSubmatrix]
  exact Finset.prod_eq_one fun i _ ↦ (mem_unitDiagSubgroup_iff_entry_diag.mp hD) i.1

/-- Every leading principal submatrix of a proper Riordan array is a unit in the matrix ring, with
inverse `principalSubmatrix m D⁻¹`. -/
theorem isUnit_principalSubmatrix (m : ℕ) (D : RiordanArray Z) :
    IsUnit (principalSubmatrix m D) :=
  ⟨{ val := principalSubmatrix m D
     inv := principalSubmatrix m D⁻¹
     val_inv := by rw [← principalSubmatrix_mul, mul_inv_cancel, principalSubmatrix_one]
     inv_val := by rw [← principalSubmatrix_mul, inv_mul_cancel, principalSubmatrix_one] }, rfl⟩

/-- Group homomorphism `RiordanArray Z →* Matrix.GeneralLinearGroup (Fin (m + 1)) Z` sending a
proper Riordan array `D` to its invertible $(m + 1) \times (m + 1)$ leading principal submatrix. -/
noncomputable def principalGLHom (m : ℕ) :
    RiordanArray Z →* Matrix.GeneralLinearGroup (Fin (m + 1)) Z where
  toFun D :=
    { val := principalSubmatrix m D
      inv := principalSubmatrix m D⁻¹
      val_inv := by rw [← principalSubmatrix_mul, mul_inv_cancel, principalSubmatrix_one]
      inv_val := by rw [← principalSubmatrix_mul, inv_mul_cancel, principalSubmatrix_one] }
  map_one' := Units.ext (principalSubmatrix_one m)
  map_mul' D₁ D₂ := Units.ext (principalSubmatrix_mul m D₁ D₂)

@[simp, grind =]
theorem coe_principalGLHom_apply (m : ℕ) (D : RiordanArray Z) :
    (principalGLHom m D : Matrix (Fin (m + 1)) (Fin (m + 1)) Z) = principalSubmatrix m D := by
  rfl

end PrincipalSubmatrix

/-- The finite matrix group $\mathcal{R}_m'(Z) \le \mathrm{GL}_{m+1}(Z)$ consisting of
$(m + 1) \times (m + 1)$ leading principal submatrices $R_m(f, g)$ of elements of
`unitDiagSubgroup Z`. -/
noncomputable def finiteUnitDiagSubgroup (Z : Type*) [CommRing Z] (m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) Z) :=
  (unitDiagSubgroup Z).map (principalGLHom m)

/-- Unfolding identity for `finiteUnitDiagSubgroup`. -/
theorem finiteUnitDiagSubgroup_def (Z : Type*) [CommRing Z] (m : ℕ) :
    finiteUnitDiagSubgroup Z m = (unitDiagSubgroup Z).map (principalGLHom m) := by
  rfl

/-- The finite Lagrange subgroup $\mathcal{L}_m'(Z) \le \mathrm{GL}_{m+1}(Z)$ consisting of
$(m + 1) \times (m + 1)$ leading principal submatrices $R_m(1, g)$ of elements of
`unitLagrangeSubgroup Z`. -/
noncomputable def finiteUnitLagrangeSubgroup (Z : Type*) [CommRing Z] (m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) Z) :=
  (unitLagrangeSubgroup Z).map (principalGLHom m)

/-- Unfolding identity for `finiteUnitLagrangeSubgroup`. -/
theorem finiteUnitLagrangeSubgroup_def (Z : Type*) [CommRing Z] (m : ℕ) :
    finiteUnitLagrangeSubgroup Z m = (unitLagrangeSubgroup Z).map (principalGLHom m) := by
  rfl

section TruncationBridges

variable {Z : Type*} [CommRing Z]

/-- `finiteUnitLagrangeSubgroup Z m` is a subgroup of `finiteUnitDiagSubgroup Z m`. -/
theorem finiteUnitLagrangeSubgroup_le_finiteUnitDiagSubgroup (m : ℕ) :
    finiteUnitLagrangeSubgroup Z m ≤ finiteUnitDiagSubgroup Z m := by
  rw [finiteUnitLagrangeSubgroup_def, finiteUnitDiagSubgroup_def]
  exact Subgroup.map_mono unitLagrangeSubgroup_le_unitDiagSubgroup

/-- Membership in `finiteUnitDiagSubgroup Z m` as existence of a realizing
`D ∈ unitDiagSubgroup Z`. -/
theorem mem_finiteUnitDiagSubgroup_iff {m : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin (m + 1)) Z} :
    M ∈ finiteUnitDiagSubgroup Z m ↔
      ∃ D ∈ unitDiagSubgroup Z,
        (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Z) = principalSubmatrix m D := by
  rw [finiteUnitDiagSubgroup_def, Subgroup.mem_map]
  refine ⟨fun ⟨D, hD, hM⟩ ↦ ⟨D, hD, ?_⟩, fun ⟨D, hD, hM⟩ ↦ ⟨D, hD, Units.ext hM.symm⟩⟩
  rw [← hM, coe_principalGLHom_apply]

/-- An invertible $(m + 1) \times (m + 1)$ matrix belongs to `finiteUnitLagrangeSubgroup Z m` if
and only if its underlying matrix is $R_m(1, \omega)$ for some
$\omega \in \mathcal{J}(Z)$. -/
theorem mem_finiteUnitLagrangeSubgroup_iff {m : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin (m + 1)) Z} :
    M ∈ finiteUnitLagrangeSubgroup Z m ↔
      ∃ ω : substitutionSubgroup Z,
        (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Z) = principalSubmatrix m (lagrangeStrict ω) := by
  rw [finiteUnitLagrangeSubgroup_def, Subgroup.mem_map]
  refine ⟨fun ⟨D, hD, hM⟩ ↦ ?_, fun ⟨ω, hM⟩ ↦ ?_⟩
  · obtain ⟨hd, hh⟩ := mem_unitLagrangeSubgroup_iff.mp hD
    let ω : substitutionSubgroup Z := ⟨D.h, mem_substitutionSubgroup_iff.mpr hh⟩
    have hD_eq : D = lagrangeStrict ω := by
      ext1
      · rw [d_lagrangeStrict, hd]
      · rw [h_lagrangeStrict]
    exact ⟨ω, by rw [← hM, coe_principalGLHom_apply, hD_eq]⟩
  · exact ⟨lagrangeStrict ω, lagrangeStrict_mem_unitLagrangeSubgroup ω, Units.ext hM.symm⟩

/-- For `1 ≤ m`, two principal Lagrange matrices $R_m(1, \omega)$ and $R_m(1, g)$ are equal if and
only if the coefficients of $\omega$ and $g$ agree in all degrees `i ≤ m`. -/
theorem principalSubmatrix_lagrangeStrict_eq_iff {m : ℕ}
    {ω g : substitutionSubgroup Z} (hm : 1 ≤ m) :
    principalSubmatrix m (lagrangeStrict ω) = principalSubmatrix m (lagrangeStrict g) ↔
      ∀ i ≤ m, coeff i ω.1.toPowerSeries = coeff i g.1.toPowerSeries := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hcol :=
      congr_fun (congr_fun h ⟨i, Nat.lt_succ_of_le hi⟩) ⟨1, Nat.lt_succ_of_le hm⟩
    simpa only [principalSubmatrix_apply, entry_lagrangeStrict_col_one] using hcol
  · have hdvd : X ^ (m + 1) ∣ ω.1.toPowerSeries - g.1.toPowerSeries := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub, sub_eq_zero]
      exact h i (Nat.lt_succ_iff.mp hi)
    ext i j
    simp only [principalSubmatrix_apply, entry_lagrangeStrict]
    have hdvd_pow : X ^ (m + 1) ∣ ω.1.toPowerSeries ^ j.1 - g.1.toPowerSeries ^ j.1 :=
      hdvd.trans (sub_dvd_pow_sub_pow _ _ j.1)
    have hc := (X_pow_dvd_iff.mp hdvd_pow) i.1 i.2
    rwa [map_sub, sub_eq_zero] at hc

/-- Two principal Lagrange matrices $R_m(1, \omega)$ and $R_m(1, g)$ are equal if and only if the
coefficients of $\omega$ and $g$ agree in all degrees `2 ≤ i ≤ m`. -/
theorem principalSubmatrix_lagrangeStrict_eq_iff_two_le {m : ℕ}
    {ω g : substitutionSubgroup Z} :
    principalSubmatrix m (lagrangeStrict ω) = principalSubmatrix m (lagrangeStrict g) ↔
      ∀ i, 2 ≤ i → i ≤ m → coeff i ω.1.toPowerSeries = coeff i g.1.toPowerSeries := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ i hi2 hi0 ↦ by omega, fun _ ↦ ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simp
  · rw [principalSubmatrix_lagrangeStrict_eq_iff hm]
    refine ⟨fun h i _ him ↦ h i him, fun h i him ↦ ?_⟩
    rcases i with _ | _ | i
    · simp
    · simp
    · exact h (i + 2) (by omega) him

/-- For `1 ≤ m`, $(R_m(1, \omega))^n = R_m(1, g)$ if and only if the `n`-th compositional power
$\omega^{[n]}$ agrees with $g$ in all degrees `2 ≤ i ≤ m`. -/
theorem principalSubmatrix_lagrangeStrict_pow_eq_iff {m n : ℕ}
    {ω g : substitutionSubgroup Z} (hm : 1 ≤ m) :
    (principalSubmatrix m (lagrangeStrict ω)) ^ n = principalSubmatrix m (lagrangeStrict g) ↔
      ∀ i, 2 ≤ i → i ≤ m → coeff i ((ω ^ n).1.toPowerSeries) = coeff i g.1.toPowerSeries := by
  rw [← principalSubmatrix_pow, lagrangeStrict_pow, principalSubmatrix_lagrangeStrict_eq_iff hm]
  refine ⟨fun h i _ him ↦ h i him, fun h i him ↦ ?_⟩
  rcases i with _ | _ | i
  · simp
  · exact (coeff_one_coe_substitutionSubgroup (ω ^ n)).trans
      (coeff_one_coe_substitutionSubgroup g).symm
  · exact h (i + 2) (by omega) him

/-- $\omega^{[n]} = g$ in $\mathcal{J}(Z)$ if and only if $(R_m(1, \omega))^n = R_m(1, g)$ holds
for every `m ≥ 2`. -/
theorem lagrangeStrict_pow_eq_iff_forall_principalSubmatrix
    {ω g : substitutionSubgroup Z} {n : ℕ} :
    ω ^ n = g ↔
      ∀ m, 2 ≤ m →
        (principalSubmatrix m (lagrangeStrict ω)) ^ n =
          principalSubmatrix m (lagrangeStrict g) := by
  rw [ext_coeff_of_two_le]
  refine ⟨fun h m hm ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [principalSubmatrix_lagrangeStrict_pow_eq_iff (by omega)]
    exact fun i hi2 _ ↦ h i hi2
  · exact (principalSubmatrix_lagrangeStrict_pow_eq_iff (by omega)).mp (h k hk) k hk le_rfl

/-- For `1 ≤ k`, an element $\omega \in \mathcal{J}(Z)$ has multiplicity at least `k` if and only
if the $k \times k$ principal submatrix $R_{k-1}(1, \omega)$ equals the identity matrix. -/
theorem le_strictMultiplicity_iff_principalSubmatrix_eq_one {k : ℕ}
    {ω : substitutionSubgroup Z} (hk : 1 ≤ k) :
    (k : ℕ∞) ≤ strictMultiplicity ω ↔
      principalSubmatrix (k - 1) (lagrangeStrict ω) = 1 := by
  rw [le_strictMultiplicity_iff, ← principalSubmatrix_one (k - 1),
    ← lagrangeStrict_one, principalSubmatrix_lagrangeStrict_eq_iff_two_le]
  refine ⟨fun h i hi2 hik ↦ ?_, fun h i hi2 hik ↦ ?_⟩
  · have hX : coeff i ((1 : substitutionSubgroup Z).1.toPowerSeries) = 0 := by
      rw [toPowerSeries_coe_one, coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega]
    rw [hX]
    exact h i hi2 (by omega)
  · have hX : coeff i ((1 : substitutionSubgroup Z).1.toPowerSeries) = 0 := by
      rw [toPowerSeries_coe_one, coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega]
    rw [← hX]
    exact h i hi2 (by omega)

end TruncationBridges

end Papers.arxiv_2509_25972
