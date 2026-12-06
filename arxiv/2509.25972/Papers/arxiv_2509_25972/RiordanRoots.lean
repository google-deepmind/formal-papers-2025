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

public import Papers.arxiv_2509_25972.Multiplicity
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Roots in the Unit-Diagonal Riordan Group $\mathcal{R}'(Z)$

This module formalizes Section 4 (`\label{Section_RZ}`, Theorem 13 `\label{theo.e}`) and Section 5
(`\label{Section_RZexamples}`, Theorems 14 and 15) of `arXiv:2509.25972v1` on top of
`unitDiagSubgroup Z`, using standard Lean axioms:

1. **Infinite matrix-vector action, 1FTRM, and stabilisers (Section 4)**: `mulVecSeq D v`
   computes the product of `D : RiordanArray Z` against `v : ℕ → Z`, satisfying
   `mulVecSeq_eq_coeff_subst` (1FTRM), `mulVecSeq_one`, and `mulVecSeq_mul`. `IsStabilized D v`
   asserts `mulVecSeq D v = v` (`isStabilized_iff_subst`).
2. **Power law and Theorem 13**: `d_pow` and `d_coe_pow_unitDiagSubgroup`
   express `(R ^ n).1.d` as $\prod_{j < n} (\alpha \circ \omega^{[j]})$.
   `unitDiagSubgroup_pow_eq_implies` proves the forward direction of Theorem 13 via
   `stabilizerStepArray Rfg (hSubstitution Rαω)`. The converse fails in general
   (`erratum_theo_e_converse`), and `unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one`
   provides the sharp repaired equivalence when `[IsDomain Z] [CharZero Z]` and
   `hSubstitution Rfg ≠ 1`.
3. **Constructive root extraction in $\mathcal{R}'(Z)$ (Section 5)**: via a degree-by-degree
   product congruence and `alphaApprox`, `pow_injective_unitDiagSubgroup_of_isSMulRegular` and
   `existsUnique_pow_eq_unitDiagSubgroup_of_isUnit_natCast` yield Theorem 14 over
   characteristic-zero fields and Theorem 15 over `ℤ` (both via `HasUniqueDiv ℤ` and via
   `unitDiagSubgroup ℚ`).

## Main declarations

* `mulVecSeq`, `mulVecSeq_def`, `mulVecSeq_apply`, `mulVecSeq_eq_coeff_subst`, `mulVecSeq_coeff`,
  `mulVecSeq_one`, `mulVecSeq_mul`, `mulVecSeq_pow`.
* `IsStabilized`, `isStabilized_def`, `isStabilized_iff`, `isStabilized_iff_subst`,
  `isStabilized_coeff_iff_subst`, `isStabilized_one`, `isStabilized_mul`, `isStabilized_pow`.
* `d_pow`, `h_pow`, `d_coe_pow_unitDiagSubgroup`, `stabilizerStepArray`,
  `stabilizerStepArray_def`, `d_coe_stabilizerStepArray`, `hSubstitution_stabilizerStepArray`,
  `h_coe_stabilizerStepArray`, `stabilizerStepArray_one_left`,
  `d_coe_stabilizerStepArray_one_right`.
* `unitDiagSubgroup_pow_eq_iff`, `unitDiagSubgroup_pow_eq_implies`, `erratum_theo_e_converse`,
  `eq_C_of_subst_eq_self`, `unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one`,
  `hasUniqueRoots_substitutionSubgroup_of_unitDiagSubgroup`,
  `isAlgebraicallyComplete_substitutionSubgroup_of_unitDiagSubgroup`.
* `pow_injective_unitDiagSubgroup_of_isSMulRegular`, `hasUniqueRoots_unitDiagSubgroup`,
  `instHasUniqueRootsUnitDiagSubgroup`, `existsUnique_pow_eq_unitDiagSubgroup_of_isUnit_natCast`,
  `isAlgebraicallyComplete_unitDiagSubgroup_of_forall_isUnit_natCast`,
  `hasUniqueRoots_unitDiagSubgroup_of_forall_isUnit_natCast`,
  `existsUnique_pow_eq_unitDiagSubgroup_of_charZero`,
  `isAlgebraicallyComplete_unitDiagSubgroup_of_charZero`,
  `hasUniqueRoots_unitDiagSubgroup_of_charZero`, `hasUniqueRoots_unitDiagSubgroup_int`.

## Source correspondence

`arXiv:2509.25972v1`:
* Section 4, 1FTRM, Operation Law,
  and stabilisers: `mulVecSeq`, `mulVecSeq_eq_coeff_subst`, `mulVecSeq_mul`, `IsStabilized`,
  `isStabilized_iff_subst`.
* Section 4, opening remark ($\mathcal{R}'(Z)$ URE $\implies \mathcal{J}(Z)$ URE):
  `hasUniqueRoots_substitutionSubgroup_of_unitDiagSubgroup`,
  `isAlgebraicallyComplete_substitutionSubgroup_of_unitDiagSubgroup`.
* Section 4, Theorem 13: `d_coe_pow_unitDiagSubgroup`, `stabilizerStepArray`,
  `unitDiagSubgroup_pow_eq_implies`, `erratum_theo_e_converse`,
  `unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one`.
* Section 5, Theorem 14:
  `existsUnique_pow_eq_unitDiagSubgroup_of_charZero`,
  `isAlgebraicallyComplete_unitDiagSubgroup_of_charZero`,
  `hasUniqueRoots_unitDiagSubgroup_of_charZero`.
* Section 5, Theorem 15: `hasUniqueRoots_unitDiagSubgroup_int`.

## Formalization Notes

* In `arXiv:2509.25972v1`, Section 4, Theorem 13, the converse direction
  asserts that $\omega^{[n]} = g$ and stabilization of $\alpha$ by $R(f / (f \circ \omega), g)$
  imply $R(\alpha, \omega)^n = R(f, g)$. When $g = X$ and $\omega = X$, the stabiliser condition
  $R(1, X) \alpha = \alpha$ holds for every $\alpha$ with $\alpha(0) = 1$. Thus
  `erratum_theo_e_converse` exhibits $R(f, g) = 1$ and $R(\alpha, \omega) = R(1 + X, X)$ over any
  nontrivial commutative ring $Z$ and any $n \ge 1$ as a counterexample. The repaired equivalence
  `unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one` assumes `[IsDomain Z] [CharZero Z]`
  and `hSubstitution Rfg ≠ 1`.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries TauCeti TauCeti.FormalCoordinate RiordanArray
open scoped BigOperators

/-! ### Infinite Matrix-Vector Action, 1FTRM, and Stabilisers -/

section MatrixVectorAction

variable {Z : Type*} [CommRing Z]

/-- Action of a proper Riordan array `D : RiordanArray Z` on an infinite column vector
`v : ℕ → Z`, defined entrywise by `(D v)_n = ∑ k ≤ n, D.entry n k * v k`. -/
noncomputable def mulVecSeq (D : RiordanArray Z) (v : ℕ → Z) (n : ℕ) : Z :=
  ∑ k ∈ Finset.range (n + 1), D.entry n k * v k

/-- Unfolding identity for `mulVecSeq`. -/
theorem mulVecSeq_def (D : RiordanArray Z) (v : ℕ → Z) :
    mulVecSeq D v = fun n ↦ ∑ k ∈ Finset.range (n + 1), D.entry n k * v k := by
  rfl

@[simp, grind =]
theorem mulVecSeq_apply (D : RiordanArray Z) (v : ℕ → Z) (n : ℕ) :
    mulVecSeq D v n = ∑ k ∈ Finset.range (n + 1), D.entry n k * v k := by
  rfl

/-- **First Fundamental Theorem of Riordan Matrices (1FTRM)**: `mulVecSeq D v n` extracts the
degree-`n` coefficient of `D.d * (PowerSeries.mk v).subst D.h.toPowerSeries`. -/
theorem mulVecSeq_eq_coeff_subst (D : RiordanArray Z) (v : ℕ → Z) (n : ℕ) :
    mulVecSeq D v n = coeff n (D.d * (PowerSeries.mk v).subst D.h.toPowerSeries) := by
  rw [mulVecSeq_apply, ← ftra_coeff D (PowerSeries.mk v) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mk]

/-- **1FTRM for generating series**: acting on the coefficient vector of `H : Z⟦X⟧` produces the
coefficients of `D.d * H.subst D.h.toPowerSeries`. -/
theorem mulVecSeq_coeff (D : RiordanArray Z) (H : Z⟦X⟧) (n : ℕ) :
    mulVecSeq D (fun k ↦ coeff k H) n = coeff n (D.d * H.subst D.h.toPowerSeries) := by
  rw [mulVecSeq_eq_coeff_subst]
  have hmk : PowerSeries.mk (fun k ↦ coeff k H) = H := PowerSeries.ext fun k ↦ coeff_mk k _
  rw [hmk]

@[simp]
theorem mulVecSeq_one (v : ℕ → Z) : mulVecSeq (1 : RiordanArray Z) v = v := by
  ext n
  rw [mulVecSeq_eq_coeff_subst, d_one, h_one, toPowerSeries_one, one_mul, X_subst, coeff_mk]

/-- Infinite lower-triangular matrix-vector associativity:
`mulVecSeq (D₁ * D₂) v = mulVecSeq D₁ (mulVecSeq D₂ v)`. -/
theorem mulVecSeq_mul (D₁ D₂ : RiordanArray Z) (v : ℕ → Z) :
    mulVecSeq (D₁ * D₂) v = mulVecSeq D₁ (mulVecSeq D₂ v) := by
  ext n
  have hmk : PowerSeries.mk (mulVecSeq D₂ v) = D₂.d * (PowerSeries.mk v).subst D₂.h.toPowerSeries :=
    PowerSeries.ext fun k ↦ by rw [coeff_mk, mulVecSeq_eq_coeff_subst]
  rw [mulVecSeq_eq_coeff_subst, d_mul, h_mul, ← subst_subst, mul_assoc,
    ← subst_mul D₁.h.hasSubst, mulVecSeq_eq_coeff_subst, hmk]

/-- Iterated action of powers of a Riordan array on a sequence. -/
theorem mulVecSeq_pow (D : RiordanArray Z) (n : ℕ) (v : ℕ → Z) :
    mulVecSeq (D ^ n) v = (mulVecSeq D)^[n] v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mulVecSeq_mul, ih, Function.iterate_succ_apply']

/-- A proper Riordan array `D` **stabilizes** a column vector `v : ℕ → Z` (lies in the
stabiliser of `v`) when `v` is a `1`-eigenvector of `D`, i.e., `mulVecSeq D v = v`. -/
def IsStabilized (D : RiordanArray Z) (v : ℕ → Z) : Prop :=
  mulVecSeq D v = v

/-- Unfolding identity for `IsStabilized`. -/
theorem isStabilized_def (D : RiordanArray Z) (v : ℕ → Z) :
    IsStabilized D v ↔ mulVecSeq D v = v := by
  rfl

@[simp, grind =]
theorem isStabilized_iff (D : RiordanArray Z) (v : ℕ → Z) :
    IsStabilized D v ↔ ∀ n : ℕ, mulVecSeq D v n = v n := by
  exact funext_iff

/-- Generating-series characterization of `IsStabilized`: `D` stabilizes `v` if and only if
`D.d * (PowerSeries.mk v).subst D.h.toPowerSeries = PowerSeries.mk v`. -/
theorem isStabilized_iff_subst (D : RiordanArray Z) (v : ℕ → Z) :
    IsStabilized D v ↔ D.d * (PowerSeries.mk v).subst D.h.toPowerSeries = PowerSeries.mk v := by
  rw [isStabilized_iff, PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [mulVecSeq_eq_coeff_subst, coeff_mk]

/-- Generating-series characterization of `IsStabilized` for the coefficient sequence of `H`. -/
theorem isStabilized_coeff_iff_subst (D : RiordanArray Z) (H : Z⟦X⟧) :
    IsStabilized D (fun k ↦ coeff k H) ↔ D.d * H.subst D.h.toPowerSeries = H := by
  rw [isStabilized_iff_subst]
  have hmk : PowerSeries.mk (fun k ↦ coeff k H) = H := PowerSeries.ext fun k ↦ coeff_mk k _
  rw [hmk]

/-- The identity Riordan array stabilizes every sequence. -/
theorem isStabilized_one (v : ℕ → Z) : IsStabilized (1 : RiordanArray Z) v := by
  rw [isStabilized_def, mulVecSeq_one]

/-- Products of arrays stabilizing `v` also stabilize `v`. -/
theorem isStabilized_mul {D₁ D₂ : RiordanArray Z} {v : ℕ → Z}
    (h₁ : IsStabilized D₁ v) (h₂ : IsStabilized D₂ v) :
    IsStabilized (D₁ * D₂) v := by
  rw [isStabilized_def, mulVecSeq_mul, h₂, h₁]

/-- Powers of an array stabilizing `v` also stabilize `v`. -/
theorem isStabilized_pow {D : RiordanArray Z} {v : ℕ → Z}
    (h : IsStabilized D v) (n : ℕ) :
    IsStabilized (D ^ n) v := by
  induction n with
  | zero => rw [pow_zero]; exact isStabilized_one v
  | succ n ih => rw [pow_succ]; exact isStabilized_mul ih h

end MatrixVectorAction

/-! ### Power Law, Theorem 13 (`theo.e`), Erratum 4, and Sharp Repair -/

section Theorem13

variable {Z : Type*} [CommRing Z]

/-- First power-series component of an `n`-th power in `RiordanArray Z`:
`(D ^ n).d = ∏ j ∈ Finset.range n, D.d.subst ((D.h ^ j).toPowerSeries)`. -/
theorem d_pow (D : RiordanArray Z) (n : ℕ) :
    (D ^ n).d = ∏ j ∈ Finset.range n, D.d.subst ((D.h ^ j).toPowerSeries) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', d_mul, ih]
      have hsubst :
          PowerSeries.subst D.h.toPowerSeries
              (∏ j ∈ Finset.range n, D.d.subst ((D.h ^ j).toPowerSeries)) =
            ∏ j ∈ Finset.range n, D.d.subst ((D.h ^ (j + 1)).toPowerSeries) := by
        rw [← D.h.substAlgEquiv_apply, map_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [D.h.substAlgEquiv_apply, subst_subst, _root_.pow_succ]
      rw [hsubst, mul_comm D.d _,
        Finset.prod_range_succ' (fun j ↦ D.d.subst ((D.h ^ j).toPowerSeries)) n]
      simp

/-- Second component of an `n`-th power in `RiordanArray Z`: `(D ^ n).h = D.h ^ n`. -/
theorem h_pow (D : RiordanArray Z) (n : ℕ) : (D ^ n).h = D.h ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, h_mul, ih, _root_.pow_succ']

/-- First power-series component of an `n`-th power in `unitDiagSubgroup Z`. -/
theorem d_coe_pow_unitDiagSubgroup (R : unitDiagSubgroup Z) (n : ℕ) :
    (R ^ n).1.d =
      ∏ j ∈ Finset.range n, R.1.d.subst (((hSubstitution R) ^ j).1.toPowerSeries) := by
  rw [coe_unitDiagSubgroup_pow, d_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [coe_substitutionSubgroup_pow, coe_hSubstitution]

/-- The auxiliary Riordan matrix $R(f / (f \circ \omega), g)$ appearing in Theorem 13, where `f
= Rfg.1.d` and `g = hSubstitution Rfg`. -/
noncomputable def stabilizerStepArray (Rfg : unitDiagSubgroup Z)
    (ω : substitutionSubgroup Z) : unitDiagSubgroup Z :=
  ofUnitDiag (Rfg.1.d * invOfUnit (Rfg.1.d.subst ω.1.toPowerSeries) 1)
    (by
      rw [map_mul, constantCoeff_d_coe_unitDiagSubgroup, one_mul, constantCoeff_invOfUnit,
        inv_one, Units.val_one])
    (hSubstitution Rfg)

/-- Unfolding identity for `stabilizerStepArray`. -/
theorem stabilizerStepArray_def (Rfg : unitDiagSubgroup Z) (ω : substitutionSubgroup Z) :
    stabilizerStepArray Rfg ω =
      ofUnitDiag (Rfg.1.d * invOfUnit (Rfg.1.d.subst ω.1.toPowerSeries) 1)
        (by
          rw [map_mul, constantCoeff_d_coe_unitDiagSubgroup, one_mul, constantCoeff_invOfUnit,
            inv_one, Units.val_one])
        (hSubstitution Rfg) := by
  rfl

@[simp, grind =]
theorem d_coe_stabilizerStepArray (Rfg : unitDiagSubgroup Z) (ω : substitutionSubgroup Z) :
    (stabilizerStepArray Rfg ω).1.d =
      Rfg.1.d * invOfUnit (Rfg.1.d.subst ω.1.toPowerSeries) 1 := by
  rw [stabilizerStepArray_def, d_coe_ofUnitDiag]

@[simp, grind =]
theorem hSubstitution_stabilizerStepArray (Rfg : unitDiagSubgroup Z) (ω : substitutionSubgroup Z) :
    hSubstitution (stabilizerStepArray Rfg ω) = hSubstitution Rfg := by
  rw [stabilizerStepArray_def, hSubstitution_ofUnitDiag]

@[simp]
theorem h_coe_stabilizerStepArray (Rfg : unitDiagSubgroup Z) (ω : substitutionSubgroup Z) :
    (stabilizerStepArray Rfg ω).1.h = Rfg.1.h := by
  rw [stabilizerStepArray_def, h_coe_ofUnitDiag, coe_hSubstitution]

@[simp]
theorem stabilizerStepArray_one_left (ω : substitutionSubgroup Z) :
    stabilizerStepArray (1 : unitDiagSubgroup Z) ω = 1 := by
  apply Subtype.ext
  ext1
  · rw [d_coe_stabilizerStepArray, coe_unitDiagSubgroup_one, d_one, subst_one, one_mul]
    have h := mul_invOfUnit (1 : Z⟦X⟧) 1 constantCoeff_one
    rwa [one_mul] at h
  · simp

/-- Evaluating `stabilizerStepArray Rfg 1` produces first power series `1`. -/
theorem d_coe_stabilizerStepArray_one_right (Rfg : unitDiagSubgroup Z) :
    (stabilizerStepArray Rfg 1).1.d = 1 := by
  rw [d_coe_stabilizerStepArray, toPowerSeries_coe_one, X_subst]
  exact mul_invOfUnit Rfg.1.d 1 (constantCoeff_d_coe_unitDiagSubgroup Rfg)

/-- Exact power-equation characterization in `unitDiagSubgroup Z`:
$R(\alpha, \omega)^n = R(f, g)$ if and only if $\omega^{[n]} = g$ and
$\prod_{j=0}^{n-1} (\alpha \circ \omega^{[j]}) = f$. -/
theorem unitDiagSubgroup_pow_eq_iff (Rαω Rfg : unitDiagSubgroup Z) (n : ℕ) :
    Rαω ^ n = Rfg ↔
      (hSubstitution Rαω) ^ n = hSubstitution Rfg ∧
        ∏ j ∈ Finset.range n,
            Rαω.1.d.subst (((hSubstitution Rαω) ^ j).1.toPowerSeries) = Rfg.1.d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hh, hd⟩ ↦ ?_⟩
  · rw [← hSubstitution_pow, h]
  · rw [← d_coe_pow_unitDiagSubgroup, h]
  · apply Subtype.ext
    ext1
    · rw [d_coe_pow_unitDiagSubgroup, hd]
    · have hh' := congrArg (fun g : substitutionSubgroup Z ↦ (g : FormalCoordinate Z)) hh
      simpa only [coe_unitDiagSubgroup_pow, h_pow, coe_substitutionSubgroup_pow,
        coe_hSubstitution] using hh'

private theorem prod_subst_mul_step (α : Z⟦X⟧) (ω : substitutionSubgroup Z) (n : ℕ) :
    α * PowerSeries.subst ω.1.toPowerSeries
        (∏ j ∈ Finset.range n, α.subst ((ω ^ j).1.toPowerSeries)) =
      (∏ j ∈ Finset.range n, α.subst ((ω ^ j).1.toPowerSeries)) *
        α.subst ((ω ^ n).1.toPowerSeries) := by
  have hsub :
      PowerSeries.subst ω.1.toPowerSeries
          (∏ j ∈ Finset.range n, α.subst ((ω ^ j).1.toPowerSeries)) =
        ∏ j ∈ Finset.range n, α.subst ((ω ^ (j + 1)).1.toPowerSeries) := by
    rw [← ω.1.substAlgEquiv_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ω.1.substAlgEquiv_apply, subst_subst, ← coe_substitutionSubgroup_mul, _root_.pow_succ]
  have h0 : α.subst ((ω ^ (0 : ℕ)).1.toPowerSeries) = α := by
    rw [_root_.pow_zero, toPowerSeries_coe_one, X_subst]
  rw [hsub, mul_comm α _]
  calc
    (∏ j ∈ Finset.range n, α.subst ((ω ^ (j + 1)).1.toPowerSeries)) * α
        = (∏ j ∈ Finset.range n, α.subst ((ω ^ (j + 1)).1.toPowerSeries)) *
            α.subst ((ω ^ (0 : ℕ)).1.toPowerSeries) := by rw [h0]
    _ = ∏ j ∈ Finset.range (n + 1), α.subst ((ω ^ j).1.toPowerSeries) :=
          (Finset.prod_range_succ' (fun j ↦ α.subst ((ω ^ j).1.toPowerSeries)) n).symm
    _ = (∏ j ∈ Finset.range n, α.subst ((ω ^ j).1.toPowerSeries)) *
          α.subst ((ω ^ n).1.toPowerSeries) :=
          Finset.prod_range_succ (fun j ↦ α.subst ((ω ^ j).1.toPowerSeries)) n

/-- **Theorem 13, forward direction**: over any commutative ring `Z`, if
`Rαω ^ n = Rfg` in `unitDiagSubgroup Z`, then `(hSubstitution Rαω) ^ n = hSubstitution Rfg` and
`stabilizerStepArray Rfg (hSubstitution Rαω)` stabilizes the coefficient sequence of `Rαω.1.d`. -/
theorem unitDiagSubgroup_pow_eq_implies {Rαω Rfg : unitDiagSubgroup Z} {n : ℕ}
    (h : Rαω ^ n = Rfg) :
    (hSubstitution Rαω) ^ n = hSubstitution Rfg ∧
      IsStabilized (stabilizerStepArray Rfg (hSubstitution Rαω)).1
        (fun k ↦ coeff k Rαω.1.d) := by
  obtain ⟨hωn, hprod⟩ := (unitDiagSubgroup_pow_eq_iff Rαω Rfg n).mp h
  refine ⟨hωn, ?_⟩
  rw [isStabilized_coeff_iff_subst, d_coe_stabilizerStepArray, h_coe_stabilizerStepArray]
  set ω := hSubstitution Rαω
  set f := Rfg.1.d
  have hstep := prod_subst_mul_step Rαω.1.d ω n
  rw [hprod, hωn] at hstep
  have hfω : constantCoeff (f.subst ω.1.toPowerSeries) = ((1 : Zˣ) : Z) := by
    rw [constantCoeff_subst_toPowerSeries, constantCoeff_d_coe_unitDiagSubgroup, Units.val_one]
  calc
    f * invOfUnit (f.subst ω.1.toPowerSeries) 1 * Rαω.1.d.subst Rfg.1.h.toPowerSeries
        = invOfUnit (f.subst ω.1.toPowerSeries) 1 *
            (f * Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries) := by
            rw [← coe_hSubstitution Rfg]; ring
    _ = invOfUnit (f.subst ω.1.toPowerSeries) 1 * (Rαω.1.d * f.subst ω.1.toPowerSeries) := by
          rw [← hstep]
    _ = Rαω.1.d * (invOfUnit (f.subst ω.1.toPowerSeries) 1 * f.subst ω.1.toPowerSeries) := by ring
    _ = Rαω.1.d := by rw [invOfUnit_mul _ 1 hfω, mul_one]

end Theorem13

/-- **Erratum 4 (Theorem 13 converse counterexample)**: over ANY nontrivial commutative ring `Z`
and ANY `n ≥ 1`, setting `Rfg = 1` (`R(1, X)`) and `Rαω = R(1 + X, X)` satisfies both
`(hSubstitution Rαω) ^ n = hSubstitution Rfg` and the stabiliser condition for `Rαω.1.d`, yet
`Rαω ^ n ≠ Rfg` since `[X^n]((1 + X)^n) = 1 ≠ 0 = [X^n](1)`. -/
theorem erratum_theo_e_converse (Z : Type*) [CommRing Z] [Nontrivial Z] {n : ℕ} (hn : 1 ≤ n) :
    ∃ Rfg Rαω : unitDiagSubgroup Z,
      (hSubstitution Rαω) ^ n = hSubstitution Rfg ∧
        IsStabilized (stabilizerStepArray Rfg (hSubstitution Rαω)).1
          (fun k ↦ coeff k Rαω.1.d) ∧
        Rαω ^ n ≠ Rfg := by
  have h1X : constantCoeff (1 + X : Z⟦X⟧) = 1 := by simp
  let Rfg : unitDiagSubgroup Z := 1
  let Rαω : unitDiagSubgroup Z := ofUnitDiag (1 + X) h1X 1
  refine ⟨Rfg, Rαω, ?_, ?_, ?_⟩
  · simp [Rαω, Rfg]
  · rw [show hSubstitution Rαω = 1 from hSubstitution_ofUnitDiag _ _ _,
      show Rfg = 1 from rfl, stabilizerStepArray_one_left, coe_unitDiagSubgroup_one]
    exact isStabilized_one _
  · intro heq
    have hpow : Rαω.1.d ^ n = (1 : Z⟦X⟧) := by
      have hd' := congrArg (fun D : unitDiagSubgroup Z ↦ D.1.d) heq
      rw [coe_unitDiagSubgroup_pow, d_pow] at hd'
      have hconst : (∏ j ∈ Finset.range n, Rαω.1.d.subst ((Rαω.1.h ^ j).toPowerSeries)) =
          Rαω.1.d ^ n := by
        calc
          ∏ j ∈ Finset.range n, Rαω.1.d.subst ((Rαω.1.h ^ j).toPowerSeries)
              = ∏ _j ∈ Finset.range n, Rαω.1.d :=
                  Finset.prod_congr rfl fun j _ ↦ by simp [Rαω]
          _ = Rαω.1.d ^ n := by rw [Finset.prod_const, Finset.card_range]
      rwa [hconst] at hd'
    have hpoly : ((1 + X : Z⟦X⟧) ^ n) =
        (((1 + Polynomial.X : Polynomial Z) ^ n : Polynomial Z) : Z⟦X⟧) := by
      rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
    have hlhs : coeff n ((1 + X : Z⟦X⟧) ^ n) = 1 := by
      rw [hpoly, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_self,
        Nat.cast_one]
    have hrhs : coeff n (1 : Z⟦X⟧) = 0 := by
      rw [coeff_one, ite_eq_right_iff.mpr fun _ ↦ by omega]
    have hd_eq : Rαω.1.d = 1 + X := d_coe_ofUnitDiag _ _ _
    have hcoeff := congrArg (coeff n) hpow
    rw [hd_eq, hlhs, hrhs] at hcoeff
    exact one_ne_zero hcoeff

/-- Over an integral domain `Z` of characteristic zero, any power series fixed under substitution
by a non-identity element `ω ≠ 1` of `substitutionSubgroup Z` is constant. -/
theorem eq_C_of_subst_eq_self {Z : Type*} [CommRing Z] [IsDomain Z] [CharZero Z]
    {ω : substitutionSubgroup Z} (hω : ω ≠ 1) {u : Z⟦X⟧}
    (hu : u.subst ω.1.toPowerSeries = u) :
    u = C (constantCoeff u) := by
  let v : Z⟦X⟧ := u - C (constantCoeff u)
  have hv_const : constantCoeff v = 0 := by simp [v]
  have hv_subst : v.subst ω.1.toPowerSeries = v := by
    rw [← ω.1.substAlgEquiv_apply, map_sub, C_eq_algebraMap, AlgEquiv.commutes,
      ← C_eq_algebraMap, ω.1.substAlgEquiv_apply, hu]
  suffices hv0 : v = 0 from sub_eq_zero.mp hv0
  by_contra hv_ne
  let m : ℕ := v.order.toNat
  have hm_ne : m ≠ 0 := toNat_order_ne_zero hv_const hv_ne
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have hm_coeff : coeff m v ≠ 0 := coeff_order hv_ne
  have hm_lt : ∀ i < m, coeff i v = 0 := fun i hi ↦
    coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le (coe_toNat_order hv_ne).le)
  let ωs : Z⟦X⟧ := ω.1.toPowerSeries
  let r : Z⟦X⟧ := ωs - X
  have hr_ne : r ≠ 0 := fun hr0 ↦ hω (ext_toPowerSeries (sub_eq_zero.mp hr0))
  have hr_ord2 : (2 : ℕ∞) ≤ r.order := nat_le_order _ 2 fun i hi ↦ by
    rcases i with _ | _ | i
    · simp [r, ωs]
    · simp [r, ωs, coeff_X]
    · omega
  let k : ℕ := r.order.toNat
  have hk_ord : (k : ℕ∞) = r.order := coe_toNat_order hr_ne
  have hk2 : 2 ≤ k := Nat.cast_le.mp (hk_ord ▸ hr_ord2)
  have hk_coeff : coeff k r ≠ 0 := coeff_order hr_ne
  have hr_dvd : X ^ k ∣ r := X_pow_dvd_iff.mpr fun i hi ↦
    coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le hk_ord.le)
  have hω_m : coeff (m + k - 1) (ωs ^ m) = (m : Z) * coeff k r := by
    have hsplit : ωs = r + X := by simp [r]
    rw [hsplit, add_pow, map_sum]
    have hterm : ∀ t ∈ Finset.range (m + 1),
        coeff (m + k - 1) (r ^ t * X ^ (m - t) * (m.choose t : Z⟦X⟧)) =
          if t = 1 then (m : Z) * coeff k r else 0 := by
      intro t ht
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rcases t with _ | _ | t
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, coeff_X_pow]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · simp only [zero_add, pow_one, Nat.choose_one_right, ↓reduceIte]
        rw [← map_natCast C m, mul_comm (r * X ^ (m - 1)), coeff_C_mul,
          mul_comm r (X ^ (m - 1)), coeff_X_pow_mul', ite_eq_left (by omega : m - 1 ≤ m + k - 1),
          show m + k - 1 - (m - 1) = k by omega]
      · rw [ite_eq_right (by omega : t + 2 ≠ 1)]
        have hdvd_pow : X ^ (k * (t + 2) + (m - (t + 2))) ∣
            r ^ (t + 2) * X ^ (m - (t + 2)) * (m.choose (t + 2) : Z⟦X⟧) := by
          rw [pow_add, pow_mul]
          exact dvd_mul_of_dvd_left (mul_dvd_mul (pow_dvd_pow_of_dvd hr_dvd _) dvd_rfl) _
        have hk_mul : k + (t + 2) ≤ k * (t + 2) := by
          have h1 : 2 * (t + 1) ≤ k * (t + 1) := Nat.mul_le_mul_right (t + 1) hk2
          have h2 : k * (t + 2) = k + k * (t + 1) := by ring
          omega
        exact X_pow_dvd_iff.mp hdvd_pow (m + k - 1) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (by omega : 1 < m + 1))]
  have hω_gt : ∀ j : ℕ, m + 1 ≤ j →
      coeff (m + k - 1) (ωs ^ j) = if j = m + k - 1 then 1 else 0 := by
    intro j hj
    have hdvd_sub : X ^ (k + (j - 1)) ∣ ωs ^ j - X ^ j := by
      have hsum : X ^ (j - 1) ∣ ∑ s ∈ Finset.range j, ωs ^ s * X ^ (j - 1 - s) := by
        refine Finset.dvd_sum fun s hs ↦ ?_
        have hsj : s < j := Finset.mem_range.mp hs
        have hXω : X ∣ ωs := X_dvd_iff.mpr ω.1.constantCoeff_toPowerSeries
        calc
          X ^ (j - 1) = X ^ s * X ^ (j - 1 - s) := by rw [← pow_add, show s + (j - 1 - s) =
            j - 1 by omega]
          _ ∣ ωs ^ s * X ^ (j - 1 - s) := mul_dvd_mul (pow_dvd_pow_of_dvd hXω s) dvd_rfl
      rw [← geom_sum₂_mul ωs X j, pow_add, mul_comm (X ^ k) (X ^ (j - 1))]
      exact mul_dvd_mul hsum hr_dvd
    have hdiff0 : coeff (m + k - 1) (ωs ^ j - X ^ j) = 0 :=
      X_pow_dvd_iff.mp hdvd_sub (m + k - 1) (by omega)
    rw [map_sub, sub_eq_zero] at hdiff0
    rw [hdiff0, coeff_X_pow]
    exact ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsubst_coeff : coeff (m + k - 1) (v.subst ωs) =
      coeff m v * ((m : Z) * coeff k r) + coeff (m + k - 1) v := by
    rw [coeff_subst_eq_sum_range v ω.1.constantCoeff_toPowerSeries (m + k - 1),
      show m + k - 1 + 1 = m + k by omega]
    have hsplit_sum : ∀ j ∈ Finset.range (m + k),
        coeff j v • coeff (m + k - 1) (ωs ^ j) =
          (if j = m then coeff m v * ((m : Z) * coeff k r) else 0) +
            (if j = m + k - 1 then coeff (m + k - 1) v else 0) := by
      intro j _
      rw [smul_eq_mul]
      rcases lt_trichotomy j m with hjm | rfl | hmj
      · rw [hm_lt j hjm, zero_mul, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, hω_m]
      · rw [ite_eq_right (by omega), zero_add, hω_gt j hmj]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hzero : coeff m v * ((m : Z) * coeff k r) = 0 := by
    have heq := congrArg (coeff (m + k - 1)) hv_subst
    rw [hsubst_coeff] at heq
    exact add_right_cancel (heq.trans (zero_add _).symm)
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hm_coeff h1
  · rcases mul_eq_zero.mp h2 with h2a | h2b
    · exact hm_ne (Nat.cast_eq_zero.mp h2a)
    · exact hk_coeff h2b

/-- **Repaired Theorem 13**: over an integral domain `Z` of characteristic zero,
whenever `hSubstitution Rfg ≠ 1`, `Rαω ^ n = Rfg` holds in `unitDiagSubgroup Z` if and only if
`(hSubstitution Rαω) ^ n = hSubstitution Rfg` and
`stabilizerStepArray Rfg (hSubstitution Rαω)` stabilizes the coefficient sequence of `Rαω.1.d`. -/
theorem unitDiagSubgroup_pow_eq_iff_of_isDomain_charZero_ne_one {Z : Type*} [CommRing Z]
    [IsDomain Z] [CharZero Z] {Rαω Rfg : unitDiagSubgroup Z} (hg : hSubstitution Rfg ≠ 1)
    (n : ℕ) :
    Rαω ^ n = Rfg ↔
      (hSubstitution Rαω) ^ n = hSubstitution Rfg ∧
        IsStabilized (stabilizerStepArray Rfg (hSubstitution Rαω)).1
          (fun k ↦ coeff k Rαω.1.d) := by
  refine ⟨fun h ↦ unitDiagSubgroup_pow_eq_implies h, fun ⟨hωn, hstab⟩ ↦ ?_⟩
  rw [unitDiagSubgroup_pow_eq_iff]
  refine ⟨hωn, ?_⟩
  set ω := hSubstitution Rαω
  set f := Rfg.1.d
  set F : Z⟦X⟧ := ∏ j ∈ Finset.range n, Rαω.1.d.subst ((ω ^ j).1.toPowerSeries)
  have hω_ne : ω ≠ 1 := fun hω1 ↦ hg (by rw [hω1, one_pow] at hωn; exact hωn.symm)
  rw [isStabilized_coeff_iff_subst, d_coe_stabilizerStepArray, h_coe_stabilizerStepArray] at hstab
  have hfω : constantCoeff (f.subst ω.1.toPowerSeries) = ((1 : Zˣ) : Z) := by
    rw [constantCoeff_subst_toPowerSeries, constantCoeff_d_coe_unitDiagSubgroup, Units.val_one]
  have hf1 : constantCoeff f = ((1 : Zˣ) : Z) := by
    rw [constantCoeff_d_coe_unitDiagSubgroup, Units.val_one]
  have hstab_eq : f * Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries =
      Rαω.1.d * f.subst ω.1.toPowerSeries := by
    have hmul := congrArg (· * f.subst ω.1.toPowerSeries) hstab
    rw [← coe_hSubstitution Rfg] at hmul
    calc
      f * Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries
          = f * (invOfUnit (f.subst ω.1.toPowerSeries) 1 * f.subst ω.1.toPowerSeries) *
              Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries := by
              rw [invOfUnit_mul _ 1 hfω, mul_one]
      _ = (f * invOfUnit (f.subst ω.1.toPowerSeries) 1 *
              Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries) *
            f.subst ω.1.toPowerSeries := by ring
      _ = Rαω.1.d * f.subst ω.1.toPowerSeries := hmul
  have hF_step := prod_subst_mul_step Rαω.1.d ω n
  rw [hωn] at hF_step
  have hF_comm : Rαω.1.d * (f * F.subst ω.1.toPowerSeries) =
      Rαω.1.d * (F * f.subst ω.1.toPowerSeries) := by
    calc
      Rαω.1.d * (f * F.subst ω.1.toPowerSeries)
          = f * (Rαω.1.d * F.subst ω.1.toPowerSeries) := by ring
      _ = f * (F * Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries) := by rw [hF_step]
      _ = F * (f * Rαω.1.d.subst (hSubstitution Rfg).1.toPowerSeries) := by ring
      _ = F * (Rαω.1.d * f.subst ω.1.toPowerSeries) := by rw [hstab_eq]
      _ = Rαω.1.d * (F * f.subst ω.1.toPowerSeries) := by ring
  have hα_unit : IsUnit Rαω.1.d := isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_d_coe_unitDiagSubgroup]; exact isUnit_one)
  have hFf : f * F.subst ω.1.toPowerSeries = F * f.subst ω.1.toPowerSeries :=
    hα_unit.mul_left_cancel hF_comm
  let u : Z⟦X⟧ := F * invOfUnit f 1
  have hu_subst : u.subst ω.1.toPowerSeries = u := by
    have hinv_subst :
        (invOfUnit f 1).subst ω.1.toPowerSeries * f.subst ω.1.toPowerSeries = 1 := by
      rw [← subst_mul ω.1.hasSubst, invOfUnit_mul f 1 hf1, subst_one]
    have hfω_unit : IsUnit (f.subst ω.1.toPowerSeries) := isUnit_iff_constantCoeff.mpr (by
      rw [hfω, Units.val_one]; exact isUnit_one)
    refine hfω_unit.mul_right_cancel ?_
    calc
      u.subst ω.1.toPowerSeries * f.subst ω.1.toPowerSeries
          = F.subst ω.1.toPowerSeries *
              ((invOfUnit f 1).subst ω.1.toPowerSeries * f.subst ω.1.toPowerSeries) := by
                rw [subst_mul ω.1.hasSubst]; ring
      _ = F.subst ω.1.toPowerSeries := by rw [hinv_subst, mul_one]
      _ = (invOfUnit f 1 * f) * F.subst ω.1.toPowerSeries := by
            rw [invOfUnit_mul f 1 hf1, one_mul]
      _ = invOfUnit f 1 * (f * F.subst ω.1.toPowerSeries) := by ring
      _ = invOfUnit f 1 * (F * f.subst ω.1.toPowerSeries) := by rw [hFf]
      _ = u * f.subst ω.1.toPowerSeries := by ring
  have hu_const : constantCoeff u = 1 := by
    have hF_const : constantCoeff F = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun j _ ↦ by
        rw [constantCoeff_subst_toPowerSeries, constantCoeff_d_coe_unitDiagSubgroup]
    rw [map_mul, hF_const, one_mul, constantCoeff_invOfUnit, inv_one, Units.val_one]
  have hu_one : u = 1 := by
    have heq := eq_C_of_subst_eq_self hω_ne hu_subst
    rwa [hu_const, map_one] at heq
  calc
    F = F * (invOfUnit f 1 * f) := by rw [invOfUnit_mul f 1 hf1, mul_one]
    _ = u * f := by ring
    _ = f := by rw [hu_one, one_mul]

/-- Section 4 opening remark: if `unitDiagSubgroup Z` is a URE-group (`HasUniqueRoots`), then
so is `substitutionSubgroup Z`, via the embedding `unitLagrangeMulEquiv Z`. -/
theorem hasUniqueRoots_substitutionSubgroup_of_unitDiagSubgroup (Z : Type*) [CommRing Z]
    [HasUniqueRoots (unitDiagSubgroup Z)] :
    HasUniqueRoots (substitutionSubgroup Z) := by
  let emb : substitutionSubgroup Z →* unitDiagSubgroup Z :=
    (Subgroup.inclusion unitLagrangeSubgroup_le_unitDiagSubgroup).comp
      (unitLagrangeMulEquiv Z).toMonoidHom
  have hemb : Function.Injective emb :=
    (Subgroup.inclusion_injective unitLagrangeSubgroup_le_unitDiagSubgroup).comp
      (unitLagrangeMulEquiv Z).injective
  exact Function.Injective.hasUniqueRoots emb hemb

/-- If `unitDiagSubgroup Z` is algebraically complete, then so is `substitutionSubgroup Z`, by
projecting `n`-th roots along `hSubstitution`. -/
theorem isAlgebraicallyComplete_substitutionSubgroup_of_unitDiagSubgroup (Z : Type*) [CommRing Z]
    (hZ : IsAlgebraicallyComplete (unitDiagSubgroup Z)) :
    IsAlgebraicallyComplete (substitutionSubgroup Z) := by
  rw [isAlgebraicallyComplete_iff] at hZ ⊢
  intro g n hn
  obtain ⟨Rαω, hpow⟩ := hZ ⟨lagrangeStrict g, lagrangeStrict_mem_unitDiagSubgroup g⟩ hn
  refine ⟨hSubstitution Rαω, ?_⟩
  rw [← hSubstitution_pow, hpow]
  exact Subtype.ext (by rw [coe_hSubstitution]; exact h_lagrangeStrict g)

/-! ### Root Existence and Uniqueness in $\mathcal{R}'(Z)$, Theorems 14 & 15 -/

section RootExtraction

variable {Z : Type*} [CommRing Z]

private theorem X_pow_succ_dvd_subst_sub_subst {φ α β : Z⟦X⟧} {k : ℕ}
    (hφ0 : constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1) (hdvd : X ^ k ∣ β - α) :
    X ^ (k + 1) ∣ β.subst φ - (α.subst φ + C (coeff k (β - α)) * X ^ k) := by
  have hφs : HasSubst φ := .of_constantCoeff_zero' hφ0
  set c : Z := coeff k (β - α)
  have hid :
      β.subst φ - (α.subst φ + C c * X ^ k) =
        (β - α - C c * X ^ k).subst φ + C c * (φ ^ k - X ^ k) := by
    have hC : (C c).subst φ = C c := by rw [subst_C]; rfl
    rw [subst_sub hφs, subst_sub hφs, subst_mul hφs, hC, subst_pow hφs, subst_X hφs]
    ring
  rw [hid]
  refine dvd_add (X_pow_dvd_subst hφ0 ?_) (dvd_mul_of_dvd_right ?_ (C c))
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, coeff_C_mul_X_pow]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · rw [ite_eq_right (by omega), sub_zero]
      exact (X_pow_dvd_iff.mp hdvd) i hik
    · rw [ite_eq_left rfl, sub_self]
  · rcases k with _ | m
    · simp
    · have hXφ : X ^ 2 ∣ φ - X := X_pow_dvd_iff.mpr fun i hi ↦ by
        rcases i with _ | _ | i
        · simp [hφ0]
        · simp [hφ1, coeff_X]
        · omega
      have hsum : X ^ m ∣ ∑ s ∈ Finset.range (m + 1), φ ^ s * X ^ (m - s) := by
        refine Finset.dvd_sum fun s hs ↦ ?_
        have hsm : s < m + 1 := Finset.mem_range.mp hs
        have hX : X ∣ φ := X_dvd_iff.mpr hφ0
        calc
          X ^ m = X ^ s * X ^ (m - s) := by rw [← pow_add, show s + (m - s) = m by omega]
          _ ∣ φ ^ s * X ^ (m - s) := mul_dvd_mul (pow_dvd_pow_of_dvd hX s) dvd_rfl
      rw [← geom_sum₂_mul φ X (m + 1), show m + 1 + 1 = m + 2 by omega, pow_add]
      exact mul_dvd_mul hsum hXφ

private theorem X_pow_succ_dvd_prod_sub {ι : Type*} (s : Finset ι) {k : ℕ} (hk : 1 ≤ k)
    {P Q : ι → Z⟦X⟧} {c : Z} (hP : ∀ j ∈ s, constantCoeff (P j) = 1)
    (hQ : ∀ j ∈ s, X ^ (k + 1) ∣ Q j - (P j + C c * X ^ k)) :
    X ^ (k + 1) ∣
      (∏ j ∈ s, Q j) - (∏ j ∈ s, P j + C ((s.card : Z) * c) * X ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      have hPs : ∀ i ∈ s, constantCoeff (P i) = 1 := fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
      have hQs : ∀ i ∈ s, X ^ (k + 1) ∣ Q i - (P i + C c * X ^ k) :=
        fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi)
      have hPj : constantCoeff (P j) = 1 := hP j (Finset.mem_insert_self j s)
      obtain ⟨R₂, hR₂⟩ := hQ j (Finset.mem_insert_self j s)
      obtain ⟨R₁, hR₁⟩ := ih hPs hQs
      set A : Z⟦X⟧ := ∏ i ∈ s, P i
      set d : Z := (s.card : Z) * c
      have hA : constantCoeff A = 1 := by
        dsimp only [A]; rw [map_prod]; exact Finset.prod_eq_one hPs
      have hQj_eq : Q j = P j + C c * X ^ k + X ^ (k + 1) * R₂ := by linear_combination hR₂
      have hB_eq : (∏ i ∈ s, Q i) = A + C d * X ^ k + X ^ (k + 1) * R₁ := by
        linear_combination hR₁
      have hXP : X ∣ P j - 1 := X_dvd_iff.mpr (by simp [hPj])
      have hXA : X ∣ A - 1 := X_dvd_iff.mpr (by simp [hA])
      have hcard : ((insert j s).card : Z) * c = d + c := by
        rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [Finset.prod_insert hj, Finset.prod_insert hj, hcard, map_add, add_mul]
      have hid :
          Q j * (∏ i ∈ s, Q i) - (P j * A + (C d * X ^ k + C c * X ^ k)) =
            (P j - 1) * X ^ k * C d + (A - 1) * X ^ k * C c + C (c * d) * X ^ (k + k) +
              X ^ (k + 1) * (R₂ * (A + C d * X ^ k + X ^ (k + 1) * R₁) +
                (P j + C c * X ^ k) * R₁) := by
        nth_rw 1 [hQj_eq, hB_eq]
        simp only [map_mul, pow_add]
        ring
      rw [← show A = ∏ i ∈ s, P i from rfl, hid]
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) (dvd_mul_right _ _)
      · rw [pow_succ']
        exact dvd_mul_of_dvd_left (mul_dvd_mul hXP dvd_rfl) _
      · rw [pow_succ']
        exact dvd_mul_of_dvd_left (mul_dvd_mul hXA dvd_rfl) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega : k + 1 ≤ k + k)) _

private theorem X_pow_succ_dvd_prod_subst_sub {n k : ℕ} (hk : 1 ≤ k)
    {φ : ℕ → Z⟦X⟧} (hφ : ∀ j ∈ Finset.range n, constantCoeff (φ j) = 0 ∧ coeff 1 (φ j) = 1)
    {α β : Z⟦X⟧} (hα : constantCoeff α = 1) (hdvd : X ^ k ∣ β - α) :
    X ^ (k + 1) ∣
      (∏ j ∈ Finset.range n, β.subst (φ j)) -
        (∏ j ∈ Finset.range n, α.subst (φ j) + C ((n : Z) * coeff k (β - α)) * X ^ k) := by
  have hP : ∀ j ∈ Finset.range n, constantCoeff (α.subst (φ j)) = 1 := fun j hj ↦
    (constantCoeff_subst_of_constantCoeff_zero (hφ j hj).1 α).trans (by
      rw [Algebra.algebraMap_self_apply, hα])
  have hQ : ∀ j ∈ Finset.range n,
      X ^ (k + 1) ∣ β.subst (φ j) - (α.subst (φ j) + C (coeff k (β - α)) * X ^ k) :=
    fun j hj ↦ X_pow_succ_dvd_subst_sub_subst (hφ j hj).1 (hφ j hj).2 hdvd
  simpa only [Finset.card_range] using X_pow_succ_dvd_prod_sub (Finset.range n) hk hP hQ

private theorem coeff_prod_subst_eq_of_lt {n k i : ℕ} (hk : 1 ≤ k) (hik : i < k)
    {φ : ℕ → Z⟦X⟧} (hφ : ∀ j ∈ Finset.range n, constantCoeff (φ j) = 0 ∧ coeff 1 (φ j) = 1)
    {α β : Z⟦X⟧} (hα : constantCoeff α = 1) (hagree : ∀ r < k, coeff r β = coeff r α) :
    coeff i (∏ j ∈ Finset.range n, β.subst (φ j)) =
      coeff i (∏ j ∈ Finset.range n, α.subst (φ j)) := by
  have hdvd : X ^ k ∣ β - α := X_pow_dvd_iff.mpr fun r hr ↦ by rw [map_sub, hagree r hr, sub_self]
  have hdiff := X_pow_dvd_iff.mp (X_pow_succ_dvd_prod_subst_sub hk hφ hα hdvd) i (by omega)
  rw [map_sub, map_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, sub_eq_zero] at hdiff
  exact hdiff

private theorem coeff_prod_subst_eq_self {n k : ℕ} (hk : 1 ≤ k)
    {φ : ℕ → Z⟦X⟧} (hφ : ∀ j ∈ Finset.range n, constantCoeff (φ j) = 0 ∧ coeff 1 (φ j) = 1)
    {α β : Z⟦X⟧} (hα : constantCoeff α = 1) (hagree : ∀ r < k, coeff r β = coeff r α) :
    coeff k (∏ j ∈ Finset.range n, β.subst (φ j)) =
      coeff k (∏ j ∈ Finset.range n, α.subst (φ j)) + (n : Z) * (coeff k β - coeff k α) := by
  have hdvd : X ^ k ∣ β - α := X_pow_dvd_iff.mpr fun r hr ↦ by rw [map_sub, hagree r hr, sub_self]
  have hdiff :=
    X_pow_dvd_iff.mp (X_pow_succ_dvd_prod_subst_sub hk hφ hα hdvd) k (Nat.lt_succ_self k)
  rw [map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl, map_sub, sub_eq_zero] at hdiff
  exact hdiff

/-- Whenever `n ≠ 0` and scalar multiplication by `n` on `Z` is injective (`IsSMulRegular Z n`),
the `n`-th power map on `unitDiagSubgroup Z` is injective. -/
theorem pow_injective_unitDiagSubgroup_of_isSMulRegular {n : ℕ} (hn : n ≠ 0)
    (hreg : IsSMulRegular Z n) :
    Function.Injective (fun D : unitDiagSubgroup Z ↦ D ^ n) := by
  intro D₁ D₂ hpow
  dsimp only at hpow
  have hω : hSubstitution D₁ = hSubstitution D₂ := by
    refine pow_injective_of_isSMulRegular hn hreg ?_
    dsimp only
    rw [← hSubstitution_pow, ← hSubstitution_pow, hpow]
  set ω : substitutionSubgroup Z := hSubstitution D₁
  let φ : ℕ → Z⟦X⟧ := fun j ↦ (ω ^ j).1.toPowerSeries
  have hφ : ∀ j ∈ Finset.range n, constantCoeff (φ j) = 0 ∧ coeff 1 (φ j) = 1 := fun j _ ↦
    ⟨constantCoeff_coe_substitutionSubgroup _, coeff_one_coe_substitutionSubgroup _⟩
  have hprod_eq :
      ∏ j ∈ Finset.range n, D₁.1.d.subst (φ j) = ∏ j ∈ Finset.range n, D₂.1.d.subst (φ j) := by
    have hd1 := ((unitDiagSubgroup_pow_eq_iff D₁ (D₁ ^ n) n).mp rfl).2
    have hd2 := ((unitDiagSubgroup_pow_eq_iff D₂ (D₁ ^ n) n).mp hpow.symm).2
    rw [← hω] at hd2
    exact hd1.trans hd2.symm
  have hcoeff_eq : ∀ k : ℕ, coeff k D₁.1.d = coeff k D₂.1.d := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        rcases k with _ | m
        · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
            constantCoeff_d_coe_unitDiagSubgroup, constantCoeff_d_coe_unitDiagSubgroup]
        · have heq := coeff_prod_subst_eq_self (Nat.succ_pos m) hφ
            (constantCoeff_d_coe_unitDiagSubgroup D₂) ih
          rw [hprod_eq, left_eq_add, mul_sub] at heq
          exact hreg (by dsimp only; rw [nsmul_eq_mul, nsmul_eq_mul]; exact sub_eq_zero.mp heq)
  apply Subtype.ext
  ext1
  · exact PowerSeries.ext hcoeff_eq
  · have hh := congrArg (fun g : substitutionSubgroup Z ↦ (g : FormalCoordinate Z)) hω
    simpa only [ω, coe_hSubstitution] using hh

end RootExtraction

/-- Over any commutative ring `Z` with `HasUniqueDiv Z`, `unitDiagSubgroup Z` is a URE-group
(`HasUniqueRoots`). -/
theorem hasUniqueRoots_unitDiagSubgroup (Z : Type*) [CommRing Z] [HasUniqueDiv Z] :
    HasUniqueRoots (unitDiagSubgroup Z) where
  pow_left_injective _ hn :=
    pow_injective_unitDiagSubgroup_of_isSMulRegular hn (IsSMulRegular.nat_of_hasUniqueDiv hn)

/-- Scoped `HasUniqueRoots` instance on `unitDiagSubgroup Z` under `[HasUniqueDiv Z]`. -/
scoped instance instHasUniqueRootsUnitDiagSubgroup (Z : Type*) [CommRing Z] [HasUniqueDiv Z] :
    HasUniqueRoots (unitDiagSubgroup Z) :=
  hasUniqueRoots_unitDiagSubgroup Z

section UnitOrderExtraction

variable {Z : Type*} [CommRing Z]

private noncomputable def alphaApprox (u : Zˣ) (n : ℕ) (φ : ℕ → Z⟦X⟧) (f : Z⟦X⟧) : ℕ → Z⟦X⟧
  | 0 => 1
  | k + 1 =>
      let ψ := alphaApprox u n φ f k
      let c := (↑u⁻¹ : Z) *
        (coeff (k + 1) f - coeff (k + 1) (∏ j ∈ Finset.range n, ψ.subst (φ j)))
      ψ + C c * X ^ (k + 1)

private theorem alphaApprox_spec (u : Zˣ) (n : ℕ) (hu : (u : Z) = (n : Z))
    {φ : ℕ → Z⟦X⟧} (hφ : ∀ j ∈ Finset.range n, constantCoeff (φ j) = 0 ∧ coeff 1 (φ j) = 1)
    {f : Z⟦X⟧} (hf : constantCoeff f = 1) (k : ℕ) :
    constantCoeff (alphaApprox u n φ f k) = 1 ∧
      ∀ i ≤ k, coeff i (∏ j ∈ Finset.range n, (alphaApprox u n φ f k).subst (φ j)) =
        coeff i f := by
  induction k with
  | zero =>
      refine ⟨by simp [alphaApprox], fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      have hprod1 : (∏ j ∈ Finset.range n, (1 : Z⟦X⟧).subst (φ j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ subst_one _
      simp only [alphaApprox, hprod1, coeff_zero_eq_constantCoeff_apply, constantCoeff_one, hf]
  | succ k ih =>
      obtain ⟨ih_const, ih_agree⟩ := ih
      set ψ := alphaApprox u n φ f k
      set c := (↑u⁻¹ : Z) *
        (coeff (k + 1) f - coeff (k + 1) (∏ j ∈ Finset.range n, ψ.subst (φ j)))
      set β := ψ + C c * X ^ (k + 1)
      have hconst : constantCoeff β = 1 := by
        simp only [β, map_add, map_mul, map_pow, constantCoeff_C, constantCoeff_X,
          zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero, ih_const]
      have hagree : ∀ r < k + 1, coeff r β = coeff r ψ := fun r hr ↦ by
        simp only [β, map_add, coeff_C_mul_X_pow]
        rw [ite_eq_right (by omega), add_zero]
      have hstep_diff : coeff (k + 1) β - coeff (k + 1) ψ = c := by
        simp only [β, map_add, coeff_C_mul_X_pow, ↓reduceIte]
        ring
      change constantCoeff β = 1 ∧ ∀ i ≤ k + 1,
        coeff i (∏ j ∈ Finset.range n, β.subst (φ j)) = coeff i f
      refine ⟨hconst, fun i hi ↦ ?_⟩
      rcases lt_or_eq_of_le hi with hik | rfl
      · rw [coeff_prod_subst_eq_of_lt (Nat.succ_pos k) hik hφ ih_const hagree]
        exact ih_agree i (Nat.lt_succ_iff.mp hik)
      · rw [coeff_prod_subst_eq_self (Nat.succ_pos k) hφ ih_const hagree, hstep_diff]
        dsimp only [c]
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]

private theorem coeff_alphaApprox_eq_of_le (u : Zˣ) (n : ℕ) (φ : ℕ → Z⟦X⟧) (f : Z⟦X⟧)
    {i m : ℕ} (him : i ≤ m) :
    coeff i (alphaApprox u n φ f m) = coeff i (alphaApprox u n φ f i) := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [← ih]
      simp only [alphaApprox, map_add, coeff_C_mul_X_pow]
      rw [ite_eq_right (by omega), add_zero]

/-- Whenever `n ≠ 0` and `(n : Z)` is a unit in `Z`, every element `Rfg : unitDiagSubgroup Z`
admits a unique `n`-th root `Rαω` in `unitDiagSubgroup Z` satisfying `Rαω ^ n = Rfg`, constructed
coefficient-by-coefficient via `alphaApprox`. -/
theorem existsUnique_pow_eq_unitDiagSubgroup_of_isUnit_natCast {n : ℕ} (hn : n ≠ 0)
    (hu : IsUnit (n : Z)) (Rfg : unitDiagSubgroup Z) :
    ∃! Rαω : unitDiagSubgroup Z, Rαω ^ n = Rfg := by
  obtain ⟨ω, hω, _⟩ := existsUnique_pow_eq_of_isUnit_natCast hn hu (hSubstitution Rfg)
  let u : Zˣ := hu.unit
  have hu_val : (u : Z) = (n : Z) := hu.unit_spec
  let φ : ℕ → Z⟦X⟧ := fun j ↦ (ω ^ j).1.toPowerSeries
  have hφ : ∀ j ∈ Finset.range n, constantCoeff (φ j) = 0 ∧ coeff 1 (φ j) = 1 := fun j _ ↦
    ⟨constantCoeff_coe_substitutionSubgroup _, coeff_one_coe_substitutionSubgroup _⟩
  let α : Z⟦X⟧ := PowerSeries.mk fun k ↦ coeff k (alphaApprox u n φ Rfg.1.d k)
  have hα_const : constantCoeff α = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [alphaApprox]
  let Rαω : unitDiagSubgroup Z := ofUnitDiag α hα_const ω
  have hprod : ∏ j ∈ Finset.range n, α.subst (φ j) = Rfg.1.d := by
    ext k
    have hlt : ∀ r < k + 1, coeff r α = coeff r (alphaApprox u n φ Rfg.1.d k) := by
      intro r hr
      rw [coeff_mk]
      exact (coeff_alphaApprox_eq_of_le u n φ Rfg.1.d (Nat.lt_succ_iff.mp hr)).symm
    have hspec := alphaApprox_spec u n hu_val hφ (constantCoeff_d_coe_unitDiagSubgroup Rfg) k
    rw [coeff_prod_subst_eq_of_lt (Nat.succ_pos k) (Nat.lt_succ_self k) hφ hspec.1 hlt]
    exact hspec.2 k le_rfl
  have hpow : Rαω ^ n = Rfg :=
    (unitDiagSubgroup_pow_eq_iff Rαω Rfg n).mpr
      ⟨by simpa [Rαω] using hω, by simpa [Rαω, φ] using hprod⟩
  exact ⟨Rαω, hpow, fun R' hR' ↦
    pow_injective_unitDiagSubgroup_of_isSMulRegular hn (isSMulRegular_of_isUnit_natCast hu)
      (hR'.trans hpow.symm)⟩

/-- If `(n : Z)` is a unit in `Z` for every nonzero `n : ℕ`, then `unitDiagSubgroup Z` is
algebraically complete. -/
theorem isAlgebraicallyComplete_unitDiagSubgroup_of_forall_isUnit_natCast
    (hZ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Z)) :
    IsAlgebraicallyComplete (unitDiagSubgroup Z) :=
  (isAlgebraicallyComplete_iff _).mpr fun Rfg _ hn ↦
    (existsUnique_pow_eq_unitDiagSubgroup_of_isUnit_natCast hn (hZ _ hn) Rfg).exists

/-- If `(n : Z)` is a unit in `Z` for every nonzero `n : ℕ`, then `unitDiagSubgroup Z` has unique
root extraction (`HasUniqueRoots`). -/
theorem hasUniqueRoots_unitDiagSubgroup_of_forall_isUnit_natCast
    (hZ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Z)) :
    HasUniqueRoots (unitDiagSubgroup Z) where
  pow_left_injective _ hn :=
    pow_injective_unitDiagSubgroup_of_isSMulRegular hn (isSMulRegular_of_isUnit_natCast (hZ _ hn))

/-! #### Theorem 14: Characteristic-Zero Fields -/

/-- **Theorem 14 (unique roots form)**: over any field `K` of characteristic zero and any `n ≠ 0`,
every element `Rfg` of `unitDiagSubgroup K` admits a unique `n`-th root `Rαω` in
`unitDiagSubgroup K`. -/
theorem existsUnique_pow_eq_unitDiagSubgroup_of_charZero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : n ≠ 0) (Rfg : unitDiagSubgroup K) :
    ∃! Rαω : unitDiagSubgroup K, Rαω ^ n = Rfg :=
  existsUnique_pow_eq_unitDiagSubgroup_of_isUnit_natCast hn
    (IsUnit.mk0 (n : K) (Nat.cast_ne_zero.mpr hn)) Rfg

/-- **Theorem 14 (algebraic completeness)**: over any field `K` of characteristic zero,
`unitDiagSubgroup K` is algebraically complete. -/
theorem isAlgebraicallyComplete_unitDiagSubgroup_of_charZero (K : Type*) [Field K] [CharZero K] :
    IsAlgebraicallyComplete (unitDiagSubgroup K) :=
  isAlgebraicallyComplete_unitDiagSubgroup_of_forall_isUnit_natCast fun _ hn ↦
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hn)

/-- **Theorem 14 (URE-group)**: over any field `K` of characteristic zero, `unitDiagSubgroup K` is
a URE-group (`HasUniqueRoots`). -/
theorem hasUniqueRoots_unitDiagSubgroup_of_charZero (K : Type*) [Field K] [CharZero K] :
    HasUniqueRoots (unitDiagSubgroup K) :=
  hasUniqueRoots_unitDiagSubgroup_of_forall_isUnit_natCast fun _ hn ↦
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hn)

/-! #### Theorem 15: The Integer Unit-Diagonal Riordan Group $\mathcal{R}'(\mathbb{Z})$ -/

/-- **Theorem 15**: `unitDiagSubgroup ℤ` is a URE-group (`HasUniqueRoots`), proved via the
injective group homomorphism `mapUnitDiagSubgroup (Int.castRingHom ℚ)` into
`unitDiagSubgroup ℚ`. -/
theorem hasUniqueRoots_unitDiagSubgroup_int : HasUniqueRoots (unitDiagSubgroup ℤ) := by
  have : HasUniqueRoots (unitDiagSubgroup ℚ) := hasUniqueRoots_unitDiagSubgroup_of_charZero ℚ
  exact Function.Injective.hasUniqueRoots (mapUnitDiagSubgroup (Int.castRingHom ℚ))
    (mapUnitDiagSubgroup_injective Int.cast_injective)

end UnitOrderExtraction

end Papers.arxiv_2509_25972
