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
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Invertible
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Compositional Roots in $\mathcal{J}(\mathbb{K})$, Characteristic $p > 0$, and $\mathbb{Z}_2$

This module formalizes Section 3.1 (Theorem 3 `\label{theo.bg}` and Proposition 4) and Section 3.2
(the geometric subgroup $\mathcal{G}(Z)$, Lemma 5, Theorem 6, Corollary 7, and Proposition 8 for
$\mathbb{Z}_2$ together with its case-3 erratum) of `arXiv:2509.25972v1`, using standard Lean
axioms:

1. **Characteristic-zero fields (Section 3.1)**: Over a field `K` with `[CharZero K]`, every
   nonzero natural number `n` is invertible in `K`, so `substitutionSubgroup K` is both
   algebraically complete and has unique root extraction
   (`existsUnique_pow_eq_substitutionSubgroup_of_charZero`,
   `isAlgebraicallyComplete_substitutionSubgroup_of_charZero`,
   `hasUniqueRoots_substitutionSubgroup_of_charZero`), and `n`-th powers preserve
   `strictMultiplicity` (`strictMultiplicity_eq_of_pow_eq_of_charZero`).
2. **Geometric subgroup $\mathcal{G}(Z)$ (Section 3.2, Lemma 5)**: The series
   `geomSeries r = X * PowerSeries.mk (fun n ↦ r ^ n)` ($X / (1 - r X)$) satisfy
   `(geomSeries r).subst (geomSeries s) = geomSeries (r + s)`, defining an injective homomorphism
   `geomHom Z : Multiplicative Z →* substitutionSubgroup Z` and isomorphism
   `geomMulEquiv Z : Multiplicative Z ≃* geomSubgroup Z`.
3. **Positive characteristic rings and fields (Section 3.2, Theorem 6 and Corollary 7)**: When
   `[Nontrivial Z]` and `[CharP Z p]` with `0 < p`, `geomElement (1 : Z)` has order `p`, yielding
   non-uniqueness of `n`-th roots and non-existence of `n`-th roots for `X + X^2` whenever
   `p ∣ n` and `1 ≤ n`; over a field `K` of characteristic `p > 0`, unique `n`-th roots still
   exist whenever `¬ p ∣ n`.
4. **Square roots in $\mathcal{L}_7'(\mathbb{Z}_2)$ (Section 3.2, Proposition 8 and Erratum 2)**:
   An element `g : substitutionSubgroup (ZMod 2)` admits a square root modulo truncation at
   degree `7` iff `g₂ = g₃ = 0` and `(g₄, g₅, g₇) ∈ {(0, 0, 0), (0, 1, 1), (1, 0, 0)}`
   (`exists_sq_principalSubmatrix_seven_iff_zmod_two`), correcting the paper's printed third case
   and witnessing both directions with `X + X^4 + X^5 + X^7` and `X + X^4`
   (`erratum_prop_zmod_two_case_three`).

## Main declarations

* `existsUnique_pow_eq_substitutionSubgroup_of_charZero`,
  `isAlgebraicallyComplete_substitutionSubgroup_of_charZero`,
  `hasUniqueRoots_substitutionSubgroup_of_charZero`, `strictMultiplicity_eq_of_pow_eq_of_charZero`.
* `geomSeries`, `geomSeries_def`, `coeff_geomSeries`, `one_sub_C_mul_X_mul_geomSeries`,
  `geomSeries_subst_geomSeries`, `geomCoord`, `geomElement`, `geomElement_mul`,
  `geomElement_injective`, `geomHom`, `geomSubgroup`, `geomHom_injective`, `geomMulEquiv`.
* `orderOf_geomElement_one`, `exists_orderOf_eq_charP_ne_one`, `exists_two_roots_of_dvd`,
  `not_hasUniqueRoots_substitutionSubgroup_of_charP`, `exists_no_root_of_dvd`,
  `not_isAlgebraicallyComplete_substitutionSubgroup_of_charP`,
  `existsUnique_pow_eq_substitutionSubgroup_of_charP_not_dvd`.
* `exists_sq_principalSubmatrix_seven_iff_zmod_two`,
  `exists_sq_mem_finiteUnitLagrangeSubgroup_seven_iff_zmod_two`,
  `erratum_prop_zmod_two_case_three`.

## Source correspondence

`arXiv:2509.25972v1`:
* Section 3.1, Theorem 3:
  `existsUnique_pow_eq_substitutionSubgroup_of_charZero`,
  `isAlgebraicallyComplete_substitutionSubgroup_of_charZero`,
  `hasUniqueRoots_substitutionSubgroup_of_charZero`.
* Section 3.1, Proposition 4 (strengthened from `2 ≤ n` to `1 ≤ n`):
  `strictMultiplicity_eq_of_pow_eq_of_charZero`.
* Section 3.2, Lemma 5: `geomSeries`, `geomSeries_subst_geomSeries`, `geomHom`, `geomSubgroup`,
  `geomHom_injective`, `geomMulEquiv`.
* Section 3.2, Theorem 6: `exists_orderOf_eq_charP_ne_one`, `exists_two_roots_of_dvd`,
  `not_hasUniqueRoots_substitutionSubgroup_of_charP`, `exists_no_root_of_dvd`,
  `not_isAlgebraicallyComplete_substitutionSubgroup_of_charP`.
* Section 3.2, Corollary 7: `existsUnique_pow_eq_substitutionSubgroup_of_charP_not_dvd`.
* Section 3.2, Proposition 8 (repaired case 3) and Erratum 2:
  `exists_sq_principalSubmatrix_seven_iff_zmod_two`,
  `exists_sq_mem_finiteUnitLagrangeSubgroup_seven_iff_zmod_two`,
  `erratum_prop_zmod_two_case_three`.

## Formalization Notes

* In `arXiv:2509.25972v1`, Section 3.2, Proposition 8 (line 657), the third case is printed as
  $g_4 = 1, g_5 = g_7 = 1$. In the authors' own case analysis at line 701, setting
  $(\omega_2, \omega_3) = (1, 0)$ yields $g_4 = 1$ and $g_5 = g_7 = 0$ (while $(\omega_2, \omega_3)
  = (1, 1)$ gives $g_4 = g_5 = g_7 = 0$ with $g_6 = \omega_4 + \omega_5$ arbitrary).
  `exists_sq_principalSubmatrix_seven_iff_zmod_two` proves the repaired equivalence with
  $g_4 = 1, g_5 = g_7 = 0$, and `erratum_prop_zmod_two_case_three` exhibits
  $X + X^4 + X^5 + X^7 \in \mathcal{J}(\mathbb{Z}_2)$ with no square root at truncation `7` and
  $X + X^4 \in \mathcal{J}(\mathbb{Z}_2)$ with square root $X + X^2$.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries
open TauCeti (FormalCoordinate)
open TauCeti.FormalCoordinate
open scoped BigOperators

/-! ### Section 3.1: Characteristic-Zero Fields -/

section CharZeroField

/-- Theorem 3: over a field `K` of characteristic zero, every element
`g : substitutionSubgroup K` has a unique `n`-th compositional root for every `n ≠ 0`. -/
theorem existsUnique_pow_eq_substitutionSubgroup_of_charZero {K : Type*} [Field K] [CharZero K]
    (g : substitutionSubgroup K) {n : ℕ} (hn : n ≠ 0) :
    ∃! ω : substitutionSubgroup K, ω ^ n = g :=
  existsUnique_pow_eq_of_isUnit_natCast hn
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) g

/-- Theorem 3: for any field `K` of characteristic zero,
`substitutionSubgroup K` is algebraically complete. -/
theorem isAlgebraicallyComplete_substitutionSubgroup_of_charZero (K : Type*) [Field K]
    [CharZero K] :
    IsAlgebraicallyComplete (substitutionSubgroup K) :=
  isAlgebraicallyComplete_substitutionSubgroup_of_forall_isUnit_natCast fun _ hn ↦
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)

/-- Theorem 3: for any field `K` of characteristic zero,
`substitutionSubgroup K` has unique root extraction (is a URE-group). -/
theorem hasUniqueRoots_substitutionSubgroup_of_charZero (K : Type*) [Field K] [CharZero K] :
    HasUniqueRoots (substitutionSubgroup K) :=
  hasUniqueRoots_substitutionSubgroup_of_forall_isUnit_natCast fun _ hn ↦
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)

/-- Proposition 4 (strengthened to all `1 ≤ n`): over a field `K` of characteristic zero, if
`ω ^ n = g` in `substitutionSubgroup K` with `1 ≤ n`, then `g` and `ω` have the same
multiplicity. -/
theorem strictMultiplicity_eq_of_pow_eq_of_charZero {K : Type*} [Field K] [CharZero K]
    {g ω : substitutionSubgroup K} {n : ℕ} (hn : 1 ≤ n) (h : ω ^ n = g) :
    strictMultiplicity g = strictMultiplicity ω := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hreg : IsSMulRegular K n :=
    isSMulRegular_of_isUnit_natCast (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn0))
  rw [← h, strictMultiplicity_pow_eq_of_isSMulRegular hn0 hreg]

end CharZeroField

/-! ### Section 3.2: The Geometric Subgroup $\mathcal{G}(Z)$ and Lemma 5 -/

section GeometricSubgroup

variable {Z : Type*} [CommRing Z]

/-- The geometric formal power series $X / (1 - r X) = X + r X^2 + r^2 X^3 + \cdots$ in
`Z⟦X⟧`. -/
noncomputable def geomSeries (r : Z) : Z⟦X⟧ :=
  X * PowerSeries.mk fun n ↦ r ^ n

/-- Unfolding identity for `geomSeries`. -/
theorem geomSeries_def (r : Z) :
    geomSeries r = X * PowerSeries.mk fun n ↦ r ^ n := by
  rfl

@[simp, grind =]
theorem coeff_geomSeries (r : Z) (k : ℕ) :
    coeff k (geomSeries r) = if k = 0 then 0 else r ^ (k - 1) := by
  rcases k with _ | k
  · simp [geomSeries_def]
  · simp [geomSeries_def]

/-- The constant coefficient of `geomSeries r` is `0`. -/
@[simp]
theorem constantCoeff_geomSeries (r : Z) : constantCoeff (geomSeries r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_geomSeries, ite_eq_left_iff.mpr fun h ↦
    absurd rfl h]

/-- The linear (`X^1`) coefficient of `geomSeries r` is `1`. -/
theorem coeff_one_geomSeries (r : Z) : coeff 1 (geomSeries r) = 1 := by
  rw [coeff_geomSeries, ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero, Nat.sub_self,
    pow_zero]

/-- Coefficient formula `coeff (k + 1) (geomSeries r) = r ^ k`. -/
theorem coeff_succ_geomSeries (r : Z) (k : ℕ) :
    coeff (k + 1) (geomSeries r) = r ^ k := by
  rw [coeff_geomSeries, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
    Nat.add_sub_cancel]

/-- The quadratic (`X^2`) coefficient of `geomSeries r` is `r`. -/
theorem coeff_two_geomSeries (r : Z) : coeff 2 (geomSeries r) = r := by
  simpa only [pow_one] using coeff_succ_geomSeries r 1

private theorem one_sub_C_mul_X_mul_mk_pow (r : Z) :
    (1 - C r * X) * PowerSeries.mk (fun n ↦ r ^ n) = 1 := by
  ext k
  rcases k with _ | k
  · simp
  · rw [sub_mul, one_mul, map_sub, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_mk, pow_succ', sub_self, coeff_one]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)).symm

/-- Fundamental algebraic identity `(1 - C r * X) * geomSeries r = X`. -/
theorem one_sub_C_mul_X_mul_geomSeries (r : Z) :
    (1 - C r * X) * geomSeries r = X := by
  rw [geomSeries_def, ← mul_assoc, mul_comm (1 - C r * X) X, mul_assoc,
    one_sub_C_mul_X_mul_mk_pow, mul_one]

/-- The geometric series at `r = 0` is `X`. -/
@[simp]
theorem geomSeries_zero : geomSeries (0 : Z) = X := by
  have h := one_sub_C_mul_X_mul_geomSeries (0 : Z)
  simpa only [map_zero, zero_mul, sub_zero, one_mul] using h

/-- Composition law for geometric series:
`(geomSeries r).subst (geomSeries s) = geomSeries (r + s)`. -/
theorem geomSeries_subst_geomSeries (r s : Z) :
    (geomSeries r).subst (geomSeries s) = geomSeries (r + s) := by
  have hs : HasSubst (geomSeries s) := HasSubst.of_constantCoeff_zero' (constantCoeff_geomSeries s)
  have hsubst := congrArg (PowerSeries.subst (geomSeries s)) (one_sub_C_mul_X_mul_geomSeries r)
  rw [subst_mul hs, subst_sub hs, subst_one, subst_mul hs, subst_C, subst_X hs] at hsubst
  change (1 - C r * geomSeries s) * (geomSeries r).subst (geomSeries s) = geomSeries s at hsubst
  have hprod : (1 - C s * X) * (1 - C r * geomSeries s) = 1 - C (r + s) * X := by
    calc
      (1 - C s * X) * (1 - C r * geomSeries s)
          = (1 - C s * X) - C r * ((1 - C s * X) * geomSeries s) := by ring
      _ = (1 - C s * X) - C r * X := by rw [one_sub_C_mul_X_mul_geomSeries]
      _ = 1 - C (r + s) * X := by rw [map_add]; ring
  have hlhs : (1 - C (r + s) * X) * (geomSeries r).subst (geomSeries s) = X := by
    calc
      (1 - C (r + s) * X) * (geomSeries r).subst (geomSeries s)
          = (1 - C s * X) * ((1 - C r * geomSeries s) * (geomSeries r).subst (geomSeries s)) := by
              rw [← hprod, mul_assoc]
      _ = (1 - C s * X) * geomSeries s := by rw [hsubst]
      _ = X := one_sub_C_mul_X_mul_geomSeries s
  have hu : IsUnit (1 - C (r + s) * X) := by
    rw [isUnit_iff_constantCoeff, map_sub, constantCoeff_one, map_mul, constantCoeff_X,
      mul_zero, sub_zero]
    exact isUnit_one
  exact hu.mul_left_cancel (hlhs.trans (one_sub_C_mul_X_mul_geomSeries (r + s)).symm)

/-- The geometric formal coordinate $X / (1 - r X)$ in `FormalCoordinate Z`. -/
noncomputable def geomCoord (r : Z) : FormalCoordinate Z where
  toPowerSeries := geomSeries r
  constantCoeff_toPowerSeries := constantCoeff_geomSeries r
  isUnit_coeff_one := by
    rw [coeff_one_geomSeries]
    exact isUnit_one

/-- Unfolding identity for `geomCoord`. -/
theorem geomCoord_def (r : Z) :
    geomCoord r =
      ⟨geomSeries r, constantCoeff_geomSeries r, coeff_one_geomSeries r ▸ isUnit_one⟩ := by
  rfl

@[simp, grind =]
theorem toPowerSeries_geomCoord (r : Z) : (geomCoord r).toPowerSeries = geomSeries r := by
  rfl

/-- The geometric element $X / (1 - r X)$ as a member of `substitutionSubgroup Z`. -/
noncomputable def geomElement (r : Z) : substitutionSubgroup Z :=
  mkStrict (geomSeries r) (constantCoeff_geomSeries r) (coeff_one_geomSeries r)

/-- Unfolding identity for `geomElement`. -/
theorem geomElement_def (r : Z) :
    geomElement r =
      mkStrict (geomSeries r) (constantCoeff_geomSeries r) (coeff_one_geomSeries r) := by
  rfl

@[simp, grind =]
theorem coe_geomElement (r : Z) : (geomElement r : FormalCoordinate Z) = geomCoord r := by
  exact FormalCoordinate.ext (toPowerSeries_coe_mkStrict _ _ _)

/-- Underlying formal power series of `geomElement r`. -/
@[grind =]
theorem toPowerSeries_coe_geomElement (r : Z) :
    (geomElement r).1.toPowerSeries = geomSeries r :=
  toPowerSeries_coe_mkStrict _ _ _

/-- `geomElement 0` is the identity `1 : substitutionSubgroup Z`. -/
@[simp]
theorem geomElement_zero : geomElement (0 : Z) = 1 :=
  ext_toPowerSeries (by simp)

/-- Composition of geometric elements adds parameters:
`geomElement r * geomElement s = geomElement (r + s)`. -/
theorem geomElement_mul (r s : Z) :
    geomElement r * geomElement s = geomElement (r + s) := by
  refine ext_toPowerSeries ?_
  rw [toPowerSeries_coe_mul, toPowerSeries_coe_geomElement, toPowerSeries_coe_geomElement,
    toPowerSeries_coe_geomElement, geomSeries_subst_geomSeries]

/-- Natural-number powers of `geomElement r`:
`(geomElement r) ^ n = geomElement ((n : Z) * r)`. -/
theorem geomElement_pow (r : Z) (n : ℕ) :
    (geomElement r) ^ n = geomElement ((n : Z) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, geomElement_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The inverse of `geomElement r` is `geomElement (-r)`. -/
theorem geomElement_inv (r : Z) : (geomElement r)⁻¹ = geomElement (-r) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [geomElement_mul, add_neg_cancel, geomElement_zero]

/-- The map `r ↦ geomElement r` is injective. -/
theorem geomElement_injective : Function.Injective (geomElement (Z := Z)) := by
  intro r s h
  have hc := congrArg (fun g : substitutionSubgroup Z ↦ coeff 2 g.1.toPowerSeries) h
  simpa only [toPowerSeries_coe_geomElement, coeff_two_geomSeries] using hc

@[simp]
theorem geomElement_inj {r s : Z} : geomElement r = geomElement s ↔ r = s :=
  geomElement_injective.eq_iff

variable (Z) in
/-- Lemma 5: the group homomorphism `Multiplicative Z →* substitutionSubgroup Z` sending `r` to
$X / (1 - r X)$. -/
noncomputable def geomHom : Multiplicative Z →* substitutionSubgroup Z where
  toFun r := geomElement (Multiplicative.toAdd r)
  map_one' := geomElement_zero
  map_mul' _ _ := (geomElement_mul _ _).symm

/-- Unfolding identity for `geomHom`. -/
theorem geomHom_def (r : Multiplicative Z) :
    geomHom Z r = geomElement (Multiplicative.toAdd r) := by
  rfl

@[simp, grind =]
theorem geomHom_apply (r : Multiplicative Z) :
    geomHom Z r = geomElement (Multiplicative.toAdd r) := by
  rfl

/-- Value of `geomHom Z` on `Multiplicative.ofAdd r`. -/
theorem geomHom_ofAdd (r : Z) : geomHom Z (Multiplicative.ofAdd r) = geomElement r := by
  rfl

variable (Z) in
/-- Lemma 5: `geomHom Z` is injective. -/
theorem geomHom_injective : Function.Injective (geomHom Z) := by
  intro _ _ h
  exact Multiplicative.toAdd.injective (geomElement_injective h)

variable (Z) in
/-- The **geometric subgroup** $\mathcal{G}(Z) \le \mathcal{J}(Z)$, defined as the range of
`geomHom Z`. -/
noncomputable def geomSubgroup : Subgroup (substitutionSubgroup Z) :=
  (geomHom Z).range

variable (Z) in
/-- Unfolding identity for `geomSubgroup`. -/
theorem geomSubgroup_def :
    geomSubgroup Z = (geomHom Z).range := by
  rfl

@[simp, grind =]
theorem mem_geomSubgroup_iff {g : substitutionSubgroup Z} :
    g ∈ geomSubgroup Z ↔ ∃ r : Z, geomElement r = g := by
  rw [geomSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨Multiplicative.toAdd r, hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨Multiplicative.ofAdd r, hr⟩⟩

/-- Every `geomElement r` belongs to `geomSubgroup Z`. -/
theorem geomElement_mem_geomSubgroup (r : Z) : geomElement r ∈ geomSubgroup Z :=
  mem_geomSubgroup_iff.mpr ⟨r, rfl⟩

variable (Z) in
/-- Lemma 5: isomorphism `Multiplicative Z ≃* geomSubgroup Z` between the additive group of `Z`
and the geometric subgroup $\mathcal{G}(Z)$. -/
noncomputable def geomMulEquiv : Multiplicative Z ≃* geomSubgroup Z :=
  MulEquiv.ofBijective (geomHom Z).rangeRestrict
    ⟨(MonoidHom.rangeRestrict_injective_iff).mpr (geomHom_injective Z),
      (geomHom Z).rangeRestrict_surjective⟩

@[simp, grind =]
theorem coe_geomMulEquiv_apply (r : Multiplicative Z) :
    (geomMulEquiv Z r : substitutionSubgroup Z) = geomHom Z r := by
  rfl

/-- Coercion of `geomMulEquiv Z (Multiplicative.ofAdd r)` to `substitutionSubgroup Z`. -/
theorem coe_geomMulEquiv_ofAdd (r : Z) :
    (geomMulEquiv Z (Multiplicative.ofAdd r) : substitutionSubgroup Z) = geomElement r := by
  rfl

@[simp]
theorem geomMulEquiv_symm_geomElement (r : Z) :
    (geomMulEquiv Z).symm ⟨geomElement r, geomElement_mem_geomSubgroup r⟩ =
      Multiplicative.ofAdd r := by
  exact (geomMulEquiv Z).symm_apply_apply (Multiplicative.ofAdd r)

end GeometricSubgroup

/-! ### Section 3.2: Positive Characteristic Rings and Fields (Theorem 6 and Corollary 7) -/

section PositiveCharacteristic

/-- The element `geomElement (1 : Z)` has multiplicative order equal to the characteristic `p` of
`Z`. -/
theorem orderOf_geomElement_one (Z : Type*) [CommRing Z] {p : ℕ} [CharP Z p] :
    orderOf (geomElement (1 : Z)) = p := by
  rw [← geomHom_ofAdd, orderOf_injective (geomHom Z) (geomHom_injective Z),
    orderOf_ofAdd_eq_addOrderOf]
  exact (CharP.eq Z ‹CharP Z p› (CharP.addOrderOf_one Z)).symm

/-- Theorem 6(a): over a nontrivial commutative ring `Z` of characteristic `p > 0`, there exists a
non-identity element `ω : substitutionSubgroup Z` of finite order `p`. -/
theorem exists_orderOf_eq_charP_ne_one (Z : Type*) [CommRing Z] [Nontrivial Z]
    {p : ℕ} [CharP Z p] (hp : 0 < p) :
    ∃ ω : substitutionSubgroup Z, ω ≠ 1 ∧ orderOf ω = p := by
  refine ⟨geomElement (1 : Z), ?_, ?_⟩
  · rw [← geomElement_zero (Z := Z), ne_eq, geomElement_inj]
    exact one_ne_zero
  · rw [orderOf_eq_iff hp]
    refine ⟨?_, fun m hm hpos ↦ ?_⟩
    · rw [geomElement_pow, mul_one, CharP.cast_eq_zero, geomElement_zero]
    · rw [geomElement_pow, mul_one, ← geomElement_zero (Z := Z), ne_eq, geomElement_inj,
        CharP.cast_eq_zero_iff Z p m]
      exact Nat.not_dvd_of_pos_of_lt hpos hm

/-- Theorem 6(b): over a nontrivial commutative ring `Z` of characteristic `p > 0`, for every
`n : ℕ` divisible by `p`, some `g : substitutionSubgroup Z` admits at least two distinct `n`-th
roots. -/
theorem exists_two_roots_of_dvd (Z : Type*) [CommRing Z] [Nontrivial Z]
    {p : ℕ} [CharP Z p] (hp : 0 < p) {n : ℕ} (hpn : p ∣ n) :
    ∃ g ω₁ ω₂ : substitutionSubgroup Z, ω₁ ≠ ω₂ ∧ ω₁ ^ n = g ∧ ω₂ ^ n = g := by
  obtain ⟨ω, hω_ne, hω_ord⟩ := exists_orderOf_eq_charP_ne_one Z hp
  refine ⟨1, 1, ω, hω_ne.symm, one_pow n, ?_⟩
  exact orderOf_dvd_iff_pow_eq_one.mp (hω_ord ▸ hpn)

/-- Theorem 6(b): over a nontrivial commutative ring `Z` of characteristic `p > 0`,
`substitutionSubgroup Z` does not have unique root extraction. -/
theorem not_hasUniqueRoots_substitutionSubgroup_of_charP (Z : Type*) [CommRing Z] [Nontrivial Z]
    {p : ℕ} [CharP Z p] (hp : 0 < p) :
    ¬ HasUniqueRoots (substitutionSubgroup Z) := by
  intro h
  obtain ⟨g, ω₁, ω₂, hne, h1, h2⟩ := exists_two_roots_of_dvd Z hp dvd_rfl
  exact hne (h.pow_left_injective hp.ne' (h1.trans h2.symm))

/-- Theorem 6(c): over a nontrivial commutative ring `Z` of characteristic `p > 0`, for every
`n ≥ 1` divisible by `p`, `g = X + X ^ 2` admits no `n`-th compositional root in
`substitutionSubgroup Z`. -/
theorem exists_no_root_of_dvd (Z : Type*) [CommRing Z] [Nontrivial Z]
    {p : ℕ} [CharP Z p] {n : ℕ} (hn : 1 ≤ n) (hpn : p ∣ n) :
    ∃ g : substitutionSubgroup Z, ∀ ω : substitutionSubgroup Z, ω ^ n ≠ g := by
  have h0 : constantCoeff (X + X ^ 2 : Z⟦X⟧) = 0 := by simp
  have h1 : coeff 1 (X + X ^ 2 : Z⟦X⟧) = 1 := by simp [coeff_X]
  let g : substitutionSubgroup Z := mkStrict (X + X ^ 2 : Z⟦X⟧) h0 h1
  refine ⟨g, fun ω hω ↦ ?_⟩
  have hmat :
      (principalSubmatrix 2 (lagrangeStrict ω)) ^ n =
        principalSubmatrix 2 (lagrangeStrict g) := by
    rw [← principalSubmatrix_pow, lagrangeStrict_pow, hω]
  have h2 :=
    ((principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations le_rfl hn).mp hmat).1
  have hnp : (n : Z) = 0 := (CharP.cast_eq_zero_iff Z p n).mpr hpn
  have hg2 : coeff 2 g.1.toPowerSeries = 1 := by
    have hX2 : coeff 2 (X : Z⟦X⟧) = 0 := by simp [coeff_X]
    simp [g, hX2]
  rw [hnp, zero_mul, hg2] at h2
  exact zero_ne_one h2

/-- Theorem 6(c): over a nontrivial commutative ring `Z` of characteristic `p > 0`,
`substitutionSubgroup Z` is not algebraically complete. -/
theorem not_isAlgebraicallyComplete_substitutionSubgroup_of_charP (Z : Type*) [CommRing Z]
    [Nontrivial Z] {p : ℕ} [CharP Z p] (hp : 0 < p) :
    ¬ IsAlgebraicallyComplete (substitutionSubgroup Z) := by
  intro h
  obtain ⟨g, hg⟩ := exists_no_root_of_dvd Z hp dvd_rfl
  obtain ⟨ω, hω⟩ := (isAlgebraicallyComplete_iff _).mp h g hp.ne'
  exact hg ω hω

/-- Corollary 7: over a field `K` of characteristic `p > 0`, every `g : substitutionSubgroup K`
admits a unique `n`-th compositional root whenever `¬ p ∣ n`. -/
theorem existsUnique_pow_eq_substitutionSubgroup_of_charP_not_dvd {K : Type*} [Field K]
    {p : ℕ} [CharP K p] (hp : 0 < p) {n : ℕ} (hn : ¬ p ∣ n)
    (g : substitutionSubgroup K) :
    ∃! ω : substitutionSubgroup K, ω ^ n = g := by
  have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ dvd_zero p)
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp.ne'
  have hu : IsUnit (n : K) := (CharP.isUnit_natCast_iff hp_prime).mpr hn
  exact existsUnique_pow_eq_of_isUnit_natCast hn0 hu g

end PositiveCharacteristic

/-! ### Section 3.2: Square Roots at Truncation 7 over $\mathbb{Z}_2$ (Proposition 8 & Erratum 2) -/

section ZModTwo

private theorem coeff_mul_eq_sum_range {Z : Type*} [CommRing Z] (a b : Z⟦X⟧) (n : ℕ) :
    coeff n (a * b) = ∑ i ∈ Finset.range (n + 1), coeff i a * coeff (n - i) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i a * coeff j b)]

private theorem coeff_pow_eq_divXUnit {Z : Type*} [CommRing Z]
    (ω : substitutionSubgroup Z) {k m : ℕ} (hm : m ≤ k) :
    coeff k (ω.1.toPowerSeries ^ m) = coeff (k - m) ((ω.1.divXUnit : Z⟦X⟧) ^ m) := by
  rw [← X_mul_divXUnit ω.1, mul_pow]
  conv_lhs => rw [show k = m + (k - m) by omega]
  rw [coeff_X_pow_mul']
  simp

private theorem coeff_divXUnit_zero {Z : Type*} [CommRing Z] (ω : substitutionSubgroup Z) :
    coeff 0 (ω.1.divXUnit : Z⟦X⟧) = 1 := by
  rw [coeff_divXUnit, zero_add, coeff_one_coe_substitutionSubgroup]

private theorem coeff_divXUnit_succ {Z : Type*} [CommRing Z] (ω : substitutionSubgroup Z)
    (j : ℕ) :
    coeff (j + 1) (ω.1.divXUnit : Z⟦X⟧) = coeff (j + 2) ω.1.toPowerSeries :=
  coeff_divXUnit ω.1 (j + 1)

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

private theorem coeff_sq_zmod_two (ω : substitutionSubgroup (ZMod 2)) :
    coeff 2 ((ω ^ 2).1.toPowerSeries) = 0 ∧
      coeff 3 ((ω ^ 2).1.toPowerSeries) = 0 ∧
        coeff 4 ((ω ^ 2).1.toPowerSeries) =
          coeff 2 ω.1.toPowerSeries +
            coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries ∧
          coeff 5 ((ω ^ 2).1.toPowerSeries) =
            coeff 3 ω.1.toPowerSeries +
              coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries ∧
            coeff 6 ((ω ^ 2).1.toPowerSeries) =
              coeff 3 ω.1.toPowerSeries * coeff 4 ω.1.toPowerSeries +
                coeff 2 ω.1.toPowerSeries * coeff 5 ω.1.toPowerSeries ∧
              coeff 7 ((ω ^ 2).1.toPowerSeries) =
                coeff 3 ω.1.toPowerSeries +
                  coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries := by
  let f := ω.1.toPowerSeries
  let s := (ω.1.divXUnit : (ZMod 2)⟦X⟧)
  let a2 := coeff 2 f
  let a3 := coeff 3 f
  let a4 := coeff 4 f
  let a5 := coeff 5 f
  let a6 := coeff 6 f
  have hf0 : constantCoeff f = 0 := constantCoeff_coe_substitutionSubgroup ω
  have h0f : coeff 0 f = 0 := coeff_zero_coe_substitutionSubgroup ω
  have h1f : coeff 1 f = 1 := coeff_one_coe_substitutionSubgroup ω
  have hs0 : coeff 0 s = 1 := coeff_divXUnit_zero ω
  have hs1 : coeff 1 s = a2 := coeff_divXUnit_succ ω 0
  have hs2 : coeff 2 s = a3 := coeff_divXUnit_succ ω 1
  have hs3 : coeff 3 s = a4 := coeff_divXUnit_succ ω 2
  have hs4 : coeff 4 s = a5 := coeff_divXUnit_succ ω 3
  have hs5 : coeff 5 s = a6 := coeff_divXUnit_succ ω 4
  have hs2_0 : coeff 0 (s ^ 2) = 1 := by
    rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_one, hs0, mul_one]
  have hs2_1 : coeff 1 (s ^ 2) = 0 := by
    rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hs0, hs1, zmod2_add_self]
  have hs2_2 : coeff 2 (s ^ 2) = a2 := by
    rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs0, hs1, hs2, one_mul, mul_one]
    rw [zmod2_mul_self, add_comm a3 a2, add_assoc, zmod2_add_self, add_zero]
  have hs2_3 : coeff 3 (s ^ 2) = 0 := by
    rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs0, hs1, hs2, hs3, one_mul, mul_one]
    linear_combination (zmod2_add_self a4) + (zmod2_add_self (a2 * a3))
  have hs2_4 : coeff 4 (s ^ 2) = a3 := by
    rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs0, hs1, hs2, hs3, hs4, one_mul, mul_one]
    linear_combination (zmod2_add_self a5) + (zmod2_add_self (a2 * a4)) + (zmod2_mul_self a3)
  have hs2_5 : coeff 5 (s ^ 2) = 0 := by
    rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs0, hs1, hs2, hs3, hs4, hs5, one_mul, mul_one]
    linear_combination (zmod2_add_self a6) + (zmod2_add_self (a2 * a5)) +
      (zmod2_add_self (a3 * a4))
  have hs3_0 : coeff 0 (s ^ 3) = 1 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_one, hs2_0, hs0, mul_one]
  have hs3_1 : coeff 1 (s ^ 3) = a2 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hs2_0, hs2_1, hs0, hs1]
  have hs3_2 : coeff 2 (s ^ 3) = a2 + a3 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [hs2_0, hs2_1, hs2_2, hs0, hs2, add_comm]
  have hs3_3 : coeff 3 (s ^ 3) = a2 + a4 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs2_0, hs2_1, hs2_2, hs2_3, hs0, hs1, hs3,
      one_mul, zero_mul, add_zero]
    rw [zmod2_mul_self, add_comm]
  have hs3_4 : coeff 4 (s ^ 3) = a3 + a2 * a3 + a5 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs2_0, hs2_1, hs2_2, hs2_3, hs2_4, hs0, hs2, hs4,
      one_mul, zero_mul, add_zero]
    ring
  have hs4_0 : coeff 0 (s ^ 4) = 1 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_one, hs3_0, hs0, mul_one]
  have hs4_1 : coeff 1 (s ^ 4) = 0 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hs3_0, hs3_1, hs0, hs1, zmod2_add_self]
  have hs4_2 : coeff 2 (s ^ 4) = 0 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs3_0, hs3_1, hs3_2, hs0, hs1, hs2, one_mul, mul_one]
    linear_combination (zmod2_add_self a3) + (zmod2_add_self a2) + (zmod2_mul_self a2)
  have hs4_3 : coeff 3 (s ^ 4) = 0 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hs3_0, hs3_1, hs3_2, hs3_3, hs0, hs1, hs2, hs3,
      one_mul, mul_one]
    linear_combination (zmod2_add_self a4) + (zmod2_add_self a2) + (zmod2_add_self (a2 * a3)) +
      (zmod2_mul_self a2)
  have hs5_0 : coeff 0 (s ^ 5) = 1 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_one, hs4_0, hs0, mul_one]
  have hs5_1 : coeff 1 (s ^ 5) = a2 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hs4_0, hs4_1, hs0, hs1]
  have hs5_2 : coeff 2 (s ^ 5) = a3 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [hs4_0, hs4_1, hs4_2, hs0, hs2]
  have hs6_0 : coeff 0 (s ^ 6) = 1 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_one, hs5_0, hs0, mul_one]
  have hs6_1 : coeff 1 (s ^ 6) = 0 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hs5_0, hs5_1, hs0, hs1, zmod2_add_self]
  have hs7_0 : coeff 0 (s ^ 7) = 1 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_one, hs6_0, hs0, mul_one]
  have hsq : ∀ k, coeff k ((ω ^ 2).1.toPowerSeries) =
      ∑ m ∈ Finset.range (k + 1), coeff m f * coeff k (f ^ m) := by
    intro k
    rw [sq, toPowerSeries_coe_mul, coeff_subst_eq_sum_range f hf0 k]
    simp_rw [smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsq 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [h0f, zero_mul, zero_add, h1f, pow_one, one_mul,
      coeff_pow_eq_divXUnit ω (by decide : 2 ≤ 2), Nat.sub_self, hs2_0, mul_one]
    exact zmod2_add_self a2
  · rw [hsq 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [h0f, zero_mul, zero_add, h1f, pow_one, one_mul,
      coeff_pow_eq_divXUnit ω (by decide : 2 ≤ 3), coeff_pow_eq_divXUnit ω (by decide : 3 ≤ 3)]
    rw [show (3 - 2 : ℕ) = 1 by decide, Nat.sub_self, hs2_1, hs3_0, mul_zero, add_zero, mul_one]
    exact zmod2_add_self a3
  · rw [hsq 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [h0f, zero_mul, zero_add, h1f, pow_one, one_mul,
      coeff_pow_eq_divXUnit ω (by decide : 2 ≤ 4), coeff_pow_eq_divXUnit ω (by decide : 3 ≤ 4),
      coeff_pow_eq_divXUnit ω (by decide : 4 ≤ 4)]
    rw [show (4 - 2 : ℕ) = 2 by decide, show (4 - 3 : ℕ) = 1 by decide, Nat.sub_self,
      hs2_2, hs3_1, hs4_0, mul_one]
    linear_combination (zmod2_add_self a4) + (zmod2_mul_self a2)
  · rw [hsq 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [h0f, zero_mul, zero_add, h1f, pow_one, one_mul,
      coeff_pow_eq_divXUnit ω (by decide : 2 ≤ 5), coeff_pow_eq_divXUnit ω (by decide : 3 ≤ 5),
      coeff_pow_eq_divXUnit ω (by decide : 4 ≤ 5), coeff_pow_eq_divXUnit ω (by decide : 5 ≤ 5)]
    rw [show (5 - 2 : ℕ) = 3 by decide, show (5 - 3 : ℕ) = 2 by decide,
      show (5 - 4 : ℕ) = 1 by decide, Nat.sub_self, hs2_3, hs3_2, hs4_1, hs5_0,
      mul_zero, add_zero, mul_one]
    linear_combination (zmod2_add_self a5) + (zmod2_mul_self a3)
  · rw [hsq 6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [h0f, zero_mul, zero_add, h1f, pow_one, one_mul,
      coeff_pow_eq_divXUnit ω (by decide : 2 ≤ 6), coeff_pow_eq_divXUnit ω (by decide : 3 ≤ 6),
      coeff_pow_eq_divXUnit ω (by decide : 4 ≤ 6), coeff_pow_eq_divXUnit ω (by decide : 5 ≤ 6),
      coeff_pow_eq_divXUnit ω (by decide : 6 ≤ 6)]
    rw [show (6 - 2 : ℕ) = 4 by decide, show (6 - 3 : ℕ) = 3 by decide,
      show (6 - 4 : ℕ) = 2 by decide, show (6 - 5 : ℕ) = 1 by decide, Nat.sub_self,
      hs2_4, hs3_3, hs4_2, hs5_1, hs6_0, mul_zero, add_zero, mul_one]
    linear_combination (zmod2_add_self a6) + (zmod2_add_self (a2 * a3))
  · rw [hsq 7, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [h0f, zero_mul, zero_add, h1f, pow_one, one_mul,
      coeff_pow_eq_divXUnit ω (by decide : 2 ≤ 7), coeff_pow_eq_divXUnit ω (by decide : 3 ≤ 7),
      coeff_pow_eq_divXUnit ω (by decide : 4 ≤ 7), coeff_pow_eq_divXUnit ω (by decide : 5 ≤ 7),
      coeff_pow_eq_divXUnit ω (by decide : 6 ≤ 7), coeff_pow_eq_divXUnit ω (by decide : 7 ≤ 7)]
    rw [show (7 - 2 : ℕ) = 5 by decide, show (7 - 3 : ℕ) = 4 by decide,
      show (7 - 4 : ℕ) = 3 by decide, show (7 - 5 : ℕ) = 2 by decide,
      show (7 - 6 : ℕ) = 1 by decide, Nat.sub_self,
      hs2_5, hs3_4, hs4_3, hs5_2, hs6_1, hs7_0, mul_zero, add_zero, mul_one]
    linear_combination (zmod2_add_self (coeff 7 f)) + (zmod2_add_self (a3 * a5)) +
      (1 + a2) * (zmod2_mul_self a3)

private theorem sq_principalSubmatrix_seven_iff_coeffs (ω g : substitutionSubgroup (ZMod 2)) :
    (principalSubmatrix 7 (lagrangeStrict ω)) ^ 2 = principalSubmatrix 7 (lagrangeStrict g) ↔
      coeff 2 g.1.toPowerSeries = 0 ∧
        coeff 3 g.1.toPowerSeries = 0 ∧
          coeff 4 g.1.toPowerSeries =
            coeff 2 ω.1.toPowerSeries +
              coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries ∧
            coeff 5 g.1.toPowerSeries =
              coeff 3 ω.1.toPowerSeries +
                coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries ∧
              coeff 6 g.1.toPowerSeries =
                coeff 3 ω.1.toPowerSeries * coeff 4 ω.1.toPowerSeries +
                  coeff 2 ω.1.toPowerSeries * coeff 5 ω.1.toPowerSeries ∧
                coeff 7 g.1.toPowerSeries =
                  coeff 3 ω.1.toPowerSeries +
                    coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries := by
  rw [principalSubmatrix_lagrangeStrict_pow_eq_iff (by decide : 1 ≤ 7)]
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := coeff_sq_zmod_two ω
  refine ⟨fun h ↦ ?_, fun ⟨g2, g3, g4, g5, g6, g7⟩ i hi2 hi7 ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (h 2 le_rfl (by decide)).symm.trans h2
    · exact (h 3 (by decide) (by decide)).symm.trans h3
    · exact (h 4 (by decide) (by decide)).symm.trans h4
    · exact (h 5 (by decide) (by decide)).symm.trans h5
    · exact (h 6 (by decide) (by decide)).symm.trans h6
    · exact (h 7 (by decide) le_rfl).symm.trans h7
  · interval_cases i
    · exact h2.trans g2.symm
    · exact h3.trans g3.symm
    · exact h4.trans g4.symm
    · exact h5.trans g5.symm
    · exact h6.trans g6.symm
    · exact h7.trans g7.symm

/-- Proposition 8 (repaired case 3): over `ZMod 2`, the truncated Lagrange matrix
`principalSubmatrix 7 (lagrangeStrict g)` admits a square root of the form
`principalSubmatrix 7 (lagrangeStrict ω)` if and only if `g₂ = g₃ = 0` and `(g₄, g₅, g₇)` is one
of `(0, 0, 0)`, `(0, 1, 1)`, or `(1, 0, 0)`. -/
theorem exists_sq_principalSubmatrix_seven_iff_zmod_two (g : substitutionSubgroup (ZMod 2)) :
    (∃ ω : substitutionSubgroup (ZMod 2),
      (principalSubmatrix 7 (lagrangeStrict ω)) ^ 2 = principalSubmatrix 7 (lagrangeStrict g)) ↔
      coeff 2 g.1.toPowerSeries = 0 ∧
        coeff 3 g.1.toPowerSeries = 0 ∧
          ((coeff 4 g.1.toPowerSeries = 0 ∧
              coeff 5 g.1.toPowerSeries = 0 ∧
                coeff 7 g.1.toPowerSeries = 0) ∨
            (coeff 4 g.1.toPowerSeries = 0 ∧
              coeff 5 g.1.toPowerSeries = 1 ∧
                coeff 7 g.1.toPowerSeries = 1) ∨
            (coeff 4 g.1.toPowerSeries = 1 ∧
              coeff 5 g.1.toPowerSeries = 0 ∧
                coeff 7 g.1.toPowerSeries = 0)) := by
  refine ⟨fun ⟨ω, hω⟩ ↦ ?_, fun ⟨hg2, hg3, hcases⟩ ↦ ?_⟩
  · obtain ⟨g2, g3, g4, g5, _, g7⟩ := (sq_principalSubmatrix_seven_iff_coeffs ω g).mp hω
    refine ⟨g2, g3, ?_⟩
    rw [g4, g5, g7]
    generalize coeff 2 ω.1.toPowerSeries = a2
    generalize coeff 3 ω.1.toPowerSeries = a3
    revert a2 a3
    decide
  · let c := coeff 6 g.1.toPowerSeries
    rcases hcases with ⟨hg4, hg5, hg7⟩ | ⟨hg4, hg5, hg7⟩ | ⟨hg4, hg5, hg7⟩
    · let p : (ZMod 2)⟦X⟧ := X + C c * (X ^ 2 + X ^ 3 + X ^ 4)
      have hp0 : constantCoeff p = 0 := by simp [p]
      have hp1 : coeff 1 p = 1 := by
        simp [p, coeff_X, mul_add, coeff_C_mul]
      let ω : substitutionSubgroup (ZMod 2) := mkStrict p hp0 hp1
      refine ⟨ω, (sq_principalSubmatrix_seven_iff_coeffs ω g).mpr ?_⟩
      have hc2 : coeff 2 ω.1.toPowerSeries = c := by simp [ω, p, coeff_X, mul_add, coeff_C_mul]
      have hc3 : coeff 3 ω.1.toPowerSeries = c := by simp [ω, p, coeff_X, mul_add, coeff_C_mul]
      have hc4 : coeff 4 ω.1.toPowerSeries = c := by simp [ω, p, coeff_X, mul_add, coeff_C_mul]
      have hc5 : coeff 5 ω.1.toPowerSeries = 0 := by simp [ω, p, coeff_X, mul_add, coeff_C_mul]
      rw [hc2, hc3, hc4, hc5, hg2, hg3, hg4, hg5, hg7]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · rw [zmod2_mul_self, zmod2_add_self]
      · rw [zmod2_mul_self, zmod2_add_self]
      · rw [zmod2_mul_self, mul_zero, add_zero]
      · rw [zmod2_mul_self, zmod2_add_self]
    · let p : (ZMod 2)⟦X⟧ := X + X ^ 3 + C c * X ^ 4
      have hp0 : constantCoeff p = 0 := by simp [p]
      have hp1 : coeff 1 p = 1 := by simp [p, coeff_X, coeff_C_mul]
      let ω : substitutionSubgroup (ZMod 2) := mkStrict p hp0 hp1
      refine ⟨ω, (sq_principalSubmatrix_seven_iff_coeffs ω g).mpr ?_⟩
      have hc2 : coeff 2 ω.1.toPowerSeries = 0 := by simp [ω, p, coeff_X, coeff_C_mul]
      have hc3 : coeff 3 ω.1.toPowerSeries = 1 := by simp [ω, p, coeff_X, coeff_C_mul]
      have hc4 : coeff 4 ω.1.toPowerSeries = c := by simp [ω, p, coeff_X, coeff_C_mul]
      have hc5 : coeff 5 ω.1.toPowerSeries = 0 := by simp [ω, p, coeff_X, coeff_C_mul]
      rw [hc2, hc3, hc4, hc5, hg2, hg3, hg4, hg5, hg7]
      simp [c]
    · let p : (ZMod 2)⟦X⟧ := X + X ^ 2 + C c * X ^ 5
      have hp0 : constantCoeff p = 0 := by simp [p]
      have hp1 : coeff 1 p = 1 := by simp [p, coeff_X, coeff_C_mul]
      let ω : substitutionSubgroup (ZMod 2) := mkStrict p hp0 hp1
      refine ⟨ω, (sq_principalSubmatrix_seven_iff_coeffs ω g).mpr ?_⟩
      have hc2 : coeff 2 ω.1.toPowerSeries = 1 := by simp [ω, p, coeff_X, coeff_C_mul]
      have hc3 : coeff 3 ω.1.toPowerSeries = 0 := by simp [ω, p, coeff_X, coeff_C_mul]
      have hc4 : coeff 4 ω.1.toPowerSeries = 0 := by simp [ω, p, coeff_X, coeff_C_mul]
      have hc5 : coeff 5 ω.1.toPowerSeries = c := by simp [ω, p, coeff_X, coeff_C_mul]
      rw [hc2, hc3, hc4, hc5, hg2, hg3, hg4, hg5, hg7]
      simp [c]

/-- Subgroup formulation of Proposition 8 inside `finiteUnitLagrangeSubgroup (ZMod 2) 7`:
`principalGLHom 7 (lagrangeStrict g)` is a square in `finiteUnitLagrangeSubgroup (ZMod 2) 7`
under the same conditions. -/
theorem exists_sq_mem_finiteUnitLagrangeSubgroup_seven_iff_zmod_two
    (g : substitutionSubgroup (ZMod 2)) :
    (∃ M ∈ finiteUnitLagrangeSubgroup (ZMod 2) 7,
      M ^ 2 = principalGLHom 7 (lagrangeStrict g)) ↔
      coeff 2 g.1.toPowerSeries = 0 ∧
        coeff 3 g.1.toPowerSeries = 0 ∧
          ((coeff 4 g.1.toPowerSeries = 0 ∧
              coeff 5 g.1.toPowerSeries = 0 ∧
                coeff 7 g.1.toPowerSeries = 0) ∨
            (coeff 4 g.1.toPowerSeries = 0 ∧
              coeff 5 g.1.toPowerSeries = 1 ∧
                coeff 7 g.1.toPowerSeries = 1) ∨
            (coeff 4 g.1.toPowerSeries = 1 ∧
              coeff 5 g.1.toPowerSeries = 0 ∧
                coeff 7 g.1.toPowerSeries = 0)) := by
  rw [← exists_sq_principalSubmatrix_seven_iff_zmod_two g]
  constructor
  · rintro ⟨M, hM, hsq⟩
    obtain ⟨ω, hω⟩ := mem_finiteUnitLagrangeSubgroup_iff.mp hM
    refine ⟨ω, ?_⟩
    have hval := congrArg (fun N : Matrix.GeneralLinearGroup (Fin 8) (ZMod 2) ↦
      (N : Matrix (Fin 8) (Fin 8) (ZMod 2))) hsq
    simpa only [Units.val_pow_eq_pow_val, hω, coe_principalGLHom_apply] using hval
  · rintro ⟨ω, hω⟩
    refine ⟨principalGLHom 7 (lagrangeStrict ω),
      mem_finiteUnitLagrangeSubgroup_iff.mpr ⟨ω, coe_principalGLHom_apply 7 (lagrangeStrict ω)⟩,
      Units.ext ?_⟩
    simpa only [Units.val_pow_eq_pow_val, coe_principalGLHom_apply] using hω

/-- Erratum 2 witness for Section 3.2, Proposition 8 (line 657):
1. `g_bad = X + X^4 + X^5 + X^7` satisfies the printed third case `(g₄, g₅, g₇) = (1, 1, 1)`
   yet admits no square root at truncation `7`.
2. `g_good = X + X^4` satisfies the repaired third case `(g₄, g₅, g₇) = (1, 0, 0)` and admits the
   square root `ω = X + X^2` at truncation `7`. -/
theorem erratum_prop_zmod_two_case_three :
    (∃ g_bad : substitutionSubgroup (ZMod 2),
      coeff 2 g_bad.1.toPowerSeries = 0 ∧
        coeff 3 g_bad.1.toPowerSeries = 0 ∧
          coeff 4 g_bad.1.toPowerSeries = 1 ∧
            coeff 5 g_bad.1.toPowerSeries = 1 ∧
              coeff 7 g_bad.1.toPowerSeries = 1 ∧
                ∀ ω : substitutionSubgroup (ZMod 2),
                  (principalSubmatrix 7 (lagrangeStrict ω)) ^ 2 ≠
                    principalSubmatrix 7 (lagrangeStrict g_bad)) ∧
      (∃ g_good : substitutionSubgroup (ZMod 2),
        coeff 2 g_good.1.toPowerSeries = 0 ∧
          coeff 3 g_good.1.toPowerSeries = 0 ∧
            coeff 4 g_good.1.toPowerSeries = 1 ∧
              coeff 5 g_good.1.toPowerSeries = 0 ∧
                coeff 7 g_good.1.toPowerSeries = 0 ∧
                  ∃ ω : substitutionSubgroup (ZMod 2),
                    (principalSubmatrix 7 (lagrangeStrict ω)) ^ 2 =
                      principalSubmatrix 7 (lagrangeStrict g_good)) := by
  let p_bad : (ZMod 2)⟦X⟧ := X + X ^ 4 + X ^ 5 + X ^ 7
  have hbad0 : constantCoeff p_bad = 0 := by simp [p_bad]
  have hbad1 : coeff 1 p_bad = 1 := by simp [p_bad, coeff_X]
  let g_bad : substitutionSubgroup (ZMod 2) := mkStrict p_bad hbad0 hbad1
  let p_good : (ZMod 2)⟦X⟧ := X + X ^ 4
  have hgood0 : constantCoeff p_good = 0 := by simp [p_good]
  have hgood1 : coeff 1 p_good = 1 := by simp [p_good, coeff_X]
  let g_good : substitutionSubgroup (ZMod 2) := mkStrict p_good hgood0 hgood1
  let p_root : (ZMod 2)⟦X⟧ := X + X ^ 2
  have hroot0 : constantCoeff p_root = 0 := by simp [p_root]
  have hroot1 : coeff 1 p_root = 1 := by simp [p_root, coeff_X]
  let ω_root : substitutionSubgroup (ZMod 2) := mkStrict p_root hroot0 hroot1
  refine ⟨⟨g_bad, by simp [g_bad, p_bad, coeff_X], by simp [g_bad, p_bad, coeff_X],
      by simp [g_bad, p_bad, coeff_X], by simp [g_bad, p_bad, coeff_X],
      by simp [g_bad, p_bad, coeff_X], fun ω hω ↦ ?_⟩,
    ⟨g_good, by simp [g_good, p_good, coeff_X], by simp [g_good, p_good, coeff_X],
      by simp [g_good, p_good, coeff_X], by simp [g_good, p_good, coeff_X],
      by simp [g_good, p_good, coeff_X], ω_root, ?_⟩⟩
  · have hiff := (exists_sq_principalSubmatrix_seven_iff_zmod_two g_bad).mp ⟨ω, hω⟩
    have h4 : coeff 4 g_bad.1.toPowerSeries = 1 := by simp [g_bad, p_bad, coeff_X]
    have h5 : coeff 5 g_bad.1.toPowerSeries = 1 := by simp [g_bad, p_bad, coeff_X]
    rcases hiff.2.2 with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, h5', _⟩
    · exact absurd (h4.symm.trans h4') (by decide)
    · exact absurd (h4.symm.trans h4') (by decide)
    · exact absurd (h5.symm.trans h5') (by decide)
  · rw [sq_principalSubmatrix_seven_iff_coeffs]
    have hc2 : coeff 2 ω_root.1.toPowerSeries = 1 := by simp [ω_root, p_root, coeff_X]
    have hc3 : coeff 3 ω_root.1.toPowerSeries = 0 := by simp [ω_root, p_root, coeff_X]
    have hc4 : coeff 4 ω_root.1.toPowerSeries = 0 := by simp [ω_root, p_root, coeff_X]
    have hc5 : coeff 5 ω_root.1.toPowerSeries = 0 := by simp [ω_root, p_root, coeff_X]
    rw [hc2, hc3, hc4, hc5]
    simp [g_good, p_good, coeff_X]

end ZModTwo

end Papers.arxiv_2509_25972
