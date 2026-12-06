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

public import Papers.arxiv_2509_25972.RiordanRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Stabilisers, Conjugacy, and Roots in $\mathcal{A}(\mathbb{K})$ and $\mathcal{R}(\mathbb{K})$

This module formalizes Section 6 of `arXiv:2509.25972v1` on top of
`Papers.arxiv_2509_25972.RiordanRoots`, using standard Lean axioms:

1. **Stabilisers of infinite column vectors (Section 6.1, Theorem 16)**: Powers of an element of
   `unitDiagSubgroup Z` stabilizing `v` also stabilize `v` (`isStabilized_pow_of_isStabilized`);
   every `h : substitutionSubgroup Z` and `v : ℕ → Z` with `v 0 = 1` admits a unique first
   component `d` stabilizing `v` (`existsUnique_d_isStabilized`); and over a URE-group
   `unitDiagSubgroup Z`, roots inherit stabilization (`isStabilized_of_pow_eq_of_hasUniqueRoots`).
2. **Conjugacy equivariance (Section 6.2)**: Conjugation preserves `n`-th roots in any group
   (`pow_eq_conj_iff`, `conjRootsEquiv`), specialized to `substitutionSubgroup Z` and
   `TauCeti.FormalCoordinate Z`.
3. **Roots in $\mathcal{A}(\mathbb{K})$ (Section 6.3, Proposition 17, Corollary 18, Erratum 5)**:
   When `linearCoeff g` is not a root of unity, the recursive series construction yields a unique
   `n`-th root in `FormalCoordinate K` above each `n`-th root of `linearCoeff g`
   (`equivRootsFormalCoordinateOfNotIsOfFinOrder`,
   `exists_pow_eq_formalCoordinate_of_not_isOfFinOrder`, `ncard_roots_formalCoordinate_eq`,
   `ncard_roots_formalCoordinate_eq_nat`). When `g` has finite order over a characteristic-zero
   field, Bochner linearization (`bochnerLinearizer`) conjugates `g` to
   `homothety (linearCoeff g)`, giving existence of `n`-th roots over algebraically closed fields
   (`exists_pow_eq_formalCoordinate_of_isOfFinOrder`), while the cardinality claim fails
   drastically (`erratum_cor_finite_order_infinite_sq_roots_one`,
   `erratum_cor_finite_order_infinite_sq_roots_neg_one`).
4. **The Riordan group $\mathcal{R}(\mathbb{K})$ over a field (Section 6.4, Definition 5)**:
   Connects `RiordanArray K` directly to Definition 5 via `mem_field_riordan_iff`,
   `ofFieldSeries`, and `exists_riordanArray_iff_field`.

## Main declarations

* `isStabilized_pow_of_isStabilized`, `existsUnique_d_isStabilized`,
  `isStabilized_of_pow_eq_of_hasUniqueRoots`.
* `pow_eq_conj_iff`, `conjRootsEquiv`, `pow_eq_conj_iff_substitutionSubgroup`,
  `pow_eq_conj_iff_formalCoordinate`.
* `not_isOfFinOrder_linearCoeff_iff`, `linearCoeff_sum_pow_ne_zero`,
  `existsUnique_pow_eq_formalCoordinate_of_linearCoeff`,
  `equivRootsFormalCoordinateOfNotIsOfFinOrder`,
  `exists_pow_eq_formalCoordinate_of_not_isOfFinOrder`,
  `ncard_roots_formalCoordinate_eq`, `ncard_roots_field_eq`,
  `ncard_roots_formalCoordinate_eq_nat`.
* `bochnerLinearizer`, `bochnerLinearizer_conj_eq`, `exists_conj_homothety_of_isOfFinOrder`,
  `exists_pow_eq_formalCoordinate_of_isOfFinOrder`,
  `erratum_cor_finite_order_infinite_sq_roots_one`,
  `erratum_cor_finite_order_infinite_sq_roots_neg_one`.
* `mem_field_riordan_iff`, `field_riordan_coeff_ne_zero`, `ofFieldSeries`,
  `exists_riordanArray_iff_field`.

## Source correspondence

`arXiv:2509.25972v1`, Section 6:
* Section 6.1, Theorem 16: `isStabilized_pow_of_isStabilized`, `existsUnique_d_isStabilized`,
  `isStabilized_of_pow_eq_of_hasUniqueRoots`.
* Section 6.2: `pow_eq_conj_iff`, `conjRootsEquiv`, `pow_eq_conj_iff_substitutionSubgroup`,
  `pow_eq_conj_iff_formalCoordinate`.
* Section 6.3, Proposition 17: `equivRootsFormalCoordinateOfNotIsOfFinOrder`,
  `exists_pow_eq_formalCoordinate_of_not_isOfFinOrder`, `ncard_roots_formalCoordinate_eq`,
  `ncard_roots_formalCoordinate_eq_nat`.
* Section 6.3, Corollary 18 (existence) and Erratum 5: `bochnerLinearizer`,
  `bochnerLinearizer_conj_eq`, `exists_pow_eq_formalCoordinate_of_isOfFinOrder`,
  `erratum_cor_finite_order_infinite_sq_roots_one`,
  `erratum_cor_finite_order_infinite_sq_roots_neg_one`.
* Section 6.4, Definition 5: `mem_field_riordan_iff`, `ofFieldSeries`,
  `exists_riordanArray_iff_field`.

## Formalization Notes

* In `arXiv:2509.25972v1`, Section 6.3, Corollary 18 (lines 1086–1088) asserts that if `g` has
  finite order in $\mathcal{A}(\mathbb{K})$ over an algebraically closed field $\mathbb{K}$ of
  characteristic zero, then $g$ has as many $n$-th roots in $\mathcal{A}(\mathbb{K})$ as $g_1$ has
  in $\mathbb{K}$. While existence holds via Bochner linearization
  (`exists_pow_eq_formalCoordinate_of_isOfFinOrder`), the root count fails because the
  centralizer of $g_1 X$ in $\mathcal{J}(\mathbb{K})$ can be infinite: for $g(X) = X$
  (`n = 2`), the family $\omega_c(X) = -X / (1 + c X)$ satisfies $\omega_c^{[2]} = X$ with
  $[X^2]\omega_c = c$, giving infinitely many square roots
  (`erratum_cor_finite_order_infinite_sq_roots_one`); and for $g(X) = -X$ (`orderOf g = 2`,
  `n = 2`), conjugating $i X$ by $h_d(X) = X + d X^3$ yields infinitely many square roots with
  $[X^3]\omega_d = 2 i d$ (`erratum_cor_finite_order_infinite_sq_roots_neg_one`), whereas $g_1$
  has only $2$ square roots in $\mathbb{K}$.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries TauCeti TauCeti.FormalCoordinate RiordanArray
open scoped BigOperators

/-! ### Section 6.1: Stabiliser of an Infinite Column Vector (Theorem 16) -/

section Theorem16

variable {Z : Type*} [CommRing Z]

/-- Theorem 16(1): if a unit-diagonal Riordan array `D : unitDiagSubgroup Z` stabilizes `v`,
then `(D ^ n).1` stabilizes `v` for every `n : ℕ` (in particular for every `n ≥ 1`). -/
theorem isStabilized_pow_of_isStabilized {D : unitDiagSubgroup Z} {v : ℕ → Z}
    (h : IsStabilized D.1 v) (n : ℕ) : IsStabilized (D ^ n).1 v := by
  rw [coe_unitDiagSubgroup_pow]
  exact isStabilized_pow h n

/-- Uniqueness for the first component (Theorem 16 proof): for any `h : substitutionSubgroup Z`
and any vector `v : ℕ → Z` with `v 0 = 1`, there exists a unique first series `d` with
`constantCoeff d = 1` such that `R(d, h)` stabilizes `v`. -/
theorem existsUnique_d_isStabilized (h : substitutionSubgroup Z) {v : ℕ → Z} (hv : v 0 = 1) :
    ∃! d : {d : Z⟦X⟧ // constantCoeff d = 1}, IsStabilized (ofUnitDiag d.1 d.2 h).1 v := by
  let V : Z⟦X⟧ := PowerSeries.mk v
  let W : Z⟦X⟧ := V.subst h.1.toPowerSeries
  have hV : constantCoeff V = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hv]
  have hW : constantCoeff W = ((1 : Zˣ) : Z) := by
    dsimp only [W]
    rw [constantCoeff_subst_toPowerSeries, hV, Units.val_one]
  let d0 : Z⟦X⟧ := V * invOfUnit W 1
  have hd0 : constantCoeff d0 = 1 := by
    rw [map_mul, hV, one_mul, constantCoeff_invOfUnit, inv_one, Units.val_one]
  have hW_unit : IsUnit W :=
    isUnit_iff_constantCoeff.mpr (by rw [hW, Units.val_one]; exact isUnit_one)
  refine ⟨⟨d0, hd0⟩, ?_, fun d' hd' ↦ ?_⟩
  · dsimp only
    rw [isStabilized_iff_subst, d_coe_ofUnitDiag, h_coe_ofUnitDiag]
    change d0 * W = V
    dsimp only [d0]
    rw [mul_assoc, invOfUnit_mul W 1 hW, mul_one]
  · dsimp only at hd'
    rw [isStabilized_iff_subst, d_coe_ofUnitDiag, h_coe_ofUnitDiag] at hd'
    apply Subtype.ext
    refine hW_unit.mul_right_cancel ?_
    change d'.1 * W = d0 * W
    dsimp only [d0]
    rw [hd', mul_assoc, invOfUnit_mul W 1 hW, mul_one]

/-- Theorem 16(2): if `unitDiagSubgroup Z` is a URE-group (`HasUniqueRoots`), `v 0 = 1`,
`Rfg` stabilizes `v`, `1 ≤ n`, and `Rαω ^ n = Rfg`, then `Rαω` also stabilizes `v`. -/
theorem isStabilized_of_pow_eq_of_hasUniqueRoots (hURE : HasUniqueRoots (unitDiagSubgroup Z))
    {Rαω Rfg : unitDiagSubgroup Z} {v : ℕ → Z} (hv : v 0 = 1) (hRfg : IsStabilized Rfg.1 v)
    {n : ℕ} (hn : 1 ≤ n) (hpow : Rαω ^ n = Rfg) :
    IsStabilized Rαω.1 v := by
  obtain ⟨αtilde, hαtilde_stab, _⟩ := existsUnique_d_isStabilized (hSubstitution Rαω) hv
  let Rtilde : unitDiagSubgroup Z := ofUnitDiag αtilde.1 αtilde.2 (hSubstitution Rαω)
  have hpow_stab : IsStabilized (Rtilde ^ n).1 v :=
    isStabilized_pow_of_isStabilized hαtilde_stab n
  have hsub_eq : hSubstitution (Rtilde ^ n) = hSubstitution Rfg := by
    rw [hSubstitution_pow, hSubstitution_ofUnitDiag, ← hSubstitution_pow, hpow]
  let dpow : {d : Z⟦X⟧ // constantCoeff d = 1} :=
    ⟨(Rtilde ^ n).1.d, constantCoeff_d_coe_unitDiagSubgroup (Rtilde ^ n)⟩
  let df : {d : Z⟦X⟧ // constantCoeff d = 1} :=
    ⟨Rfg.1.d, constantCoeff_d_coe_unitDiagSubgroup Rfg⟩
  have hdpow_stab : IsStabilized (ofUnitDiag dpow.1 dpow.2 (hSubstitution Rfg)).1 v := by
    rwa [← hsub_eq, ofUnitDiag_d_h]
  have hdf_stab : IsStabilized (ofUnitDiag df.1 df.2 (hSubstitution Rfg)).1 v := by
    rwa [ofUnitDiag_d_h]
  have hd_eq : dpow = df := by
    obtain ⟨_, _, huniq⟩ := existsUnique_d_isStabilized (hSubstitution Rfg) hv
    exact (huniq dpow hdpow_stab).trans (huniq df hdf_stab).symm
  have hRtilde_pow : Rtilde ^ n = Rfg := by
    apply Subtype.ext
    ext1
    · exact congrArg Subtype.val hd_eq
    · have hh := congrArg (fun g : substitutionSubgroup Z ↦ (g : FormalCoordinate Z)) hsub_eq
      simpa only [coe_hSubstitution] using hh
  have hR_eq : Rtilde = Rαω :=
    hURE.pow_left_injective (Nat.one_le_iff_ne_zero.mp hn) (hRtilde_pow.trans hpow.symm)
  rwa [← hR_eq]

end Theorem16

/-! ### Section 6.2: Conjugacy Classes and Equivariance of Roots -/

section Conjugacy

/-- Conjugacy equivariance of `n`-th powers in any group:
`(h * ω * h⁻¹) ^ n = h * g * h⁻¹ ↔ ω ^ n = g`. -/
theorem pow_eq_conj_iff {G : Type*} [Group G] (h ω g : G) (n : ℕ) :
    (h * ω * h⁻¹) ^ n = h * g * h⁻¹ ↔ ω ^ n = g := by
  rw [conj_pow, mul_right_cancel_iff, mul_left_cancel_iff]

/-- Conjugation by `h` defines a bijection between the `n`-th roots of `g` and the `n`-th roots of
`h * g * h⁻¹` in any group. -/
def conjRootsEquiv {G : Type*} [Group G] (h g : G) (n : ℕ) :
    {ω : G // ω ^ n = g} ≃ {ψ : G // ψ ^ n = h * g * h⁻¹} where
  toFun ω := ⟨h * ω.1 * h⁻¹, (pow_eq_conj_iff h ω.1 g n).mpr ω.2⟩
  invFun ψ :=
    ⟨h⁻¹ * ψ.1 * h, by
      have hψ := (pow_eq_conj_iff h (h⁻¹ * ψ.1 * h) g n).mp
      rw [show h * (h⁻¹ * ψ.1 * h) * h⁻¹ = ψ.1 by group] at hψ
      exact hψ ψ.2⟩
  left_inv ω := by ext; group
  right_inv ψ := by ext; group

@[simp]
theorem conjRootsEquiv_apply {G : Type*} [Group G] (h g : G) (n : ℕ)
    (ω : {ω : G // ω ^ n = g}) :
    (conjRootsEquiv h g n ω : G) = h * ω.1 * h⁻¹ := by
  unfold conjRootsEquiv
  rfl

@[simp]
theorem conjRootsEquiv_symm_apply {G : Type*} [Group G] (h g : G) (n : ℕ)
    (ψ : {ψ : G // ψ ^ n = h * g * h⁻¹}) :
    ((conjRootsEquiv h g n).symm ψ : G) = h⁻¹ * ψ.1 * h := by
  unfold conjRootsEquiv
  rfl

/-- Conjugacy equivariance of `n`-th roots in `substitutionSubgroup Z`. -/
theorem pow_eq_conj_iff_substitutionSubgroup {Z : Type*} [CommRing Z]
    (h ω g : substitutionSubgroup Z) (n : ℕ) :
    (h * ω * h⁻¹) ^ n = h * g * h⁻¹ ↔ ω ^ n = g :=
  pow_eq_conj_iff h ω g n

/-- Conjugacy equivariance of `n`-th roots in `TauCeti.FormalCoordinate Z`. -/
theorem pow_eq_conj_iff_formalCoordinate {Z : Type*} [CommRing Z]
    (h ω g : FormalCoordinate Z) (n : ℕ) :
    (h * ω * h⁻¹) ^ n = h * g * h⁻¹ ↔ ω ^ n = g :=
  pow_eq_conj_iff h ω g n

end Conjugacy

/-! ### Section 6.3: Roots in $\mathcal{A}(\mathbb{K})$ (Proposition 17) -/

section FormalCoordinateNonRootOfUnity

private theorem coeff_subst_sub_coeff_subst_of_agree {R : Type*} [CommRing R] {f A B : R⟦X⟧}
    {k : ℕ} (hk : 2 ≤ k) (hf0 : constantCoeff f = 0) (hA0 : constantCoeff A = 0)
    (hB0 : constantCoeff B = 0) (hagree : ∀ r < k, coeff r B = coeff r A) :
    (∀ i < k, coeff i (f.subst B) = coeff i (f.subst A)) ∧
      coeff k (f.subst B) = coeff k (f.subst A) + coeff 1 f * (coeff k B - coeff k A) := by
  have hdvd_BA : X ^ k ∣ B - A :=
    X_pow_dvd_iff.mpr fun r hr ↦ by rw [map_sub, hagree r hr, sub_self]
  have hXA : X ∣ A := X_dvd_iff.mpr hA0
  have hXB : X ∣ B := X_dvd_iff.mpr hB0
  have hpow_dvd : ∀ m : ℕ, 2 ≤ m → X ^ (k + 1) ∣ B ^ m - A ^ m := by
    intro m hm
    have hsum : X ∣ ∑ s ∈ Finset.range m, B ^ s * A ^ (m - 1 - s) := by
      refine Finset.dvd_sum fun s _ ↦ ?_
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact dvd_mul_of_dvd_right (dvd_trans hXA (dvd_pow_self A (by omega))) _
      · exact dvd_mul_of_dvd_left (dvd_trans hXB (dvd_pow_self B (by omega))) _
    rw [pow_succ', ← geom_sum₂_mul B A m]
    exact mul_dvd_mul hsum hdvd_BA
  have hcoeff_pow_eq : ∀ (i m : ℕ), i ≤ k → 2 ≤ m → coeff i (B ^ m) = coeff i (A ^ m) := by
    intro i m hik hm
    have hc := (X_pow_dvd_iff.mp (hpow_dvd m hm)) i (Nat.lt_succ_of_le hik)
    rwa [map_sub, sub_eq_zero] at hc
  have hdiff_eq : ∀ i : ℕ, i ≤ k →
      coeff i (f.subst B) - coeff i (f.subst A) =
        ∑ m ∈ Finset.range (i + 1), coeff m f * (coeff i (B ^ m) - coeff i (A ^ m)) := by
    intro i _
    rw [coeff_subst_eq_sum_range f hB0 i, coeff_subst_eq_sum_range f hA0 i,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [smul_eq_mul, mul_sub]
  refine ⟨fun i hik ↦ sub_eq_zero.mp ?_, eq_add_of_sub_eq' ?_⟩
  · rw [hdiff_eq i (le_of_lt hik)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases m with _ | _ | m
    · simp
    · rw [pow_one, pow_one, hagree i hik, sub_self, mul_zero]
    · rw [hcoeff_pow_eq i (m + 2) (le_of_lt hik) (by omega), sub_self, mul_zero]
  · rw [hdiff_eq k le_rfl, Finset.sum_eq_single 1]
    · rw [pow_one, pow_one]
    · intro m _ hm1
      rcases m with _ | _ | m
      · rw [coeff_zero_eq_constantCoeff_apply, hf0, zero_mul]
      · exact absurd rfl hm1
      · rw [hcoeff_pow_eq k (m + 2) le_rfl (by omega), sub_self, mul_zero]
    · intro hk1
      exfalso
      exact hk1 (Finset.mem_range.mpr (by omega))

private theorem coeff_pow_formalCoordinate_step {R : Type*} [CommRing R]
    {φ ψ : FormalCoordinate R} {k : ℕ} (hk : 2 ≤ k)
    (hagree : ∀ r < k, coeff r ψ.toPowerSeries = coeff r φ.toPowerSeries) (n : ℕ) :
    (∀ r < k, coeff r (ψ ^ n).toPowerSeries = coeff r (φ ^ n).toPowerSeries) ∧
      coeff k (ψ ^ n).toPowerSeries =
        coeff k (φ ^ n).toPowerSeries +
          (coeff k ψ.toPowerSeries - coeff k φ.toPowerSeries) *
            ∑ j ∈ Finset.range n, coeff 1 φ.toPowerSeries ^ (n - 1 + j * (k - 1)) := by
  let u : R := coeff 1 φ.toPowerSeries
  let c : R := coeff k ψ.toPowerSeries - coeff k φ.toPowerSeries
  have h1ψ : coeff 1 ψ.toPowerSeries = u := hagree 1 (by omega)
  induction n with
  | zero =>
      simp
  | succ n ih =>
      obtain ⟨ih_lt, ih_k⟩ := ih
      let A : R⟦X⟧ := (φ ^ n).toPowerSeries
      let B : R⟦X⟧ := (ψ ^ n).toPowerSeries
      have hA0 : constantCoeff A = 0 := (φ ^ n).constantCoeff_toPowerSeries
      have hB0 : constantCoeff B = 0 := (ψ ^ n).constantCoeff_toPowerSeries
      have h1B : coeff 1 B = u ^ n := by
        have hlin : (linearCoeff (ψ ^ n) : R) = (linearCoeff ψ : R) ^ n := by
          rw [map_pow, Units.val_pow_eq_pow_val]
        simpa only [val_linearCoeff, h1ψ] using hlin
      have hdvd_ψφ : X ^ k ∣ ψ.toPowerSeries - φ.toPowerSeries :=
        X_pow_dvd_iff.mpr fun r hr ↦ by rw [map_sub, hagree r hr, sub_self]
      have hord_ψφ : (k : ℕ∞) ≤ (ψ.toPowerSeries - φ.toPowerSeries).order :=
        nat_le_order _ k fun r hr ↦ by rw [map_sub, hagree r hr, sub_self]
      have hsub1 : (∀ r < k, coeff r ((ψ.toPowerSeries - φ.toPowerSeries).subst B) = 0) ∧
          coeff k ((ψ.toPowerSeries - φ.toPowerSeries).subst B) = c * u ^ (n * k) := by
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · exact X_pow_dvd_iff.mp (X_pow_dvd_subst hB0 hdvd_ψφ) r hr
        · rw [coeff_subst_eq_mul_pow hB0 hord_ψφ, Algebra.algebraMap_self_apply, map_sub, h1B,
            ← pow_mul]
      obtain ⟨hsub2_lt, hsub2_k⟩ :=
        coeff_subst_sub_coeff_subst_of_agree hk φ.constantCoeff_toPowerSeries hA0 hB0 ih_lt
      have hsplit : ∀ r : ℕ,
          coeff r (ψ ^ (n + 1)).toPowerSeries =
            coeff r ((ψ.toPowerSeries - φ.toPowerSeries).subst B) +
              coeff r (φ.toPowerSeries.subst B) := by
        intro r
        rw [pow_succ', toPowerSeries_mul, ← map_add,
          ← subst_add (HasSubst.of_constantCoeff_zero' hB0), sub_add_cancel]
      have hφ_succ : (φ ^ (n + 1)).toPowerSeries = φ.toPowerSeries.subst A := by
        rw [pow_succ', toPowerSeries_mul]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · rw [hsplit r, hsub1.1 r hr, zero_add, hsub2_lt r hr, ← hφ_succ]
      · rw [hsplit k, hsub1.2, hsub2_k, ← hφ_succ, ih_k, add_sub_cancel_left]
        have hsum_step :
            u ^ (n * k) + u * ∑ j ∈ Finset.range n, u ^ (n - 1 + j * (k - 1)) =
              ∑ j ∈ Finset.range (n + 1), u ^ (n + j * (k - 1)) := by
          rcases n with _ | m
          · simp
          · have hmul : u * ∑ j ∈ Finset.range (m + 1), u ^ (m + j * (k - 1)) =
                ∑ j ∈ Finset.range (m + 1), u ^ (m + 1 + j * (k - 1)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← _root_.pow_succ', show m + j * (k - 1) + 1 = m + 1 + j * (k - 1) by omega]
            have hexp : (m + 1) * k = m + 1 + (m + 1) * (k - 1) := by
              calc
                (m + 1) * k = (m + 1) * (1 + (k - 1)) := by congr 1; omega
                _ = m + 1 + (m + 1) * (k - 1) := by ring
            simp only [Nat.add_sub_cancel] at hmul ⊢
            rw [hmul, hexp, add_comm]
            conv_rhs => rw [Finset.sum_range_succ]
        rw [Nat.add_sub_cancel, ← hsum_step]
        ring

/-- Equivalence characterizing when `linearCoeff g` does not have finite order. -/
theorem not_isOfFinOrder_linearCoeff_iff {K : Type*} [Field K] (g : FormalCoordinate K) :
    ¬ IsOfFinOrder (linearCoeff g) ↔ ∀ m : ℕ, 1 ≤ m → coeff 1 g.toPowerSeries ^ m ≠ 1 := by
  rw [isOfFinOrder_iff_pow_eq_one]
  push Not
  refine ⟨fun h m hm hpow ↦ h m hm (Units.ext ?_), fun h m hm hpow ↦ ?_⟩
  · simpa only [Units.val_pow_eq_pow_val, val_linearCoeff, Units.val_one] using hpow
  · have hval := congrArg Units.val hpow
    simp only [Units.val_pow_eq_pow_val, val_linearCoeff, Units.val_one] at hval
    exact h m hm hval

/-- If `linearCoeff g` is not a root of unity and `u ^ n = linearCoeff g`, then the
linear coefficient multiplier `∑ j ∈ Finset.range n, (u : K) ^ (j * (k - 1))` is nonzero for every
`k ≥ 2`. -/
theorem linearCoeff_sum_pow_ne_zero {K : Type*} [Field K] {g : FormalCoordinate K}
    (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} {u : Kˣ}
    (hu : u ^ n = linearCoeff g) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range n, (u : K) ^ (j * (k - 1)) ≠ 0 := by
  intro hzero
  have hmul :
      (∑ j ∈ Finset.range n, ((u : K) ^ (k - 1)) ^ j) * ((u : K) ^ (k - 1) - 1) =
        ((u : K) ^ (k - 1)) ^ n - 1 := geom_sum_mul ((u : K) ^ (k - 1)) n
  have hsum_eq : (∑ j ∈ Finset.range n, ((u : K) ^ (k - 1)) ^ j) = 0 := by
    simpa only [← pow_mul, mul_comm (k - 1)] using hzero
  rw [hsum_eq, zero_mul, eq_comm, sub_eq_zero, ← pow_mul, mul_comm (k - 1) n, pow_mul,
    ← Units.val_pow_eq_pow_val, hu, val_linearCoeff] at hmul
  exact (not_isOfFinOrder_linearCoeff_iff g).mp hg (k - 1) (by omega) hmul

private theorem shifted_sum_pow_ne_zero {K : Type*} [Field K] {g : FormalCoordinate K}
    (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} {u : Kˣ}
    (hu : u ^ n = linearCoeff g) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range n, (u : K) ^ (n - 1 + j * (k - 1)) ≠ 0 := by
  have hfac :
      ∑ j ∈ Finset.range n, (u : K) ^ (n - 1 + j * (k - 1)) =
        (u : K) ^ (n - 1) * ∑ j ∈ Finset.range n, (u : K) ^ (j * (k - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero _ u.ne_zero) (linearCoeff_sum_pow_ne_zero hg hu hk)

private noncomputable def coordRootApprox {K : Type*} [Field K] (g : FormalCoordinate K)
    (n : ℕ) (u : Kˣ) : ℕ → FormalCoordinate K
  | 0 => homothety u
  | 1 => homothety u
  | m + 2 =>
      let k := m + 2
      let ψ := coordRootApprox g n u (m + 1)
      let den := ∑ j ∈ Finset.range n, (u : K) ^ (n - 1 + j * (k - 1))
      let c := (coeff k g.toPowerSeries - coeff k (ψ ^ n).toPowerSeries) * den⁻¹
      { toPowerSeries :=
          PowerSeries.mk fun i ↦
            if i = k then coeff k ψ.toPowerSeries + c else coeff i ψ.toPowerSeries
        constantCoeff_toPowerSeries := by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            coeff_zero_eq_constantCoeff_apply]
          exact ψ.constantCoeff_toPowerSeries
        isUnit_coeff_one := by
          rw [coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          exact ψ.isUnit_coeff_one }

private theorem linearCoeff_coordRootApprox {K : Type*} [Field K] (g : FormalCoordinate K)
    (n : ℕ) (u : Kˣ) (m : ℕ) : linearCoeff (coordRootApprox g n u m) = u := by
  induction m with
  | zero => exact linearCoeff_homothety u
  | succ m ih =>
      rcases m with _ | m
      · exact linearCoeff_homothety u
      · apply Units.ext
        have hval := congrArg Units.val ih
        rw [val_linearCoeff, coordRootApprox, coeff_mk,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        simpa only [val_linearCoeff] using hval

private theorem coeff_coordRootApprox_eq_of_le {K : Type*} [Field K] (g : FormalCoordinate K)
    (n : ℕ) (u : Kˣ) {i m : ℕ} (him : i ≤ m) :
    coeff i (coordRootApprox g n u m).toPowerSeries =
      coeff i (coordRootApprox g n u i).toPowerSeries := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [← ih]
      rcases m with _ | m
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [coordRootApprox, coordRootApprox]
      · rw [coordRootApprox, coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private theorem coeff_pow_coordRootApprox_spec {K : Type*} [Field K] {g : FormalCoordinate K}
    (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} {u : Kˣ}
    (hu : u ^ n = linearCoeff g) (m : ℕ) :
    ∀ i ≤ m, coeff i ((coordRootApprox g n u m) ^ n).toPowerSeries = coeff i g.toPowerSeries := by
  induction m with
  | zero =>
      intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      simp
  | succ m ih =>
      rcases m with _ | m
      · intro i hi
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · simp
        · have hlin : linearCoeff ((coordRootApprox g n u 1) ^ n) = linearCoeff g := by
            rw [map_pow, linearCoeff_coordRootApprox, hu]
          have hval := congrArg Units.val hlin
          simpa only [val_linearCoeff] using hval
      · let k := m + 2
        let ψ := coordRootApprox g n u (m + 1)
        let φ := coordRootApprox g n u (m + 2)
        have hagree : ∀ r < k, coeff r φ.toPowerSeries = coeff r ψ.toPowerSeries := by
          intro r hr
          dsimp only [φ]
          rw [coordRootApprox, coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        have hstep := coeff_pow_formalCoordinate_step (by omega : 2 ≤ k) hagree n
        intro i hi
        rcases lt_or_eq_of_le hi with hik | rfl
        · rw [hstep.1 i hik]
          exact ih i (Nat.lt_succ_iff.mp hik)
        · rw [hstep.2]
          have hc : coeff k φ.toPowerSeries - coeff k ψ.toPowerSeries =
              (coeff k g.toPowerSeries - coeff k (ψ ^ n).toPowerSeries) *
                (∑ j ∈ Finset.range n, (u : K) ^ (n - 1 + j * (k - 1)))⁻¹ := by
            dsimp only [φ]
            rw [coordRootApprox, coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              add_sub_cancel_left]
          have h1ψ : coeff 1 ψ.toPowerSeries = (u : K) := by
            have h := congrArg Units.val (linearCoeff_coordRootApprox g n u (m + 1))
            simpa only [val_linearCoeff] using h
          have hden : ∑ j ∈ Finset.range n, (u : K) ^ (n - 1 + j * (k - 1)) ≠ 0 :=
            shifted_sum_pow_ne_zero hg hu (by omega : 2 ≤ k)
          rw [hc, h1ψ, mul_assoc, inv_mul_cancel₀ hden, mul_one, add_sub_cancel]

/-- **Proposition 17 (existence and uniqueness for a fixed root of `g₁`)**: over a field `K`,
if `linearCoeff g` is not a root of unity and `u : Kˣ` satisfies `u ^ n = linearCoeff g`, then
there exists a unique `ω : FormalCoordinate K` satisfying `ω ^ n = g` and `linearCoeff ω = u`. -/
theorem existsUnique_pow_eq_formalCoordinate_of_linearCoeff {K : Type*} [Field K]
    {g : FormalCoordinate K} (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ}
    {u : Kˣ} (hu : u ^ n = linearCoeff g) :
    ∃! ω : FormalCoordinate K, ω ^ n = g ∧ linearCoeff ω = u := by
  let ω : FormalCoordinate K :=
    { toPowerSeries := PowerSeries.mk fun k ↦ coeff k (coordRootApprox g n u k).toPowerSeries
      constantCoeff_toPowerSeries := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
        exact (coordRootApprox g n u 0).constantCoeff_toPowerSeries
      isUnit_coeff_one := by
        rw [coeff_mk]
        exact (coordRootApprox g n u 1).isUnit_coeff_one }
  have hcoeff_ω (k : ℕ) :
      coeff k ω.toPowerSeries = coeff k (coordRootApprox g n u k).toPowerSeries := by
    rw [coeff_mk]
  have hlin_ω : linearCoeff ω = u := by
    apply Units.ext
    rw [val_linearCoeff, hcoeff_ω 1]
    simpa only [val_linearCoeff] using congrArg Units.val (linearCoeff_coordRootApprox g n u 1)
  have hpow_ω : ω ^ n = g := by
    apply FormalCoordinate.ext
    ext k
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hk2) with rfl | rfl
      · simp
      · have hlin : linearCoeff (ω ^ n) = linearCoeff g := by
          rw [map_pow, hlin_ω, hu]
        simpa only [val_linearCoeff] using congrArg Units.val hlin
    · let ψ := coordRootApprox g n u k
      have hagree : ∀ r < k + 1, coeff r ω.toPowerSeries = coeff r ψ.toPowerSeries := by
        intro r hr
        rw [hcoeff_ω r]
        exact (coeff_coordRootApprox_eq_of_le g n u (Nat.lt_succ_iff.mp hr)).symm
      have hstep := coeff_pow_formalCoordinate_step (by omega : 2 ≤ k + 1) hagree n
      rw [hstep.1 k (Nat.lt_succ_self k)]
      exact coeff_pow_coordRootApprox_spec hg hu k k le_rfl
  refine ⟨ω, ⟨hpow_ω, hlin_ω⟩, fun ω' ⟨hpow', hlin'⟩ ↦ ?_⟩
  apply FormalCoordinate.ext
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp
      · have hval := congrArg Units.val (hlin'.trans hlin_ω.symm)
        simpa only [val_linearCoeff] using hval
      · have hagree : ∀ r < k + 2, coeff r ω'.toPowerSeries = coeff r ω.toPowerSeries :=
          fun r hr ↦ ih r hr
        have hstep := coeff_pow_formalCoordinate_step (by omega : 2 ≤ k + 2) hagree n
        have heq := congrArg (fun φ : FormalCoordinate K ↦ coeff (k + 2) φ.toPowerSeries)
          (hpow'.trans hpow_ω.symm)
        rw [hstep.2] at heq
        rcases mul_eq_zero.mp (add_eq_left.mp heq) with hdiff | hsum
        · exact sub_eq_zero.mp hdiff
        · exfalso
          have h1ω : coeff 1 ω.toPowerSeries = (u : K) := by
            simpa only [val_linearCoeff] using congrArg Units.val hlin_ω
          rw [h1ω] at hsum
          exact shifted_sum_pow_ne_zero hg hu (by omega : 2 ≤ k + 2) hsum

/-- **Proposition 17 (explicit bijection of roots)**: when `linearCoeff g` is not a root of unity
and `1 ≤ n`, taking the linear coefficient defines a bijection between the `n`-th roots of `g` in
`TauCeti.FormalCoordinate K` and the `n`-th roots of `coeff 1 g.toPowerSeries` in `K`. -/
noncomputable def equivRootsFormalCoordinateOfNotIsOfFinOrder {K : Type*} [Field K]
    {g : FormalCoordinate K} (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} (hn : 1 ≤ n) :
    {ω : FormalCoordinate K // ω ^ n = g} ≃ {u : K // u ^ n = coeff 1 g.toPowerSeries} where
  toFun ω :=
    ⟨coeff 1 ω.1.toPowerSeries, by
      have hlin := congrArg (fun φ : FormalCoordinate K ↦ (linearCoeff φ : K)) ω.2
      simpa only [map_pow, Units.val_pow_eq_pow_val, val_linearCoeff] using hlin⟩
  invFun u :=
    let hu0 : u.1 ≠ 0 := by
      intro h0
      have hpow : coeff 1 g.toPowerSeries = 0 := by
        rw [← u.2, h0, zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
      exact g.isUnit_coeff_one.ne_zero hpow
    let uUnit : Kˣ := Units.mk0 u.1 hu0
    have hu_pow : uUnit ^ n = linearCoeff g := Units.ext (by
      dsimp only [uUnit]
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, val_linearCoeff] using u.2)
    let h := existsUnique_pow_eq_formalCoordinate_of_linearCoeff hg hu_pow
    ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩
  left_inv ω := by
    dsimp only
    set u := coeff 1 ω.1.toPowerSeries
    have hu0 : u ≠ 0 := ω.1.isUnit_coeff_one.ne_zero
    let uUnit : Kˣ := Units.mk0 u hu0
    have hu_pow : uUnit ^ n = linearCoeff g := Units.ext (by
      dsimp only [uUnit]
      have hlin := congrArg (fun φ : FormalCoordinate K ↦ (linearCoeff φ : K)) ω.2
      simpa only [map_pow, Units.val_pow_eq_pow_val, val_linearCoeff, Units.val_mk0] using hlin)
    have huniq := existsUnique_pow_eq_formalCoordinate_of_linearCoeff hg hu_pow
    apply Subtype.ext
    exact ((Classical.choose_spec huniq).2 ω.1 ⟨ω.2, Units.ext (val_linearCoeff ω.1)⟩).symm
  right_inv u := by
    dsimp only
    set hu0 : u.1 ≠ 0 := by
      intro h0
      have hpow : coeff 1 g.toPowerSeries = 0 := by
        rw [← u.2, h0, zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
      exact g.isUnit_coeff_one.ne_zero hpow
    let uUnit : Kˣ := Units.mk0 u.1 hu0
    have hu_pow : uUnit ^ n = linearCoeff g := Units.ext (by
      dsimp only [uUnit]
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, val_linearCoeff] using u.2)
    have huniq := existsUnique_pow_eq_formalCoordinate_of_linearCoeff hg hu_pow
    apply Subtype.ext
    have hlin := congrArg Units.val (Classical.choose_spec huniq).1.2
    dsimp only [uUnit] at hlin
    simpa only [val_linearCoeff, Units.val_mk0] using hlin

/-- **Proposition 17 (existence)**: over an algebraically closed field `K`, if `linearCoeff g` is
not a root of unity and `1 ≤ n`, then `g` admits an `n`-th compositional root in
`TauCeti.FormalCoordinate K`. -/
theorem exists_pow_eq_formalCoordinate_of_not_isOfFinOrder {K : Type*} [Field K] [IsAlgClosed K]
    {g : FormalCoordinate K} (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ω : FormalCoordinate K, ω ^ n = g := by
  obtain ⟨u, hu⟩ :=
    IsAlgClosed.exists_pow_nat_eq (coeff 1 g.toPowerSeries) (n := n) (by omega)
  exact ⟨(equivRootsFormalCoordinateOfNotIsOfFinOrder hg hn).symm ⟨u, hu⟩,
    ((equivRootsFormalCoordinateOfNotIsOfFinOrder hg hn).symm ⟨u, hu⟩).2⟩

/-- **Proposition 17 (cardinality equivalence)**: when `linearCoeff g` is not a root of unity and
`1 ≤ n`, the number of `n`-th roots of `g` in `TauCeti.FormalCoordinate K` equals the number of
`n`-th roots of `coeff 1 g.toPowerSeries` in `K`. -/
theorem ncard_roots_formalCoordinate_eq {K : Type*} [Field K] {g : FormalCoordinate K}
    (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {ω : FormalCoordinate K // ω ^ n = g} =
      Nat.card {u : K // u ^ n = coeff 1 g.toPowerSeries} :=
  Nat.card_congr (equivRootsFormalCoordinateOfNotIsOfFinOrder hg hn)

/-- Over an algebraically closed field `K` of characteristic zero, every nonzero `a : K` has
exactly `n` roots of order `n` (`1 ≤ n`). -/
theorem ncard_roots_field_eq {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {a : K}
    (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {u : K // u ^ n = a} = n := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a (n := n) (by omega)
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp hn)] at hα
    exact ha hα.symm
  let e : rootsOfUnity n K ≃ {u : K // u ^ n = a} :=
    { toFun := fun ζ ↦ ⟨(ζ.1 : K) * α, by
        have hζ := congrArg Units.val ((mem_rootsOfUnity n ζ.1).mp ζ.2)
        rw [Units.val_pow_eq_pow_val, Units.val_one] at hζ
        rw [mul_pow, hζ, one_mul, hα]⟩
      invFun := fun u ↦
        let hu0 : u.1 ≠ 0 := by
          intro h0
          have hu2 := u.2
          rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp hn)] at hu2
          exact ha hu2.symm
        ⟨Units.mk0 (u.1 * α⁻¹) (mul_ne_zero hu0 (inv_ne_zero hα0)),
          (mem_rootsOfUnity n _).mpr (Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow, u.2,
              hα, mul_inv_cancel₀ ha]))⟩
      left_inv := fun ζ ↦ by
        apply Subtype.ext
        apply Units.ext
        simp [mul_inv_cancel_right₀ hα0]
      right_inv := fun u ↦ by
        apply Subtype.ext
        simp [inv_mul_cancel_right₀ hα0] }
  have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  rw [← Nat.card_congr e, IsAlgClosed.natCard_rootsOfUnity K (by omega)]

/-- **Proposition 17 (root count `= n`)**: over an algebraically closed field `K` of
characteristic zero, if `linearCoeff g` is not a root of unity and `1 ≤ n`, then `g` has exactly
`n` roots of order `n` in `TauCeti.FormalCoordinate K`. -/
theorem ncard_roots_formalCoordinate_eq_nat {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {g : FormalCoordinate K} (hg : ¬ IsOfFinOrder (linearCoeff g)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {ω : FormalCoordinate K // ω ^ n = g} = n := by
  rw [ncard_roots_formalCoordinate_eq hg hn, ncard_roots_field_eq g.isUnit_coeff_one.ne_zero hn]

end FormalCoordinateNonRootOfUnity

/-! ### Section 6.3: Finite-Order Elements, Bochner Linearization, Corollary 18 & Erratum 5 -/

section FiniteOrderAndErratum

/-- The Bochner linearizer in `substitutionSubgroup K` of a finite-order formal coordinate `g`
over a field `K` of characteristic zero:
$h(X) = \frac{1}{m} \sum_{j=0}^{m-1} g_1^{-j} g^{[j]}(X)$, where $m = \mathrm{orderOf}(g)$ and
$g_1 = \mathrm{linearCoeff}(g)$. -/
noncomputable def bochnerLinearizer {K : Type*} [Field K] [CharZero K] (g : FormalCoordinate K)
    (hg : IsOfFinOrder g) : substitutionSubgroup K :=
  let m := orderOf g
  let g₁ : K := linearCoeff g
  let hSeries : K⟦X⟧ := (m : K)⁻¹ • ∑ j ∈ Finset.range m, (g₁⁻¹) ^ j • (g ^ j).toPowerSeries
  mkStrict hSeries
    (by
      dsimp only [hSeries]
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, map_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [coeff_smul, coeff_zero_eq_constantCoeff_apply, (g ^ j).constantCoeff_toPowerSeries,
        smul_zero])
    (by
      have hm_pos : 0 < m := hg.orderOf_pos
      have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hterm : ∀ j ∈ Finset.range m,
          coeff 1 ((g₁⁻¹) ^ j • (g ^ j).toPowerSeries) = 1 := by
        intro j _
        have hgj : coeff 1 (g ^ j).toPowerSeries = g₁ ^ j := by
          dsimp only [g₁]
          rw [← val_linearCoeff]
          have h := congrArg Units.val (map_pow linearCoeff g j)
          simpa only [Units.val_pow_eq_pow_val] using h
        rw [coeff_smul, hgj, smul_eq_mul, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero j (linearCoeff g).ne_zero)]
      dsimp only [hSeries]
      rw [coeff_smul, map_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ hm_ne])

/-- Unfolding identity for `bochnerLinearizer`. -/
theorem bochnerLinearizer_def {K : Type*} [Field K] [CharZero K] (g : FormalCoordinate K)
    (hg : IsOfFinOrder g) :
    (bochnerLinearizer g hg).1.toPowerSeries =
      ((orderOf g : K)⁻¹) •
        ∑ j ∈ Finset.range (orderOf g),
          (((linearCoeff g : K)⁻¹) ^ j) • (g ^ j).toPowerSeries := by
  rw [bochnerLinearizer, toPowerSeries_coe_mkStrict]

/-- **Bochner linearization (commutation form)**: for any finite-order `g : FormalCoordinate K`
over a characteristic-zero field,
`(bochnerLinearizer g hg).1 * g = homothety (linearCoeff g) * (bochnerLinearizer g hg).1`. -/
theorem bochnerLinearizer_mul_eq {K : Type*} [Field K] [CharZero K] (g : FormalCoordinate K)
    (hg : IsOfFinOrder g) :
    (bochnerLinearizer g hg).1 * g = homothety (linearCoeff g) * (bochnerLinearizer g hg).1 := by
  let m := orderOf g
  let g₁ := linearCoeff g
  have hm_pos : 0 < m := hg.orderOf_pos
  have hg_pow : g ^ m = 1 := pow_orderOf_eq_one g
  have hg₁_pow : (g₁ : K) ^ m = 1 := by
    have h := congrArg Units.val (map_pow linearCoeff g m)
    rw [hg_pow, map_one, Units.val_one, Units.val_pow_eq_pow_val] at h
    exact h.symm
  have hinv_last : ((g₁ : K)⁻¹) ^ (m - 1) = (g₁ : K) := by
    have hmul : ((g₁ : K)⁻¹) ^ (m - 1) * (g₁ : K)⁻¹ = 1 := by
      rw [← pow_succ, show m - 1 + 1 = m by omega, inv_pow, hg₁_pow, inv_one]
    exact eq_of_mul_inv_eq_one hmul
  apply FormalCoordinate.ext
  rw [toPowerSeries_mul, ← g.substAlgEquiv_apply, bochnerLinearizer_def, map_smul, map_sum,
    toPowerSeries_mul, ← (bochnerLinearizer g hg).1.substAlgEquiv_apply, toPowerSeries_homothety,
    map_smul, substAlgEquiv_X, bochnerLinearizer_def, smul_smul, mul_comm (g₁ : K) _,
    ← smul_smul]
  conv_rhs => rw [Finset.smul_sum]
  refine congrArg ((m : K)⁻¹ • ·) ?_
  have hL :
      ∑ j ∈ Finset.range m,
          g.substAlgEquiv (((g₁ : K)⁻¹) ^ j • (g ^ j).toPowerSeries) =
        ∑ j ∈ Finset.range (m - 1),
            ((g₁ : K)⁻¹) ^ j • (g ^ (j + 1)).toPowerSeries + (g₁ : K) • X := by
    have hterm : ∀ j ∈ Finset.range m,
        g.substAlgEquiv (((g₁ : K)⁻¹) ^ j • (g ^ j).toPowerSeries) =
          ((g₁ : K)⁻¹) ^ j • (g ^ (j + 1)).toPowerSeries := by
      intro j _
      rw [map_smul, g.substAlgEquiv_apply, ← toPowerSeries_mul, ← pow_succ]
    rw [Finset.sum_congr rfl hterm, show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
      show m - 1 + 1 = m by omega, hg_pow, toPowerSeries_one, hinv_last]
  have hR :
      ∑ j ∈ Finset.range m,
          (g₁ : K) • (((g₁ : K)⁻¹) ^ j • (g ^ j).toPowerSeries) =
        ∑ j ∈ Finset.range (m - 1),
            ((g₁ : K)⁻¹) ^ j • (g ^ (j + 1)).toPowerSeries + (g₁ : K) • X := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ', pow_zero, pow_zero, one_smul,
      toPowerSeries_one]
    refine congrArg (· + (g₁ : K) • X) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [smul_smul, pow_succ', mul_inv_cancel_left₀ g₁.ne_zero]
  exact hL.trans hR.symm

/-- **Bochner linearization (conjugacy form)**: for any finite-order `g : FormalCoordinate K` over
a field `K` of characteristic zero,
`(bochnerLinearizer g hg).1 * g * (bochnerLinearizer g hg).1⁻¹ = homothety (linearCoeff g)`. -/
theorem bochnerLinearizer_conj_eq {K : Type*} [Field K] [CharZero K] (g : FormalCoordinate K)
    (hg : IsOfFinOrder g) :
    (bochnerLinearizer g hg).1 * g * (bochnerLinearizer g hg).1⁻¹ =
      homothety (linearCoeff g) := by
  rw [bochnerLinearizer_mul_eq g hg, mul_inv_cancel_right]

/-- Every finite-order formal coordinate over a field of characteristic zero is conjugate via an
element of `substitutionSubgroup K` to its linear part `homothety (linearCoeff g)`. -/
theorem exists_conj_homothety_of_isOfFinOrder {K : Type*} [Field K] [CharZero K]
    {g : FormalCoordinate K} (hg : IsOfFinOrder g) :
    ∃ h : substitutionSubgroup K, h.1 * g * h.1⁻¹ = homothety (linearCoeff g) :=
  ⟨bochnerLinearizer g hg, bochnerLinearizer_conj_eq g hg⟩

/-- **Repaired Corollary 18 (existence)**: over an algebraically closed field `K` of
characteristic zero, every finite-order element `g : FormalCoordinate K` admits an `n`-th
compositional root for every `n ≥ 1`. -/
theorem exists_pow_eq_formalCoordinate_of_isOfFinOrder {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {g : FormalCoordinate K} (hg : IsOfFinOrder g) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ω : FormalCoordinate K, ω ^ n = g := by
  obtain ⟨ω₁_val, hω₁⟩ :=
    IsAlgClosed.exists_pow_nat_eq (coeff 1 g.toPowerSeries) (n := n) (by omega)
  have hω₁_ne : ω₁_val ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp hn)] at hω₁
    exact g.isUnit_coeff_one.ne_zero hω₁.symm
  let ω₁ : Kˣ := Units.mk0 ω₁_val hω₁_ne
  have hω₁_pow : ω₁ ^ n = linearCoeff g := Units.ext (by
    dsimp only [ω₁]
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, val_linearCoeff] using hω₁)
  let h := bochnerLinearizer g hg
  refine ⟨h.1⁻¹ * homothety ω₁ * h.1, ?_⟩
  have hconj_pow : (h.1⁻¹ * homothety ω₁ * h.1) ^ n = h.1⁻¹ * (homothety ω₁) ^ n * h.1 := by
    simpa only [inv_inv] using conj_pow (a := h.1⁻¹) (b := homothety ω₁) (i := n)
  dsimp only [h] at hconj_pow ⊢
  rw [hconj_pow, ← map_pow, hω₁_pow, ← bochnerLinearizer_conj_eq g hg]
  group

private theorem natCard_sq_roots_one {K : Type*} [Field K] [CharZero K] :
    Nat.card {u : K // u ^ 2 = (1 : K)} = 2 := by
  classical
  have hne : (1 : K) ≠ -1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination h
    exact two_ne_zero h2
  let e : Bool ≃ {u : K // u ^ 2 = (1 : K)} :=
    { toFun := fun b ↦ if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
      invFun := fun u ↦ if u.1 = 1 then true else false
      left_inv := fun b ↦ by cases b <;> simp [hne.symm]
      right_inv := fun u ↦ by
        rcases sq_eq_one_iff.mp u.2 with hu | hu
        · exact Subtype.ext (by simp [hu])
        · exact Subtype.ext (by simp [hu, hne.symm]) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Erratum 5 (counterexample at `g = 1`)**: over ANY field `K` of characteristic zero,
`g = (1 : FormalCoordinate K)` has finite order and `coeff 1 g = 1` has `2` square roots in `K`,
yet `g` has infinitely many square roots in `TauCeti.FormalCoordinate K`, witnessed by
$\omega_c(X) = -X \sum_{k \ge 0} (-c)^k X^k$ (`coeff 2 ω_c = c`). -/
theorem erratum_cor_finite_order_infinite_sq_roots_one (K : Type*) [Field K] [CharZero K] :
    IsOfFinOrder (1 : FormalCoordinate K) ∧
      Nat.card {u : K // u ^ 2 = coeff 1 (1 : FormalCoordinate K).toPowerSeries} = 2 ∧
      Infinite {ω : FormalCoordinate K // ω ^ 2 = (1 : FormalCoordinate K)} := by
  refine ⟨IsOfFinOrder.one, ?_, ?_⟩
  · simpa only [toPowerSeries_one, coeff_X, ite_true] using natCard_sq_roots_one (K := K)
  · have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    let ω : K → {φ : FormalCoordinate K // φ ^ 2 = (1 : FormalCoordinate K)} := fun c ↦
      let f : K⟦X⟧ := -X * PowerSeries.mk fun k ↦ (-c) ^ k
      have hf0 : constantCoeff f = 0 := by simp [f]
      have hf1 : coeff 1 f = -1 := by
        dsimp only [f]
        rw [neg_mul, map_neg, coeff_succ_X_mul, coeff_mk, pow_zero]
      have hprod : (1 + C c * X) * f = -X := by
        have hmk : (1 + C c * X) * PowerSeries.mk (fun k : ℕ ↦ (-c) ^ k) = 1 := by
          ext k
          rcases k with _ | k
          · simp
          · rw [add_mul, one_mul, map_add, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
              coeff_mk, pow_succ', coeff_one,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
            ring
        calc
          (1 + C c * X) * f = -(X * ((1 + C c * X) * PowerSeries.mk fun k ↦ (-c) ^ k)) := by
            simp only [f]; ring
          _ = -X := by rw [hmk, mul_one]
      have hinv : (1 + C c * X) * (1 + C c * f) = 1 := by
        calc
          (1 + C c * X) * (1 + C c * f) = (1 + C c * X) + C c * ((1 + C c * X) * f) := by ring
          _ = (1 + C c * X) + C c * (-X) := by rw [hprod]
          _ = 1 := by ring
      have hsubst : f.subst f = X := by
        have hs : HasSubst f := .of_constantCoeff_zero' hf0
        have hsub := congrArg (PowerSeries.subst f) hprod
        rw [subst_mul hs, subst_add hs, subst_one, subst_mul hs, subst_C, subst_X hs,
          ← coe_substAlgHom hs, map_neg, coe_substAlgHom, subst_X hs] at hsub
        change (1 + C c * f) * f.subst f = -f at hsub
        have hmul := congrArg ((1 + C c * X) * ·) hsub
        rw [← mul_assoc, hinv, one_mul, mul_neg, hprod, neg_neg] at hmul
        exact hmul
      let φ : FormalCoordinate K := ⟨f, hf0, hf1 ▸ isUnit_one.neg⟩
      ⟨φ, FormalCoordinate.ext (by rw [sq, toPowerSeries_mul, toPowerSeries_one]; exact hsubst)⟩
    refine Infinite.of_injective ω fun c₁ c₂ h ↦ ?_
    have hc := congrArg (fun x : {φ : FormalCoordinate K // φ ^ 2 = (1 : FormalCoordinate K)} ↦
      coeff 2 x.1.toPowerSeries) h
    simp only [ω, neg_mul, map_neg, coeff_succ_X_mul, coeff_mk, pow_one, neg_neg] at hc
    exact hc

/-- **Erratum 5 (counterexample at `g = -X`)**: over ANY algebraically closed field `K` of
characteristic zero, `g = homothety (-1 : Kˣ)` is a non-identity element of order `2` whose linear
coefficient `-1` has `2` square roots in `K`, yet `g` has infinitely many square roots in
`TauCeti.FormalCoordinate K`, witnessed by `h_d⁻¹ * homothety i * h_d` for
`h_d(X) = X + d X^3` (`coeff 3 ω_d = 2 i d`). -/
theorem erratum_cor_finite_order_infinite_sq_roots_neg_one (K : Type*) [Field K] [CharZero K]
    [IsAlgClosed K] :
    homothety (-1 : Kˣ) ≠ 1 ∧
      orderOf (homothety (-1 : Kˣ) : FormalCoordinate K) = 2 ∧
      IsOfFinOrder (homothety (-1 : Kˣ) : FormalCoordinate K) ∧
      Nat.card
          {u : K // u ^ 2 = coeff 1 (homothety (-1 : Kˣ) : FormalCoordinate K).toPowerSeries} =
        2 ∧
      Infinite {ω : FormalCoordinate K // ω ^ 2 = homothety (-1 : Kˣ)} := by
  let g : FormalCoordinate K := homothety (-1 : Kˣ)
  have hg_ne : g ≠ 1 := by
    intro h
    have h1 : (-1 : K) = 1 := by
      have hc := congrArg (fun φ : FormalCoordinate K ↦ coeff 1 φ.toPowerSeries) h
      simpa only [g, toPowerSeries_homothety, Units.val_neg, Units.val_one, neg_smul, one_smul,
        map_neg, coeff_X, ite_true, toPowerSeries_one] using hc
    have h2 : (2 : K) = 0 := by linear_combination -h1
    exact two_ne_zero h2
  have hg_sq : g ^ 2 = 1 := by
    dsimp only [g]
    rw [← map_pow, neg_sq, one_pow, map_one]
  have hord : orderOf g = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨hg_sq, fun m hm2 hm0 ↦ ?_⟩
    obtain rfl : m = 1 := by omega
    rwa [pow_one]
  have hg_fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hg_sq⟩
  have hg_coeff1 : coeff 1 g.toPowerSeries = -1 := by
    simp [g, toPowerSeries_homothety, coeff_X]
  have hcard : Nat.card {u : K // u ^ 2 = coeff 1 g.toPowerSeries} = 2 := by
    rw [hg_coeff1]
    exact ncard_roots_field_eq (by norm_num : (-1 : K) ≠ 0) (by decide : 1 ≤ 2)
  refine ⟨hg_ne, hord, hg_fin, hcard, ?_⟩
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide : 0 < 2)
  have hi0 : i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hi
    norm_num at hi
  let iUnit : Kˣ := Units.mk0 i hi0
  have hiUnit_sq : iUnit ^ 2 = -1 := Units.ext (by
    dsimp only [iUnit]
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one] using hi)
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let hSub : K → substitutionSubgroup K := fun d ↦
    mkStrict (X + C d * X ^ 3)
      (by simp)
      (by
        have h3 : coeff 1 (X ^ 3 : K⟦X⟧) = 0 := by simp [coeff_X_pow]
        simp [coeff_X, coeff_C_mul, h3])
  let ω : K → {φ : FormalCoordinate K // φ ^ 2 = g} := fun d ↦
    let hd := hSub d
    have hcomm : g * hd.1 = hd.1 * g := by
      apply FormalCoordinate.ext
      dsimp only [g]
      have hsNeg : HasSubst (-X : K⟦X⟧) := .of_constantCoeff_zero' (by simp)
      rw [toPowerSeries_mul, toPowerSeries_mul, toPowerSeries_homothety, Units.val_neg,
        Units.val_one, neg_smul, one_smul, ← coe_substAlgHom hd.1.hasSubst, map_neg,
        coe_substAlgHom, subst_X hd.1.hasSubst, toPowerSeries_coe_mkStrict,
        subst_X_add_C_mul_X_pow hsNeg]
      change -(X + C d * X ^ 3) = -X + C d * (-X) ^ 3
      ring
    have hconj_g : hd.1⁻¹ * g * hd.1 = g := by
      rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    ⟨hd.1⁻¹ * homothety iUnit * hd.1, by
      have hconj_pow :
          (hd.1⁻¹ * homothety iUnit * hd.1) ^ 2 = hd.1⁻¹ * (homothety iUnit) ^ 2 * hd.1 := by
        rw [sq, sq]
        group
      rw [hconj_pow, ← map_pow, hiUnit_sq, hconj_g]⟩
  refine Infinite.of_injective ω fun d₁ d₂ h ↦ ?_
  have hcoeff3 : ∀ d : K, coeff 3 (ω d).1.toPowerSeries = 2 * i * d := by
    intro d
    let hd := hSub d
    have hrel : hd.1 * (ω d).1 = homothety iUnit * hd.1 := by
      dsimp only [ω, hd]
      group
    have hrel_ps := congrArg (fun φ : FormalCoordinate K ↦ coeff 3 φ.toPowerSeries) hrel
    conv_lhs at hrel_ps =>
      rw [toPowerSeries_mul, toPowerSeries_coe_mkStrict,
        subst_X_add_C_mul_X_pow (ω d).1.hasSubst]
    conv_rhs at hrel_ps =>
      rw [toPowerSeries_mul, ← hd.1.substAlgEquiv_apply, toPowerSeries_homothety, map_smul,
        substAlgEquiv_X, toPowerSeries_coe_mkStrict, Units.val_mk0]
    change coeff 3 ((ω d).1.toPowerSeries + C d * (ω d).1.toPowerSeries ^ 3) =
      coeff 3 (i • (X + C d * X ^ 3)) at hrel_ps
    have h3_cube : coeff 3 ((ω d).1.toPowerSeries ^ 3) = -i := by
      obtain ⟨s, hs⟩ := X_dvd_iff.mpr (ω d).1.constantCoeff_toPowerSeries
      have hs0 : constantCoeff s = i := by
        have hc1 := congrArg (coeff 1) hs
        have hlin_unit : linearCoeff (ω d).1 = iUnit := by
          dsimp only [ω]
          rw [map_mul, map_mul, map_inv, mem_substitutionSubgroup_iff_linearCoeff.mp hd.2,
            inv_one, one_mul, linearCoeff_homothety, mul_one]
        have hlin : coeff 1 (ω d).1.toPowerSeries = i := by
          rw [← val_linearCoeff, hlin_unit]
          rfl
        rw [hlin, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hc1
        exact hc1.symm
      have hcube : (ω d).1.toPowerSeries ^ 3 = X ^ 3 * s ^ 3 := by
        rw [hs, mul_pow]
      rw [hcube, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, map_pow, hs0, show i ^ 3 = i ^ 2 * i by ring, hi]
      ring
    have hX3 : coeff 3 (X : K⟦X⟧) = 0 := by simp [coeff_X]
    have h3X3 : coeff 3 (X ^ 3 : K⟦X⟧) = 1 := by simp [coeff_X_pow]
    rw [map_add, coeff_C_mul, h3_cube, coeff_smul, map_add, hX3, zero_add, coeff_C_mul, h3X3,
      mul_one, smul_eq_mul] at hrel_ps
    linear_combination hrel_ps
  have hc := congrArg (fun x : {φ : FormalCoordinate K // φ ^ 2 = g} ↦
    coeff 3 x.1.toPowerSeries) h
  rw [hcoeff3 d₁, hcoeff3 d₂] at hc
  have h2i : (2 : K) * i ≠ 0 := mul_ne_zero two_ne_zero hi0
  exact mul_left_cancel₀ h2i (by linear_combination hc)

end FiniteOrderAndErratum

/-! ### Section 6.4: Definition 5 ($\mathcal{R}(\mathbb{K})$) -/

section FieldRiordanGroup

/-- **Definition 5**: over any field `K`, the defining series conditions of a
Riordan matrix `D : RiordanArray K` — `D.d ∈ K⟦X⟧ \ X K⟦X⟧` and
`D.h.toPowerSeries ∈ X K⟦X⟧ \ X^2 K⟦X⟧` — are equivalent to `constantCoeff D.d ≠ 0` and
`coeff 1 D.h.toPowerSeries ≠ 0`. -/
theorem mem_field_riordan_iff {K : Type*} [Field K] (D : RiordanArray K) :
    (¬ X ∣ D.d ∧ X ∣ D.h.toPowerSeries ∧ ¬ X ^ 2 ∣ D.h.toPowerSeries) ↔
      constantCoeff D.d ≠ 0 ∧ coeff 1 D.h.toPowerSeries ≠ 0 := by
  have hd_iff : ¬ X ∣ D.d ↔ constantCoeff D.d ≠ 0 :=
    not_congr X_dvd_iff
  have hh1 : X ∣ D.h.toPowerSeries := X_dvd_iff.mpr D.h.constantCoeff_toPowerSeries
  have hh2_iff : ¬ X ^ 2 ∣ D.h.toPowerSeries ↔ coeff 1 D.h.toPowerSeries ≠ 0 := by
    rw [X_pow_dvd_iff]
    refine not_congr ⟨fun h ↦ h 1 (by decide), fun h i hi ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hi) with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff_apply]
      exact D.h.constantCoeff_toPowerSeries
    · exact h
  rw [hd_iff, hh2_iff]
  exact ⟨fun ⟨hd, _, hh⟩ ↦ ⟨hd, hh⟩, fun ⟨hd, hh⟩ ↦ ⟨hd, hh1, hh⟩⟩

/-- Every `D : RiordanArray K` over a field `K` satisfies `constantCoeff D.d ≠ 0` and
`coeff 1 D.h.toPowerSeries ≠ 0`. -/
theorem field_riordan_coeff_ne_zero {K : Type*} [Field K] (D : RiordanArray K) :
    constantCoeff D.d ≠ 0 ∧ coeff 1 D.h.toPowerSeries ≠ 0 :=
  ⟨D.isUnit_constantCoeff_d.ne_zero, D.h.isUnit_coeff_one.ne_zero⟩

/-- Construct a Riordan matrix $R(d, g) \in \mathcal{R}(\mathbb{K})$ over a field `K` from two
formal power series `d, g : K⟦X⟧` satisfying `constantCoeff d ≠ 0`, `constantCoeff g = 0`, and
`coeff 1 g ≠ 0` (Definition 5). -/
noncomputable def ofFieldSeries {K : Type*} [Field K] (d g : K⟦X⟧)
    (hd : constantCoeff d ≠ 0) (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g ≠ 0) :
    RiordanArray K :=
  ⟨d, isUnit_iff_ne_zero.mpr hd, ⟨g, hg0, isUnit_iff_ne_zero.mpr hg1⟩⟩

/-- Unfolding identity for `ofFieldSeries`. -/
theorem ofFieldSeries_def {K : Type*} [Field K] (d g : K⟦X⟧)
    (hd : constantCoeff d ≠ 0) (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g ≠ 0) :
    ofFieldSeries d g hd hg0 hg1 =
      ⟨d, isUnit_iff_ne_zero.mpr hd, ⟨g, hg0, isUnit_iff_ne_zero.mpr hg1⟩⟩ := by
  rfl

@[simp, grind =]
theorem d_ofFieldSeries {K : Type*} [Field K] (d g : K⟦X⟧)
    (hd : constantCoeff d ≠ 0) (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g ≠ 0) :
    (ofFieldSeries d g hd hg0 hg1).d = d := by
  rfl

@[simp, grind =]
theorem toPowerSeries_h_ofFieldSeries {K : Type*} [Field K] (d g : K⟦X⟧)
    (hd : constantCoeff d ≠ 0) (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g ≠ 0) :
    (ofFieldSeries d g hd hg0 hg1).h.toPowerSeries = g := by
  rfl

/-- Entry formula for `ofFieldSeries d g`, matching Definition 5's column generating function
`d * g^j`. -/
theorem entry_ofFieldSeries {K : Type*} [Field K] (d g : K⟦X⟧)
    (hd : constantCoeff d ≠ 0) (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g ≠ 0) (n j : ℕ) :
    (ofFieldSeries d g hd hg0 hg1).entry n j = coeff n (d * g ^ j) := by
  rw [entry_def, d_ofFieldSeries, toPowerSeries_h_ofFieldSeries]

/-- A pair `(d, g)` of formal power series over a field `K` defines a Riordan matrix `R(d, g)` in
`RiordanArray K` if and only if `constantCoeff d ≠ 0`, `constantCoeff g = 0`, and
`coeff 1 g ≠ 0`. -/
theorem exists_riordanArray_iff_field {K : Type*} [Field K] (d g : K⟦X⟧) :
    (∃ D : RiordanArray K, D.d = d ∧ D.h.toPowerSeries = g) ↔
      constantCoeff d ≠ 0 ∧ constantCoeff g = 0 ∧ coeff 1 g ≠ 0 := by
  refine ⟨fun ⟨D, hd, hg⟩ ↦ ?_, fun ⟨hd, hg0, hg1⟩ ↦ ?_⟩
  · have hnz := field_riordan_coeff_ne_zero D
    refine ⟨hd ▸ hnz.1, ?_, hg ▸ hnz.2⟩
    rw [← hg]
    exact D.h.constantCoeff_toPowerSeries
  · exact ⟨ofFieldSeries d g hd hg0 hg1, rfl, rfl⟩

end FieldRiordanGroup

end Papers.arxiv_2509_25972
