module

/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_04184.AsymmetricMetric
public import Papers.arxiv_2504_04184.GroupSubsets

import Mathlib.Tactic.Group

/-!
# Metrics on the Power Set of a Group Induced from Word Length

This module formalizes Section 3.2 ("Metrics on the power set of a group") of Tatsuhiko Yagasaki,
*Note on the induced metric on power sets of groups* (`arXiv:2504.04184v1`).

## Main declarations

- `Group.wordDist`, `Group.wordLen`: the extended word metric `d_S` and word length `ν_S` on a
  group `G` with respect to an arbitrary subset `S ⊆ G`, with integer-level characterizations and
  Hausdorff metric identification `Metric.asymHausdorff (wordDist S)`.
- `Group.nuH`, `Group.rho`, `Group.symNuH`, `Group.symRho`: the multiplicative and additive
  asymmetric metrics `ν_H`, `ρ = log ν_H` and their symmetrizations `ν̂_H`, `ρ̂` on `Set G`.
- `Group.isAsymMetric_wordDist`, `Group.isExtMetric_wordDist_of_isSymmSet`,
  `Group.isGroupNorm_wordLen_of_isSymmSet`, `Group.isConjInvariantFn_wordLen_of_isConjInvSet`:
  basic properties of `d_S` and `ν_S`.
- `Group.isMulAsymMetric_nuH_nonTriv`, `Group.isAsymMetric_rho_nonTriv`,
  `Group.isExtMetric_symRho_withOne`, `Group.quotNuH`, `Group.quotRho`,
  `Group.isAsymIsometry_subsetsWithoutOneEquivWithOne_nuH`,
  `Group.isAsymIsometry_subsetsWithoutOneEquivQuot_nuH`,
  `Group.isAsymIsometry_subsetsWithOneEquivQuot_nuH`, `Group.union_subset_mul_of_one_mem`,
  `Group.nuH_union_mul_le`, `Group.nuH_mul_union_le`: asymmetric metric, quotient, and
  union/product properties of `ν_H`.
- `Group.LeftInvFun`, `Group.leftInvFuncEquiv`, `Group.isAsymIsometry_leftInvFuncEquiv_add`:
  isometric bijection between functions on `G \ A` and left-invariant functions on `G² \ η⁻¹(A)`.
- `Group.funcMulMetric_wordLen_eq_nuH`, `Group.funcAddMetric_asymLog_wordLen_eq_rho`,
  `Group.wordLenLogMap`, `Group.wordDistLogMap`, `Group.wordLenLogMap_injective`,
  `Group.wordLenLogMap_antiIsometric`, `Group.wordLenLogMap_isAsymIsometric_sym`,
  `Group.wordDistLogMap_isAsymIsometric_sym`: isometric embedding of `(S'(G)*, ρ̂)` into the
  function spaces `(G^\times → ℝ≥0∞, μ̂)` and `(F_L(G² \ Δ(G)), μ̂)`.
- `Group.fgSubsetsWithoutOne`, `Group.fgSubsetsWithoutOneCard`, `Group.nfgSubsetsWithoutOne`,
  `Group.nfgSubsetsWithoutOneCard`, `Group.symRho_lt_top_of_isFGSet`,
  `Group.nuH_lt_top_of_isNFGSet`, `Group.symRho_lt_top_of_isNFGSet`: finite-metric subspaces of
  finitely generated and finitely normally generated sets.

## Source correspondence

- `\label{defn_d_S}` and following definitions (lines 568–640): `Group.wordDist`, `Group.wordLen`,
  `Group.nuH`, `Group.rho`, `Group.symNuH`, `Group.symRho`, and Hausdorff characterizations.
- `\label{fact_d-nu}` (lines 642–664): `Group.isAsymMetric_wordDist` through
  `Group.isConjInvariantFn_wordLen_of_isConjInvSet`.
- `\label{fact_nu_H}` (lines 666–695): `Group.nuH_eq_one_iff` through `Group.nuH_mul_union_le`.
- Fact 3.4 (lines 698–707): `Group.LeftInvFun`, `Group.leftInvFuncEquiv`, and isometry theorems.
- Proposition 3.1 (lines 710–758): `Group.funcMulMetric_wordLen_eq_nuH`, `Group.wordLenLogMap`,
  `Group.wordDistLogMap`, and isometric/anti-isometric embedding theorems.
- `\label{exp_finite}` (lines 763–786): `Group.fgSubsetsWithoutOne`, `Group.nfgSubsetsWithoutOne`,
  and finiteness of `ν_H` and `ρ̂` on `S'_{fg}(G)` and `S'_{nfg}(G)*`.
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2504_04184

namespace Group

section WordDistAndLen

variable {G : Type*} [Group G]

/-- The extended word metric `d_S(x, y) = inf { n : ℕ | y ∈ {x} * S ^ n }` on `G`. -/
noncomputable def wordDist (S : Set G) (x y : G) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : y ∈ ({x} : Set G) * S ^ n), (n : ℝ≥0∞)

theorem wordDist_def (S : Set G) (x y : G) :
    wordDist S x y = ⨅ (n : ℕ) (_ : y ∈ ({x} : Set G) * S ^ n), (n : ℝ≥0∞) := rfl

/-- The extended word length `ν_S(x) = d_S(1, x)` on `G`. -/
noncomputable def wordLen (S : Set G) (x : G) : ℝ≥0∞ := wordDist S 1 x

theorem wordLen_def (S : Set G) (x : G) : wordLen S x = wordDist S 1 x := rfl

private lemma mem_singleton_mul_iff {A : Set G} {x y : G} :
    y ∈ ({x} : Set G) * A ↔ x⁻¹ * y ∈ A := by
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h1, s, hs, h2⟩ ↦ by subst h1; subst h2; simpa using hs,
    fun h ↦ ⟨x, rfl, x⁻¹ * y, h, mul_inv_cancel_left x y⟩⟩

/-- `wordDist S x y` attains values in `ℕ ∪ {∞}`. -/
theorem wordDist_values_nat (S : Set G) (x y : G) :
    wordDist S x y = ⊤ ∨ ∃ n : ℕ, wordDist S x y = n := by
  classical
  by_cases h : ∃ n : ℕ, y ∈ ({x} : Set G) * S ^ n
  · right
    let m := Nat.find h
    refine ⟨m, le_antisymm (iInf₂_le m (Nat.find_spec h)) ?_⟩
    exact le_iInf fun k ↦ le_iInf fun hk ↦ Nat.cast_le.mpr (Nat.find_min' h hk)
  · left
    push Not at h
    simp only [wordDist, h, iInf_false, iInf_top]

/-- `wordDist S x y ≤ n` iff `y ∈ {x} * S^{\le n}`. -/
theorem wordDist_le_natCast_iff {S : Set G} {x y : G} {n : ℕ} :
    wordDist S x y ≤ n ↔ y ∈ ({x} : Set G) * setPowLe S n := by
  constructor
  · intro h
    rcases wordDist_values_nat S x y with htop | ⟨m, hm⟩
    · rw [htop] at h; exact (ENNReal.not_top_le_coe h).elim
    · have hmn : m ≤ n := by rw [hm, Nat.cast_le] at h; exact h
      have hlt : wordDist S x y < ((m + 1 : ℕ) : ℝ≥0∞) := by
        rw [hm]; exact_mod_cast Nat.lt_succ_self m
      rw [wordDist, iInf_lt_iff] at hlt
      rcases hlt with ⟨k, hk⟩
      rw [iInf_lt_iff] at hk
      rcases hk with ⟨hyk, hklt⟩
      have hkn : k ≤ n := by
        have hkm : k < m + 1 := by exact_mod_cast hklt
        omega
      exact Set.mul_subset_mul_left (pow_subset_setPowLe hkn) hyk
  · intro hy
    rw [mem_singleton_mul_iff, mem_setPowLe] at hy
    rcases hy with ⟨k, hkn, hxk⟩
    have hyk : y ∈ ({x} : Set G) * S ^ k := mem_singleton_mul_iff.mpr hxk
    exact (iInf₂_le (f := fun (k : ℕ) (_ : y ∈ ({x} : Set G) * S ^ k) ↦ (k : ℝ≥0∞)) k hyk).trans
      (by exact_mod_cast hkn)

/-- `wordDist S x y ≤ n` iff `x⁻¹ * y ∈ S^{\le n}`. -/
theorem wordDist_le_natCast_iff_inv_mul {S : Set G} {x y : G} {n : ℕ} :
    wordDist S x y ≤ n ↔ x⁻¹ * y ∈ setPowLe S n :=
  wordDist_le_natCast_iff.trans mem_singleton_mul_iff

/-- `wordDist S x y < ⊤` iff `y ∈ {x} * S^\infty`. -/
theorem wordDist_lt_top_iff {S : Set G} {x y : G} :
    wordDist S x y < ⊤ ↔ y ∈ ({x} : Set G) * setPowInf S := by
  constructor
  · intro h
    rcases wordDist_values_nat S x y with htop | ⟨n, hn⟩
    · exact (h.ne htop).elim
    · have hy := wordDist_le_natCast_iff.mp hn.le
      rw [mem_singleton_mul_iff, mem_setPowLe] at hy
      rcases hy with ⟨k, -, hxk⟩
      exact mem_singleton_mul_iff.mpr (mem_setPowInf.mpr ⟨k, hxk⟩)
  · intro hy
    rw [mem_singleton_mul_iff, mem_setPowInf] at hy
    rcases hy with ⟨n, hxn⟩
    have hyn : y ∈ ({x} : Set G) * S ^ n := mem_singleton_mul_iff.mpr hxn
    have hle : wordDist S x y ≤ n :=
      iInf₂_le (f := fun (k : ℕ) (_ : y ∈ ({x} : Set G) * S ^ k) ↦ (k : ℝ≥0∞)) n hyn
    exact lt_of_le_of_lt hle (ENNReal.natCast_lt_top n)

/-- `wordDist S x y` expressed via `x⁻¹ * y ∈ S ^ n`. -/
theorem wordDist_eq_iInf_inv_mul (S : Set G) (x y : G) :
    wordDist S x y = ⨅ (n : ℕ) (_ : x⁻¹ * y ∈ S ^ n), (n : ℝ≥0∞) := by
  simp only [wordDist, mem_singleton_mul_iff]

/-- `wordLen S x = inf { n : ℕ | x ∈ S ^ n }`. -/
theorem wordLen_eq_iInf (S : Set G) (x : G) :
    wordLen S x = ⨅ (n : ℕ) (_ : x ∈ S ^ n), (n : ℝ≥0∞) := by
  rw [wordLen_def, wordDist_eq_iInf_inv_mul]; simp

/-- `wordLen S x` attains values in `ℕ ∪ {∞}`. -/
theorem wordLen_values_nat (S : Set G) (x : G) :
    wordLen S x = ⊤ ∨ ∃ n : ℕ, wordLen S x = n :=
  wordDist_values_nat S 1 x

/-- `wordLen S x ≤ n` iff `x ∈ S^{\le n}`. -/
theorem wordLen_le_natCast_iff {S : Set G} {x : G} {n : ℕ} :
    wordLen S x ≤ n ↔ x ∈ setPowLe S n := by
  rw [wordLen_def, wordDist_le_natCast_iff_inv_mul]; simp

/-- `wordLen S x < ⊤` iff `x ∈ S^\infty`. -/
theorem wordLen_lt_top_iff {S : Set G} {x : G} :
    wordLen S x < ⊤ ↔ x ∈ setPowInf S := by
  rw [wordLen_def, wordDist_lt_top_iff, mem_singleton_mul_iff]; simp

/-- The `n`-neighborhood of `A` for `wordDist S` is `A * S^{\le n}`. -/
theorem asymNbhd_wordDist_nat (S A : Set G) (n : ℕ) :
    Metric.asymNbhd (wordDist S) A (n : ℝ≥0) = A * setPowLe S n := by
  ext y
  rw [Metric.mem_asymNbhd_iff, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, hle⟩
    have hle' : wordDist S a y ≤ (n : ℝ≥0∞) := by simpa using hle
    exact ⟨a, ha, a⁻¹ * y, wordDist_le_natCast_iff_inv_mul.mp hle', mul_inv_cancel_left a y⟩
  · rintro ⟨a, ha, s, hs, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hle : wordDist S a (a * s) ≤ (n : ℝ≥0∞) :=
      wordDist_le_natCast_iff_inv_mul.mpr (by simpa using hs)
    simpa using hle

/-- For `n : ℕ`, `(d_S)_H(A, A') ≤ n ↔ A' ⊆ A * S^{\le n}`. -/
theorem asymHausdorff_wordDist_le_natCast_iff {S A A' : Set G} {n : ℕ} :
    Metric.asymHausdorff (wordDist S) A A' ≤ n ↔ A' ⊆ A * setPowLe S n := by
  have hval : ∀ x y, wordDist S x y = ⊤ ∨ ∃ k ∈ Set.range ((↑) : ℕ → ℝ≥0), wordDist S x y = k :=
    fun x y ↦ (wordDist_values_nat S x y).imp_right fun ⟨m, hm⟩ ↦ ⟨m, ⟨m, rfl⟩, by simpa using hm⟩
  have h1 := Metric.asymHausdorff_le_coe_iff_subset_asymNbhd_discrete
    Metric.finite_sep_le_nat_range hval A A' (n : ℝ≥0)
  simpa [asymNbhd_wordDist_nat] using h1

/-- `(d_S)_H(A, A') = inf { n : ℕ | A' ⊆ A * S^{\le n} }`. -/
theorem asymHausdorff_wordDist_eq_iInf (S A A' : Set G) :
    Metric.asymHausdorff (wordDist S) A A' = ⨅ (n : ℕ) (_ : A' ⊆ A * setPowLe S n), (n : ℝ≥0∞) := by
  apply le_antisymm
  · exact le_iInf fun n ↦ le_iInf fun hn ↦ asymHausdorff_wordDist_le_natCast_iff.mpr hn
  · rcases Metric.asymHausdorff_values_nat (wordDist_values_nat S) A A' with
      htop | ⟨n, ⟨hn, -⟩, heq⟩
    · rw [htop]; exact le_top
    · rw [heq]
      change A' ⊆ Metric.asymNbhd (wordDist S) A (n : ℝ≥0) at hn
      rw [asymNbhd_wordDist_nat] at hn
      exact iInf₂_le n hn

/-! ### Properties of `wordDist` and `wordLen` -/

/-- `d_S(x, y) = ν_S(x⁻¹ * y)`. -/
theorem wordDist_eq_wordLen (S : Set G) (x y : G) :
    wordDist S x y = wordLen S (x⁻¹ * y) := by
  rw [wordDist_eq_iInf_inv_mul, wordLen_eq_iInf]

/-- `d_S(x, y) = 0 ↔ x = y`. -/
theorem wordDist_eq_zero_iff {S : Set G} {x y : G} :
    wordDist S x y = 0 ↔ x = y := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, wordDist_le_natCast_iff_inv_mul, setPowLe_zero,
    Set.mem_singleton_iff, inv_mul_eq_one, eq_comm]

/-- `ν_S(x) = 0 ↔ x = 1`. -/
theorem wordLen_eq_zero_iff {S : Set G} {x : G} : wordLen S x = 0 ↔ x = 1 := by
  rw [wordLen_def, wordDist_eq_zero_iff, eq_comm]

/-- `d_S` is a nondegenerate additive asymmetric metric on `G`. -/
theorem isNondegenerateAsymMetric_wordDist (S : Set G) :
    Metric.IsNondegenerateAsymMetric (wordDist S) where
  self x := wordDist_eq_zero_iff.mpr rfl
  triangle x y z := by
    rcases wordDist_values_nat S x y with hxy | ⟨m, hm⟩
    · simp [hxy]
    rcases wordDist_values_nat S y z with hyz | ⟨n, hn⟩
    · simp [hyz]
    rw [hm, hn, ← Nat.cast_add, wordDist_le_natCast_iff_inv_mul, ← setPowLe_mul]
    have h1 := wordDist_le_natCast_iff_inv_mul.mp hm.le
    have h2 := wordDist_le_natCast_iff_inv_mul.mp hn.le
    exact ⟨x⁻¹ * y, h1, y⁻¹ * z, h2, by group⟩
  eq_of_zero h _ := wordDist_eq_zero_iff.mp h

/-- `d_S` is an additive asymmetric metric on `G`. -/
theorem isAsymMetric_wordDist (S : Set G) : Metric.IsAsymMetric (wordDist S) :=
  (isNondegenerateAsymMetric_wordDist S).toIsAsymMetric

/-- Subadditivity of word length: `ν_S(x * y) ≤ ν_S(x) + ν_S(y)`. -/
theorem wordLen_mul_le (S : Set G) (x y : G) :
    wordLen S (x * y) ≤ wordLen S x + wordLen S y := by
  have h := (isAsymMetric_wordDist S).triangle 1 x (x * y)
  simpa [wordDist_eq_wordLen] using h

/-- `d_S(x, y) = d_{S⁻¹}(y, x)`. -/
theorem wordDist_inv (S : Set G) (x y : G) : wordDist S x y = wordDist S⁻¹ y x := by
  rw [wordDist_eq_iInf_inv_mul, wordDist_eq_iInf_inv_mul]
  refine iInf_congr fun n ↦ ?_
  have hiff : x⁻¹ * y ∈ S ^ n ↔ y⁻¹ * x ∈ S⁻¹ ^ n := by
    rw [← set_pow_inv, Set.mem_inv]
    have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
    rw [hinv]
  simp only [hiff]

/-- Left-invariance of `wordDist`: `d_S(a * x, a * y) = d_S(x, y)`. -/
theorem wordDist_mul_left (S : Set G) (a x y : G) :
    wordDist S (a * x) (a * y) = wordDist S x y := by
  rw [wordDist_eq_wordLen, wordDist_eq_wordLen]
  congr 1; group

/-- Conjugation equivariance of `wordDist`: `d_{S^a}(x^a, y^a) = d_S(x, y)`. -/
theorem wordDist_conj (S : Set G) (a x y : G) :
    wordDist (conjSet S {a}) (a⁻¹ * x * a) (a⁻¹ * y * a) = wordDist S x y := by
  rw [wordDist_eq_iInf_inv_mul, wordDist_eq_iInf_inv_mul]
  refine iInf_congr fun n ↦ ?_
  have hiff : (a⁻¹ * x * a)⁻¹ * (a⁻¹ * y * a) ∈ conjSet S {a} ^ n ↔ x⁻¹ * y ∈ S ^ n := by
    rw [← conjSet_pow_singleton, mem_conjSet]
    have hmul : (a⁻¹ * x * a)⁻¹ * (a⁻¹ * y * a) = a⁻¹ * (x⁻¹ * y) * a := by group
    rw [hmul]
    constructor
    · rintro ⟨z, hz, b, hb, hEq⟩
      rw [Set.mem_singleton_iff] at hb; subst hb
      have hzx : z = x⁻¹ * y := mul_left_cancel (mul_right_cancel hEq)
      exact hzx ▸ hz
    · intro h
      exact ⟨x⁻¹ * y, h, a, rfl, rfl⟩
  simp only [hiff]

/-- Conjugation equivariance of `wordLen`: `ν_{S^a}(x^a) = ν_S(x)`. -/
theorem wordLen_conj (S : Set G) (a x : G) :
    wordLen (conjSet S {a}) (a⁻¹ * x * a) = wordLen S x := by
  have h := wordDist_conj S a 1 x
  simpa [wordLen_def] using h

/-- `ν_S⁻¹({0}) = {1}`. -/
theorem wordLen_preimage_zero (S : Set G) : wordLen S ⁻¹' {0} = {1} := by
  ext x; simp [wordLen_eq_zero_iff]

/-- `ν_S⁻¹({1}) = S \ {1}`. -/
theorem wordLen_preimage_one (S : Set G) : wordLen S ⁻¹' {1} = S \ {1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · intro h
    have hxne : x ≠ 1 := fun hx1 ↦ by
      rw [hx1, wordLen_eq_zero_iff.mpr rfl] at h; exact zero_ne_one h
    have hxle : x ∈ setPowLe S 1 := wordLen_le_natCast_iff.mp (by simpa using h.le)
    rcases mem_setPowLe.mp hxle with ⟨k, hk, hxk⟩
    cases k with
    | zero => exact (hxne (by simpa using hxk)).elim
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨by simpa using hxk, hxne⟩
  · rintro ⟨hxS, hxne⟩
    have hle : wordLen S x ≤ (1 : ℕ) :=
      wordLen_le_natCast_iff.mpr (mem_setPowLe.mpr ⟨1, le_rfl, by simpa using hxS⟩)
    rcases wordLen_values_nat S x with htop | ⟨n, hn⟩
    · rw [htop] at hle; exact (ENNReal.not_top_le_coe hle).elim
    · have hn1 : n ≤ 1 := by rw [hn, Nat.cast_le] at hle; exact hle
      have hn0 : n ≠ 0 := fun h0 ↦ hxne (wordLen_eq_zero_iff.mp (by simpa [h0] using hn))
      have hnEq : n = 1 := by omega
      simpa [hnEq] using hn

/-- If `S` is symmetric, then `wordDist S` is an extended metric on `G`. -/
theorem isExtMetric_wordDist_of_isSymmSet {S : Set G} (hS : IsSymmSet S) :
    Metric.IsExtMetric (wordDist S) where
  toIsNondegenerateAsymMetric := isNondegenerateAsymMetric_wordDist S
  symm x y := by rw [wordDist_inv, isSymmSet_iff.mp hS]

/-- If `S` is symmetric, then `wordLen S` is a group norm on `G`. -/
theorem isGroupNorm_wordLen_of_isSymmSet {S : Set G} (hS : IsSymmSet S) :
    IsGroupNorm (wordLen S) := by
  refine ⟨fun _ ↦ wordLen_eq_zero_iff, fun x ↦ ?_, wordLen_mul_le S⟩
  have h := (isExtMetric_wordDist_of_isSymmSet hS).symm 1 x
  simpa [wordDist_eq_wordLen] using h.symm

/-- If `S` is conjugation-invariant, then `wordDist S` is conjugation-invariant. -/
theorem wordDist_conj_of_isConjInvSet {S : Set G} (hS : IsConjInvSet S) (a x y : G) :
    wordDist S (a * x * a⁻¹) (a * y * a⁻¹) = wordDist S x y := by
  have h := wordDist_conj S a⁻¹ x y
  rw [isConjInvSet_iff_conjSet_singleton_eq.mp hS a⁻¹, inv_inv] at h
  exact h

/-- If `S` is conjugation-invariant, then `wordLen S` is conjugation-invariant. -/
theorem isConjInvariantFn_wordLen_of_isConjInvSet {S : Set G} (hS : IsConjInvSet S) :
    IsConjInvariantFn (wordLen S) := by
  rw [isConjInvariantFn_iff]
  intro x a
  have h := wordDist_conj_of_isConjInvSet hS a 1 x
  simpa [wordLen_def] using h

end WordDistAndLen

section NuHAndRho

variable {G : Type*} [Group G]

/-- The Hausdorff-like extension `ν_H(S, T) = (ν_S)_H(T) = (d_S)_H({1}, T)`. -/
noncomputable def nuH (S T : Set G) : ℝ≥0∞ :=
  Metric.asymHausdorff (wordDist S) {1} T

theorem nuH_def (S T : Set G) : nuH S T = Metric.asymHausdorff (wordDist S) {1} T := rfl

/-- The additive asymmetric metric `ρ(S, T) = log ν_H(S, T)`. -/
noncomputable def rho (S T : Set G) : ℝ≥0∞ := Metric.asymLog (nuH S T)

theorem rho_def (S T : Set G) : rho S T = Metric.asymLog (nuH S T) := rfl

/-- The symmetrized multiplicative metric `ν̂_H(S, T) = max (ν_H S T) (ν_H T S)`. -/
noncomputable def symNuH (S T : Set G) : ℝ≥0∞ := Metric.symmetrize nuH S T

theorem symNuH_def (S T : Set G) : symNuH S T = Metric.symmetrize nuH S T := rfl

/-- The symmetrized additive metric `ρ̂(S, T) = max (ρ S T) (ρ T S)`. -/
noncomputable def symRho (S T : Set G) : ℝ≥0∞ := Metric.symmetrize rho S T

theorem symRho_def (S T : Set G) : symRho S T = Metric.symmetrize rho S T := rfl

/-- `ν_H(S, A) = ⨆ x ∈ A, ν_S(x)`. -/
theorem nuH_eq_iSup (S A : Set G) : nuH S A = ⨆ x ∈ A, wordLen S x := by
  apply le_antisymm
  · by_cases htop : (⨆ x ∈ A, wordLen S x) = ⊤
    · rw [htop]; exact le_top
    · let r := (⨆ x ∈ A, wordLen S x).toNNReal
      have hr : ∀ x ∈ A, wordLen S x ≤ (r : ℝ≥0∞) := fun x hx ↦
        (le_biSup (fun y ↦ wordLen S y) hx).trans (ENNReal.coe_toNNReal htop).ge
      have hsub : A ⊆ Metric.asymNbhd (wordDist S) {1} r := fun x hx ↦
        Metric.mem_asymNbhd_iff.mpr ⟨1, Set.mem_singleton 1, hr x hx⟩
      exact (Metric.asymHausdorff_le_coe_of_subset hsub).trans (ENNReal.coe_toNNReal htop).le
  · refine iSup₂_le fun x hx ↦ ?_
    have hle := Metric.asymHausdorff_mono_right (wordDist S) {1} (Set.singleton_subset_iff.mpr hx)
    simpa [nuH_def, wordLen_def] using hle

/-- `ν_H(S, A) ≤ n` iff `A ⊆ S^{\le n}` (for `n : ℕ`). -/
theorem nuH_le_natCast_iff {S A : Set G} {n : ℕ} :
    nuH S A ≤ n ↔ A ⊆ setPowLe S n := by
  rw [nuH_def, asymHausdorff_wordDist_le_natCast_iff]
  simp [Set.singleton_one]

/-- `ν_H(S, A)` takes values in `ℕ ∪ {∞}`. -/
theorem nuH_values_nat (S A : Set G) : nuH S A = ⊤ ∨ ∃ n : ℕ, nuH S A = n := by
  rcases Metric.asymHausdorff_values_nat (wordDist_values_nat S) {1} A with
    htop | ⟨n, -, heq⟩
  · exact Or.inl htop
  · exact Or.inr ⟨n, heq⟩

/-- `ν_H(S, ∅) = 0`. -/
@[simp, grind =]
theorem nuH_empty (S : Set G) : nuH S ∅ = 0 := by simp [nuH_eq_iSup]

/-- `ν_H(S, A) = 0 ↔ A ⊆ {1}`. -/
theorem nuH_eq_zero_iff {S A : Set G} : nuH S A = 0 ↔ A ⊆ {1} := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, nuH_le_natCast_iff, setPowLe_zero]

/-- `ν_H(S, A) = 0 ↔ A = ∅ ∨ A = {1}`. -/
theorem nuH_eq_zero_iff_eq_empty_or_singleton_one {S A : Set G} :
    nuH S A = 0 ↔ A = ∅ ∨ A = {1} :=
  nuH_eq_zero_iff.trans Set.subset_singleton_iff_eq

/-- `1 ≤ ν_H(S, A)` whenever `A` is non-trivial (`A ⊈ {1}`). -/
theorem one_le_nuH {S A : Set G} (hA : IsNonTrivSubset A) : 1 ≤ nuH S A := by
  rcases nuH_values_nat S A with htop | ⟨n, hn⟩
  · rw [htop]; exact le_top
  · rw [hn]
    have hn0 : n ≠ 0 := fun h0 ↦
      (isNonTrivSubset_iff_not_subset_singleton_one.mp hA)
        (nuH_eq_zero_iff.mp (by simpa [h0] using hn))
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- `ρ̂(S, T) = log (ν̂_H(S, T))`. -/
theorem symRho_eq_asymLog_symNuH (S T : Set G) : symRho S T = Metric.asymLog (symNuH S T) :=
  Metric.symmetrize_asymLog nuH S T

/-- `ρ̂(S, T) = log (max (⨆ x ∈ T, ν_S x) (⨆ x ∈ S, ν_T x))`. -/
theorem symRho_eq_asymLog_iSup (S T : Set G) :
    symRho S T = Metric.asymLog (max (⨆ x ∈ T, wordLen S x) (⨆ x ∈ S, wordLen T x)) := by
  rw [symRho_eq_asymLog_symNuH, symNuH_def, Metric.symmetrize_apply, nuH_eq_iSup, nuH_eq_iSup]

/-! ### Properties of `nuH`, `rho`, `symRho`, and quotient metrics -/

/-- `ν_H(S, A) = 1 ↔ IsNonTrivSubset A ∧ A ⊆ insert 1 S`. -/
theorem nuH_eq_one_iff {S A : Set G} :
    nuH S A = 1 ↔ IsNonTrivSubset A ∧ A ⊆ insert 1 S := by
  have hpow1 : setPowLe S 1 = insert 1 S := by
    rw [← insert_one_pow S 1, pow_one]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [isNonTrivSubset_iff_not_subset_singleton_one, ← nuH_eq_zero_iff, h]; exact one_ne_zero
    · rw [← hpow1, ← nuH_le_natCast_iff, h]; simp
  · rintro ⟨hnt, hsub⟩
    refine le_antisymm ?_ (one_le_nuH hnt)
    have hle : nuH S A ≤ (1 : ℕ) := nuH_le_natCast_iff.mpr (hpow1.symm ▸ hsub)
    simpa using hle

/-- `ν_H(S, T) = 1 ∧ ν_H(T, S) = 1 ↔ S \ {1} = T \ {1} ∧ (S \ {1}).Nonempty`. -/
theorem nuH_eq_one_and_iff {S T : Set G} :
    (nuH S T = 1 ∧ nuH T S = 1) ↔ S \ {1} = T \ {1} ∧ (S \ {1}).Nonempty := by
  rw [nuH_eq_one_iff, nuH_eq_one_iff]
  constructor
  · rintro ⟨⟨_, hTS⟩, ⟨hSnt, hST⟩⟩
    refine ⟨?_, isNonTrivSubset_iff_diff_nonempty.mp hSnt⟩
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxS, hne⟩ ↦ ⟨(hST hxS).resolve_left hne, hne⟩,
      fun ⟨hxT, hne⟩ ↦ ⟨(hTS hxT).resolve_left hne, hne⟩⟩
  · rintro ⟨heq, hne⟩
    have hSnt : IsNonTrivSubset S := isNonTrivSubset_iff_diff_nonempty.mpr hne
    have hTnt : IsNonTrivSubset T := isNonTrivSubset_iff_diff_nonempty.mpr (heq ▸ hne)
    refine ⟨⟨hTnt, fun x hx ↦ ?_⟩, ⟨hSnt, fun x hx ↦ ?_⟩⟩
    · by_cases h1 : x = 1
      · exact Or.inl h1
      · have : x ∈ S \ {1} := heq.symm ▸ ⟨hx, h1⟩
        exact Or.inr this.1
    · by_cases h1 : x = 1
      · exact Or.inl h1
      · have : x ∈ T \ {1} := heq ▸ ⟨hx, h1⟩
        exact Or.inr this.1

/-- `ν_H(S, insert 1 A) = ν_H(S, A)`. -/
@[simp, grind =]
theorem nuH_insert_one_right (S A : Set G) : nuH S (insert 1 A) = nuH S A := by
  rw [nuH_eq_iSup, nuH_eq_iSup, iSup_insert, wordLen_eq_zero_iff.mpr rfl]
  simp

/-- `ν_H(insert 1 S, A) = ν_H(S, A)`. -/
@[simp, grind =]
theorem nuH_insert_one_left (S A : Set G) : nuH (insert 1 S) A = nuH S A := by
  have hiff : ∀ n : ℕ, nuH (insert 1 S) A ≤ n ↔ nuH S A ≤ n := fun n ↦ by
    rw [nuH_le_natCast_iff, nuH_le_natCast_iff, setPowLe_insert_one]
  apply le_antisymm
  · rcases nuH_values_nat S A with htop | ⟨n, hn⟩
    · rw [htop]; exact le_top
    · rw [hn]; exact (hiff n).mpr hn.le
  · rcases nuH_values_nat (insert 1 S) A with htop | ⟨n, hn⟩
    · rw [htop]; exact le_top
    · rw [hn]; exact (hiff n).mp hn.le

/-- `ν_H(S, S) = 1` for every non-trivial subset `S`. -/
theorem nuH_self_of_isNonTrivSubset {S : Set G} (hS : IsNonTrivSubset S) : nuH S S = 1 :=
  nuH_eq_one_iff.mpr ⟨hS, Set.subset_insert 1 S⟩

/-- Submultiplicativity `ν_H(S, U) ≤ ν_H(S, T) * ν_H(T, U)` whenever `T` is non-trivial. -/
theorem nuH_triangle {S T U : Set G} (hT : IsNonTrivSubset T) :
    nuH S U ≤ nuH S T * nuH T U := by
  rcases nuH_values_nat S T with hST | ⟨m, hm⟩
  · by_cases hTU0 : nuH T U = 0
    · have hUsub : U ⊆ {1} := nuH_eq_zero_iff.mp hTU0
      rw [nuH_eq_zero_iff.mpr hUsub]; exact zero_le
    · rw [hST, ENNReal.top_mul hTU0]; exact le_top
  rcases nuH_values_nat T U with hTU | ⟨n, hn⟩
  · have hm0 : (m : ℝ≥0∞) ≠ 0 := by
      have h1 : (1 : ℝ≥0∞) ≤ m := hm ▸ one_le_nuH hT
      exact (zero_lt_one.trans_le h1).ne'
    rw [hm, hTU, ENNReal.mul_top hm0]; exact le_top
  rw [hm, hn, ← Nat.cast_mul, nuH_le_natCast_iff]
  have h1 : T ⊆ setPowLe S m := nuH_le_natCast_iff.mp hm.le
  have h2 : U ⊆ setPowLe T n := nuH_le_natCast_iff.mp hn.le
  exact h2.trans ((setPowLe_mono_left h1 n).trans (setPowLe_setPowLe_subset S m n))

/-- `ν_H` is a multiplicative asymmetric metric on `{S : Set G // IsNonTrivSubset S}`. -/
theorem isMulAsymMetric_nuH_nonTriv :
    Metric.IsMulAsymMetric (fun S T : {S : Set G // IsNonTrivSubset S} ↦ nuH S.1 T.1) where
  one_le _ T := one_le_nuH T.2
  self S := nuH_self_of_isNonTrivSubset S.2
  triangle _ T _ := nuH_triangle T.2

/-- `ρ` is an additive asymmetric metric on `{S : Set G // IsNonTrivSubset S}`. -/
theorem isAsymMetric_rho_nonTriv :
    Metric.IsAsymMetric (fun S T : {S : Set G // IsNonTrivSubset S} ↦ rho S.1 T.1) :=
  isMulAsymMetric_nuH_nonTriv.asymLog

/-- `ν_H` is a nondegenerate multiplicative asymmetric metric on `S'(G)*`. -/
theorem isNondegenerateMulAsymMetric_nuH_withoutOne :
    Metric.IsNondegenerateMulAsymMetric
      (fun S T : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S} ↦ nuH S.1 T.1) where
  one_le _ T := one_le_nuH T.2.2
  self S := nuH_self_of_isNonTrivSubset S.2.2
  triangle _ T _ := nuH_triangle T.2.2
  eq_of_one {S T} h1 h2 := by
    have heq := (nuH_eq_one_and_iff.mp ⟨h1, h2⟩).1
    apply Subtype.ext; ext x
    by_cases hx : x = 1
    · subst hx; simp [S.2.1, T.2.1]
    · have := Set.ext_iff.mp heq x; simpa [hx] using this

/-- `ν_H` is a nondegenerate multiplicative asymmetric metric on `S''(G)*`. -/
theorem isNondegenerateMulAsymMetric_nuH_withOne :
    Metric.IsNondegenerateMulAsymMetric
      (fun S T : {S : Set G // 1 ∈ S ∧ IsNonTrivSubset S} ↦ nuH S.1 T.1) where
  one_le _ T := one_le_nuH T.2.2
  self S := nuH_self_of_isNonTrivSubset S.2.2
  triangle _ T _ := nuH_triangle T.2.2
  eq_of_one {S T} h1 h2 := by
    have heq := (nuH_eq_one_and_iff.mp ⟨h1, h2⟩).1
    apply Subtype.ext; ext x
    by_cases hx : x = 1
    · subst hx; simp [S.2.1, T.2.1]
    · have := Set.ext_iff.mp heq x; simpa [hx] using this

/-- `ρ̂` is an extended metric on `S''(G)*`. -/
theorem isExtMetric_symRho_withOne :
    Metric.IsExtMetric
      (fun S T : {S : Set G // 1 ∈ S ∧ IsNonTrivSubset S} ↦ symRho S.1 T.1) :=
  (Metric.isExtMetric_symmetrize_iff
    (isNondegenerateMulAsymMetric_nuH_withOne (G := G)).toIsMulAsymMetric.asymLog).mpr
    (isNondegenerateMulAsymMetric_nuH_withOne (G := G)).asymLog

/-- `ρ̂` is an extended metric on `S'(G)*`. -/
theorem isExtMetric_symRho_withoutOne :
    Metric.IsExtMetric
      (fun S T : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S} ↦ symRho S.1 T.1) :=
  (Metric.isExtMetric_symmetrize_iff
    (isNondegenerateMulAsymMetric_nuH_withoutOne (G := G)).toIsMulAsymMetric.asymLog).mpr
    (isNondegenerateMulAsymMetric_nuH_withoutOne (G := G)).asymLog

/-- `nuH` respects the equivalence relation `oneEquivSetoid G`. -/
theorem nuH_congr_oneEquiv {S₁ S₂ T₁ T₂ : Set G}
    (hS : (oneEquivSetoid G).r S₁ S₂) (hT : (oneEquivSetoid G).r T₁ T₂) :
    nuH S₁ T₁ = nuH S₂ T₂ := by
  have hIns : ∀ {A B : Set G}, A \ {1} = B \ {1} → insert (1 : G) A = insert (1 : G) B := by
    intro A B h; ext x; by_cases hx : x = 1
    · simp [hx]
    · simpa [hx] using Set.ext_iff.mp h x
  rw [← nuH_insert_one_left S₁, ← nuH_insert_one_right _ T₁,
    hIns hS, hIns hT, nuH_insert_one_left, nuH_insert_one_right]

/-- The induced multiplicative function `ν̃_H([S], [T]) = ν_H(S, T)` on `QuotSubsets G`. -/
noncomputable def quotNuH : QuotSubsets G → QuotSubsets G → ℝ≥0∞ :=
  Quotient.lift₂ nuH fun _ _ _ _ h1 h2 ↦ nuH_congr_oneEquiv h1 h2

@[simp, grind =]
theorem quotNuH_mk (S T : Set G) :
    quotNuH (Quotient.mk (oneEquivSetoid G) S) (Quotient.mk (oneEquivSetoid G) T) = nuH S T := rfl

/-- The induced logarithmic function `ρ̃([S], [T]) = log ν̃_H([S], [T])` on `QuotSubsets G`. -/
noncomputable def quotRho (q₁ q₂ : QuotSubsets G) : ℝ≥0∞ := Metric.asymLog (quotNuH q₁ q₂)

theorem quotRho_def (q₁ q₂ : QuotSubsets G) : quotRho q₁ q₂ = Metric.asymLog (quotNuH q₁ q₂) := rfl

@[simp, grind =]
theorem quotRho_mk (S T : Set G) :
    quotRho (Quotient.mk (oneEquivSetoid G) S) (Quotient.mk (oneEquivSetoid G) T) = rho S T := rfl

/-- Non-triviality predicate on the quotient `QuotSubsets G` (`[S] ∈ S~(G)*`). -/
def IsNonTrivQuot (q : QuotSubsets G) : Prop :=
  Quotient.liftOn q IsNonTrivSubset fun A B h ↦ propext <| by
    rw [isNonTrivSubset_iff_diff_nonempty, isNonTrivSubset_iff_diff_nonempty, h]

@[simp, grind =]
theorem isNonTrivQuot_mk (S : Set G) :
    IsNonTrivQuot (Quotient.mk (oneEquivSetoid G) S) ↔ IsNonTrivSubset S := Iff.rfl

/-- `subsetsWithoutOneEquivWithOne` is an isometry for `ν_H`. -/
theorem isAsymIsometry_subsetsWithoutOneEquivWithOne_nuH :
    Metric.IsAsymIsometry
      (fun S T : subsetsWithoutOne G ↦ nuH S.1 T.1)
      (fun S T : subsetsWithOne G ↦ nuH S.1 T.1)
      (subsetsWithoutOneEquivWithOne G) :=
  ⟨fun S T ↦ by simp, (subsetsWithoutOneEquivWithOne G).bijective⟩

/-- `subsetsWithoutOneEquivQuot` is an isometry between `(S'(G), ν_H)` and `(S~(G), ν̃_H)`. -/
theorem isAsymIsometry_subsetsWithoutOneEquivQuot_nuH :
    Metric.IsAsymIsometry
      (fun S T : subsetsWithoutOne G ↦ nuH S.1 T.1)
      quotNuH (subsetsWithoutOneEquivQuot G) :=
  ⟨fun _ _ ↦ rfl, (subsetsWithoutOneEquivQuot G).bijective⟩

/-- `subsetsWithOneEquivQuot` is an isometry between `(S''(G), ν_H)` and `(S~(G), ν̃_H)`. -/
theorem isAsymIsometry_subsetsWithOneEquivQuot_nuH :
    Metric.IsAsymIsometry
      (fun S T : subsetsWithOne G ↦ nuH S.1 T.1)
      quotNuH (subsetsWithOneEquivQuot G) :=
  ⟨fun _ _ ↦ rfl, (subsetsWithOneEquivQuot G).bijective⟩

/-- `ν̃_H` is a nondegenerate multiplicative asymmetric metric on `S~(G)*`. -/
theorem isNondegenerateMulAsymMetric_quotNuH_nonTriv :
    Metric.IsNondegenerateMulAsymMetric
      (fun p q : {q : QuotSubsets G // IsNonTrivQuot q} ↦ quotNuH p.1 q.1) where
  one_le p q := by
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
    induction p using Quotient.inductionOn with | h S =>
    induction q using Quotient.inductionOn with | h T =>
    exact one_le_nuH hq
  self p := by
    rcases p with ⟨p, hp⟩
    induction p using Quotient.inductionOn with | h S =>
    exact nuH_self_of_isNonTrivSubset hp
  triangle p q r := by
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩; rcases r with ⟨r, hr⟩
    induction p using Quotient.inductionOn with | h S =>
    induction q using Quotient.inductionOn with | h T =>
    induction r using Quotient.inductionOn with | h U =>
    exact nuH_triangle hq
  eq_of_one {p q} h1 h2 := by
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
    apply Subtype.ext
    induction p using Quotient.inductionOn with | h S =>
    induction q using Quotient.inductionOn with | h T =>
    exact Quotient.sound (nuH_eq_one_and_iff.mp ⟨h1, h2⟩).1

/-- For `1 ∈ S` and `1 ∈ T`, `S ∪ T ⊆ S * T`. -/
theorem union_subset_mul_of_one_mem {S T : Set G} (hS : (1 : G) ∈ S) (hT : (1 : G) ∈ T) :
    S ∪ T ⊆ S * T :=
  Set.union_subset (Set.subset_mul_left S hT) (Set.subset_mul_right T hS)

/-- For `1 ∈ S` and `1 ∈ T`, `S * T ⊆ (S ∪ T) ^ 2`. -/
theorem mul_subset_union_sq (S T : Set G) : S * T ⊆ (S ∪ T) ^ 2 := by
  rw [sq]
  exact Set.mul_subset_mul Set.subset_union_left Set.subset_union_right

/-- For `1 ∈ S`, `ν_H(S ∪ T, S * T) ≤ 2`. -/
theorem nuH_union_mul_le {S T : Set G} (hS : (1 : G) ∈ S) :
    nuH (S ∪ T) (S * T) ≤ 2 := by
  have h1 : (1 : G) ∈ S ∪ T := Or.inl hS
  have hle : nuH (S ∪ T) (S * T) ≤ (2 : ℕ) := by
    rw [nuH_le_natCast_iff, setPowLe_eq_pow_of_one_mem h1]
    exact mul_subset_union_sq S T
  simpa using hle

/-- For `1 ∈ S` and `1 ∈ T`, `ν_H(S * T, S ∪ T) ≤ 1`. -/
theorem nuH_mul_union_le {S T : Set G} (hS : (1 : G) ∈ S) (hT : (1 : G) ∈ T) :
    nuH (S * T) (S ∪ T) ≤ 1 := by
  have h1 : (1 : G) ∈ S * T := ⟨1, hS, 1, hT, mul_one 1⟩
  have hle : nuH (S * T) (S ∪ T) ≤ (1 : ℕ) := by
    rw [nuH_le_natCast_iff, setPowLe_eq_pow_of_one_mem h1, pow_one]
    exact union_subset_mul_of_one_mem hS hT
  simpa using hle

end NuHAndRho

section LeftInvariantFunctions

variable {G : Type*} [Group G]

/-- The quotient map `η(x, y) = x⁻¹ * y` on `G × G`. -/
def diffMap (p : G × G) : G := p.1⁻¹ * p.2

theorem diffMap_def (p : G × G) : diffMap p = p.1⁻¹ * p.2 := rfl

@[simp, grind =]
theorem diffMap_apply (x y : G) : diffMap (x, y) = x⁻¹ * y := rfl

/-- Left-invariant extended-valued functions on `(G × G) \ η⁻¹(A)`. -/
abbrev LeftInvFun (A : Set G) : Type _ :=
  {g : {p : G × G // diffMap p ∉ A} → ℝ≥0∞ //
    ∀ (a : G) (p : {p : G × G // diffMap p ∉ A}),
      g ⟨(a * p.1.1, a * p.1.2), by simpa [diffMap] using p.2⟩ = g p}

/-- Canonical bijection `φ : ({x // x ∉ A} → ℝ≥0∞) ≃ LeftInvFun A` sending `f` to `f ∘ η`. -/
def leftInvFuncEquiv (A : Set G) : ({x : G // x ∉ A} → ℝ≥0∞) ≃ LeftInvFun A where
  toFun f := ⟨fun p ↦ f ⟨diffMap p.1, p.2⟩, fun a p ↦ by
    have hd : diffMap (a * p.1.1, a * p.1.2) = diffMap p.1 := by simp [diffMap]
    exact congrArg f (Subtype.ext hd)⟩
  invFun g := fun x ↦ g.1 ⟨(1, x.1), by simpa [diffMap] using x.2⟩
  left_inv f := by funext x; exact congrArg f (Subtype.ext (by simp [diffMap]))
  right_inv g := by
    apply Subtype.ext; funext p
    have h := g.2 p.1.1 ⟨(1, diffMap p.1), by simpa [diffMap] using p.2⟩
    have hp : (⟨(p.1.1 * 1, p.1.1 * diffMap p.1), by simpa [diffMap] using p.2⟩ :
        {q : G × G // diffMap q ∉ A}) = p := by
      apply Subtype.ext; ext <;> simp [diffMap]
    rw [hp] at h
    exact h.symm

@[simp, grind =]
theorem leftInvFuncEquiv_apply (A : Set G) (f : {x : G // x ∉ A} → ℝ≥0∞)
    (p : {p : G × G // diffMap p ∉ A}) :
    (leftInvFuncEquiv A f).1 p = f ⟨diffMap p.1, p.2⟩ := rfl

@[simp, grind =]
theorem leftInvFuncEquiv_symm_apply (A : Set G) (g : LeftInvFun A) (x : {x : G // x ∉ A}) :
    (leftInvFuncEquiv A).symm g x = g.1 ⟨(1, x.1), by simpa [diffMap] using x.2⟩ := rfl

/-- `leftInvFuncEquiv A` is an isometry for the additive function-space metric `μ`. -/
theorem isAsymIsometry_leftInvFuncEquiv_add (A : Set G) :
    Metric.IsAsymIsometry Metric.funcAddMetric
      (fun g₁ g₂ : LeftInvFun A ↦ Metric.funcAddMetric g₁.1 g₂.1)
      (leftInvFuncEquiv A) := by
  refine ⟨fun f₁ f₂ ↦ ?_, (leftInvFuncEquiv A).bijective⟩
  have hiff : ∀ r : ℝ≥0,
      Metric.funcAddMetric (leftInvFuncEquiv A f₁).1 (leftInvFuncEquiv A f₂).1 ≤ r ↔
        Metric.funcAddMetric f₁ f₂ ≤ r := fun r ↦ by
    rw [Metric.funcAddMetric_le_coe_iff, Metric.funcAddMetric_le_coe_iff]
    constructor
    · intro h x
      have hx := h ⟨(1, x.1), by simpa [diffMap] using x.2⟩
      have heq : (⟨diffMap (1, x.1), by simpa [diffMap] using x.2⟩ : {y : G // y ∉ A}) = x :=
        Subtype.ext (by simp [diffMap])
      simpa [leftInvFuncEquiv_apply, heq] using hx
    · intro h p
      exact h ⟨diffMap p.1, p.2⟩
  refine le_antisymm ?_ ?_
  · by_cases htop : Metric.funcAddMetric f₁ f₂ = ⊤
    · rw [htop]; exact le_top
    · exact ((hiff _).mpr (ENNReal.coe_toNNReal htop).ge).trans (ENNReal.coe_toNNReal htop).le
  · by_cases htop : Metric.funcAddMetric (leftInvFuncEquiv A f₁).1 (leftInvFuncEquiv A f₂).1 = ⊤
    · change Metric.funcAddMetric f₁ f₂ ≤
        Metric.funcAddMetric (leftInvFuncEquiv A f₁).1 (leftInvFuncEquiv A f₂).1
      rw [htop]; exact le_top
    · exact ((hiff _).mp (ENNReal.coe_toNNReal htop).ge).trans (ENNReal.coe_toNNReal htop).le

/-- `leftInvFuncEquiv A` is an isometry for the symmetrized function-space metric `μ̂`. -/
theorem isAsymIsometry_leftInvFuncEquiv_symAdd (A : Set G) :
    Metric.IsAsymIsometry (Metric.symmetrize Metric.funcAddMetric)
      (Metric.symmetrize (fun g₁ g₂ : LeftInvFun A ↦ Metric.funcAddMetric g₁.1 g₂.1))
      (leftInvFuncEquiv A) :=
  ⟨fun f₁ f₂ ↦ by
    simp only [Metric.symmetrize_apply,
      (isAsymIsometry_leftInvFuncEquiv_add A).1 f₁ f₂,
      (isAsymIsometry_leftInvFuncEquiv_add A).1 f₂ f₁],
    (leftInvFuncEquiv A).bijective⟩

/-- Functions on `G \ A` taking values in `J ⊆ ℝ≥0∞` correspond bijectively to left-invariant
functions on `(G × G) \ η⁻¹(A)` taking values in `J`. -/
def leftInvFuncSubsetEquiv (A : Set G) (J : Set ℝ≥0∞) :
    {f : {x : G // x ∉ A} → ℝ≥0∞ // ∀ x, f x ∈ J} ≃
      {g : LeftInvFun A // ∀ p, g.1 p ∈ J} where
  toFun f := ⟨leftInvFuncEquiv A f.1, fun p ↦ f.2 ⟨diffMap p.1, p.2⟩⟩
  invFun g := ⟨(leftInvFuncEquiv A).symm g.1, fun x ↦ g.2 ⟨(1, x.1), by simpa [diffMap] using x.2⟩⟩
  left_inv f := Subtype.ext ((leftInvFuncEquiv A).left_inv f.1)
  right_inv g := Subtype.ext ((leftInvFuncEquiv A).right_inv g.1)

/-- `leftInvFuncSubsetEquiv A J` is an isometry for `μ`. -/
theorem isAsymIsometry_leftInvFuncSubsetEquiv_add (A : Set G) (J : Set ℝ≥0∞) :
    Metric.IsAsymIsometry
      (fun f₁ f₂ : {f : {x : G // x ∉ A} → ℝ≥0∞ // ∀ x, f x ∈ J} ↦
        Metric.funcAddMetric f₁.1 f₂.1)
      (fun g₁ g₂ : {g : LeftInvFun A // ∀ p, g.1 p ∈ J} ↦
        Metric.funcAddMetric g₁.1.1 g₂.1.1)
      (leftInvFuncSubsetEquiv A J) :=
  ⟨fun f₁ f₂ ↦ (isAsymIsometry_leftInvFuncEquiv_add A).1 f₁.1 f₂.1,
    (leftInvFuncSubsetEquiv A J).bijective⟩

end LeftInvariantFunctions

section FunctionSpaceEmbedding

variable {G : Type*} [Group G]

/-- For `n ≥ 1`, `T ⊆ S^{\le n}` if and only if `ν_S(x) ≤ n * ν_T(x)` for every `x : G`. -/
theorem subset_setPowLe_iff_wordLen_le_mul {S T : Set G} {n : ℕ} (hn : 1 ≤ n) :
    T ⊆ setPowLe S n ↔ ∀ x : G, wordLen S x ≤ (n : ℝ≥0∞) * wordLen T x := by
  constructor
  · intro hsub x
    rcases wordLen_values_nat T x with htop | ⟨m, hm⟩
    · have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      rw [htop, ENNReal.mul_top hn0]; exact le_top
    · rw [hm, ← Nat.cast_mul, wordLen_le_natCast_iff]
      have hxm : x ∈ setPowLe T m := wordLen_le_natCast_iff.mp hm.le
      exact setPowLe_setPowLe_subset S n m (setPowLe_mono_left hsub m hxm)
  · intro hle x hxT
    have hTx : wordLen T x ≤ (1 : ℕ) :=
      wordLen_le_natCast_iff.mpr (mem_setPowLe.mpr ⟨1, le_rfl, by simpa using hxT⟩)
    rw [← wordLen_le_natCast_iff]
    calc
      wordLen S x ≤ (n : ℝ≥0∞) * wordLen T x := hle x
      _ ≤ (n : ℝ≥0∞) * (1 : ℕ) := by gcongr
      _ = n := by simp

/-- For every `S : Set G` and non-trivial `T : Set G`,
`ν_H(S, T) = λ(ν_T|_{G^\times}, ν_S|_{G^\times})`. -/
theorem funcMulMetric_wordLen_eq_nuH (S : Set G) {T : Set G} (hT : IsNonTrivSubset T) :
    Metric.funcMulMetric (fun x : {x : G // x ≠ 1} ↦ wordLen T x.1)
      (fun x : {x : G // x ≠ 1} ↦ wordLen S x.1) = nuH S T := by
  have hiff : ∀ s : ℝ≥0, 1 ≤ s →
      (Metric.funcMulMetric (fun x : {x : G // x ≠ 1} ↦ wordLen T x.1)
          (fun x : {x : G // x ≠ 1} ↦ wordLen S x.1) ≤ s ↔ nuH S T ≤ s) := by
    intro s hs
    rw [Metric.funcMulMetric_le_coe_iff _ _ hs]
    constructor
    · intro h
      rw [nuH_eq_iSup]
      refine iSup₂_le fun t ht ↦ ?_
      by_cases ht1 : t = 1
      · simp [ht1, wordLen_eq_zero_iff.mpr rfl]
      · have hTt : wordLen T t = 1 := by
          have hmem : t ∈ wordLen T ⁻¹' {1} := by rw [wordLen_preimage_one]; exact ⟨ht, ht1⟩
          simpa using hmem
        simpa [hTt] using h ⟨t, ht1⟩
    · intro h x
      rcases nuH_values_nat S T with htop | ⟨n, hn⟩
      · rw [htop] at h; exact (ENNReal.not_top_le_coe h).elim
      · have hns : (n : ℝ≥0∞) ≤ s := hn ▸ h
        have hn1 : 1 ≤ n := by
          have : (1 : ℝ≥0∞) ≤ n := hn ▸ one_le_nuH hT
          exact_mod_cast this
        have hsub : T ⊆ setPowLe S n := nuH_le_natCast_iff.mp hn.le
        have hle := (subset_setPowLe_iff_wordLen_le_mul hn1).mp hsub x.1
        exact hle.trans (by gcongr)
  apply le_antisymm
  · by_cases htop : nuH S T = ⊤
    · rw [htop]; exact le_top
    · have h1 : 1 ≤ (nuH S T).toNNReal := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal htop]
        exact one_le_nuH hT
      exact ((hiff _ h1).mpr (ENNReal.coe_toNNReal htop).ge).trans (ENNReal.coe_toNNReal htop).le
  · by_cases htop :
        Metric.funcMulMetric (fun x : {x : G // x ≠ 1} ↦ wordLen T x.1)
          (fun x : {x : G // x ≠ 1} ↦ wordLen S x.1) = ⊤
    · rw [htop]; exact le_top
    · have h1 : 1 ≤ (Metric.funcMulMetric (fun x : {x : G // x ≠ 1} ↦ wordLen T x.1)
          (fun x : {x : G // x ≠ 1} ↦ wordLen S x.1)).toNNReal := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal htop]
        exact Metric.one_le_funcMulMetric _ _
      exact ((hiff _ h1).mp (ENNReal.coe_toNNReal htop).ge).trans (ENNReal.coe_toNNReal htop).le

/-- For every `S : Set G` and non-trivial `T : Set G`,
`ρ(S, T) = μ(log ν_T|_{G^\times}, log ν_S|_{G^\times})`. -/
theorem funcAddMetric_asymLog_wordLen_eq_rho {S T : Set G} (hT : IsNonTrivSubset T) :
    Metric.funcAddMetric (fun x : {x : G // x ≠ 1} ↦ Metric.asymLog (wordLen T x.1))
      (fun x : {x : G // x ≠ 1} ↦ Metric.asymLog (wordLen S x.1)) = rho S T := by
  have hge : ∀ (A : Set G) (x : {x : G // x ≠ 1}), 1 ≤ wordLen A x.1 := fun A x ↦ by
    rcases wordLen_values_nat A x.1 with htop | ⟨n, hn⟩
    · rw [htop]; exact le_top
    · rw [hn]
      have hn0 : n ≠ 0 := fun h0 ↦ x.2 (wordLen_eq_zero_iff.mp (by simpa [h0] using hn))
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  rw [Metric.funcAddMetric_eq_asymLog_funcMulMetric, rho_def, ← funcMulMetric_wordLen_eq_nuH S hT]
  congr 1; congr 1
  · funext x; exact Metric.asymExp_asymLog (hge T x)
  · funext x; exact Metric.asymExp_asymLog (hge S x)

/-- The map `ζ : S'(G)* → (G^\times → ℝ≥0∞)` sending `S` to `log ν_S`. -/
noncomputable def wordLenLogMap (S : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S}) :
    {x : G // x ≠ 1} → ℝ≥0∞ :=
  fun x ↦ Metric.asymLog (wordLen S.1 x.1)

theorem wordLenLogMap_def (S : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S}) (x : {x : G // x ≠ 1}) :
    wordLenLogMap S x = Metric.asymLog (wordLen S.1 x.1) := rfl

/-- `ζ : S'(G)* → (G^\times → ℝ≥0∞)` is injective. -/
theorem wordLenLogMap_injective :
    Function.Injective (wordLenLogMap (G := G)) := by
  intro S T hST
  apply Subtype.ext; ext x
  by_cases hx : x = 1
  · subst hx; simp [S.2.1, T.2.1]
  · have hge : ∀ (A : Set G), 1 ≤ wordLen A x := fun A ↦ by
      rcases wordLen_values_nat A x with htop | ⟨n, hn⟩
      · rw [htop]; exact le_top
      · rw [hn]
        have hn0 : n ≠ 0 := fun h0 ↦ hx (wordLen_eq_zero_iff.mp (by simpa [h0] using hn))
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hval : Metric.asymLog (wordLen S.1 x) = Metric.asymLog (wordLen T.1 x) :=
      congrFun hST ⟨x, hx⟩
    have h1 : wordLen S.1 x = 1 ↔ wordLen T.1 x = 1 := by
      rw [← Metric.asymLog_eq_zero_iff (hge S.1), ← Metric.asymLog_eq_zero_iff (hge T.1), hval]
    have hmemS : x ∈ S.1 ↔ wordLen S.1 x = 1 := by
      have := Set.ext_iff.mp (wordLen_preimage_one S.1) x
      simpa [hx] using this.symm
    have hmemT : x ∈ T.1 ↔ wordLen T.1 x = 1 := by
      have := Set.ext_iff.mp (wordLen_preimage_one T.1) x
      simpa [hx] using this.symm
    exact hmemS.trans (h1.trans hmemT.symm)

/-- `ζ` is anti-isometric with respect to `ρ` and `μ`: `ρ(S, T) = μ(ζ(T), ζ(S))`. -/
theorem wordLenLogMap_antiIsometric (S T : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S}) :
    rho S.1 T.1 = Metric.funcAddMetric (wordLenLogMap T) (wordLenLogMap S) :=
  (funcAddMetric_asymLog_wordLen_eq_rho T.2.2).symm

/-- `ζ : (S'(G)*, ρ̂) → (G^\times → ℝ≥0∞, μ̂)` is an isometric injection. -/
theorem wordLenLogMap_isAsymIsometric_sym :
    Metric.IsAsymIsometric
      (fun S T : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S} ↦ symRho S.1 T.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (wordLenLogMap (G := G)) := fun S T ↦ by
  simp only [symRho_def, Metric.symmetrize_apply, wordLenLogMap_antiIsometric, max_comm]

/-- The composite map `φ ∘ ζ : S'(G)* → F_L(G² \ Δ(G))` sending `S` to `log d_S`. -/
noncomputable def wordDistLogMap (S : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S}) :
    LeftInvFun ({1} : Set G) :=
  leftInvFuncEquiv ({1} : Set G) (fun x : {x : G // x ∉ ({1} : Set G)} ↦
    wordLenLogMap S ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩)

theorem wordDistLogMap_apply (S : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S})
    (p : {p : G × G // diffMap p ∉ ({1} : Set G)}) :
    (wordDistLogMap S).1 p = Metric.asymLog (wordDist S.1 p.1.1 p.1.2) := by
  rw [wordDist_eq_wordLen]; rfl

/-- `φ ∘ ζ : (S'(G)*, ρ̂) → (F_L(G² \ Δ(G)), μ̂)` is injective. -/
theorem wordDistLogMap_injective : Function.Injective (wordDistLogMap (G := G)) := by
  intro S T hST
  have hfn := (leftInvFuncEquiv ({1} : Set G)).injective hST
  apply wordLenLogMap_injective
  funext x
  exact congrFun hfn ⟨x.1, Set.mem_singleton_iff.not.mpr x.2⟩

/-- `φ ∘ ζ : (S'(G)*, ρ̂) → (F_L(G² \ Δ(G)), μ̂)` is an isometric map. -/
theorem wordDistLogMap_isAsymIsometric_sym :
    Metric.IsAsymIsometric
      (fun S T : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S} ↦ symRho S.1 T.1)
      (Metric.symmetrize (fun g₁ g₂ : LeftInvFun ({1} : Set G) ↦ Metric.funcAddMetric g₁.1 g₂.1))
      (wordDistLogMap (G := G)) := fun S T ↦ by
  rw [wordDistLogMap, wordDistLogMap,
    (isAsymIsometry_leftInvFuncEquiv_symAdd ({1} : Set G)).1]
  have hEq : ∀ (A B : {S : Set G // 1 ∉ S ∧ IsNonTrivSubset S}),
      Metric.funcAddMetric
        (fun x : {x : G // x ∉ ({1} : Set G)} ↦
          wordLenLogMap A ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩)
        (fun x : {x : G // x ∉ ({1} : Set G)} ↦
          wordLenLogMap B ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩) =
      Metric.funcAddMetric (wordLenLogMap A) (wordLenLogMap B) := fun A B ↦ by
    have hle : ∀ r : ℝ≥0,
        Metric.funcAddMetric
          (fun x : {x : G // x ∉ ({1} : Set G)} ↦
            wordLenLogMap A ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩)
          (fun x : {x : G // x ∉ ({1} : Set G)} ↦
            wordLenLogMap B ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩) ≤ r ↔
        Metric.funcAddMetric (wordLenLogMap A) (wordLenLogMap B) ≤ r := fun r ↦ by
      rw [Metric.funcAddMetric_le_coe_iff, Metric.funcAddMetric_le_coe_iff]
      exact ⟨fun h x ↦ h ⟨x.1, Set.mem_singleton_iff.not.mpr x.2⟩,
        fun h x ↦ h ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩⟩
    apply le_antisymm
    · by_cases ht : Metric.funcAddMetric (wordLenLogMap A) (wordLenLogMap B) = ⊤
      · rw [ht]; exact le_top
      · exact ((hle _).mpr (ENNReal.coe_toNNReal ht).ge).trans (ENNReal.coe_toNNReal ht).le
    · by_cases ht : Metric.funcAddMetric
          (fun x : {x : G // x ∉ ({1} : Set G)} ↦
            wordLenLogMap A ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩)
          (fun x : {x : G // x ∉ ({1} : Set G)} ↦
            wordLenLogMap B ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩) = ⊤
      · rw [ht]; exact le_top
      · exact ((hle _).mp (ENNReal.coe_toNNReal ht).ge).trans (ENNReal.coe_toNNReal ht).le
  have hsym := wordLenLogMap_isAsymIsometric_sym S T
  simp only [Metric.symmetrize_apply] at hsym ⊢
  rw [hEq S T, hEq T S]
  exact hsym

end FunctionSpaceEmbedding

section FiniteMetricSubspaces

/-- The family `S'_{fg}(G)` of finite symmetric generating subsets not containing `1`. -/
def fgSubsetsWithoutOne (G : Type*) [Group G] : Set (Set G) :=
  {S : Set G | 1 ∉ S ∧ IsFGSet S}

theorem fgSubsetsWithoutOne_def (G : Type*) [Group G] :
    fgSubsetsWithoutOne G = {S : Set G | 1 ∉ S ∧ IsFGSet S} := rfl

@[simp, grind =]
theorem mem_fgSubsetsWithoutOne {G : Type*} [Group G] {S : Set G} :
    S ∈ fgSubsetsWithoutOne G ↔ 1 ∉ S ∧ IsFGSet S := Iff.rfl

/-- The family `S'_{fg}(G)_n` of `n`-element finite symmetric generating subsets without `1`. -/
def fgSubsetsWithoutOneCard (G : Type*) [Group G] (n : ℕ) : Set (Set G) :=
  {S ∈ fgSubsetsWithoutOne G | S.ncard = n}

theorem fgSubsetsWithoutOneCard_def (G : Type*) [Group G] (n : ℕ) :
    fgSubsetsWithoutOneCard G n = {S ∈ fgSubsetsWithoutOne G | S.ncard = n} := rfl

@[simp, grind =]
theorem mem_fgSubsetsWithoutOneCard {G : Type*} [Group G] {n : ℕ} {S : Set G} :
    S ∈ fgSubsetsWithoutOneCard G n ↔ S ∈ fgSubsetsWithoutOne G ∧ S.ncard = n := Iff.rfl

/-- The family `S'_{nfg}(G)*` of non-trivial subsets `S ⊆ G \ {1}` with `S^\infty = G` and
`S = C_A` for some finite `A ⊆ G \ {1}`. -/
def nfgSubsetsWithoutOne (G : Type*) [Group G] : Set (Set G) :=
  {S : Set G | 1 ∉ S ∧ IsNonTrivSubset S ∧ IsGenSet S ∧
    ∃ A : Set G, A ⊆ Set.univ \ {1} ∧ A.Finite ∧ S = symmConjClosure A}

theorem nfgSubsetsWithoutOne_def (G : Type*) [Group G] :
    nfgSubsetsWithoutOne G =
      {S : Set G | 1 ∉ S ∧ IsNonTrivSubset S ∧ IsGenSet S ∧
        ∃ A : Set G, A ⊆ Set.univ \ {1} ∧ A.Finite ∧ S = symmConjClosure A} := rfl

@[simp, grind =]
theorem mem_nfgSubsetsWithoutOne {G : Type*} [Group G] {S : Set G} :
    S ∈ nfgSubsetsWithoutOne G ↔ 1 ∉ S ∧ IsNonTrivSubset S ∧ IsGenSet S ∧
      ∃ A : Set G, A ⊆ Set.univ \ {1} ∧ A.Finite ∧ S = symmConjClosure A := Iff.rfl

/-- The family `S'_{nfg}(G)*_n` with `|A| = n`. -/
def nfgSubsetsWithoutOneCard (G : Type*) [Group G] (n : ℕ) : Set (Set G) :=
  {S : Set G | 1 ∉ S ∧ IsNonTrivSubset S ∧ IsGenSet S ∧
    ∃ A : Set G, A ⊆ Set.univ \ {1} ∧ A.Finite ∧ A.ncard = n ∧ S = symmConjClosure A}

theorem nfgSubsetsWithoutOneCard_def (G : Type*) [Group G] (n : ℕ) :
    nfgSubsetsWithoutOneCard G n =
      {S : Set G | 1 ∉ S ∧ IsNonTrivSubset S ∧ IsGenSet S ∧
        ∃ A : Set G, A ⊆ Set.univ \ {1} ∧ A.Finite ∧ A.ncard = n ∧ S = symmConjClosure A} := rfl

@[simp, grind =]
theorem mem_nfgSubsetsWithoutOneCard {G : Type*} [Group G] {n : ℕ} {S : Set G} :
    S ∈ nfgSubsetsWithoutOneCard G n ↔ 1 ∉ S ∧ IsNonTrivSubset S ∧ IsGenSet S ∧
      ∃ A : Set G, A ⊆ Set.univ \ {1} ∧ A.Finite ∧ A.ncard = n ∧ S = symmConjClosure A := Iff.rfl

/-- If `S` generates `G` and `B` is finite, then `ν_H(S, B) < ⊤`. -/
theorem nuH_lt_top_of_isGenSet_finite {G : Type*} [Group G] {S B : Set G}
    (hS : IsGenSet S) (hB : B.Finite) : nuH S B < ⊤ := by
  have hfin : ∀ b ∈ B, wordLen S b < ⊤ := fun b _ ↦ by
    rw [wordLen_lt_top_iff, isGenSet_iff.mp hS]; exact Set.mem_univ b
  refine Set.Finite.induction_on B hB (by simp) ?_ hfin
  intro a s _ _ ih hfin'
  rw [nuH_eq_iSup, iSup_insert]
  exact max_lt (hfin' a (Set.mem_insert a s))
    (by rw [← nuH_eq_iSup]; exact ih fun b hb ↦ hfin' b (Set.mem_insert_of_mem a hb))

/-- On finite symmetric generating sets, `ν_H(S, T) < ⊤`. -/
theorem nuH_lt_top_of_isFGSet {G : Type*} [Group G] {S T : Set G}
    (hS : IsFGSet S) (hT : IsFGSet T) : nuH S T < ⊤ :=
  nuH_lt_top_of_isGenSet_finite hS.1 hT.2.2

private lemma symRho_lt_top_of_nuH_lt_top {G : Type*} [Group G] {S T : Set G}
    (hST : nuH S T < ⊤) (hTS : nuH T S < ⊤) : symRho S T < ⊤ := by
  rw [symRho_eq_asymLog_symNuH, lt_top_iff_ne_top]
  intro htop
  rw [Metric.asymLog_eq_top_iff, symNuH_def, Metric.symmetrize_apply] at htop
  exact (max_lt hST hTS).ne htop

/-- On finite symmetric generating sets, `ρ̂(S, T) < ⊤`. -/
theorem symRho_lt_top_of_isFGSet {G : Type*} [Group G] {S T : Set G}
    (hS : IsFGSet S) (hT : IsFGSet T) : symRho S T < ⊤ :=
  symRho_lt_top_of_nuH_lt_top (nuH_lt_top_of_isFGSet hS hT) (nuH_lt_top_of_isFGSet hT hS)

/-- For symmetric conjugation-invariant `S`, `ν_S` has the same image on `C_B` as on `B`, hence
`ν_H(S, C_B) = ν_H(S, B)`. -/
theorem nuH_symmConjClosure_eq {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmConjSet S) (B : Set G) : nuH S (symmConjClosure B) = nuH S B := by
  have hnorm : IsGroupNorm (wordLen S) := isGroupNorm_wordLen_of_isSymmSet hS.1
  have hconj : IsConjInvariantFn (wordLen S) := isConjInvariantFn_wordLen_of_isConjInvSet hS.2
  rw [nuH_eq_iSup, nuH_eq_iSup]
  apply le_antisymm
  · refine iSup₂_le fun y hy ↦ ?_
    rcases mem_symmConjClosure.mp hy with ⟨x, hx | hx, a, rfl⟩
    · rw [isConjInvariantFn_iff_right.mp hconj x a]
      exact le_biSup (fun b ↦ wordLen S b) hx
    · rw [isConjInvariantFn_iff_right.mp hconj x a, ← hnorm.2.1 x]
      exact le_biSup (fun b ↦ wordLen S b) hx
  · refine iSup₂_le fun b hb ↦ ?_
    exact le_biSup (fun y ↦ wordLen S y) (mem_symmConjClosure.mpr ⟨b, Or.inl hb, 1, by simp⟩)

/-- For `S, T` satisfying `IsNFGSet`, `ν_H(S, T) < ⊤`. -/
theorem nuH_lt_top_of_isNFGSet {G : Type*} [Group G] {S T : Set G}
    (hS : IsNFGSet S) (hT : IsNFGSet T) : nuH S T < ⊤ := by
  rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hS with ⟨hSg, A, -, hSA⟩
  rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hT with ⟨-, B, hBfin, hTB⟩
  have hSsc : IsSymmConjSet S := isSymmConjSet_iff_exists_symmConjClosure.mpr ⟨A, hSA⟩
  rw [hTB, nuH_symmConjClosure_eq hSsc B]
  exact nuH_lt_top_of_isGenSet_finite hSg hBfin

/-- For `S, T ∈ S'_{nfg}(G)*`, `1 ≤ ν_H(S, T) < ⊤` and `ρ̂(S, T) < ⊤`. -/
theorem nuH_mem_Ico_top_and_symRho_lt_top_of_mem_nfgSubsetsWithoutOne {G : Type*} [Group G]
    {S T : Set G} (hS : S ∈ nfgSubsetsWithoutOne G) (hT : T ∈ nfgSubsetsWithoutOne G) :
    (1 ≤ nuH S T ∧ nuH S T < ⊤) ∧ symRho S T < ⊤ := by
  have toNFG : ∀ {U : Set G}, U ∈ nfgSubsetsWithoutOne G → IsNFGSet U := fun hU ↦ by
    rcases hU.2.2.2 with ⟨A, -, hAfin, hUA⟩
    exact isNFGSet_iff_exists_finite_symmConjClosure.mpr ⟨hU.2.2.1, A, hAfin, hUA⟩
  have hSnfg := toNFG hS
  have hTnfg := toNFG hT
  have hST : nuH S T < ⊤ := nuH_lt_top_of_isNFGSet hSnfg hTnfg
  have hTS : nuH T S < ⊤ := nuH_lt_top_of_isNFGSet hTnfg hSnfg
  exact ⟨⟨one_le_nuH hT.2.1, hST⟩, symRho_lt_top_of_nuH_lt_top hST hTS⟩

/-- For `S, T` satisfying `nfg`, `ρ̂(S, T) < ⊤`. -/
theorem symRho_lt_top_of_isNFGSet {G : Type*} [Group G] {S T : Set G}
    (hS : IsNFGSet S) (hT : IsNFGSet T) : symRho S T < ⊤ :=
  symRho_lt_top_of_nuH_lt_top (nuH_lt_top_of_isNFGSet hS hT) (nuH_lt_top_of_isNFGSet hT hS)

end FiniteMetricSubspaces

end Group

end Papers.arxiv_2504_04184
