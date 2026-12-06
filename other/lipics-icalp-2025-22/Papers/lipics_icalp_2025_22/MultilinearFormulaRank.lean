module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.SparseAndROABP
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition Evaluation Matrix Rank and Anti-Concentration for Multilinear Formulas

Provides the partition evaluation matrix `partEvalMatrix`, relative rank `partRelRank`,
subadditivity,
Kronecker submultiplicativity, affine-form rank bounds, and finite-sample anti-concentration bounds
over random colourings `χ : BitString (2 * m)` used in Raz (2009) and Raz–Yehudayoff (2009) for
Theorem 5 Part 3 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025).

## Main definitions

* `posPart`, `negPart`, `imbal`: positive/negative partition of a variable set under `χ` and its
  imbalance `||pos| - |neg||`.
* `partEvalMatrix`, `partRelRank`: Boolean evaluation matrix across `(posPart χ U, negPart χ U)`
  and its normalized relative rank `rank / 2^(|U| / 2)`.

## Main results

* `partRelRank_le_imbal`, `partRelRank_add_le`, `partRelRank_smul_le`, `partRelRank_mul_le`,
  `partRelRank_prod_le`, `partRelRank_le_of_subset`, `partRelRank_linear_le`: core rank calculus.
* `partRelRank_eq_one_of_good_matching`: full relative rank `1` for the canonical matching inverse.
* `card_disjoint_blocks_bad_le`: independent multi-block anti-concentration via
  `Cslib.choose_half_sq_mul_le`.
* `card_disjoint_pairs_bichrom_le`: exponential tail bound on bichromatic disjoint pairs.
* `exists_balanced_not_mem`: conditioning on balanced colourings (`weight χ = m`).
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial Function
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

private theorem eval_eq_of_eq_on_vars {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {f g : σ → R} (h : ∀ i ∈ p.vars, f i = g i) :
    MvPolynomial.eval f p = MvPolynomial.eval g p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h i ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨m, hm, hi⟩)]

/-- Monotonicity of finite real products with nonnegative factors. -/
theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-! ### Partition Evaluation Matrix and Relative Rank -/

/-- The `true`-coloured variables of `U` under colouring `χ`. -/
@[expose, nolint defsWithUnderscore]
def posPart {N : ℕ} (χ : BitString N) (U : Finset (Fin N)) : Finset (Fin N) :=
  U.filter fun i => χ i = true

theorem card_posPart_univ {N : ℕ} (χ : BitString N) :
    (posPart χ Finset.univ).card = weight χ := rfl

/-- The `false`-coloured variables of `U` under colouring `χ`. -/
@[expose, nolint defsWithUnderscore]
def negPart {N : ℕ} (χ : BitString N) (U : Finset (Fin N)) : Finset (Fin N) :=
  U.filter fun i => χ i = false

/-- Imbalance `||posPart χ U| - |negPart χ U||` of a variable subset `U` under colouring `χ`. -/
@[nolint defsWithUnderscore]
def imbal {N : ℕ} (χ : BitString N) (U : Finset (Fin N)) : ℕ :=
  (((posPart χ U).card : ℤ) - ((negPart χ U).card : ℤ)).natAbs

theorem posPart_add_negPart {N : ℕ} (χ : BitString N) (U : Finset (Fin N)) :
    (posPart χ U).card + (negPart χ U).card = U.card := by
  have hneg : negPart χ U = U.filter fun i => ¬ χ i = true := by
    ext i; simp [negPart]
  rw [posPart, hneg, Finset.card_filter_add_card_filter_not]

/-- Combine Boolean assignments on `posPart χ U` and `negPart χ U` into a full `BitString N`
(defaulting to `false` outside `U`). -/
@[nolint defsWithUnderscore]
def combinePartBits {N : ℕ} (χ : BitString N) (U : Finset (Fin N))
    (a : posPart χ U → Bool) (b : negPart χ U → Bool) : BitString N := fun i =>
  if h1 : i ∈ posPart χ U then a ⟨i, h1⟩
  else if h2 : i ∈ negPart χ U then b ⟨i, h2⟩
  else false

/-- The Boolean evaluation matrix of `p` across the partition `(posPart χ U, negPart χ U)`. -/
@[nolint defsWithUnderscore]
noncomputable def partEvalMatrix {F' : Type*} [CommRing F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) (p : MvPolynomial (Fin N) F') :
    Matrix (posPart χ U → Bool) (negPart χ U → Bool) F' :=
  fun a b => MvPolynomial.eval (bitPoint (combinePartBits χ U a b)) p

/-- The relative rank `rank(partEvalMatrix χ U p) / 2^(|U| / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def partRelRank {F' : Type*} [CommRing F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) (p : MvPolynomial (Fin N) F') : ℝ :=
  (Matrix.rank (partEvalMatrix χ U p) : ℝ) / (2 : ℝ) ^ ((U.card : ℝ) / 2)

theorem partRelRank_nonneg {F' : Type*} [CommRing F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) (p : MvPolynomial (Fin N) F') : 0 ≤ partRelRank χ U p := by
  unfold partRelRank; positivity

theorem partRelRank_zero {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) : partRelRank χ U (0 : MvPolynomial (Fin N) F') = 0 := by
  have hM : partEvalMatrix χ U (0 : MvPolynomial (Fin N) F') = 0 := by
    ext a b; simp [partEvalMatrix]
  rw [partRelRank, hM, Matrix.rank_zero]; simp

/-- Trivial imbalance bound: `partRelRank χ U p ≤ 2 ^ (-imbal χ U / 2)`. -/
theorem partRelRank_le_imbal {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) (p : MvPolynomial (Fin N) F') :
    partRelRank χ U p ≤ (2 : ℝ) ^ (-((imbal χ U : ℝ) / 2)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h1 : Matrix.rank (partEvalMatrix χ U p) ≤ 2 ^ (posPart χ U).card := by
    have h := Matrix.rank_le_card_height (partEvalMatrix χ U p)
    simpa [Fintype.card_fun, Fintype.card_coe] using h
  have h2 : Matrix.rank (partEvalMatrix χ U p) ≤ 2 ^ (negPart χ U).card := by
    have h := Matrix.rank_le_card_width (partEvalMatrix χ U p)
    simpa [Fintype.card_fun, Fintype.card_coe] using h
  have hmin : Matrix.rank (partEvalMatrix χ U p) ≤
      2 ^ min (posPart χ U).card (negPart χ U).card := by
    rcases le_total (posPart χ U).card (negPart χ U).card with hle | hle
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right hle]; exact h2
  have hsum := posPart_add_negPart χ U
  have hexp : ((min (posPart χ U).card (negPart χ U).card : ℕ) : ℝ) - (U.card : ℝ) / 2 =
      -((imbal χ U : ℝ) / 2) := by
    dsimp [imbal]
    rcases le_total (posPart χ U).card (negPart χ U).card with hle | hle
    · rw [min_eq_left hle]
      have habs : (((posPart χ U).card : ℤ) - ((negPart χ U).card : ℤ)).natAbs =
          (negPart χ U).card - (posPart χ U).card := by omega
      rw [habs, Nat.cast_sub hle, ← hsum, Nat.cast_add]; ring
    · rw [min_eq_right hle]
      have habs : (((posPart χ U).card : ℤ) - ((negPart χ U).card : ℤ)).natAbs =
          (posPart χ U).card - (negPart χ U).card := by omega
      rw [habs, Nat.cast_sub hle, ← hsum, Nat.cast_add]; ring
  rw [partRelRank, div_le_iff₀ (Real.rpow_pos_of_pos h2pos _)]
  calc (Matrix.rank (partEvalMatrix χ U p) : ℝ)
      ≤ ((2 ^ min (posPart χ U).card (negPart χ U).card : ℕ) : ℝ) := by exact_mod_cast hmin
    _ = (2 : ℝ) ^ ((min (posPart χ U).card (negPart χ U).card : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ = (2 : ℝ) ^ (-((imbal χ U : ℝ) / 2)) * (2 : ℝ) ^ ((U.card : ℝ) / 2) := by
        rw [← Real.rpow_add h2pos]; congr 1; linarith

/-- Subadditivity of `partRelRank`. -/
theorem partRelRank_add_le {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) (p q : MvPolynomial (Fin N) F') :
    partRelRank χ U (p + q) ≤ partRelRank χ U p + partRelRank χ U q := by
  have hM : partEvalMatrix χ U (p + q) = partEvalMatrix χ U p + partEvalMatrix χ U q := by
    ext a b; simp [partEvalMatrix]
  rw [partRelRank, partRelRank, partRelRank, ← add_div, hM]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Matrix.rank_add_le (partEvalMatrix χ U p) (partEvalMatrix χ U q)

/-- Scalar multiplication cannot increase `partRelRank`. -/
theorem partRelRank_smul_le {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) (c : F') (p : MvPolynomial (Fin N) F') :
    partRelRank χ U (MvPolynomial.C c * p) ≤ partRelRank χ U p := by
  have hM : partEvalMatrix χ U (MvPolynomial.C c * p) = c • partEvalMatrix χ U p := by
    ext a b; simp [partEvalMatrix, smul_eq_mul]
  rw [partRelRank, partRelRank, hM]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Matrix.rank_smul_le c (partEvalMatrix χ U p)

/-- Subadditivity over finite sums. -/
theorem partRelRank_sum_le {F' : Type*} [Field F'] {N : ℕ} {ι : Type*} (χ : BitString N)
    (U : Finset (Fin N)) (s : Finset ι) (f : ι → MvPolynomial (Fin N) F') :
    partRelRank χ U (∑ i ∈ s, f i) ≤ ∑ i ∈ s, partRelRank χ U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partRelRank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (partRelRank_add_le χ U _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity across disjoint variable sets via Kronecker product rank. -/
theorem partRelRank_mul_le {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    {U₁ U₂ : Finset (Fin N)} (hdisj : Disjoint U₁ U₂)
    {p₁ p₂ : MvPolynomial (Fin N) F'} (hp₁ : p₁.vars ⊆ U₁) (hp₂ : p₂.vars ⊆ U₂) :
    partRelRank χ (U₁ ∪ U₂) (p₁ * p₂) ≤ partRelRank χ U₁ p₁ * partRelRank χ U₂ p₂ := by
  classical
  have hdisjP : Disjoint (posPart χ U₁) (posPart χ U₂) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisjN : Disjoint (negPart χ U₁) (negPart χ U₂) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hposU : posPart χ (U₁ ∪ U₂) = posPart χ U₁ ∪ posPart χ U₂ := Finset.filter_union _ _ _
  have hnegU : negPart χ (U₁ ∪ U₂) = negPart χ U₁ ∪ negPart χ U₂ := Finset.filter_union _ _ _
  let ePos : (posPart χ (U₁ ∪ U₂) → Bool) ≃ (posPart χ U₁ → Bool) × (posPart χ U₂ → Bool) :=
    { toFun := fun a =>
        (fun i => a ⟨i.1, hposU ▸ Finset.mem_union_left _ i.2⟩,
         fun i => a ⟨i.1, hposU ▸ Finset.mem_union_right _ i.2⟩)
      invFun := fun ab i =>
        if h1 : i.1 ∈ posPart χ U₁ then ab.1 ⟨i.1, h1⟩
        else ab.2 ⟨i.1, (Finset.mem_union.1 (hposU ▸ i.2)).resolve_left h1⟩
      left_inv := fun a => by
        funext i; dsimp; split_ifs with h1 <;> rfl
      right_inv := fun ⟨a₁, a₂⟩ => by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ posPart χ U₁ := Finset.disjoint_right.1 hdisjP i.2
          simp [hnot] }
  let eNeg : (negPart χ (U₁ ∪ U₂) → Bool) ≃ (negPart χ U₁ → Bool) × (negPart χ U₂ → Bool) :=
    { toFun := fun b =>
        (fun i => b ⟨i.1, hnegU ▸ Finset.mem_union_left _ i.2⟩,
         fun i => b ⟨i.1, hnegU ▸ Finset.mem_union_right _ i.2⟩)
      invFun := fun ab i =>
        if h1 : i.1 ∈ negPart χ U₁ then ab.1 ⟨i.1, h1⟩
        else ab.2 ⟨i.1, (Finset.mem_union.1 (hnegU ▸ i.2)).resolve_left h1⟩
      left_inv := fun b => by
        funext i; dsimp; split_ifs with h1 <;> rfl
      right_inv := fun ⟨b₁, b₂⟩ => by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ negPart χ U₁ := Finset.disjoint_right.1 hdisjN i.2
          simp [hnot] }
  have hsubmat : partEvalMatrix χ (U₁ ∪ U₂) (p₁ * p₂) =
      (Matrix.kroneckerMap (· * ·) (partEvalMatrix χ U₁ p₁) (partEvalMatrix χ U₂ p₂)).submatrix
        ePos eNeg := by
    ext a b
    simp only [partEvalMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
    congr 1
    · refine eval_eq_of_eq_on_vars fun i hi => ?_
      have hiU₁ : i ∈ U₁ := hp₁ hi
      simp only [bitPoint, combinePartBits, ePos, eNeg, Equiv.coe_fn_mk]
      cases hχ : χ i
      · have h1 : i ∉ posPart χ (U₁ ∪ U₂) := by simp [posPart, hχ]
        have h2 : i ∈ negPart χ (U₁ ∪ U₂) := Finset.mem_filter.2 ⟨Finset.mem_union_left _ hiU₁, hχ⟩
        have h3 : i ∉ posPart χ U₁ := by simp [posPart, hχ]
        have h4 : i ∈ negPart χ U₁ := Finset.mem_filter.2 ⟨hiU₁, hχ⟩
        simp [h1, h2, h3, h4]
      · have h1 : i ∈ posPart χ (U₁ ∪ U₂) := Finset.mem_filter.2 ⟨Finset.mem_union_left _ hiU₁, hχ⟩
        have h3 : i ∈ posPart χ U₁ := Finset.mem_filter.2 ⟨hiU₁, hχ⟩
        simp [h1, h3]
    · refine eval_eq_of_eq_on_vars fun i hi => ?_
      have hiU₂ : i ∈ U₂ := hp₂ hi
      simp only [bitPoint, combinePartBits, ePos, eNeg, Equiv.coe_fn_mk]
      cases hχ : χ i
      · have h1 : i ∉ posPart χ (U₁ ∪ U₂) := by simp [posPart, hχ]
        have h2 : i ∈ negPart χ (U₁ ∪ U₂) := Finset.mem_filter.2 ⟨Finset.mem_union_right _ hiU₂, hχ⟩
        have h3 : i ∉ posPart χ U₂ := by simp [posPart, hχ]
        have h4 : i ∈ negPart χ U₂ := Finset.mem_filter.2 ⟨hiU₂, hχ⟩
        simp [h1, h2, h3, h4]
      · have h1 : i ∈ posPart χ (U₁ ∪ U₂) := Finset.mem_filter.2 ⟨Finset.mem_union_right _ hiU₂, hχ⟩
        have h3 : i ∈ posPart χ U₂ := Finset.mem_filter.2 ⟨hiU₂, hχ⟩
        simp [h1, h3]
  have hrank : Matrix.rank (partEvalMatrix χ (U₁ ∪ U₂) (p₁ * p₂)) ≤
      Matrix.rank (partEvalMatrix χ U₁ p₁) * Matrix.rank (partEvalMatrix χ U₂ p₂) := by
    rw [hsubmat]
    exact (Matrix.rank_submatrix_le _ _ _).trans
      (Matrix.rank_kronecker_le (partEvalMatrix χ U₁ p₁) (partEvalMatrix χ U₂ p₂))
  rw [partRelRank, partRelRank, partRelRank, div_mul_div_comm]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_add h2pos, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hrank

/-- Submultiplicativity across a finite disjoint family of variable sets. -/
theorem partRelRank_prod_le {F' : Type*} [Field F'] {N : ℕ} {ι : Type*} (χ : BitString N)
    (s : Finset ι) (U : ι → Finset (Fin N)) (f : ι → MvPolynomial (Fin N) F')
    (hdisj : (s : Set ι).PairwiseDisjoint U) (hvars : ∀ i ∈ s, (f i).vars ⊆ U i) :
    partRelRank χ (s.biUnion U) (∏ i ∈ s, f i) ≤ ∏ i ∈ s, partRelRank χ (U i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty, partRelRank, Finset.card_empty,
      Nat.cast_zero, zero_div, Real.rpow_zero, div_one]
    have hle := Matrix.rank_le_card_height (partEvalMatrix χ ∅ (1 : MvPolynomial (Fin N) F'))
    have h1 : Fintype.card (posPart χ ∅ → Bool) = 1 := by simp [posPart]
    exact_mod_cast hle.trans_eq h1
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha, Finset.prod_insert ha]
    have hdisj_as : Disjoint (U a) (s.biUnion U) :=
      (Finset.disjoint_biUnion_right (U a) s U).2 fun i hi =>
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hvars_s : (∏ i ∈ s, f i).vars ⊆ s.biUnion U :=
      (MvPolynomial.vars_prod _).trans (Finset.biUnion_mono fun i hi =>
        hvars i (Finset.mem_insert_of_mem hi))
    have hmul := partRelRank_mul_le χ hdisj_as (hvars a (Finset.mem_insert_self a s)) hvars_s
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ (partRelRank_nonneg χ _ _))
    exact ih (hdisj.subset (Finset.subset_insert a s))
      (fun i hi => hvars i (Finset.mem_insert_of_mem hi))

/-- Enlarging the variable set `U ⊆ V` multiplies `partRelRank` by at most `2 ^ (-|V \ U| / 2)`. -/
theorem partRelRank_le_of_subset {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    {U V : Finset (Fin N)} (hUV : U ⊆ V) {p : MvPolynomial (Fin N) F'} (hp : p.vars ⊆ U) :
    partRelRank χ V p ≤ partRelRank χ U p * (2 : ℝ) ^ (-(((V \ U).card : ℝ) / 2)) := by
  have hsubP : posPart χ U ⊆ posPart χ V := Finset.filter_subset_filter _ hUV
  have hsubN : negPart χ U ⊆ negPart χ V := Finset.filter_subset_filter _ hUV
  have hsubmat : partEvalMatrix χ V p =
      (partEvalMatrix χ U p).submatrix
        (fun a i => a ⟨i.1, hsubP i.2⟩) (fun b j => b ⟨j.1, hsubN j.2⟩) := by
    ext a b
    simp only [partEvalMatrix, Matrix.submatrix_apply]
    refine eval_eq_of_eq_on_vars fun i hi => ?_
    have hiU : i ∈ U := hp hi
    have hiV : i ∈ V := hUV hiU
    simp only [bitPoint, combinePartBits]
    cases hχ : χ i
    · have h1 : i ∉ posPart χ V := by simp [posPart, hχ]
      have h2 : i ∈ negPart χ V := Finset.mem_filter.2 ⟨hiV, hχ⟩
      have h3 : i ∉ posPart χ U := by simp [posPart, hχ]
      have h4 : i ∈ negPart χ U := Finset.mem_filter.2 ⟨hiU, hχ⟩
      simp [h1, h2, h3, h4]
    · have h1 : i ∈ posPart χ V := Finset.mem_filter.2 ⟨hiV, hχ⟩
      have h3 : i ∈ posPart χ U := Finset.mem_filter.2 ⟨hiU, hχ⟩
      simp [h1, h3]
  have hrank : Matrix.rank (partEvalMatrix χ V p) ≤ Matrix.rank (partEvalMatrix χ U p) := by
    rw [hsubmat]; exact Matrix.rank_submatrix_le _ _ _
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hcardV : (V.card : ℝ) = (U.card : ℝ) + ((V \ U).card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hUV
    exact_mod_cast (by omega : V.card = U.card + (V \ U).card)
  rw [partRelRank, partRelRank, div_mul_eq_mul_div,
    le_div_iff₀ (Real.rpow_pos_of_pos h2pos _), div_mul_eq_mul_div,
    div_le_iff₀ (Real.rpow_pos_of_pos h2pos _)]
  calc (Matrix.rank (partEvalMatrix χ V p) : ℝ) * (2 : ℝ) ^ ((U.card : ℝ) / 2)
      ≤ (Matrix.rank (partEvalMatrix χ U p) : ℝ) * (2 : ℝ) ^ ((U.card : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrank) (by positivity)
    _ = (Matrix.rank (partEvalMatrix χ U p) : ℝ) *
          ((2 : ℝ) ^ (-(((V \ U).card : ℝ) / 2)) * (2 : ℝ) ^ ((V.card : ℝ) / 2)) := by
        congr 1; rw [← Real.rpow_add h2pos]; congr 1; linarith
    _ = (Matrix.rank (partEvalMatrix χ U p) : ℝ) * (2 : ℝ) ^ (-(((V \ U).card : ℝ) / 2)) *
          (2 : ℝ) ^ ((V.card : ℝ) / 2) := by ring

/-- Rank and relative-rank bounds for affine linear forms (`p.totalDegree ≤ 1`). -/
theorem rank_partEvalMatrix_linear_le {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) {p : MvPolynomial (Fin N) F'} (hp : p.totalDegree ≤ 1)
    (hvars : p.vars ⊆ U) :
    Matrix.rank (partEvalMatrix χ U p) ≤ 2 ∧
    ((posPart χ U = ∅ ∨ negPart χ U = ∅) → Matrix.rank (partEvalMatrix χ U p) ≤ 1) := by
  classical
  -- Decompose `p` on `combinePartBits χ U a b` as `fPos a + fNeg b`.
  let fPos (a : posPart χ U → Bool) : F' :=
    p.coeff 0 + ∑ i : posPart χ U, p.coeff (Finsupp.single i.1 1) * bitVal F' (a i)
  let fNeg (b : negPart χ U → Bool) : F' :=
    ∑ j : negPart χ U, p.coeff (Finsupp.single j.1 1) * bitVal F' (b j)
  have hdecomp : ∀ a b, partEvalMatrix χ U p a b = fPos a + fNeg b := by
    intro a b
    rw [partEvalMatrix, MvPolynomial.eval_eq]
    have hsupp : p.support ⊆ insert 0 (U.image fun i => Finsupp.single i 1) := by
      intro m hm
      have hdeg : m.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hp
      by_cases hm0 : m = 0
      · subst hm0; exact Finset.mem_insert_self 0 _
      · rw [Finset.mem_insert]; right
        have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm0
        obtain ⟨i, hi⟩ := hne
        have hmi1 : m i = 1 := by
          have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
          have hle : m i ≤ m.sum (fun _ k => k) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          omega
        have hm_eq : m = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hmi1]
          · simp only [Finsupp.single_eq_of_ne hji]
            by_contra hmj
            have hj : j ∈ m.support := Finsupp.mem_support_iff.2 hmj
            have h2 : m i + m j ≤ m.sum (fun _ k => k) := by
              have hpair : ({i, j} : Finset (Fin N)) ⊆ m.support := by
                intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx'
                · exact hi
                · exact (Finset.mem_singleton.1 hx') ▸ hj
              have := Finset.sum_le_sum_of_subset (f := fun x => m x) hpair
              rw [Finset.sum_pair (Ne.symm hji)] at this
              exact this
            have : 0 < m j := Nat.pos_of_ne_zero hmj
            omega
        have hiU : i ∈ U := hvars ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨m, hm, hi⟩)
        exact Finset.mem_image.2 ⟨i, hiU, hm_eq.symm⟩
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm,
      zero_mul])]
    have h0not : (0 : Fin N →₀ ℕ) ∉ U.image (fun i => Finsupp.single i 1) := by
      intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
      have h1 := DFunLike.congr_fun hi i
      simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h1
      exact one_ne_zero h1
    rw [Finset.sum_insert h0not]
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    have hinj : Set.InjOn (fun i : Fin N => Finsupp.single i 1) (U : Set (Fin N)) := by
      intro i₁ _ i₂ _ hEq
      by_contra hne
      have h1 := DFunLike.congr_fun hEq i₁
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      exact one_ne_zero h1
    rw [Finset.sum_image hinj]
    have hpart := Finset.sum_filter_add_sum_filter_not U (fun i => χ i = true)
      (fun i => p.coeff (Finsupp.single i 1) *
        ∏ j ∈ (Finsupp.single i 1).support, bitPoint (combinePartBits χ U a b) j ^
          (Finsupp.single i 1) j)
    have hneg_filt : U.filter (fun i => ¬ χ i = true) = negPart χ U := by
      ext i; simp [negPart]
    rw [← hpart, hneg_filt]
    have hpos_eq : ∑ i ∈ posPart χ U, p.coeff (Finsupp.single i 1) *
        ∏ j ∈ (Finsupp.single i 1).support, bitPoint (combinePartBits χ U a b) j ^
          (Finsupp.single i 1) j =
        ∑ i : posPart χ U, p.coeff (Finsupp.single i.1 1) * bitVal F' (a i) := by
      rw [← Finset.sum_attach (posPart χ U)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsupp1 : (Finsupp.single i.1 1).support = {i.1} :=
        Finsupp.support_single _ one_ne_zero
      simp only [hsupp1, Finset.prod_singleton, Finsupp.single_eq_same, pow_one, bitPoint,
        combinePartBits, i.2, ↓reduceDIte]
    have hneg_eq : ∑ j ∈ negPart χ U, p.coeff (Finsupp.single j 1) *
        ∏ k ∈ (Finsupp.single j 1).support, bitPoint (combinePartBits χ U a b) k ^
          (Finsupp.single j 1) k =
        ∑ j : negPart χ U, p.coeff (Finsupp.single j.1 1) * bitVal F' (b j) := by
      rw [← Finset.sum_attach (negPart χ U)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsupp1 : (Finsupp.single j.1 1).support = {j.1} :=
        Finsupp.support_single _ one_ne_zero
      have hnotP : j.1 ∉ posPart χ U := by
        have := (Finset.mem_filter.1 j.2).2; simp [posPart, this]
      simp only [hsupp1, Finset.prod_singleton, Finsupp.single_eq_same, pow_one, bitPoint,
        combinePartBits, hnotP, j.2, ↓reduceDIte]
    change p.coeff 0 + (∑ i ∈ posPart χ U, _ + ∑ j ∈ negPart χ U, _) = fPos a + fNeg b
    rw [hpos_eq, hneg_eq]; dsimp [fPos, fNeg]; ring
  constructor
  · -- Express `partEvalMatrix` as sum of two rank-`≤ 1` matrices `M₁ + M₂`.
    let M₁ : Matrix (posPart χ U → Bool) (negPart χ U → Bool) F' := fun a _ => fPos a
    let M₂ : Matrix (posPart χ U → Bool) (negPart χ U → Bool) F' := fun _ b => fNeg b
    have hM : partEvalMatrix χ U p = M₁ + M₂ := by ext a b; exact hdecomp a b
    have hM₁ : Matrix.rank M₁ ≤ 1 := by
      have hsub : M₁ = (Matrix.of fun a (_ : Fin 1) => fPos a).submatrix id (fun _ => 0) := rfl
      rw [hsub]
      exact (Matrix.rank_submatrix_le _ _ _).trans (by
        have := Matrix.rank_le_card_width (Matrix.of fun a (_ : Fin 1) => fPos a)
        simpa using this)
    have hM₂ : Matrix.rank M₂ ≤ 1 := by
      have hsub : M₂ = (Matrix.of fun (_ : Fin 1) b => fNeg b).submatrix (fun _ => 0) id := rfl
      rw [hsub]
      exact (Matrix.rank_submatrix_le _ _ _).trans (by
        have := Matrix.rank_le_card_height (Matrix.of fun (_ : Fin 1) b => fNeg b)
        simpa using this)
    rw [hM]
    exact (Matrix.rank_add_le M₁ M₂).trans (Nat.add_le_add hM₁ hM₂)
  · rintro (hP | hN)
    · have h1 := Matrix.rank_le_card_height (partEvalMatrix χ U p)
      simpa [hP] using h1
    · have h2 := Matrix.rank_le_card_width (partEvalMatrix χ U p)
      simpa [hN] using h2

/-- Relative-rank consequences for affine linear forms:
- `|U| = 1`: `≤ 2^(-1/2)`;
- `|U| = 2` and monochromatic (`imbal ≠ 0`): `≤ 2^(-1)`;
- `|U| ≥ 3`: `≤ 2^(-|U| / 6)`. -/
theorem partRelRank_linear_bounds {F' : Type*} [Field F'] {N : ℕ} (χ : BitString N)
    (U : Finset (Fin N)) {p : MvPolynomial (Fin N) F'} (hp : p.totalDegree ≤ 1)
    (hvars : p.vars ⊆ U) :
    (U.card = 1 → partRelRank χ U p ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (U.card = 2 → imbal χ U ≠ 0 → partRelRank χ U p ≤ (2 : ℝ) ^ (-1 : ℝ)) ∧
    (3 ≤ U.card → partRelRank χ U p ≤ (2 : ℝ) ^ (-((U.card : ℝ) / 6))) := by
  obtain ⟨hr2, hr1⟩ := rank_partEvalMatrix_linear_le χ U hp hvars
  have h2pos : (0 : ℝ) < 2 := by norm_num
  refine ⟨fun h1 => ?_, fun h2 himb => ?_, fun h3 => ?_⟩
  · have hmono : posPart χ U = ∅ ∨ negPart χ U = ∅ := by
      have := posPart_add_negPart χ U
      rcases eq_or_ne (posPart χ U).card 0 with hp0 | hp0
      · exact Or.inl (Finset.card_eq_zero.1 hp0)
      · exact Or.inr (Finset.card_eq_zero.1 (by omega))
    rw [partRelRank, h1, Nat.cast_one]
    calc (Matrix.rank (partEvalMatrix χ U p) : ℝ) / (2 : ℝ) ^ ((1 : ℝ) / 2)
        ≤ 1 / (2 : ℝ) ^ ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hr1 hmono) (by positivity)
      _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [one_div, ← Real.rpow_neg h2pos.le]
  · have hmono : posPart χ U = ∅ ∨ negPart χ U = ∅ := by
      have := posPart_add_negPart χ U
      dsimp [imbal] at himb
      rcases eq_or_ne (posPart χ U).card 0 with hp0 | hp0
      · exact Or.inl (Finset.card_eq_zero.1 hp0)
      · exact Or.inr (Finset.card_eq_zero.1 (by omega))
    rw [partRelRank, h2, Nat.cast_ofNat]
    calc (Matrix.rank (partEvalMatrix χ U p) : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 2)
        ≤ 1 / (2 : ℝ) ^ (1 : ℝ) := by
          norm_num
          exact div_le_div_of_nonneg_right (by exact_mod_cast hr1 hmono) (by positivity)
      _ = (2 : ℝ) ^ (-1 : ℝ) := by rw [one_div, ← Real.rpow_neg h2pos.le]
  · rw [partRelRank, div_le_iff₀ (Real.rpow_pos_of_pos h2pos _)]
    calc (Matrix.rank (partEvalMatrix χ U p) : ℝ)
        ≤ (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast hr2
      _ ≤ (2 : ℝ) ^ (-((U.card : ℝ) / 6) + (U.card : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have : (3 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast h3
          linarith
      _ = (2 : ℝ) ^ (-((U.card : ℝ) / 6)) * (2 : ℝ) ^ ((U.card : ℝ) / 2) :=
          Real.rpow_add h2pos _ _

/-! ### Link to Full-Rank Matching Evaluation Matrix -/

/-- For a balanced colouring `χ : BitString (2 * m)` (`weight χ = m`), if `f` agrees on
`{0, 1}^{2m}`
with the reciprocal of `∑_{r < m} α_r x_{y_r} x_{w_r} - β` where `y_r` enumerates `posPart χ univ`
and `w_r` enumerates `negPart χ univ`, and `α` satisfies the Lemma 19 full-degree property on all
subsets `U ⊆ Fin m`, then `partRelRank χ univ f = 1`. -/
theorem partRelRank_eq_one_of_matching_inv {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {m : ℕ} (χ : BitString (2 * m))
    (eY : Fin m ≃ posPart χ Finset.univ) (eW : Fin m ≃ negPart χ Finset.univ)
    (α : Fin m → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (hgood : ∀ U : Finset (Fin m),
      (restrictedLinearInversePoly α β U).coeff (subsetDeg U) ≠ 0)
    (f : MvPolynomial (Fin (2 * m)) F')
    (hf : ∀ a : BitString (2 * m), MvPolynomial.eval (bitPoint a) f =
      ((∑ r : Fin m, algebraMap F F' (α r) * bitVal F' (a (eY r).1) * bitVal F' (a (eW r).1)) -
        β)⁻¹) :
    partRelRank χ Finset.univ f = 1 := by
  classical
  -- Map `Fin (2 * m)` to `Fin (m + m)` sending `eY r ↦ castAdd m r` and `eW r ↦ natAdd m r`.
  let toMM : Fin (2 * m) → Fin (m + m) := fun i =>
    if hP : i ∈ posPart χ Finset.univ then Fin.castAdd m (eY.symm ⟨i, hP⟩)
    else Fin.natAdd m (eW.symm ⟨i, Finset.mem_filter.2 ⟨mem_univ i, by
      cases h : χ i with
      | false => rfl
      | true => exact absurd (Finset.mem_filter.2 ⟨mem_univ i, h⟩) hP⟩⟩)
  let g : MvPolynomial (Fin (m + m)) F' := MvPolynomial.rename toMM f
  have htoMM_Y : ∀ r : Fin m, toMM (eY r).1 = Fin.castAdd m r := fun r => by
    simp [toMM, (eY r).2]
  have htoMM_W : ∀ r : Fin m, toMM (eW r).1 = Fin.natAdd m r := fun r => by
    have hnotP : (eW r).1 ∉ posPart χ Finset.univ := by
      have := (Finset.mem_filter.1 (eW r).2).2; simp [posPart, this]
    simp only [toMM, hnotP, ↓reduceDIte]
    congr 1; exact eW.symm_apply_apply r
  let eRow : (posPart χ Finset.univ → Bool) ≃ (Fin m → Bool) :=
    Equiv.arrowCongr eY.symm (Equiv.refl Bool)
  let eCol : (negPart χ Finset.univ → Bool) ≃ (Fin m → Bool) :=
    Equiv.arrowCongr eW.symm (Equiv.refl Bool)
  have hmat : partEvalMatrix χ Finset.univ f =
      (evalMatrixBool g).submatrix eRow eCol := by
    ext a b
    simp only [partEvalMatrix, Matrix.submatrix_apply, evalMatrixBool_apply, g,
      MvPolynomial.eval_rename]
    refine eval_eq_of_eq_on_vars fun i _ => ?_
    simp only [Function.comp_apply, toMM]
    by_cases hP : i ∈ posPart χ Finset.univ
    · simp only [hP, ↓reduceDIte, Fin.append_left, bitPoint, combinePartBits, eRow,
        Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    · have hN : i ∈ negPart χ Finset.univ := Finset.mem_filter.2 ⟨mem_univ i, by
        cases h : χ i with
        | false => rfl
        | true => exact absurd (Finset.mem_filter.2 ⟨mem_univ i, h⟩) hP⟩
      simp only [hP, hN, ↓reduceDIte, Fin.append_right, bitPoint, combinePartBits, eCol,
        Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
  have hg_inv : ∀ a b : Fin m → Bool,
      MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g *
        MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) (innerProdHardPoly α β) = 1 := by
    intro a b
    let c : BitString (2 * m) := combinePartBits χ Finset.univ (eRow.symm a) (eCol.symm b)
    have hev_g : MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) g =
        MvPolynomial.eval (bitPoint c) f := by
      have h1 := congrFun (congrFun hmat (eRow.symm a)) (eCol.symm b)
      simpa [partEvalMatrix, Matrix.submatrix_apply, evalMatrixBool_apply, c] using h1.symm
    have hcY : ∀ r : Fin m, c (eY r).1 = a r := fun r => by
      simp [c, combinePartBits, (eY r).2, eRow]
    have hcW : ∀ r : Fin m, c (eW r).1 = b r := fun r => by
      have hnotP : (eW r).1 ∉ posPart χ Finset.univ := by
        have := (Finset.mem_filter.1 (eW r).2).2; simp [posPart, this]
      simp [c, combinePartBits, hnotP, (eW r).2, eCol]
    have hev_ip : MvPolynomial.eval (Fin.append (bitPoint a) (bitPoint b)) (innerProdHardPoly α β) =
        (∑ r : Fin m, algebraMap F F' (α r) * bitVal F' (c (eY r).1) * bitVal F' (c (eW r).1)) -
          β := by
      rw [eval_innerProdHardPoly]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcY r, hcW r]
    have hnz : (∑ r : Fin m, algebraMap F F' (α r) * bitVal F' (c (eY r).1) *
        bitVal F' (c (eW r).1)) - β ≠ 0 := by
      intro h0
      have hEq : β = ∑ r : Fin m, algebraMap F F' (α r) * bitVal F' (c (eY r).1) *
          bitVal F' (c (eW r).1) := (sub_eq_zero.1 h0).symm
      apply hβ
      refine ⟨∑ r : Fin m, α r * bitVal F (c (eY r).1) * bitVal F (c (eW r).1), ?_⟩
      rw [hEq, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_mul]
      cases c (eY r).1 <;> cases c (eW r).1 <;> simp [bitVal]
    rw [hev_g, hf c, hev_ip, inv_mul_cancel₀ hnz]
  have hrank : Matrix.rank (partEvalMatrix χ Finset.univ f) = 2 ^ m := by
    have hsub_rank : Matrix.rank ((evalMatrixBool g).submatrix eRow eCol) =
        Matrix.rank (evalMatrixBool g) := by
      refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
      have hback : evalMatrixBool g =
          ((evalMatrixBool g).submatrix eRow eCol).submatrix eRow.symm eCol.symm := by
        ext a b; simp
      conv_lhs => rw [hback]
      exact Matrix.rank_submatrix_le _ _ _
    rw [hmat, hsub_rank]
    exact rank_evalMatrixBool_eq_two_pow hgood hg_inv
  rw [partRelRank, hrank, Finset.card_univ, Fintype.card_fin]
  have h2 : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 ^ m : ℕ) := by
    push_cast
    rw [show (2 * (m : ℝ)) / 2 = (m : ℝ) by ring, Real.rpow_natCast]
  rw [h2, div_self (by positivity)]

/-! ### Finite-Sample Anti-Concentration over Random Colourings -/

/-- Single-block anti-concentration: among all `2 ^ |B|` colourings of `B`, at most
`t / √(|B| + 1) * 2 ^ |B|` have imbalance `< t`. -/
theorem card_imbal_block_lt_le {N : ℕ} (B : Finset (Fin N)) (t : ℕ) :
    (#{φ : B → Bool |
        (((Finset.univ.filter fun i : B => φ i = true).card : ℤ) -
          ((Finset.univ.filter fun i : B => φ i = false).card : ℤ)).natAbs < t} : ℝ) ≤
      (t : ℝ) / √((B.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ B.card := by
  classical
  let wt (φ : B → Bool) : ℕ := (Finset.univ.filter fun i : B => φ i = true).card
  have htot : ∀ φ : B →
    Bool, wt φ + (Finset.univ.filter fun i : B => φ i = false).card = B.card := by
    intro φ
    have hneg : (Finset.univ.filter fun i : B => φ i = false) =
        Finset.univ.filter fun i : B => ¬ φ i = true := by ext i; simp
    dsimp only [wt]
    rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
  let goodW : Finset ℕ := (Finset.range (B.card + 1)).filter fun w =>
    ((w : ℤ) - ((B.card - w : ℕ) : ℤ)).natAbs < t
  -- At most `t` integers `w` satisfy `|2 * w - B.card| < t`.
  have hgoodW_card : goodW.card ≤ t := by
    cases t with
    | zero =>
      have : goodW = ∅ := by ext w; simp [goodW]
      simp [this]
    | succ t' =>
      have hsub : goodW ⊆ Finset.Ico ((B.card + 1 - t') / 2) ((B.card + 1 - t') / 2 + (t' +
        1)) := by
        intro w hw
        obtain ⟨hwR, hlt⟩ := Finset.mem_filter.1 hw
        have hwle : w ≤ B.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hwR)
        rw [Finset.mem_Ico]
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
  -- Each weight fiber has size `B.card.choose w ≤ B.card.choose (B.card / 2)`.
  have hfib_sum : #{φ : B → Bool |
      (((Finset.univ.filter fun i : B => φ i = true).card : ℤ) -
        ((Finset.univ.filter fun i : B => φ i = false).card : ℤ)).natAbs < t} =
      ∑ w ∈ goodW, #{φ : B → Bool | wt φ = w} := by
    have hEq : (Finset.univ.filter fun φ : B → Bool =>
        (((Finset.univ.filter fun i : B => φ i = true).card : ℤ) -
          ((Finset.univ.filter fun i : B => φ i = false).card : ℤ)).natAbs < t) =
        (Finset.univ.filter fun φ : B → Bool => wt φ ∈ goodW) := by
      ext φ
      have h1 := htot φ
      have hle : wt φ ≤ B.card := by omega
      have hfls : (Finset.univ.filter fun i : B => φ i = false).card = B.card - wt φ := by omega
      simp only [Finset.mem_filter, mem_univ, true_and, goodW, Finset.mem_range]
      change ((wt φ : ℤ) - ((Finset.univ.filter fun i : B => φ i = false).card : ℤ)).natAbs < t ↔ _
      rw [hfls]
      exact ⟨fun h => ⟨Nat.lt_succ_iff.2 hle, h⟩, fun h => h.2⟩
    have hbi : (Finset.univ.filter fun φ : B → Bool => wt φ ∈ goodW) =
        goodW.biUnion fun w => Finset.univ.filter fun φ : B → Bool => wt φ = w := by
      ext φ; simp
    rw [hEq, hbi, Finset.card_biUnion]
    intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.2 fun φ h1 h2 =>
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hfib_le : ∀ w ∈ goodW, #{φ : B → Bool | wt φ = w} ≤ B.card.choose (B.card / 2) := by
    intro w _
    have hbij : #{φ : B → Bool | wt φ = w} = (powersetCard w (Finset.univ : Finset B)).card := by
      refine Finset.card_bij (fun φ _ => Finset.univ.filter fun i : B => φ i = true) ?_ ?_ ?_
      · intro φ hφ; exact Finset.mem_powersetCard.2 ⟨subset_univ _, (Finset.mem_filter.1 hφ).2⟩
      · intro φ₁ _ φ₂ _ hEq
        funext i
        have := Finset.ext_iff.1 hEq i
        simp only [Finset.mem_filter, mem_univ, true_and] at this
        cases h1 : φ₁ i <;> cases h2 : φ₂ i <;> simp_all
      · intro s hs
        refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only [wt]
          have hfilt : (Finset.univ.filter fun i : B => decide (i ∈ s) = true) = s := by
            ext x; simp
          rw [hfilt]; exact (Finset.mem_powersetCard.1 hs).2
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    exact Nat.choose_le_middle w B.card
  have hnat : #{φ : B → Bool |
      (((Finset.univ.filter fun i : B => φ i = true).card : ℤ) -
        ((Finset.univ.filter fun i : B => φ i = false).card : ℤ)).natAbs < t} ≤
      t * B.card.choose (B.card / 2) := by
    rw [hfib_sum]
    calc ∑ w ∈ goodW, #{φ : B → Bool | wt φ = w}
        ≤ ∑ _w ∈ goodW, B.card.choose (B.card / 2) := Finset.sum_le_sum hfib_le
      _ = goodW.card * B.card.choose (B.card / 2) := by simp
      _ ≤ t * B.card.choose (B.card / 2) := Nat.mul_le_mul_right _ hgoodW_card
  have hcb := Cslib.choose_half_sq_mul_le B.card
  have hcbR : (B.card.choose (B.card / 2) : ℝ) ≤ (2 : ℝ) ^ B.card / √((B.card + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : ((B.card.choose (B.card / 2) : ℝ) * √((B.card + 1 : ℕ) : ℝ)) ^ 2 ≤
        ((2 : ℝ) ^ B.card) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm B.card 2, pow_mul]
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4]
      exact_mod_cast hcb
    exact le_of_sq_le_sq hsq (by positivity)
  calc (#{φ : B → Bool |
        (((Finset.univ.filter fun i : B => φ i = true).card : ℤ) -
          ((Finset.univ.filter fun i : B => φ i = false).card : ℤ)).natAbs < t} : ℝ)
      ≤ (t : ℝ) * (B.card.choose (B.card / 2) : ℝ) := by exact_mod_cast hnat
    _ ≤ (t : ℝ) * ((2 : ℝ) ^ B.card / √((B.card + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcbR (by positivity)
    _ = (t : ℝ) / √((B.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ B.card := by ring

/-- Product independence over pairwise disjoint blocks: if `G : Fin q → Finset (Fin N)` are
pairwise disjoint with `∀ j, B ≤ (G j).card`, then the number of colourings `χ : BitString N`
for which `< (q + 1) / 2` blocks have imbalance `≥ t` is at most
`2 ^ q * (t / √(B + 1)) ^ ((q + 1) / 2) * 2 ^ N`. -/
theorem card_disjoint_blocks_bad_le {N q B t : ℕ} (G : Fin q → Finset (Fin N))
    (hdisj : Pairwise (Disjoint on G)) (hB : ∀ j, B ≤ (G j).card) :
    (#{χ : BitString N | #{j : Fin q | t ≤ imbal χ (G j)} < (q + 1) / 2} : ℝ) ≤
      (2 : ℝ) ^ q * ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2) * (2 : ℝ) ^ N := by
  classical
  -- If `#{j | t ≤ imbal} < (q + 1) / 2`, then `J = {j | imbal < t}` has `J.card ≥ (q + 1) / 2`!
  let badForJ (J : Finset (Fin q)) : Finset (BitString N) :=
    Finset.univ.filter fun χ => ∀ j ∈ J, imbal χ (G j) < t
  have hsub : (Finset.univ.filter fun χ : BitString N =>
        #{j : Fin q | t ≤ imbal χ (G j)} < (q + 1) / 2) ⊆
      ((Finset.univ : Finset (Fin q)).powerset.filter fun J => (q + 1) / 2 ≤ J.card).biUnion
        badForJ := by
    intro χ hχ
    have hlt := (Finset.mem_filter.1 hχ).2
    let J := Finset.univ.filter fun j : Fin q => imbal χ (G j) < t
    have hJcard : (q + 1) / 2 ≤ J.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
        (fun j => t ≤ imbal χ (G j))
      have hnot : (Finset.univ.filter fun j : Fin q => ¬ t ≤ imbal χ (G j)) = J := by
        ext j; simp [J]
      rw [hnot, Finset.card_univ, Fintype.card_fin] at htot
      omega
    exact Finset.mem_biUnion.2 ⟨J, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (subset_univ _),
      hJcard⟩,
      Finset.mem_filter.2 ⟨mem_univ _, fun j hj => (Finset.mem_filter.1 hj).2⟩⟩
  -- For each `J`, compute `(badForJ J).card` by splitting `Fin N` into `(J.biUnion G)` and its
  -- complement!
  have hJ_bound : ∀ J : Finset (Fin q),
      ((badForJ J).card : ℝ) ≤
        ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ J.card * (2 : ℝ) ^ N := by
    intro J
    let UJ : Finset (Fin N) := J.biUnion G
    let blockBad (j : Fin q) : Finset (G j → Bool) :=
      Finset.univ.filter fun φ =>
        (((Finset.univ.filter fun i : G j => φ i = true).card : ℤ) -
          ((Finset.univ.filter fun i : G j => φ i = false).card : ℤ)).natAbs < t
    have hcard_prod : (badForJ J).card =
        (∏ j ∈ J, (blockBad j).card) * 2 ^ (N - UJ.card) := by
      -- Biject `badForJ J` with `(Π j : J, blockBad j) × ({i : Fin N // i ∉ UJ} → Bool)`.
      have hcard_rest : Fintype.card ({i : Fin N // i ∉ UJ} → Bool) = 2 ^ (N - UJ.card) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe]
      have hprod_eq : (Fintype.piFinset fun j : J => blockBad j.1).card =
          ∏ j ∈ J, (blockBad j).card := by
        rw [Fintype.card_piFinset, ← Finset.prod_coe_sort J (fun j => (blockBad j).card)]
      rw [← hcard_rest, ← Finset.card_univ (α := {i : Fin N // i ∉ UJ} → Bool),
        ← hprod_eq, ← Finset.card_product]
      refine Finset.card_bij
        (fun χ _ => (fun (j : J) (i : G j.1) => χ i.1, fun (i : {i : Fin N // i ∉ UJ}) => χ i.1))
        ?_ ?_ ?_
      · intro χ hχ
        have hall := (Finset.mem_filter.1 hχ).2
        refine Finset.mem_product.2
          ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_filter.2 ⟨mem_univ _, ?_⟩,
          mem_univ _⟩
        have himb := hall j.1 j.2
        have hpos_eq : (Finset.univ.filter fun i : G j.1 => χ i.1 = true).card =
            (posPart χ (G j.1)).card := by
          refine Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_filter.2 ⟨i.2,
            (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (Finset.mem_filter.1 hi).1⟩,
              Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hi).2⟩, rfl⟩)
        have hneg_eq : (Finset.univ.filter fun i : G j.1 => χ i.1 = false).card =
            (negPart χ (G j.1)).card := by
          refine Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_filter.2 ⟨i.2,
            (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (Finset.mem_filter.1 hi).1⟩,
              Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hi).2⟩, rfl⟩)
        rw [hpos_eq, hneg_eq]; exact himb
      · intro χ₁ _ χ₂ _ hEq
        funext i
        by_cases hi : i ∈ UJ
        · obtain ⟨j, hjJ, hiG⟩ := Finset.mem_biUnion.1 hi
          exact congrFun (congrFun (congrArg Prod.fst hEq) ⟨j, hjJ⟩) ⟨i, hiG⟩
        · exact congrFun (congrArg Prod.snd hEq) ⟨i, hi⟩
      · intro p hp
        obtain ⟨hp1, _⟩ := Finset.mem_product.1 hp
        let χ : BitString N := fun i =>
          if h : ∃ j : J, i ∈ G j.1 then p.1 (Classical.choose h) ⟨i, Classical.choose_spec h⟩
          else p.2 ⟨i, fun hU => by
            obtain ⟨j, hjJ, hiG⟩ := Finset.mem_biUnion.1 hU
            exact h ⟨⟨j, hjJ⟩, hiG⟩⟩
        have hχ_G : ∀ (j : J) (i : G j.1), χ i.1 = p.1 j i := fun j i => by
          have hex : ∃ j' : J, i.1 ∈ G j'.1 := ⟨j, i.2⟩
          simp only [χ, hex, ↓reduceDIte]
          have hch : Classical.choose hex = j := by
            by_contra hne
            have hne' : (Classical.choose hex).1 ≠ j.1 := fun h => hne (Subtype.ext h)
            exact Finset.disjoint_left.1 (hdisj hne') (Classical.choose_spec hex) i.2
          have hval : ∀ (j' : J) (h' : i.1 ∈ G j'.1), j' = j → p.1 j' ⟨i.1, h'⟩ = p.1 j i := by
            rintro j' h' rfl; rfl
          exact hval _ _ hch
        have hχ_out : ∀ i : {i : Fin N // i ∉ UJ}, χ i.1 = p.2 i := fun i => by
          have hno : ¬ ∃ j : J, i.1 ∈ G j.1 :=
            fun ⟨j, hj⟩ => i.2 (Finset.mem_biUnion.2 ⟨j.1, j.2, hj⟩)
          simp only [χ, hno, ↓reduceDIte]
        refine ⟨χ, Finset.mem_filter.2 ⟨mem_univ _, fun j hjJ => ?_⟩, Prod.ext ?_ ?_⟩
        · have hpj := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp1 ⟨j, hjJ⟩)).2
          have hpos_eq : (posPart χ (G j)).card =
              (Finset.univ.filter fun i : G j => p.1 ⟨j, hjJ⟩ i = true).card := by
            refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).1⟩)
              (fun i hi => Finset.mem_filter.2 ⟨mem_univ _, by
                rw [← hχ_G ⟨j, hjJ⟩ ⟨i,
                  (Finset.mem_filter.1 hi).1⟩]; exact (Finset.mem_filter.1 hi).2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun i hi => ⟨i.1, Finset.mem_filter.2 ⟨i.2, by
                rw [hχ_G ⟨j, hjJ⟩ i]; exact (Finset.mem_filter.1 hi).2⟩, rfl⟩)
          have hneg_eq : (negPart χ (G j)).card =
              (Finset.univ.filter fun i : G j => p.1 ⟨j, hjJ⟩ i = false).card := by
            refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).1⟩)
              (fun i hi => Finset.mem_filter.2 ⟨mem_univ _, by
                rw [← hχ_G ⟨j, hjJ⟩ ⟨i,
                  (Finset.mem_filter.1 hi).1⟩]; exact (Finset.mem_filter.1 hi).2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun i hi => ⟨i.1, Finset.mem_filter.2 ⟨i.2, by
                rw [hχ_G ⟨j, hjJ⟩ i]; exact (Finset.mem_filter.1 hi).2⟩, rfl⟩)
          dsimp [imbal]; rw [hpos_eq, hneg_eq]; exact hpj
        · funext j i; exact hχ_G j i
        · funext i; exact hχ_out i
    rw [hcard_prod]
    push_cast
    have hprod_le : (∏ j ∈ J, ((blockBad j).card : ℝ)) ≤
        ∏ j ∈ J, ((t : ℝ) / √((B + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (G j).card) := by
      refine prod_le_prod_nonneg (fun _ _ => by positivity) fun j _ => ?_
      refine (card_imbal_block_lt_le (G j) t).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right (hB j) 1)
    have hcard_UJ : UJ.card = ∑ j ∈ J, (G j).card :=
      Finset.card_biUnion fun j₁ _ j₂ _ hne => hdisj hne
    have hUJ_le : UJ.card ≤ N := (Finset.card_le_univ UJ).trans (by simp)
    calc (∏ j ∈ J, ((blockBad j).card : ℝ)) * (2 : ℝ) ^ (N - UJ.card)
        ≤ (∏ j ∈ J, ((t : ℝ) / √((B + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (G j).card)) *
            (2 : ℝ) ^ (N - UJ.card) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ J.card *
            ((∏ j ∈ J, (2 : ℝ) ^ (G j).card) * (2 : ℝ) ^ (N - UJ.card)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
      _ = ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ J.card * (2 : ℝ) ^ N := by
          rw [Finset.prod_pow_eq_pow_sum, ← hcard_UJ, ← pow_add, Nat.add_sub_of_le hUJ_le]
      _ = ((t : ℝ) / √((B : ℝ) + 1)) ^ J.card * (2 : ℝ) ^ N := by push_cast; rfl
  -- If `t / √(B + 1) ≥ 1`, the RHS is already `≥ 2 ^ N`, which trivially exceeds the LHS!
  by_cases hratio : (t : ℝ) / √((B + 1 : ℕ) : ℝ) ≤ 1
  · calc (#{χ : BitString N | #{j : Fin q | t ≤ imbal χ (G j)} < (q + 1) / 2} : ℝ)
        ≤ (∑ J ∈ (Finset.univ : Finset (Fin q)).powerset.filter (fun J => (q + 1) / 2 ≤ J.card),
            ((badForJ J).card : ℝ)) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin q)).powerset.filter (fun J => (q + 1) / 2 ≤ J.card),
            (((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2) * (2 : ℝ) ^ N) := by
          refine Finset.sum_le_sum fun J hJ => (hJ_bound J).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_of_le_one (by positivity) hratio (Finset.mem_filter.1 hJ).2
      _ ≤ (2 : ℝ) ^ q * ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2) * (2 : ℝ) ^ N := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_f : ((Finset.univ : Finset (Fin q)).powerset.filter
              (fun J => (q + 1) / 2 ≤ J.card)).card ≤ 2 ^ q := by
            calc _ ≤ (Finset.univ : Finset (Fin q)).powerset.card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 ^ q := by simp
          exact_mod_cast hcard_f
  · push Not at hratio
    have h1 : (1 : ℝ) ≤ ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2) :=
      one_le_pow₀ hratio.le
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have hcard_le : (#{χ : BitString N | #{j : Fin q | t ≤ imbal χ (G j)} < (q + 1) / 2} : ℝ) ≤
        (2 : ℝ) ^ N := by
      have : #{χ : BitString N | #{j : Fin q | t ≤ imbal χ (G j)} < (q + 1) / 2} ≤ 2 ^ N := by
        simpa [Fintype.card_fun] using Finset.card_le_univ
          (Finset.univ.filter fun χ : BitString N => #{j : Fin q | t ≤ imbal χ (G j)} < (q + 1) / 2)
      exact_mod_cast this
    calc _ ≤ 1 * 1 * (2 : ℝ) ^ N := by linarith
      _ ≤ (2 : ℝ) ^ q * ((t : ℝ) / √((B + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2) * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by norm_num) (by positivity))
            (by positivity)

/-- Exponential tail bound on bichromatic disjoint pairs (Raz–Yehudayoff base case):
for `q` pairwise disjoint 2-element sets `P : Fin q → Finset (Fin N)`, at most
`2 ^ (-q / 8) * 2 ^ N` colourings make `≥ 3q / 4` of the pairs bichromatic. -/
theorem card_disjoint_pairs_bichrom_le {N q : ℕ} (P : Fin q → Finset (Fin N))
    (hdisj : Pairwise (Disjoint on P)) (hcard2 : ∀ j, (P j).card = 2) :
    (#{χ : BitString N | 3 * q ≤ 4 * #{j : Fin q | imbal χ (P j) = 0}} : ℝ) ≤
      (2 : ℝ) ^ (-(q : ℝ) / 8) * (2 : ℝ) ^ N := by
  classical
  -- Compute `∑ χ : BitString N, (2 : ℝ) ^ #{j | imbal χ (P j) = 0} = (3 / 2)^q * 2^N`!
  let UP : Finset (Fin N) := Finset.univ.biUnion P
  have hUP_card : UP.card = 2 * q := by
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hdisj hne)]
    simp [hcard2, mul_comm]
  have hUP_le : 2 * q ≤ N := by
    rw [← hUP_card]; exact (Finset.card_le_univ UP).trans (by simp)
  -- For a single 2-element block `B`, `∑ φ : B → Bool, (if imbal = 0 then 2 else 1) = 6`.
  have hpair_mgf : ∀ j : Fin q,
      (∑ φ : P j → Bool,
        if (((Finset.univ.filter fun i : P j => φ i = true).card : ℤ) -
            ((Finset.univ.filter fun i : P j => φ i = false).card : ℤ)).natAbs = 0
        then (2 : ℝ) else 1) = 6 := by
    intro j
    obtain ⟨a, b, hab, hPj⟩ := Finset.card_eq_two.1 (hcard2 j)
    let e2 : Fin 2 ≃ P j :=
      { toFun := fun k => if k = 0 then ⟨a, hPj ▸ Finset.mem_insert_self a {b}⟩
          else ⟨b, hPj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
        invFun := fun x => if x.1 = a then 0 else 1
        left_inv := fun k => by fin_cases k <;> simp [hab.symm]
        right_inv := fun ⟨x, hx⟩ => by
          rw [hPj, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hab.symm] }
    let eF : (Fin 2 → Bool) ≃ (P j → Bool) := Equiv.arrowCongr e2 (Equiv.refl Bool)
    rw [← Equiv.sum_comp eF]
    have hcard_f : ∀ f : Fin 2 → Bool,
        (((Finset.univ.filter fun i : P j => eF f i = true).card : ℤ) -
          ((Finset.univ.filter fun i : P j => eF f i = false).card : ℤ)).natAbs = 0 ↔
        f 0 ≠ f 1 := by
      intro f
      have h1 : (Finset.univ.filter fun i : P j => eF f i = true).card =
          (Finset.univ.filter fun k : Fin 2 => f k = true).card :=
        Finset.card_bij (fun i _ => e2.symm i) (fun i hi => by
          simp only [Finset.mem_filter, mem_univ, true_and] at hi ⊢
          simpa [eF] using hi)
          (fun _ _ _ _ h => e2.symm.injective h)
          (fun k hk => ⟨e2 k, by simp [eF, (Finset.mem_filter.1 hk).2], by simp⟩)
      have h2 : (Finset.univ.filter fun i : P j => eF f i = false).card =
          (Finset.univ.filter fun k : Fin 2 => f k = false).card :=
        Finset.card_bij (fun i _ => e2.symm i) (fun i hi => by
          simp only [Finset.mem_filter, mem_univ, true_and] at hi ⊢
          simpa [eF] using hi)
          (fun _ _ _ _ h => e2.symm.injective h)
          (fun k hk => ⟨e2 k, by simp [eF, (Finset.mem_filter.1 hk).2], by simp⟩)
      rw [h1, h2]
      have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hT : (Finset.univ.filter fun k : Fin 2 => f k = true).card =
          (if f 0 = true then 1 else 0) + (if f 1 = true then 1 else 0) := by
        rw [h01, Finset.filter_insert, Finset.filter_singleton]
        split_ifs <;> simp
      have hF : (Finset.univ.filter fun k : Fin 2 => f k = false).card =
          (if f 0 = false then 1 else 0) + (if f 1 = false then 1 else 0) := by
        rw [h01, Finset.filter_insert, Finset.filter_singleton]
        split_ifs <;> simp
      rw [hT, hF]
      cases f 0 <;> cases f 1 <;> simp
    have hsum4 : ∑ f : Fin 2 → Bool, (if f 0 ≠ f 1 then (2 : ℝ) else 1) = 6 := by
      let eB : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun f => (f 0, f 1)
          invFun := fun p k => if k = 0 then p.1 else p.2
          left_inv := fun f => by funext k; fin_cases k <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Equiv.sum_comp eB.symm]
      norm_num [Fintype.sum_prod_type, eB]
    rw [← hsum4]
    refine Finset.sum_congr rfl fun f _ => if_congr (hcard_f f) rfl rfl
  -- Product MGF over all `χ : BitString N`.
  have hmgf : (∑ χ : BitString N, (2 : ℝ) ^ #{j : Fin q | imbal χ (P j) = 0}) =
      (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ N := by
    let eAll : BitString N ≃ ((j : Fin q) → (P j → Bool)) × ({i : Fin N // i ∉ UP} → Bool) :=
      { toFun := fun χ => (fun j i => χ i.1, fun i => χ i.1)
        invFun := fun p i =>
          if h : ∃ j : Fin q, i ∈ P j then p.1 (Classical.choose h) ⟨i, Classical.choose_spec h⟩
          else p.2 ⟨i, fun hU => by
            obtain ⟨j, _, hiP⟩ := Finset.mem_biUnion.1 hU; exact h ⟨j, hiP⟩⟩
        left_inv := fun χ => by
          funext i; dsimp; split_ifs with h <;> rfl
        right_inv := fun ⟨p1, p2⟩ => by
          ext j i
          · have hex : ∃ j' : Fin q, i.1 ∈ P j' := ⟨j, i.2⟩
            simp only [hex, ↓reduceDIte]
            have hch : Classical.choose hex = j := by
              by_contra hne; exact Finset.disjoint_left.1 (hdisj hne)
                (Classical.choose_spec hex) i.2
            have hval : ∀ (j' : Fin q) (h' : i.1 ∈ P j'), j' = j → p1 j' ⟨i.1, h'⟩ = p1 j i := by
              rintro j' h' rfl; rfl
            exact hval _ _ hch
          · have hno : ¬ ∃ k : Fin q, j.1 ∈ P k :=
              fun ⟨k, hk⟩ => j.2 (Finset.mem_biUnion.2 ⟨k, mem_univ _, hk⟩)
            simp only [hno, ↓reduceDIte] }
    have hterm : ∀ χ : BitString N,
        (2 : ℝ) ^ #{j : Fin q | imbal χ (P j) = 0} =
        ∏ j : Fin q,
          if (((Finset.univ.filter fun i : P j => (eAll χ).1 j i = true).card : ℤ) -
              ((Finset.univ.filter fun i : P j => (eAll χ).1 j i = false).card : ℤ)).natAbs = 0
          then (2 : ℝ) else 1 := by
      intro χ
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin q))
        (fun j => imbal χ (P j) = 0)]
      have h1 : ∀ j : Fin q,
          (((Finset.univ.filter fun i : P j => (eAll χ).1 j i = true).card : ℤ) -
            ((Finset.univ.filter fun i : P j => (eAll χ).1 j i = false).card : ℤ)).natAbs =
          imbal χ (P j) := fun j => by
        have hpos_eq : (Finset.univ.filter fun i : P j => χ i.1 = true).card =
          (posPart χ (P j)).card :=
          Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_filter.2 ⟨i.2,
            (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (Finset.mem_filter.1 hi).1⟩,
              Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hi).2⟩, rfl⟩)
        have hneg_eq : (Finset.univ.filter fun i : P j => χ i.1 = false).card =
          (negPart χ (P j)).card :=
          Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_filter.2 ⟨i.2,
            (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, (Finset.mem_filter.1 hi).1⟩,
              Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hi).2⟩, rfl⟩)
        dsimp only [eAll, Equiv.coe_fn_mk, imbal]
        rw [hpos_eq, hneg_eq]
      simp_rw [h1]
      have hp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin q => imbal χ (P j) = 0),
          (if imbal χ (P j) = 0 then (2 : ℝ) else 1) = (2 : ℝ) ^ #{j : Fin q | imbal χ (P j) =
            0} := by
        rw [Finset.prod_congr (g := fun _ => (2 : ℝ)) rfl
            (fun j hj => by simp only [(Finset.mem_filter.1 hj).2, ↓reduceIte]),
          Finset.prod_const]
      have hp2 : ∏ j ∈ Finset.univ.filter (fun j : Fin q => ¬ imbal χ (P j) = 0),
          (if imbal χ (P j) = 0 then (2 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by simp only [(Finset.mem_filter.1 hj).2, ↓reduceIte]
      rw [hp1, hp2, mul_one]
    rw [Finset.sum_congr rfl (fun χ _ => hterm χ),
      Fintype.sum_equiv eAll _ (fun p => ∏ j : Fin q,
        if (((Finset.univ.filter fun i : P j => p.1 j i = true).card : ℤ) -
            ((Finset.univ.filter fun i : P j => p.1 j i = false).card : ℤ)).natAbs = 0
        then (2 : ℝ) else 1) (fun _ => rfl),
      Fintype.sum_prod_type_right]
    have hps := Fintype.prod_sum (fun j (φ : P j → Bool) =>
      if (((Finset.univ.filter fun i : P j => φ i = true).card : ℤ) -
          ((Finset.univ.filter fun i : P j => φ i = false).card : ℤ)).natAbs = 0
      then (2 : ℝ) else 1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, hUP_card]
    rw [← hps]
    simp_rw [hpair_mgf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h6 : (6 : ℝ) ^ q = (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ (2 * q) := by
      rw [pow_mul, ← mul_pow]; norm_num
    rw [h6, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℝ) ^ (N - 2 * q) * ((3 / 2 : ℝ) ^ q * (2 : ℝ) ^ (2 * q))
        = (3 / 2 : ℝ) ^ q * ((2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (N - 2 * q)) := by ring
      _ = (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ N := by rw [← pow_add, Nat.add_sub_of_le hUP_le]
  -- Apply Markov's inequality on `E = {χ | 3 * q ≤ 4 * #{bichrom}}`.
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set E := Finset.univ.filter fun χ : BitString N => 3 * q ≤ 4 * #{j : Fin q | imbal χ (P j) = 0}
  have hmarkov : (E.card : ℝ) * (2 : ℝ) ^ (3 * (q : ℝ) / 4) ≤ (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ N := by
    rw [← hmgf]
    calc (E.card : ℝ) * (2 : ℝ) ^ (3 * (q : ℝ) / 4)
        = ∑ _χ ∈ E, (2 : ℝ) ^ (3 * (q : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ E, (2 : ℝ) ^ #{j : Fin q | imbal χ (P j) = 0} := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h34 : (3 * (q : ℝ)) ≤ 4 * (#{j : Fin q | imbal χ (P j) = 0} : ℝ) := by
            exact_mod_cast (Finset.mem_filter.1 hχ).2
          linarith
      _ ≤ ∑ χ : BitString N, (2 : ℝ) ^ #{j : Fin q | imbal χ (P j) = 0} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  -- Compare `(3 / 2) ^ q / 2 ^ (3 q / 4) ≤ 2 ^ (-q / 8)` via 8-th powers: `(3/2)^8 = 6561/256 < 32
  -- = 2^5`.
  have hconst : (3 / 2 : ℝ) ^ q ≤ (2 : ℝ) ^ (-(q : ℝ) / 8) * (2 : ℝ) ^ (3 * (q : ℝ) / 4) := by
    rw [← Real.rpow_add h2pos]
    have hexp : -(q : ℝ) / 8 + 3 * (q : ℝ) / 4 = (5 / 8 : ℝ) * (q : ℝ) := by ring
    rw [hexp, Real.rpow_mul h2pos.le, Real.rpow_natCast]
    refine pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) ?_ q
    have h8 : ((3 / 2 : ℝ) ^ 8) ≤ ((2 : ℝ) ^ (5 / 8 : ℝ)) ^ 8 := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8
  have hmul : (E.card : ℝ) * (2 : ℝ) ^ (3 * (q : ℝ) / 4) ≤
      ((2 : ℝ) ^ (-(q : ℝ) / 8) * (2 : ℝ) ^ N) * (2 : ℝ) ^ (3 * (q : ℝ) / 4) := by
    calc _ ≤ (3 / 2 : ℝ) ^ q * (2 : ℝ) ^ N := hmarkov
      _ ≤ ((2 : ℝ) ^ (-(q : ℝ) / 8) * (2 : ℝ) ^ (3 * (q : ℝ) / 4)) * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = ((2 : ℝ) ^ (-(q : ℝ) / 8) * (2 : ℝ) ^ N) * (2 : ℝ) ^ (3 * (q : ℝ) / 4) := by ring
  exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos h2pos _)

/-- Conditioning on balanced colourings: if `(#E : ℝ) * (2 * m + 1) < 2 ^ (2 * m)`, then there
exists a balanced colouring `χ : BitString (2 * m)` (`weight χ = m`) outside `E`. -/
theorem exists_balanced_not_mem {m : ℕ} (E : Finset (BitString (2 * m)))
    (hE : (E.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 * m)) :
    ∃ χ : BitString (2 * m), weight χ = m ∧ χ ∉ E := by
  classical
  set B := (Finset.univ : Finset (BitString (2 * m))).filter fun χ => weight χ = m
  have hBcard : B.card = (2 * m).choose m := by
    have hbij : B.card = (powersetCard m (Finset.univ : Finset (Fin (2 * m)))).card := by
      refine Finset.card_bij (fun χ _ => Finset.univ.filter fun i => χ i = true) ?_ ?_ ?_
      · intro χ hχ; exact Finset.mem_powersetCard.2 ⟨subset_univ _, (Finset.mem_filter.1 hχ).2⟩
      · intro χ₁ _ χ₂ _ hEq
        funext i
        have := Finset.ext_iff.1 hEq i
        simp only [Finset.mem_filter, mem_univ, true_and] at this
        cases h1 : χ₁ i <;> cases h2 : χ₂ i <;> simp_all
      · intro s hs
        refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · simp [weight, (Finset.mem_powersetCard.1 hs).2]
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h2pow : 2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m := by
    rw [← Nat.sum_range_choose (2 * m)]
    calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m :=
          Finset.sum_le_sum fun k _ => by
            simpa [Nat.mul_div_right _ zero_lt_two] using Nat.choose_le_middle k (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hEltB : E.card < B.card := by
    have hE_nat : E.card * (2 * m + 1) < 2 ^ (2 * m) := by exact_mod_cast hE
    rw [hBcard]
    nlinarith
  have hne : (B \ E).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hsub : B ⊆ E := Finset.sdiff_eq_empty_iff_subset.1 h0
    have := Finset.card_le_card hsub
    omega
  obtain ⟨χ, hχ⟩ := hne
  exact ⟨χ, (Finset.mem_filter.1 (Finset.mem_sdiff.1 hχ).1).2, (Finset.mem_sdiff.1 hχ).2⟩

end Papers.lipics_icalp_2025_22
