module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Typicality Constants, Product Distribution Concentration, and Classical HTL

This module formalizes the base-$2$ typicality constants, product distribution entropy
concentration, and the Classical Hypothesis Testing Lemma (Section I, Lemma I.1) from *Quantum
Hypothesis Testing Lemma for Deterministic Identification over
Quantum Channels* (`arXiv:2504.20991v2`), all proved under standard Lean axioms:

1. **Base-$2$ typicality constants**: $K(d) = (\log_2 \max\{d, 3\})^2$ (`typicalityConst`) and
   $\eta(d, \delta) = 2 \cdot 2^{-\delta^2 / (36 K(d))}$ (`typicalityError`).
2. **Product distribution entropy concentration**: single-letter base-$2$ Shannon entropy
   `vecEntropy2`, $n$-fold product distributions `prodProb`, additivity of product Shannon entropy
   `vecEntropy2_prodProb`, and the moment-generating function concentration bound
   `one_sub_typicalityError_le_sum_prodProb_typical`.
3. **Classical Hypothesis Testing Lemma (Lemma I.1)**: canonical base-$2$ PMF Shannon entropy
   `InformationTheory.pmfEntropyBase 2`, entropy-typical set `classicalTypicalSet`, typical-set
   probability `classicalTypicalProb`, and `classical_hypothesis_testing_lemma`.

## Main declarations

- `Papers.arxiv_2504_20991.typicalityConst`, `Papers.arxiv_2504_20991.typicalityError`
- `Papers.arxiv_2504_20991.vecEntropy2`, `Papers.arxiv_2504_20991.prodProb`,
  `Papers.arxiv_2504_20991.vecEntropy2_prodProb`,
  `Papers.arxiv_2504_20991.one_sub_typicalityError_le_sum_prodProb_typical`
- `Papers.arxiv_2504_20991.pmfEntropyBase_two_eq_vecEntropy2`,
  `Papers.arxiv_2504_20991.classicalTypicalSet`,
  `Papers.arxiv_2504_20991.classicalTypicalProb`,
  `Papers.arxiv_2504_20991.classical_hypothesis_testing_lemma`

## Source correspondence

- Section I, Lemma I.1: `classical_hypothesis_testing_lemma`
- Section II, Equation (2) classical product concentration prerequisite:
  `one_sub_typicalityError_le_sum_prodProb_typical`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Filter Matrix Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Base-2 Typicality Constants -/

/-- The base-$2$ typicality variance constant $K(d) = (\log_2 \max\{d, 3\})^2$. -/
def typicalityConst (d : ℕ) : ℝ := (Real.logb 2 (max d 3 : ℝ)) ^ 2

/-- Definitional expansion of `typicalityConst`. -/
theorem typicalityConst_def (d : ℕ) : typicalityConst d = (Real.logb 2 (max d 3 : ℝ)) ^ 2 := rfl

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma logb_two_two : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self log_two_pos.ne']

private lemma one_le_logb_two_max_three (d : ℕ) : 1 ≤ Real.logb 2 (max d 3 : ℝ) := by
  have h3 : (2 : ℝ) ≤ (max d 3 : ℝ) := le_trans (by norm_num) (le_max_right _ _)
  rw [← logb_two_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos h3

/-- The typicality constant $K(d)$ is at least $1$ for every $d \in \mathbb{N}$. -/
theorem one_le_typicalityConst (d : ℕ) : 1 ≤ typicalityConst d := by
  rw [typicalityConst_def]; nlinarith [one_le_logb_two_max_three d]

/-- The typicality constant $K(d)$ is strictly positive for every $d \in \mathbb{N}$. -/
theorem typicalityConst_pos (d : ℕ) : 0 < typicalityConst d :=
  lt_of_lt_of_le zero_lt_one (one_le_typicalityConst d)

/-- For every $d \in \mathbb{N}$, $(\log_2 d)^2 \le K(d)$. -/
theorem logb_sq_le_typicalityConst (d : ℕ) :
    (Real.logb 2 (d : ℝ)) ^ 2 ≤ typicalityConst d := by
  rw [typicalityConst_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [sq_nonneg]
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    exact pow_le_pow_left₀ (Real.logb_nonneg one_lt_two hd1)
      (Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le hd1) (le_max_left (d : ℝ) 3)) 2

/-- For every $d \in \mathbb{N}$, $\log_2 d \le K(d)$. -/
theorem logb_le_typicalityConst (d : ℕ) : Real.logb 2 (d : ℝ) ≤ typicalityConst d := by
  rcases lt_or_ge d 2 with hd | hd
  · interval_cases d <;> simp [(typicalityConst_pos _).le]
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : 1 ≤ Real.logb 2 (d : ℝ) := by
      rw [← logb_two_two]; exact Real.logb_le_logb_of_le one_lt_two two_pos hd2
    exact (by nlinarith : Real.logb 2 (d : ℝ) ≤ (Real.logb 2 (d : ℝ)) ^ 2).trans
      (logb_sq_le_typicalityConst d)

/-- The typicality tail bound $\eta(d, \delta) = 2 \cdot 2^{-\delta^2 / (36 K(d))}$. -/
def typicalityError (d : ℕ) (δ : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (-δ ^ 2 / (36 * typicalityConst d))

/-- Definitional expansion of `typicalityError`. -/
theorem typicalityError_def (d : ℕ) (δ : ℝ) :
    typicalityError d δ = 2 * (2 : ℝ) ^ (-δ ^ 2 / (36 * typicalityConst d)) := rfl

/-- The typicality error $\eta(d, \delta)$ is strictly positive. -/
theorem typicalityError_pos (d : ℕ) (δ : ℝ) : 0 < typicalityError d δ :=
  mul_pos two_pos (Real.rpow_pos_of_pos two_pos _)

/-! ### 2. Product Distribution Entropy Concentration & Classical Hypothesis Testing Lemma -/

/-- Single-letter base-$2$ Shannon entropy $H_2(q) = \sum_{y \in Y} -q(y) \log_2 q(y)$ of a real
weight vector $q : Y \to \mathbb{R}$. -/
def vecEntropy2 {Y : Type*} [Fintype Y] (q : Y → ℝ) : ℝ :=
  ∑ y : Y, -q y * Real.logb 2 (q y)

/-- Definitional expansion of `vecEntropy2`. -/
theorem vecEntropy2_def {Y : Type*} [Fintype Y] (q : Y → ℝ) :
    vecEntropy2 q = ∑ y : Y, -q y * Real.logb 2 (q y) := rfl

/-- Expression of `vecEntropy2` via `Real.negMulLog` and `Real.log 2`. -/
theorem vecEntropy2_eq_sum_negMulLog_div {Y : Type*} [Fintype Y] (q : Y → ℝ) :
    vecEntropy2 q = (∑ y : Y, Real.negMulLog (q y)) / Real.log 2 := by
  rw [vecEntropy2_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.logb, Real.negMulLog]; ring

/-- The base-$2$ Shannon entropy of a probability vector is nonnegative. -/
theorem vecEntropy2_nonneg {Y : Type*} [Fintype Y] {q : Y → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Y, q y = 1) :
    0 ≤ vecEntropy2 q := by
  rw [vecEntropy2_eq_sum_negMulLog_div]
  refine div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.negMulLog_nonneg (hq_nonneg y) ?_)
    log_two_pos.le
  exact (Finset.single_le_sum (fun z _ ↦ hq_nonneg z) (Finset.mem_univ y)).trans_eq hq_sum

/-- The base-$2$ Shannon entropy of a probability vector on $Y$ is at most $\log_2 |Y|$. -/
theorem vecEntropy2_le_logb_card {Y : Type*} [Fintype Y] {q : Y → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Y, q y = 1) :
    vecEntropy2 q ≤ Real.logb 2 (Fintype.card Y) := by
  let P : PMF Y := PMF.ofFintype (fun y ↦ ENNReal.ofReal (q y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hq_nonneg y, hq_sum, ENNReal.ofReal_one])
  have hP (y : Y) : (P y).toReal = q y := ENNReal.toReal_ofReal (hq_nonneg y)
  rw [vecEntropy2_eq_sum_negMulLog_div, Real.logb]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  have heq : (∑ y : Y, Real.negMulLog (q y)) = InformationTheory.pmfShannonEntropyReal P := by
    rw [InformationTheory.pmfShannonEntropyReal_def]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hP]
  rw [heq]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card P

/-- The $n$-fold product probability distribution $(\prod_{i=1}^n p_i)(y) = \prod_{i=1}^n p_i(y_i)$
on `Fin n → Y`. -/
def prodProb {Y : Type*} {n : ℕ} (p : Fin n → Y → ℝ) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, p i (y i)

/-- Definitional expansion of `prodProb`. -/
theorem prodProb_def {Y : Type*} {n : ℕ} (p : Fin n → Y → ℝ) (y : Fin n → Y) :
    prodProb p y = ∏ i : Fin n, p i (y i) := rfl

/-- Nonnegativity of `prodProb`. -/
theorem prodProb_nonneg {Y : Type*} {n : ℕ} {p : Fin n → Y → ℝ}
    (hp_nonneg : ∀ i y, 0 ≤ p i y) (y : Fin n → Y) :
    0 ≤ prodProb p y :=
  Finset.prod_nonneg fun i _ ↦ hp_nonneg i (y i)

/-- The product distribution `prodProb p` sums to $1$ when each factor `p i` sums to $1$. -/
theorem sum_prodProb {Y : Type*} [Fintype Y] {n : ℕ} {p : Fin n → Y → ℝ}
    (hp_sum : ∀ i, ∑ y : Y, p i y = 1) :
    ∑ y : Fin n → Y, prodProb p y = 1 := by
  simp_rw [prodProb_def]
  rw [← (Fintype.prod_sum p)]
  exact Finset.prod_eq_one fun i _ ↦ hp_sum i

private lemma negMulLog_prod_fin {n : ℕ} (a : Fin n → ℝ) :
    Real.negMulLog (∏ i : Fin n, a i) =
      ∑ i : Fin n, (∏ j : {j : Fin n // j ≠ i}, a j.1) * Real.negMulLog (a i) := by
  by_cases h0 : ∏ i : Fin n, a i = 0
  · rw [h0, Real.negMulLog_zero]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hai : a i = 0
    · rw [hai, Real.negMulLog_zero, mul_zero]
    · have hprod : a i * ∏ j : {j : Fin n // j ≠ i}, a j.1 = 0 := by
        rw [← Fintype.prod_eq_mul_prod_subtype_ne _ i, h0]
      rcases mul_eq_zero.mp hprod with h | h
      · exact (hai h).elim
      · rw [h, zero_mul]
  · have hne (i : Fin n) : a i ≠ 0 :=
      fun hai ↦ h0 (Finset.prod_eq_zero (Finset.mem_univ i) hai)
    rw [Real.negMulLog, Real.log_prod fun i _ ↦ hne i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_mul, Fintype.prod_eq_mul_prod_subtype_ne _ i, Real.negMulLog]; ring

/-- Additivity of base-$2$ Shannon entropy across independent product distributions:
$H_2(\prod_{i=1}^n p_i) = \sum_{i=1}^n H_2(p_i)$. -/
theorem vecEntropy2_prodProb {Y : Type*} [Fintype Y] {n : ℕ} {p : Fin n → Y → ℝ}
    (hp_sum : ∀ i, ∑ y : Y, p i y = 1) :
    vecEntropy2 (prodProb p) = ∑ i : Fin n, vecEntropy2 (p i) := by
  simp only [vecEntropy2_eq_sum_negMulLog_div, ← Finset.sum_div, prodProb_def]
  congr 1
  simp_rw [negMulLog_prod_fin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Matrix.piSplitRight i (fun _ : Fin n ↦ Y)).symm.sum_comp, Fintype.sum_prod_type]
  have hpoint (τ : ∀ j : {j : Fin n // j ≠ i}, Y) (a : Y) :
      (∏ j : {j : Fin n // j ≠ i},
          p j.1 ((Matrix.piSplitRight i (fun _ : Fin n ↦ Y)).symm (τ, a) j.1)) *
        Real.negMulLog (p i ((Matrix.piSplitRight i (fun _ : Fin n ↦ Y)).symm (τ, a) i)) =
      (∏ j : {j : Fin n // j ≠ i}, p j.1 (τ j)) * Real.negMulLog (p i a) := by
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin n ↦ Y) j.2 τ a]
    · rw [Matrix.piSplitRight_symm_apply_self (α := fun _ : Fin n ↦ Y) i τ a]
  simp_rw [hpoint, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← (Fintype.prod_sum (fun j : {j : Fin n // j ≠ i} ↦ p j.1))]
  have h1 : (∏ j : {j : Fin n // j ≠ i}, ∑ y : Y, p j.1 y) = 1 :=
    Finset.prod_eq_one fun j _ ↦ hp_sum j.1
  rw [h1, one_mul]

private lemma mul_log_sq_le_one {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    w * (Real.log w) ^ 2 ≤ 1 := by
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt w))
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul two_ne_zero hsw.ne', Real.log_sqrt hw0.le] at h1
  have hrew : 1 / (2 * Real.sqrt w) = (1 / 2 : ℝ) * (1 / Real.sqrt w) := by ring
  rw [hrew] at h1
  have h2 := log_two_le_one
  have h3 : -Real.log w ≤ 1 / Real.sqrt w := by linarith
  have h4 : 0 ≤ -Real.log w := neg_nonneg.mpr (Real.log_nonpos hw0.le hw1)
  have hsq : (-Real.log w) ^ 2 ≤ (1 / Real.sqrt w) ^ 2 := pow_le_pow_left₀ h4 h3 2
  rw [neg_sq, div_pow, one_pow, Real.sq_sqrt hw0.le] at hsq
  exact (le_div_iff₀' hw0).mp hsq

private lemma sum_mul_log_sq_le {Y : Type*} [Fintype Y] (S : Finset Y) {w : Y → ℝ}
    (hw_pos : ∀ y ∈ S, 0 < w y) (hw_sum : ∑ y ∈ S, w y = 1) :
    ∑ y ∈ S, w y * (Real.log (w y)) ^ 2 ≤
      (13 / 2 : ℝ) * (Real.log (max (Fintype.card Y) 3 : ℝ)) ^ 2 := by
  set M : ℝ := (max (Fintype.card Y) 3 : ℝ)
  have hM3 : (3 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hlog3 : (2 / 3 : ℝ) ≤ Real.log M := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    have hle : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) hM3
    linarith
  have hterm (y : Y) (hy : y ∈ S) :
      w y * (Real.log (w y)) ^ 2 ≤ 2 * (Real.log M) ^ 2 * w y + 2 / M := by
    have hwy0 : 0 < w y := hw_pos y hy
    have hwy1 : w y ≤ 1 :=
      (Finset.single_le_sum (fun z hz ↦ (hw_pos z hz).le) hy).trans_eq hw_sum
    rcases le_or_gt (1 / M) (w y) with hge | hlt
    · have hlog_ge : -Real.log M ≤ Real.log (w y) := by
        rw [← Real.log_inv, ← one_div]
        exact Real.log_le_log (by positivity) hge
      have hlog_le : Real.log (w y) ≤ 0 := Real.log_nonpos hwy0.le hwy1
      have hsq : (Real.log (w y)) ^ 2 ≤ (Real.log M) ^ 2 := by nlinarith
      have hmul : w y * (Real.log (w y)) ^ 2 ≤ (Real.log M) ^ 2 * w y := by nlinarith
      have hpos : 0 ≤ (Real.log M) ^ 2 * w y + 2 / M := by positivity
      linarith
    · set v : ℝ := M * w y
      have hv0 : 0 < v := mul_pos hM_pos hwy0
      have hv1 : v ≤ 1 := by linarith [(lt_div_iff₀' hM_pos).mp hlt]
      have hlog_eq : Real.log (w y) = Real.log v - Real.log M := by
        have hwv : w y = v / M := by dsimp [v]; field_simp [hM_pos.ne']
        rw [hwv, Real.log_div hv0.ne' hM_pos.ne']
      have hsq : (Real.log (w y)) ^ 2 ≤ 2 * (Real.log M) ^ 2 + 2 * (Real.log v) ^ 2 := by
        rw [hlog_eq]; nlinarith [sq_nonneg (Real.log v + Real.log M)]
      have hv_bound : v * (Real.log v) ^ 2 ≤ 1 := mul_log_sq_le_one hv0 hv1
      calc w y * (Real.log (w y)) ^ 2
          ≤ w y * (2 * (Real.log M) ^ 2 + 2 * (Real.log v) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hwy0.le
        _ = 2 * (Real.log M) ^ 2 * w y + (2 / M) * (v * (Real.log v) ^ 2) := by
            dsimp [v]; field_simp [hM_pos.ne']
        _ ≤ 2 * (Real.log M) ^ 2 * w y + (2 / M) * 1 := by gcongr
        _ = 2 * (Real.log M) ^ 2 * w y + 2 / M := by ring
  have hcard : (S.card : ℝ) ≤ M :=
    (by exact_mod_cast S.card_le_univ : (S.card : ℝ) ≤ Fintype.card Y).trans (le_max_left _ _)
  calc ∑ y ∈ S, w y * (Real.log (w y)) ^ 2
      ≤ ∑ y ∈ S, (2 * (Real.log M) ^ 2 * w y + 2 / M) := Finset.sum_le_sum hterm
    _ = 2 * (Real.log M) ^ 2 * (∑ y ∈ S, w y) + (S.card : ℝ) * (2 / M) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (Real.log M) ^ 2 * 1 + M * (2 / M) := by rw [hw_sum]; gcongr
    _ = 2 * (Real.log M) ^ 2 + 2 := by field_simp [hM_pos.ne']
    _ ≤ (13 / 2 : ℝ) * (Real.log M) ^ 2 := by nlinarith [hlog3]

private lemma mvt_second_order_nonpos {φ φ' φ'' : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 0)
    (hd1 : ∀ u, HasDerivAt φ (φ' u) u) (hd2 : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hφ'' : ∀ u, |u| ≤ (1 / 18 : ℝ) → φ'' u ≤ 0) {s : ℝ} (hs : |s| ≤ (1 / 18 : ℝ)) :
    φ s ≤ 0 := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · obtain ⟨c₁, ⟨hc₁_lo, hc₁_hi⟩, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt) (fun u _ ↦ hd1 u)
    obtain ⟨c₂, ⟨hc₂_lo, hc₂_hi⟩, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc₁_hi
      (fun u _ ↦ (hd2 u).continuousAt.continuousWithinAt) (fun u _ ↦ hd2 u)
    have hc₂_abs : |c₂| ≤ (1 / 18 : ℝ) := by
      rw [abs_le] at hs ⊢; exact ⟨by linarith, by linarith⟩
    have h2 : φ'' c₂ ≤ 0 := hφ'' c₂ hc₂_abs
    rw [hφ'0, zero_sub, zero_sub] at hc₂_eq
    have h1 : 0 ≤ φ' c₁ := by
      have := (div_le_iff₀ (neg_pos.mpr hc₁_hi)).mp (hc₂_eq ▸ h2)
      linarith
    rw [hφ0, zero_sub, zero_sub] at hc₁_eq
    have := (le_div_iff₀ (neg_pos.mpr hlt)).mp (hc₁_eq ▸ h1)
    linarith
  · exact hφ0.le
  · obtain ⟨c₁, ⟨hc₁_lo, hc₁_hi⟩, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
      (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt) (fun u _ ↦ hd1 u)
    obtain ⟨c₂, ⟨hc₂_lo, hc₂_hi⟩, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc₁_lo
      (fun u _ ↦ (hd2 u).continuousAt.continuousWithinAt) (fun u _ ↦ hd2 u)
    have hc₂_abs : |c₂| ≤ (1 / 18 : ℝ) := by
      rw [abs_le] at hs ⊢; exact ⟨by linarith, by linarith⟩
    have h2 : φ'' c₂ ≤ 0 := hφ'' c₂ hc₂_abs
    rw [hφ'0, sub_zero, sub_zero] at hc₂_eq
    have h1 : φ' c₁ ≤ 0 := by
      have := (div_le_iff₀ hc₁_lo).mp (hc₂_eq ▸ h2); linarith
    rw [hφ0, sub_zero, sub_zero] at hc₁_eq
    have := (div_le_iff₀ hgt).mp (hc₁_eq ▸ h1); linarith

private lemma single_letter_mgf_le {Y : Type*} [Fintype Y] {q : Y → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Y, q y = 1)
    {s : ℝ} (hs : |s| ≤ (1 / 18 : ℝ)) :
    ∑ y : Y, q y * Real.exp (s * (-Real.log (q y) - Real.log 2 * vecEntropy2 q)) ≤
      Real.exp (9 * Real.log 2 * typicalityConst (Fintype.card Y) * s ^ 2) := by
  classical
  let S : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < q y)
  have hq_zero_of_not_mem {y : Y} (hy : y ∉ S) : q y = 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    exact le_antisymm hy (hq_nonneg y)
  have hS_sum : ∑ y ∈ S, q y = 1 := by
    rw [← hq_sum]
    exact Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ hq_zero_of_not_mem hy
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS_sum; norm_num at hS_sum
  let a : Y → ℝ := fun y ↦ -Real.log (q y)
  let Z : ℝ → ℝ := fun u ↦ ∑ y ∈ S, Real.exp ((1 - u) * Real.log (q y))
  let Z' : ℝ → ℝ := fun u ↦ ∑ y ∈ S, a y * Real.exp ((1 - u) * Real.log (q y))
  let Z'' : ℝ → ℝ := fun u ↦ ∑ y ∈ S, (a y) ^ 2 * Real.exp ((1 - u) * Real.log (q y))
  have hZ_pos (u : ℝ) : 0 < Z u := Finset.sum_pos (fun y _ ↦ Real.exp_pos _) hS_ne
  have hZ0 : Z 0 = 1 := by
    refine (Finset.sum_congr rfl fun y hy ↦ ?_).trans hS_sum
    rw [sub_zero, one_mul, Real.exp_log (Finset.mem_filter.mp hy).2]
  have hZ'0 : Z' 0 = Real.log 2 * vecEntropy2 q := by
    dsimp [Z', a]
    rw [vecEntropy2_eq_sum_negMulLog_div, mul_div_cancel₀ _ log_two_pos.ne',
      ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [sub_zero, one_mul, Real.exp_log (Finset.mem_filter.mp hy).2, Real.negMulLog]; ring
    · intro y _ hy; rw [hq_zero_of_not_mem hy, Real.negMulLog_zero]
  have hd_lin (y : Y) (u : ℝ) :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (q y)) (a y) u :=
    (((hasDerivAt_id u).const_sub 1).mul_const (Real.log (q y))).congr_deriv (by dsimp [a]; ring)
  have hdZ (u : ℝ) : HasDerivAt Z (Z' u) u :=
    HasDerivAt.fun_sum fun y _ ↦ ((hd_lin y u).exp).congr_deriv (by ring)
  have hdZ' (u : ℝ) : HasDerivAt Z' (Z'' u) u :=
    HasDerivAt.fun_sum fun y _ ↦ (((hd_lin y u).exp).const_mul (a y)).congr_deriv (by ring)
  set C : ℝ := 18 * Real.log 2 * typicalityConst (Fintype.card Y)
  let φ : ℝ → ℝ := fun u ↦ Real.log (Z u) - u * Z' 0 - (C / 2) * u ^ 2
  let φ' : ℝ → ℝ := fun u ↦ Z' u / Z u - Z' 0 - C * u
  let φ'' : ℝ → ℝ := fun u ↦ (Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 - C
  have hφ0 : φ 0 = 0 := by simp [φ, hZ0]
  have hφ'0 : φ' 0 = 0 := by simp [φ', hZ0]
  have hdφ (u : ℝ) : HasDerivAt φ (φ' u) u := by
    have h1 : HasDerivAt (fun t ↦ Real.log (Z t)) (Z' u / Z u) u := (hdZ u).log (hZ_pos u).ne'
    have h2 : HasDerivAt (fun t ↦ t * Z' 0) (1 * Z' 0) u := (hasDerivAt_id u).mul_const (Z' 0)
    have h3 : HasDerivAt (fun t ↦ (C / 2) * t ^ 2) ((C / 2) * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul (C / 2)
    have h123 : HasDerivAt φ (Z' u / Z u - 1 * Z' 0 - (C / 2) * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (h1.sub h2).sub h3
    exact h123.congr_deriv (by dsimp [φ']; ring)
  have hdφ' (u : ℝ) : HasDerivAt φ' (φ'' u) u := by
    have h1 : HasDerivAt (fun t ↦ Z' t / Z t) ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2) u :=
      (hdZ' u).div (hdZ u) (hZ_pos u).ne'
    have h2 : HasDerivAt (fun t ↦ C * t) (C * 1) u := (hasDerivAt_id u).const_mul C
    have h12 : HasDerivAt φ' ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 - C * 1) u :=
      (h1.sub_const (Z' 0)).sub h2
    exact h12.congr_deriv (by dsimp [φ'']; ring)
  have hφ''_nonpos (u : ℝ) (hu : |u| ≤ (1 / 18 : ℝ)) : φ'' u ≤ 0 := by
    have hu_bounds := abs_le.mp hu
    have h1u : (17 / 18 : ℝ) ≤ 1 - u := by linarith
    have h1u_pos : 0 < 1 - u := by linarith
    let w : Y → ℝ := fun y ↦ Real.exp ((1 - u) * Real.log (q y)) / Z u
    have hw_pos (y : Y) (_ : y ∈ S) : 0 < w y := div_pos (Real.exp_pos _) (hZ_pos u)
    have hw_sum : ∑ y ∈ S, w y = 1 := by
      dsimp [w]; rw [← Finset.sum_div]; exact div_self (hZ_pos u).ne'
    have hlog_w (y : Y) : -Real.log (w y) = (1 - u) * a y + Real.log (Z u) := by
      dsimp [w, a]
      rw [Real.log_div (Real.exp_pos _).ne' (hZ_pos u).ne', Real.log_exp]; ring
    have hA1 : ∑ y ∈ S, w y * a y = Z' u / Z u := by
      dsimp [Z']
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ by dsimp [w]; ring
    have hA2 : ∑ y ∈ S, w y * (a y) ^ 2 = Z'' u / Z u := by
      dsimp [Z'']
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ by dsimp [w]; ring
    have hvar_id :
        (1 - u) ^ 2 * ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2) =
          (∑ y ∈ S, w y * (Real.log (w y)) ^ 2) -
            (∑ y ∈ S, w y * (-Real.log (w y))) ^ 2 := by
      have hquot : (Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 =
          (Z'' u / Z u) - (Z' u / Z u) ^ 2 := by
        have := (hZ_pos u).ne'; field_simp
      rw [hquot, ← hA2, ← hA1]
      have hs1 : ∑ y ∈ S, w y * (-Real.log (w y)) =
          (1 - u) * (∑ y ∈ S, w y * a y) + Real.log (Z u) * (∑ y ∈ S, w y) := by
        simp_rw [hlog_w]
        have : ∀ y : Y, w y * ((1 - u) * a y + Real.log (Z u)) =
            (1 - u) * (w y * a y) + Real.log (Z u) * w y := fun y ↦ by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs2 : ∑ y ∈ S, w y * (Real.log (w y)) ^ 2 =
          (1 - u) ^ 2 * (∑ y ∈ S, w y * (a y) ^ 2) +
            2 * (1 - u) * Real.log (Z u) * (∑ y ∈ S, w y * a y) +
            (Real.log (Z u)) ^ 2 * (∑ y ∈ S, w y) := by
        have : ∀ y : Y, w y * (Real.log (w y)) ^ 2 =
            (1 - u) ^ 2 * (w y * (a y) ^ 2) +
              2 * (1 - u) * Real.log (Z u) * (w y * a y) +
              (Real.log (Z u)) ^ 2 * w y := fun y ↦ by
          have hsq : (Real.log (w y)) ^ 2 = (-Real.log (w y)) ^ 2 := (neg_sq _).symm
          rw [hsq, hlog_w y]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs1, hs2, hw_sum]; ring
    have hvar_le :
        (1 - u) ^ 2 * ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2) ≤
          (13 / 2 : ℝ) * (Real.log (max (Fintype.card Y) 3 : ℝ)) ^ 2 := by
      calc (1 - u) ^ 2 * ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2)
          ≤ ∑ y ∈ S, w y * (Real.log (w y)) ^ 2 := by
            rw [hvar_id]; linarith [sq_nonneg (∑ y ∈ S, w y * (-Real.log (w y)))]
        _ ≤ (13 / 2 : ℝ) * (Real.log (max (Fintype.card Y) 3 : ℝ)) ^ 2 :=
            sum_mul_log_sq_le S hw_pos hw_sum
    have h1u_sq : (289 / 324 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith
    have hlogM_eq :
        (Real.log (max (Fintype.card Y) 3 : ℝ)) ^ 2 =
          (Real.log 2) ^ 2 * typicalityConst (Fintype.card Y) := by
      rw [typicalityConst_def, Real.logb, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 log_two_pos.ne')]
    have hlogM_sq :
        (Real.log (max (Fintype.card Y) 3 : ℝ)) ^ 2 ≤
          Real.log 2 * typicalityConst (Fintype.card Y) := by
      rw [hlogM_eq]
      nlinarith [log_two_le_one, log_two_pos, typicalityConst_pos (Fintype.card Y)]
    have hnonneg : 0 ≤ (1 - u) ^ 2 * ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2) := by
      rw [hvar_id]
      have hcs : (∑ y ∈ S, w y * (-Real.log (w y))) ^ 2 ≤
          (∑ y ∈ S, w y) * ∑ y ∈ S, w y * (-Real.log (w y)) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq S (fun y ↦ Real.sqrt (w y))
          (fun y ↦ Real.sqrt (w y) * (-Real.log (w y)))
        refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
        · congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [← mul_assoc, ← Real.sqrt_mul (hw_pos y hy).le, Real.sqrt_mul_self (hw_pos y hy).le]
        · congr 1
          · exact Finset.sum_congr rfl fun y hy ↦ Real.sq_sqrt (hw_pos y hy).le
          · refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [mul_pow, Real.sq_sqrt (hw_pos y hy).le]
      rw [hw_sum, one_mul] at hcs
      simp only [neg_sq] at hcs; linarith
    have hq_nn : 0 ≤ (Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 :=
      nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos h1u_pos)
    have h1 := (mul_le_mul_of_nonneg_right h1u_sq hq_nn).trans hvar_le
    dsimp [φ'', C]
    nlinarith [sq_nonneg (Real.log (max (Fintype.card Y) 3 : ℝ))]
  have hφs : φ s ≤ 0 := mvt_second_order_nonpos hφ0 hφ'0 hdφ hdφ' hφ''_nonpos hs
  have hlog_Z : Real.log (Z s) ≤
      s * (Real.log 2 * vecEntropy2 q) +
        9 * Real.log 2 * typicalityConst (Fintype.card Y) * s ^ 2 := by
    dsimp [φ, C] at hφs; rw [hZ'0] at hφs; linarith
  have hsum_eq :
      ∑ y : Y, q y * Real.exp (s * (-Real.log (q y) - Real.log 2 * vecEntropy2 q)) =
        Z s * Real.exp (-s * (Real.log 2 * vecEntropy2 q)) := by
    dsimp [Z]
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hqy : 0 < q y := (Finset.mem_filter.mp hy).2
      have h1 : q y * Real.exp (s * (-Real.log (q y) - Real.log 2 * vecEntropy2 q)) =
          Real.exp (Real.log (q y)) *
            Real.exp (s * (-Real.log (q y) - Real.log 2 * vecEntropy2 q)) := by
        rw [Real.exp_log hqy]
      rw [h1, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    · intro y _ hy; rw [hq_zero_of_not_mem hy, zero_mul]
  rw [hsum_eq, ← Real.exp_log (hZ_pos s), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma prodProb_mgf_le {Y : Type*} [Fintype Y] {n : ℕ} {p : Fin n → Y → ℝ}
    (hp_nonneg : ∀ i y, 0 ≤ p i y) (hp_sum : ∀ i, ∑ y : Y, p i y = 1)
    {s : ℝ} (hs : |s| ≤ (1 / 18 : ℝ)) :
    ∑ y : Fin n → Y,
        prodProb p y *
          Real.exp (s * (-Real.log (prodProb p y) -
            Real.log 2 * ∑ i : Fin n, vecEntropy2 (p i))) ≤
      Real.exp (9 * (n : ℝ) * Real.log 2 * typicalityConst (Fintype.card Y) * s ^ 2) := by
  have hterm_eq (y : Fin n → Y) :
      prodProb p y *
          Real.exp (s * (-Real.log (prodProb p y) -
            Real.log 2 * ∑ i : Fin n, vecEntropy2 (p i))) =
        ∏ i : Fin n,
          (p i (y i) *
            Real.exp (s * (-Real.log (p i (y i)) - Real.log 2 * vecEntropy2 (p i)))) := by
    rw [Finset.prod_mul_distrib, ← prodProb_def]
    by_cases h0 : prodProb p y = 0
    · rw [h0, zero_mul, zero_mul]
    · have hne (i : Fin n) : p i (y i) ≠ 0 :=
        fun hi ↦ h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      rw [← Real.exp_sum, prodProb_def, Real.log_prod fun i _ ↦ hne i]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp_rw [hterm_eq]
  rw [← (Fintype.prod_sum (fun i z ↦
    p i z * Real.exp (s * (-Real.log (p i z) - Real.log 2 * vecEntropy2 (p i)))))]
  calc ∏ i : Fin n,
        ∑ z : Y, p i z * Real.exp (s * (-Real.log (p i z) - Real.log 2 * vecEntropy2 (p i)))
      ≤ ∏ _i : Fin n, Real.exp (9 * Real.log 2 * typicalityConst (Fintype.card Y) * s ^ 2) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hp_nonneg i z) (Real.exp_pos _).le)
          (fun i _ ↦ single_letter_mgf_le (hp_nonneg i) (hp_sum i) hs)
    _ = Real.exp (9 * (n : ℝ) * Real.log 2 * typicalityConst (Fintype.card Y) * s ^ 2) := by
        rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1; ring

/-- **Product probability typicality concentration theorem**: for $n$ independent distributions
$p_1, \dots, p_n$ on a finite alphabet $Y$ and $0 < \delta \le \sqrt{n} \log_2 |Y|$, the total
probability mass of the entropy-typical set
$\{y \in Y^n : 2^{-H - \delta\sqrt{n}} \le \prod_i p_i(y_i) \le 2^{-H + \delta\sqrt{n}}\}$
is at least $1 - \eta(|Y|, \delta)$. -/
theorem one_sub_typicalityError_le_sum_prodProb_typical {Y : Type*} [Fintype Y]
    {n : ℕ} {p : Fin n → Y → ℝ} (hp_nonneg : ∀ i y, 0 ≤ p i y)
    (hp_sum : ∀ i, ∑ y : Y, p i y = 1) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card Y)) :
    1 - typicalityError (Fintype.card Y) δ ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦
          (2 : ℝ) ^ (-(∑ i : Fin n, vecEntropy2 (p i)) - δ * Real.sqrt n) ≤ prodProb p y ∧
          prodProb p y ≤ (2 : ℝ) ^ (-(∑ i : Fin n, vecEntropy2 (p i)) + δ * Real.sqrt n)),
        prodProb p y := by
  classical
  set H : ℝ := ∑ i : Fin n, vecEntropy2 (p i)
  set K : ℝ := typicalityConst (Fintype.card Y)
  have hK_pos : 0 < K := typicalityConst_pos (Fintype.card Y)
  have hsqrt_pos : 0 < Real.sqrt n := by
    by_contra! hle
    have h0 : Real.sqrt n = 0 := le_antisymm hle (Real.sqrt_nonneg n)
    rw [h0, zero_mul] at hδ_le; linarith
  have hn_pos : 0 < (n : ℝ) := Real.sqrt_pos.mp hsqrt_pos
  have hδ_le_K : δ ≤ Real.sqrt n * K :=
    hδ_le.trans (mul_le_mul_of_nonneg_left (logb_le_typicalityConst (Fintype.card Y)) hsqrt_pos.le)
  set s : ℝ := δ / (18 * Real.sqrt n * K)
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ (1 / 18 : ℝ) := by
    dsimp [s]; rw [div_le_iff₀ (by positivity)]; linarith
  have hs_abs : |s| ≤ (1 / 18 : ℝ) := by rw [abs_of_pos hs_pos]; exact hs_le
  have hns_abs : |-s| ≤ (1 / 18 : ℝ) := by rw [abs_neg]; exact hs_abs
  have hexp_ident :
      Real.exp (9 * (n : ℝ) * Real.log 2 * K * s ^ 2 - s * Real.log 2 * δ * Real.sqrt n) =
        (2 : ℝ) ^ (-δ ^ 2 / (36 * K)) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; dsimp [s]
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have h1 : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
    have h2 : K ≠ 0 := hK_pos.ne'
    field_simp; rw [hsq]; ring
  let T_lo : Finset (Fin n → Y) :=
    Finset.univ.filter (fun y : Fin n → Y ↦ prodProb p y < (2 : ℝ) ^ (-H - δ * Real.sqrt n))
  let T_hi : Finset (Fin n → Y) :=
    Finset.univ.filter (fun y : Fin n → Y ↦ (2 : ℝ) ^ (-H + δ * Real.sqrt n) < prodProb p y)
  let T_typ : Finset (Fin n → Y) :=
    Finset.univ.filter (fun y : Fin n → Y ↦
      (2 : ℝ) ^ (-H - δ * Real.sqrt n) ≤ prodProb p y ∧
      prodProb p y ≤ (2 : ℝ) ^ (-H + δ * Real.sqrt n))
  have hlo_bound : ∑ y ∈ T_lo, prodProb p y ≤ (2 : ℝ) ^ (-δ ^ 2 / (36 * K)) := by
    have h1 :
        Real.exp (s * Real.log 2 * δ * Real.sqrt n) * ∑ y ∈ T_lo, prodProb p y ≤
          ∑ y : Fin n → Y,
            prodProb p y * Real.exp (s * (-Real.log (prodProb p y) - Real.log 2 * H)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun y ↦
          mul_nonneg (prodProb_nonneg hp_nonneg y) (Real.exp_pos _).le)
      rcases eq_or_lt_of_le (prodProb_nonneg hp_nonneg y) with h0 | hpos
      · simp [← h0]
      · have hlt : prodProb p y < (2 : ℝ) ^ (-H - δ * Real.sqrt n) := (Finset.mem_filter.mp hy).2
        have hlog_lt : Real.log (prodProb p y) < (-H - δ * Real.sqrt n) * Real.log 2 := by
          have := Real.log_lt_log hpos hlt; rwa [Real.log_rpow two_pos] at this
        rw [mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hpos.le
    have h2 := h1.trans (prodProb_mgf_le hp_nonneg hp_sum hs_abs)
    have h3 := (le_div_iff₀' (Real.exp_pos _)).mpr h2
    rwa [← Real.exp_sub, hexp_ident] at h3
  have hhi_bound : ∑ y ∈ T_hi, prodProb p y ≤ (2 : ℝ) ^ (-δ ^ 2 / (36 * K)) := by
    have h1 :
        Real.exp (s * Real.log 2 * δ * Real.sqrt n) * ∑ y ∈ T_hi, prodProb p y ≤
          ∑ y : Fin n → Y,
            prodProb p y * Real.exp ((-s) * (-Real.log (prodProb p y) - Real.log 2 * H)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun y ↦
          mul_nonneg (prodProb_nonneg hp_nonneg y) (Real.exp_pos _).le)
      have hgt : (2 : ℝ) ^ (-H + δ * Real.sqrt n) < prodProb p y := (Finset.mem_filter.mp hy).2
      have hpos : 0 < prodProb p y := (Real.rpow_pos_of_pos two_pos _).trans hgt
      have hlog_gt : (-H + δ * Real.sqrt n) * Real.log 2 < Real.log (prodProb p y) := by
        have := Real.log_lt_log (Real.rpow_pos_of_pos two_pos _) hgt
        rwa [Real.log_rpow two_pos] at this
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hpos.le
    have h2 := h1.trans (prodProb_mgf_le hp_nonneg hp_sum hns_abs)
    rw [neg_sq] at h2
    have h3 := (le_div_iff₀' (Real.exp_pos _)).mpr h2
    rwa [← Real.exp_sub, hexp_ident] at h3
  have htotal : (1 : ℝ) ≤ ∑ y ∈ T_typ, prodProb p y +
      ∑ y ∈ T_lo, prodProb p y + ∑ y ∈ T_hi, prodProb p y := by
    rw [← sum_prodProb hp_sum]
    simp only [T_typ, T_lo, T_hi, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hnn := prodProb_nonneg hp_nonneg y
    by_cases h1 : (2 : ℝ) ^ (-H - δ * Real.sqrt n) ≤ prodProb p y
    · by_cases h2 : prodProb p y ≤ (2 : ℝ) ^ (-H + δ * Real.sqrt n)
      · simp only [h1, h2, and_self, ↓reduceIte]; split_ifs <;> linarith
      · have h2' : (2 : ℝ) ^ (-H + δ * Real.sqrt n) < prodProb p y := lt_of_not_ge h2
        simp only [h2, and_false, ↓reduceIte, h2']; split_ifs <;> linarith
    · have h1' : prodProb p y < (2 : ℝ) ^ (-H - δ * Real.sqrt n) := lt_of_not_ge h1
      simp only [h1, false_and, ↓reduceIte, h1']; split_ifs <;> linarith
  rw [typicalityError_def]; linarith

/-- Canonical base-$2$ PMF Shannon entropy `InformationTheory.pmfEntropyBase 2 P` agrees with
`vecEntropy2 (fun y ↦ (P y).toReal)`. -/
theorem pmfEntropyBase_two_eq_vecEntropy2 {Y : Type*} [Fintype Y] (P : PMF Y) :
    InformationTheory.pmfEntropyBase 2 P = vecEntropy2 (fun y ↦ (P y).toReal) := by
  rw [InformationTheory.pmfEntropyBase_def, vecEntropy2_eq_sum_negMulLog_div]
  norm_num

/-- Cardinality bound `InformationTheory.pmfEntropyBase 2 P ≤ log₂ |Y|`. -/
theorem pmfEntropyBase_two_le_logb_card {Y : Type*} [Fintype Y] (P : PMF Y) :
    InformationTheory.pmfEntropyBase 2 P ≤ Real.logb 2 (Fintype.card Y) := by
  rw [pmfEntropyBase_two_eq_vecEntropy2]
  exact vecEntropy2_le_logb_card (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one P)

private lemma toReal_dmcExtend_apply {X Y : Type*} (W : X → PMF Y)
    (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (PMF.pi (fun i ↦ W (x i)) y).toReal =
      prodProb (fun i b ↦ (W (x i) b).toReal) y := by
  rw [PMF.pi_apply, prodProb_def, ENNReal.toReal_prod]

/-- Additivity of `InformationTheory.pmfEntropyBase 2` across $n$-fold product distributions:
$H(W_{x^n}) = \sum_{i=1}^n H(W_{x_i})$. -/
theorem pmfEntropyBase_two_dmcExtend {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) (x : Fin n → X) :
    InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) =
      ∑ i : Fin n, InformationTheory.pmfEntropyBase 2 (W (x i)) := by
  rw [InformationTheory.pmfEntropyBase_pi]

/-- The classical entropy-typical set
$\mathcal{T}_{x^n}^\delta = \{y \in Y^n : 2^{-H(W_{x^n}) - \delta\sqrt{n}} \le W_{x^n}(y) \le
2^{-H(W_{x^n}) + \delta\sqrt{n}}\}$. -/
def classicalTypicalSet {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    Finset (Fin n → Y) :=
  Finset.univ.filter (fun y : Fin n → Y ↦
    (2 : ℝ) ^ (-InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) -
        δ * Real.sqrt n) ≤
      (PMF.pi (fun i ↦ W (x i)) y).toReal ∧
    (PMF.pi (fun i ↦ W (x i)) y).toReal ≤
      (2 : ℝ) ^ (-InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) +
        δ * Real.sqrt n))

/-- Definitional expansion of `classicalTypicalSet`. -/
theorem classicalTypicalSet_def {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    classicalTypicalSet W n δ x =
      Finset.univ.filter (fun y : Fin n → Y ↦
        (2 : ℝ) ^ (-InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) -
            δ * Real.sqrt n) ≤
          (PMF.pi (fun i ↦ W (x i)) y).toReal ∧
        (PMF.pi (fun i ↦ W (x i)) y).toReal ≤
          (2 : ℝ) ^ (-InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) +
            δ * Real.sqrt n)) := rfl

/-- Membership characterization for `classicalTypicalSet`. -/
@[simp, grind =]
theorem mem_classicalTypicalSet_iff {X Y : Type*} [Fintype Y]
    {W : X → PMF Y} {n : ℕ} {δ : ℝ} {x : Fin n → X}
    {y : Fin n → Y} :
    y ∈ classicalTypicalSet W n δ x ↔
      (2 : ℝ) ^ (-InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) -
          δ * Real.sqrt n) ≤
        (PMF.pi (fun i ↦ W (x i)) y).toReal ∧
      (PMF.pi (fun i ↦ W (x i)) y).toReal ≤
        (2 : ℝ) ^ (-InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) +
          δ * Real.sqrt n) := by
  simp [classicalTypicalSet_def]

/-- The probability mass $W_{{x'}^n}(\mathcal{T}_{x^n}^\delta)$ assigned to the typical set of
$x^n$ by the output distribution $W_{{x'}^n}$. -/
def classicalTypicalProb {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) (δ : ℝ) (x x' : Fin n → X) : ℝ :=
  ∑ y ∈ classicalTypicalSet W n δ x, (PMF.pi (fun i ↦ W (x' i)) y).toReal

/-- Definitional expansion of `classicalTypicalProb`. -/
theorem classicalTypicalProb_def {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) (δ : ℝ) (x x' : Fin n → X) :
    classicalTypicalProb W n δ x x' =
      ∑ y ∈ classicalTypicalSet W n δ x, (PMF.pi (fun i ↦ W (x' i)) y).toReal := rfl

/-- At $x' = x$, the typical set probability satisfies
$W_{x^n}(\mathcal{T}_{x^n}^\delta) \ge 1 - \eta(|Y|, \delta)$. -/
theorem one_sub_typicalityError_le_classicalTypicalProb_self {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card Y))
    (x : Fin n → X) :
    1 - typicalityError (Fintype.card Y) δ ≤ classicalTypicalProb W n δ x x := by
  rw [classicalTypicalProb_def, classicalTypicalSet_def, pmfEntropyBase_two_dmcExtend]
  simp_rw [toReal_dmcExtend_apply, pmfEntropyBase_two_eq_vecEntropy2]
  exact one_sub_typicalityError_le_sum_prodProb_typical
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i ↦ PMF.sum_toReal_eq_one (W (x i))) hδ_pos hδ_le

/-- **Classical Hypothesis Testing Lemma** (Section I, Lemma I.1): for $n$
uses of a discrete channel $W : X \to \mathrm{PMF}\,Y$, $0 < \delta \le \sqrt{n} \log_2 |Y|$, and
$x^n, {x'}^n \in X^n$ with $1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 \le \epsilon$,
$$W_{{x'}^n}(\mathcal{T}_{x^n}^\delta) \le \eta(|Y|, \delta) +
  \epsilon \left(1 + 2^{2\delta\sqrt{n}} 2^{H(W_{x^n}) - H(W_{{x'}^n})}\right).$$ -/
theorem classical_hypothesis_testing_lemma {X Y : Type*} [Fintype Y]
    (W : X → PMF Y) (n : ℕ) {δ ε : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt n * Real.logb 2 (Fintype.card Y))
    (x x' : Fin n → X)
    (hdist : 1 - (1 / 2 : ℝ) *
      ∑ y : Fin n → Y, |(PMF.pi (fun i ↦ W (x i)) y).toReal -
        (PMF.pi (fun i ↦ W (x' i)) y).toReal| ≤ ε) :
    classicalTypicalProb W n δ x x' ≤
      typicalityError (Fintype.card Y) δ +
        ε * (1 + (2 : ℝ) ^ (2 * δ * Real.sqrt n) *
          (2 : ℝ) ^ (InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x i))) -
            InformationTheory.pmfEntropyBase 2 (PMF.pi (fun i ↦ W (x' i))))) := by
  classical
  set P := PMF.pi (fun i ↦ W (x i))
  set Q := PMF.pi (fun i ↦ W (x' i))
  let p : (Fin n → Y) → ℝ := fun y ↦ (P y).toReal
  let q : (Fin n → Y) → ℝ := fun y ↦ (Q y).toReal
  set HP : ℝ := InformationTheory.pmfEntropyBase 2 P
  set HQ : ℝ := InformationTheory.pmfEntropyBase 2 Q
  let Tx := classicalTypicalSet W n δ x
  let Tx' := classicalTypicalSet W n δ x'
  let A : Finset (Fin n → Y) := Finset.univ.filter (fun y ↦ q y ≤ p y)
  have hmin_sum : ∑ y : Fin n → Y, min (p y) (q y) ≤ ε := by
    have hmin_id : ∀ y : Fin n → Y,
        min (p y) (q y) = (1 / 2 : ℝ) * (p y + q y - |p y - q y|) := fun y ↦ by
      rcases le_total (p y) (q y) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    simp_rw [hmin_id, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hp1 : ∑ y : Fin n → Y, p y = 1 := PMF.sum_toReal_eq_one P
    have hq1 : ∑ y : Fin n → Y, q y = 1 := PMF.sum_toReal_eq_one Q
    rw [hp1, hq1]; linarith
  have hA_q : ∑ y ∈ A, q y ≤ ε := by
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun y ↦
        le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hmin_sum)
    exact (min_eq_right (Finset.mem_filter.mp hy).2).symm.le
  have hAc_p : ∑ y ∈ Finset.univ \ A, p y ≤ ε := by
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun y ↦
        le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hmin_sum)
    have hlt : p y < q y := by
      simp only [A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hy
      exact hy
    exact (min_eq_left hlt.le).symm.le
  have hdiff_bound : ∑ y ∈ Tx \ Tx', q y ≤ typicalityError (Fintype.card Y) δ := by
    have hsub : Tx \ Tx' ⊆ Finset.univ \ Tx' :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ Tx) (Finset.Subset.refl Tx')
    have h1 : ∑ y ∈ Tx \ Tx', q y ≤ ∑ y ∈ Finset.univ \ Tx', q y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have h2 : ∑ y ∈ Finset.univ \ Tx', q y + ∑ y ∈ Tx', q y = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ Tx')]; exact PMF.sum_toReal_eq_one Q
    have h3 : 1 - typicalityError (Fintype.card Y) δ ≤ ∑ y ∈ Tx', q y :=
      one_sub_typicalityError_le_classicalTypicalProb_self W n hδ_pos hδ_le x'
    linarith
  have hinter_A : ∑ y ∈ (Tx ∩ Tx') ∩ A, q y ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ ↦ ENNReal.toReal_nonneg).trans hA_q
  set C_exp : ℝ := (2 : ℝ) ^ (2 * δ * Real.sqrt n) * (2 : ℝ) ^ (HP - HQ)
  have hC_exp_pos : 0 ≤ C_exp := by positivity
  have hinter_Ac : ∑ y ∈ (Tx ∩ Tx') \ A, q y ≤ C_exp * ε := by
    have hpoint (y : Fin n → Y) (hy : y ∈ (Tx ∩ Tx') \ A) : q y ≤ C_exp * p y := by
      have hy_inter : y ∈ Tx ∩ Tx' := (Finset.mem_sdiff.mp hy).1
      have hy_Tx : (2 : ℝ) ^ (-HP - δ * Real.sqrt n) ≤ p y :=
        (mem_classicalTypicalSet_iff.mp (Finset.mem_inter.mp hy_inter).1).1
      have hy_Tx' : q y ≤ (2 : ℝ) ^ (-HQ + δ * Real.sqrt n) :=
        (mem_classicalTypicalSet_iff.mp (Finset.mem_inter.mp hy_inter).2).2
      have hfactor : (2 : ℝ) ^ (-HQ + δ * Real.sqrt n) =
          C_exp * (2 : ℝ) ^ (-HP - δ * Real.sqrt n) := by
        dsimp [C_exp]; rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
      calc q y ≤ (2 : ℝ) ^ (-HQ + δ * Real.sqrt n) := hy_Tx'
        _ = C_exp * (2 : ℝ) ^ (-HP - δ * Real.sqrt n) := hfactor
        _ ≤ C_exp * p y := mul_le_mul_of_nonneg_left hy_Tx hC_exp_pos
    have hsub : (Tx ∩ Tx') \ A ⊆ Finset.univ \ A :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl A)
    calc ∑ y ∈ (Tx ∩ Tx') \ A, q y
        ≤ ∑ y ∈ (Tx ∩ Tx') \ A, C_exp * p y := Finset.sum_le_sum hpoint
      _ = C_exp * ∑ y ∈ (Tx ∩ Tx') \ A, p y := (Finset.mul_sum _ _ _).symm
      _ ≤ C_exp * ∑ y ∈ Finset.univ \ A, p y :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg)
            hC_exp_pos
      _ ≤ C_exp * ε := mul_le_mul_of_nonneg_left hAc_p hC_exp_pos
  have hsplit1 : ∑ y ∈ Tx, q y = ∑ y ∈ Tx \ Tx', q y + ∑ y ∈ Tx ∩ Tx', q y := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Tx Tx'), Finset.sdiff_union_inter]
  have hsplit2 : ∑ y ∈ Tx ∩ Tx', q y =
      ∑ y ∈ (Tx ∩ Tx') \ A, q y + ∑ y ∈ (Tx ∩ Tx') ∩ A, q y := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (Tx ∩ Tx') A), Finset.sdiff_union_inter]
  change ∑ y ∈ Tx, q y ≤ _
  linarith

end Papers.arxiv_2504_20991
