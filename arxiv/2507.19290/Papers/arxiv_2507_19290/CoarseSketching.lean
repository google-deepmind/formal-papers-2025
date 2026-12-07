module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.TwoSidedSimParams
public import PaperLib.NumericalAnalysis.LinearAlgebra.CoarseFrobeniusSketch
public import PaperLib.Statistics.Nonparametric.SampleMedian

import all Papers.arxiv_2507_19290.QueryModel
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.RandomMatrix.GaussianComparison
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Coarse Frobenius-Norm Sketching and Coarse Upper Bound on `OPT`

Formalizes Section 4.1 (`\label{sec:est}`, `alg:coarse`, `clm:hutch_coarse`, and the Coarse Upper
Bound Claim, `main.tex` L653–700):

1. **`clm_hutch_coarse` & `clm_hutch_coarse_of_hasLaw` (`\label{clm:hutch_coarse}`, L672)**:
   For `Π ∈ ℝ^{n × 2}` with i.i.d. `𝒩(0, 1/2)` Gaussian entries (`scaledGaussianMatrix n 2 (√2)⁻¹`)
   and any `δ ∈ (0, 1)`, `√(δ/2) * ‖C‖_F ≤ ‖C * Π‖_F ≤ √(2/δ) * ‖C‖_F` holds with probability
   at least `1 - δ`.
2. **`coarseOptAlg` (`\label{alg:coarse}`, L656)**:
   One-sided `AdaptiveMatvecAlg` issuing `2 * t` right matvecs across `t = max 1 ⌈72 log(2 / δ)⌉`
   independent `n × 2` scaled Gaussian sketches `Π^1, ..., Π^t`, returning the sample median of
   `M_i = √(6 |F|) * min_{B ∈ F} ‖A Π^i - B Π^i‖_F`.
3. **`coarse_upper_bound_claim` (L689)**:
   Under product Gaussian law `coarseOptMeasure n δ`, `coarseOptAlg` uses `O(log(1 / δ))`
   one-sided matvec queries (`≤ 292 log(2 / δ)` for all `δ ∈ (0, 1)`, and `≤ 584 log(1 / δ)` for
   `δ ≤ 1 / 2`) and returns `M` satisfying `optFrob A F ≤ M ≤ 6 * |F| * optFrob A F` with
   probability strictly greater than `1 - δ` (via `MultiplicativeChernoff`).

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{alg:coarse}` (L656–669): `coarseOptRounds`, `coarseOptQueries`, `coarseOptAlg`,
    `coarseOptMeasure`, `isOneSided_coarseOptAlg`, `isMeasurable_coarseOptAlg`.
  - `\label{clm:hutch_coarse}` (L672–687): `clm_hutch_coarse`, `clm_hutch_coarse_of_hasLaw`.
  - Coarse Upper Bound Claim (L689–699): `coarseOptQueries_le`, `coarse_upper_bound_claim`,
    `exists_coarse_opt_alg`.

## Formalization Notes

- `\label{alg:coarse}` L662 specifies `t = c log(1 / δ)`, which vanishes as `δ → 1⁻`; using
  `max 1 ⌈72 log(2 / δ)⌉` preserves `O(log(1 / δ))` for `δ ≤ 1 / 2` and guarantees positive query
  budgets with strict `> 1 - δ` success across the whole interval `δ ∈ (0, 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Coarse Frobenius-Norm Sketching Claim -/

section CoarseClaim

/-- **Coarse Frobenius-Norm Sketching (`\label{clm:hutch_coarse}`, L672)**: for `Π ∈ ℝ^{n × 2}`
with independent `𝒩(0, 1/2)` entries (`scaledGaussianMatrix n 2 (√2)⁻¹`), `δ ∈ (0, 1)`, and any
matrix `C` with `n` columns, `√(δ/2) ‖C‖_F ≤ ‖C Π‖_F ≤ √(2/δ) ‖C‖_F` holds with prob `≥ 1 - δ`. -/
theorem clm_hutch_coarse {ι : Type*} [Fintype ι] (n : ℕ) (C : Matrix ι (Fin n) ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹).real
        {S : Matrix (Fin n) (Fin 2) ℝ |
          (open scoped Matrix.Norms.Frobenius in
            √(δ / 2) * ‖C‖ ≤ ‖C * S‖ ∧ ‖C * S‖ ≤ √(2 / δ) * ‖C‖)} :=
  Matrix.measureReal_frobeniusNorm_mul_gaussian_two_sided_ge n C hδ0 hδ1.le

/-- `HasLaw` formulation of `\label{clm:hutch_coarse}` for any random sketch matrix `S` with
law `scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹`. -/
theorem clm_hutch_coarse_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (n : ℕ) {S : Ω → Matrix (Fin n) (Fin 2) ℝ}
    (hS : HasLaw S (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹) P)
    (C : Matrix ι (Fin n) ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      P.real {ω | (open scoped Matrix.Norms.Frobenius in
        √(δ / 2) * ‖C‖ ≤ ‖C * S ω‖ ∧ ‖C * S ω‖ ≤ √(2 / δ) * ‖C‖)} :=
  Matrix.measureReal_frobeniusNorm_mul_gaussian_two_sided_ge_of_hasLaw n hS C hδ0 hδ1.le

end CoarseClaim

/-! ### 2. Median Helper and Coarse Upper Bound Algorithm -/

section CoarseAlg

private lemma centralSampleMedian_mem_Icc_of_card_gt_half {K : ℕ} [NeZero K] (x : Fin K → ℝ)
    {a b : ℝ}
    (hcard : (K : ℝ) / 2 < ((Finset.univ.filter fun i : Fin K ↦ a ≤ x i ∧ x i ≤ b).card : ℝ)) :
    a ≤ centralSampleMedian x ∧ centralSampleMedian x ≤ b := by
  let S := Finset.univ.filter fun i : Fin K ↦ a ≤ x i ∧ x i ≤ b
  have hS_gt : K / 2 < S.card := by
    by_contra hle; push Not at hle
    have h1 : (S.card : ℝ) ≤ (K / 2 : ℕ) := by exact_mod_cast hle
    have h2 : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := by
      have hk : 2 * (K / 2) ≤ K := Nat.mul_div_le K 2
      have : (2 : ℝ) * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  have hK_pos : 0 < K := NeZero.pos K
  have hk1_lt : (K - 1) / 2 < K := by omega
  have hk2_lt : K / 2 < K := by omega
  have hk1_le_k2 : (K - 1) / 2 ≤ K / 2 := by omega
  have hlo' : ∀ {r : ℕ} (hr : r < K), (K - 1) / 2 ≤ r →
      a ≤ TauCeti.orderStatistic ⟨r, hr⟩ x := fun {r} hr hge ↦ by
    by_contra hlt; push Not at hlt
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    have hsub : (Finset.univ.filter fun i : Fin K ↦ x i < a) ⊆ Finset.univ \ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter]
      intro ⟨ha, _⟩; exact absurd hi (not_lt_of_ge ha)
    have hcard_lt := (Finset.card_le_card hsub).trans_eq
      (Finset.card_sdiff_of_subset (Finset.subset_univ S))
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_lt
    change r < (Finset.univ.filter fun i : Fin K ↦ x i < a).card at hlt
    omega
  have hhi : ∀ {r : ℕ} (hr : r < K), r ≤ K / 2 →
      TauCeti.orderStatistic ⟨r, hr⟩ x ≤ b := fun {r} hr hle ↦ by
    rw [TauCeti.orderStatistic_le_iff]
    have hsub : S ⊆ Finset.univ.filter fun i : Fin K ↦ x i ≤ b := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
    exact (lt_of_le_of_lt hle hS_gt).trans_le (Finset.card_le_card hsub)
  rw [centralSampleMedian_def]
  have ha1 := hlo' hk1_lt le_rfl
  have ha2 := hlo' hk2_lt hk1_le_k2
  have hb1 := hhi hk1_lt hk1_le_k2
  have hb2 := hhi hk2_lt le_rfl
  exact ⟨by linarith, by linarith⟩

/-- Number of independent `n × 2` Gaussian sketches `t = max 1 ⌈72 log (2 / δ)⌉` in
`\label{alg:coarse}` (`main.tex` L662). -/
def coarseOptRounds (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (72 * Real.log (2 / δ)))

/-- Definitional unfolding of `coarseOptRounds`. -/
lemma coarseOptRounds_def (δ : ℝ) :
    coarseOptRounds δ = max 1 (Nat.ceil (72 * Real.log (2 / δ))) := by rfl

instance instNeZero_coarseOptRounds (δ : ℝ) : NeZero (coarseOptRounds δ) :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩

/-- Total number of one-sided matvec queries `2 * coarseOptRounds δ` issued by `coarseOptAlg`. -/
def coarseOptQueries (δ : ℝ) : ℕ :=
  2 * coarseOptRounds δ

/-- Definitional unfolding of `coarseOptQueries`. -/
lemma coarseOptQueries_def (δ : ℝ) : coarseOptQueries δ = 2 * coarseOptRounds δ := by rfl

/-- Explicit `O(log (1 / δ))` query-complexity upper bound for `coarseOptAlg`. -/
theorem coarseOptQueries_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (coarseOptQueries δ : ℝ) ≤ 149 * Real.log (2 / δ) ∧
      (δ ≤ 1 / 2 → (coarseOptQueries δ : ℝ) ≤ 298 * Real.log (1 / δ)) := by
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h2inv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h2inv
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
    exact hlog2.trans (Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; nlinarith))
  have hrounds : (coarseOptRounds δ : ℝ) ≤ 74 * Real.log (2 / δ) := by
    rw [coarseOptRounds_def, Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith) ?_
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ 72 * Real.log (2 / δ))
    linarith
  have hbound : (coarseOptQueries δ : ℝ) ≤ 148 * Real.log (2 / δ) := by
    rw [coarseOptQueries_def, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hbound' : (coarseOptQueries δ : ℝ) ≤ 149 * Real.log (2 / δ) :=
    hbound.trans (by nlinarith)
  refine ⟨hbound', fun hδh ↦ hbound'.trans ?_⟩
  have h2_le : 2 / δ ≤ (1 / δ) ^ 2 := by
    have h1 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    rw [div_eq_mul_inv, ← one_div, sq]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hlog_dbl : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    calc Real.log (2 / δ) ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) h2_le
      _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
  linarith

/-- Product Gaussian sketch measure on `Fin (coarseOptRounds δ) → Matrix (Fin n) (Fin 2) ℝ`
with i.i.d. `𝒩(0, 1/2)` entries. -/
def coarseOptMeasure (n : ℕ) (δ : ℝ) :
    Measure (Fin (coarseOptRounds δ) → Matrix (Fin n) (Fin 2) ℝ) :=
  Measure.pi fun _ ↦ TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹

/-- Definitional unfolding of `coarseOptMeasure`. -/
lemma coarseOptMeasure_def (n : ℕ) (δ : ℝ) :
    coarseOptMeasure n δ =
      Measure.pi fun _ ↦ TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹ := by rfl

instance instIsProbabilityMeasure_coarseOptMeasure (n : ℕ) (δ : ℝ) :
    IsProbabilityMeasure (coarseOptMeasure n δ) := by
  rw [coarseOptMeasure_def]; infer_instance

private lemma coarse_col_lt {t : ℕ} (i : Fin t) (c : Fin 2) : 2 * i.1 + c.1 < 2 * t := by
  omega

/-- Coarse upper-bound estimator algorithm (`\label{alg:coarse}`, `main.tex` L656–669):
issues `2 t` non-adaptive right matvecs `A * Π^1, ..., A * Π^t` and returns the sample median
of `M_i = √(6 |F|) * min_{B ∈ F} ‖A Π^i - B Π^i‖_F`. -/
def coarseOptAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty) (δ : ℝ) :
    AdaptiveMatvecAlg n (coarseOptQueries δ)
      (Fin (coarseOptRounds δ) → Matrix (Fin n) (Fin 2) ℝ) ℝ where
  step k ω _ :=
    let i : Fin (coarseOptRounds δ) :=
      ⟨k.1 / 2, (Nat.div_lt_iff_lt_mul two_pos).mpr (by
        simpa [coarseOptQueries_def, mul_comm] using k.isLt)⟩
    let c : Fin 2 := ⟨k.1 % 2, Nat.mod_lt _ two_pos⟩
    (false, fun row ↦ ω i row c)
  output ω answers :=
    let e := finsetIdx F
    let sketchRes (i : Fin (coarseOptRounds δ)) : Matrix (Fin n) (Fin 2) ℝ :=
      Matrix.of fun row c ↦ answers ⟨2 * i.1 + c.1, coarse_col_lt i c⟩ row
    let Mvec (i : Fin (coarseOptRounds δ)) : ℝ :=
      √(6 * (F.card : ℝ)) *
        (finArgminPair F.card hF.card_pos
          (fun idx ↦ open scoped Matrix.Norms.Frobenius in
            ‖sketchRes i - (e idx : Matrix (Fin n) (Fin n) ℝ) * ω i‖)
          (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).1
    ProbabilityTheory.centralSampleMedian Mvec

/-- `coarseOptAlg` issues only right matvecs (`IsOneSided`). -/
theorem isOneSided_coarseOptAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (δ : ℝ) : (coarseOptAlg F hF δ).IsOneSided := by
  intro _ _ _; rfl

/-- `coarseOptAlg` is jointly measurable. -/
theorem isMeasurable_coarseOptAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (δ : ℝ) : (coarseOptAlg F hF δ).IsMeasurable := by
  let t := coarseOptRounds δ
  let e := finsetIdx F
  refine ⟨fun k ↦ Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun row ↦ ?_), ?_⟩
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp measurable_fst))
  · refine measurable_centralSampleMedian.comp (measurable_pi_iff.mpr fun i ↦ ?_)
    refine measurable_const.mul (measurable_fst.comp (measurable_finArgminPair F.card hF.card_pos
      (fun idx (p : (Fin t → Matrix (Fin n) (Fin 2) ℝ) ×
          (Fin (coarseOptQueries δ) → Fin n → ℝ)) ↦
        open scoped Matrix.Norms.Frobenius in
          ‖Matrix.of (fun row c ↦ p.2 ⟨2 * i.1 + c.1, coarse_col_lt i c⟩ row) -
            (e idx : Matrix (Fin n) (Fin n) ℝ) * p.1 i‖)
      (fun idx _ ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)) (fun idx ↦ ?_)
      (fun _ ↦ measurable_const)))
    refine measurable_frobeniusNorm _ fun row c ↦ ?_
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply]
    have h1 : Measurable (fun p : (Fin t → Matrix (Fin n) (Fin 2) ℝ) ×
        (Fin (coarseOptQueries δ) → Fin n → ℝ) ↦
        p.2 ⟨2 * i.1 + c.1, coarse_col_lt i c⟩ row) := by fun_prop
    refine h1.sub (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul ?_)
    exact (measurable_pi_apply c).comp ((measurable_pi_apply l).comp
      ((measurable_pi_apply i).comp measurable_fst))

private lemma coarseOptAlg_evalAnswers_eq {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (δ : ℝ) (ω : Fin (coarseOptRounds δ) → Matrix (Fin n) (Fin 2) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin (coarseOptRounds δ)) :
    Matrix.of (fun row c ↦ (coarseOptAlg F hF δ).evalAnswers ω A ⟨2 * i.1 + c.1, coarse_col_lt i c⟩
      row) = A * ω i := by
  have hev : ∀ k : Fin (coarseOptQueries δ),
      (coarseOptAlg F hF δ).evalAnswers ω A k =
        A *ᵥ fun row ↦ ω ⟨k.1 / 2, (Nat.div_lt_iff_lt_mul two_pos).mpr
          (by simpa [coarseOptQueries_def, mul_comm] using k.isLt)⟩ row
            ⟨k.1 % 2, Nat.mod_lt _ two_pos⟩ := fun k ↦
    evalAnswers_nonadaptive (coarseOptAlg F hF δ)
      (fun ω' k' row ↦ ω' ⟨k'.1 / 2, (Nat.div_lt_iff_lt_mul two_pos).mpr
        (by simpa [coarseOptQueries_def, mul_comm] using k'.isLt)⟩ row
          ⟨k'.1 % 2, Nat.mod_lt _ two_pos⟩)
      (fun _ _ _ ↦ rfl) ω A k
  ext row c
  rw [Matrix.of_apply, hev ⟨2 * i.1 + c.1, coarse_col_lt i c⟩, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hc1 : (2 * i.1 + c.1) / 2 = i.1 := by omega
  have hc2 : (2 * i.1 + c.1) % 2 = c.1 := by omega
  congr 1
  congr 1
  · ext; exact hc1
  · ext; exact hc2

/-- **Coarse Upper Bound on `OPT` (`\label{alg:coarse}` Claim, `main.tex` L689–699)**:
for any nonempty finite family `F` and `δ ∈ (0, 1)`, `coarseOptAlg` uses `O(log (1 / δ))`
one-sided matvecs and outputs `M` satisfying `optFrob A F ≤ M ≤ 6 * |F| * optFrob A F` with
probability strictly greater than `1 - δ`. -/
theorem coarse_upper_bound_claim {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    1 - δ < (coarseOptMeasure n δ).real
      {ω | optFrob A F ≤ (coarseOptAlg F hF δ).run ω A ∧
        (coarseOptAlg F hF δ).run ω A ≤ 6 * (F.card : ℝ) * optFrob A F} := by
  classical
  let t := coarseOptRounds δ
  let P := coarseOptMeasure n δ
  let alg := coarseOptAlg F hF δ
  let e := finsetIdx F
  let M_i (i : Fin t) (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
    √(6 * (F.card : ℝ)) *
      (finArgminPair F.card hF.card_pos
        (fun idx ↦ open scoped Matrix.Norms.Frobenius in
          ‖A * ω i - (e idx : Matrix (Fin n) (Fin n) ℝ) * ω i‖)
        (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).1
  have hrun_eq (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) :
      alg.run ω A = ProbabilityTheory.centralSampleMedian (fun i ↦ M_i i ω) := by
    rw [AdaptiveMatvecAlg.run_def]
    change ProbabilityTheory.centralSampleMedian (fun i ↦
      √(6 * (F.card : ℝ)) *
        (finArgminPair F.card hF.card_pos
          (fun idx ↦ open scoped Matrix.Norms.Frobenius in
            ‖(Matrix.of fun row c ↦ alg.evalAnswers ω A ⟨2 * i.1 + c.1, coarse_col_lt i c⟩ row) -
              (e idx : Matrix (Fin n) (Fin n) ℝ) * ω i‖)
          (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).1) = _
    congr 1; ext i; dsimp only [M_i]
    rw [coarseOptAlg_evalAnswers_eq]
  let δ' : ℝ := 1 / (3 * (F.card : ℝ))
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by rw [div_lt_one (by positivity)]; linarith
  let goodB (i : Fin t) (B : Matrix (Fin n) (Fin n) ℝ)
      (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) : Prop :=
    open scoped Matrix.Norms.Frobenius in
      √(δ' / 2) * ‖A - B‖ ≤ ‖(A - B) * ω i‖ ∧ ‖(A - B) * ω i‖ ≤ √(2 / δ') * ‖A - B‖
  let goodEv (i : Fin t) : Set (Fin t → Matrix (Fin n) (Fin 2) ℝ) :=
    {ω | ∀ B ∈ F, goodB i B ω}
  have hgoodEv_meas (i : Fin t) : MeasurableSet (goodEv i) := by
    rw [show goodEv i = ⋂ B ∈ F, {ω | goodB i B ω} by ext ω; simp [goodEv]]
    refine Finset.measurableSet_biInter F fun B _ ↦ ?_
    have hm : Measurable (fun ω : Fin t → Matrix (Fin n) (Fin 2) ℝ ↦
        open scoped Matrix.Norms.Frobenius in ‖(A - B) * ω i‖) := by
      refine measurable_frobeniusNorm _ fun r c ↦ ?_
      simp only [Matrix.mul_apply]
      refine Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul ?_
      exact (Matrix.measurable_apply).comp (measurable_pi_apply i)
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hgoodEv_prob (i : Fin t) : (2 / 3 : ℝ) ≤ P.real (goodEv i) := by
    have hlaw : HasLaw (fun ω : Fin t → Matrix (Fin n) (Fin 2) ℝ ↦ ω i)
        (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹) P :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin t ↦
          TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹) i).map_eq⟩
    let badB (B : Matrix (Fin n) (Fin n) ℝ) : Set (Fin t → Matrix (Fin n) (Fin 2) ℝ) :=
      {ω | ¬ goodB i B ω}
    have hbadB_le (B : Matrix (Fin n) (Fin n) ℝ) : P.real (badB B) ≤ δ' := by
      have hgoodB_meas : MeasurableSet {ω : Fin t → Matrix (Fin n) (Fin 2) ℝ | goodB i B ω} := by
        have hm : Measurable (fun ω : Fin t → Matrix (Fin n) (Fin 2) ℝ ↦
            open scoped Matrix.Norms.Frobenius in ‖(A - B) * ω i‖) := by
          refine measurable_frobeniusNorm _ fun r c ↦ ?_
          simp only [Matrix.mul_apply]
          refine Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul ?_
          exact (Matrix.measurable_apply).comp (measurable_pi_apply i)
        exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
      have hcompl : badB B = {ω | goodB i B ω}ᶜ := rfl
      rw [hcompl, measureReal_compl hgoodB_meas, probReal_univ]
      linarith [clm_hutch_coarse_of_hasLaw n hlaw (A - B) hδ'0 hδ'1]
    have hcompl_sub : (goodEv i)ᶜ ⊆ ⋃ B ∈ F, badB B := by
      intro ω hω
      simp only [Set.mem_compl_iff, goodEv, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨B, hBF, hbad⟩ := hω
      exact Set.mem_biUnion hBF hbad
    have hunion : P.real (goodEv i)ᶜ ≤ 1 / 3 := by
      calc P.real (goodEv i)ᶜ
          ≤ P.real (⋃ B ∈ F, badB B) := measureReal_mono hcompl_sub (measure_ne_top P _)
        _ ≤ ∑ B ∈ F, P.real (badB B) := measureReal_biUnion_finset_le F badB
        _ ≤ ∑ _B ∈ F, δ' := Finset.sum_le_sum fun B _ ↦ hbadB_le B
        _ = (F.card : ℝ) * (1 / (3 * (F.card : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul, δ']
        _ = 1 / 3 := by field_simp [hF_pos.ne']
    rw [measureReal_compl (hgoodEv_meas i), probReal_univ] at hunion
    linarith
  have hgood_bounds (i : Fin t) (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) (hω : ω ∈ goodEv i) :
      optFrob A F ≤ M_i i ω ∧ M_i i ω ≤ 6 * (F.card : ℝ) * optFrob A F := by
    have hsqrt_inv : √(δ' / 2) = (√(6 * (F.card : ℝ)))⁻¹ := by
      rw [show δ' / 2 = (6 * (F.card : ℝ))⁻¹ by dsimp [δ']; ring, Real.sqrt_inv]
    have hsqrt_hi : √(2 / δ') = √(6 * (F.card : ℝ)) := by
      rw [show 2 / δ' = 6 * (F.card : ℝ) by dsimp [δ']; field_simp; ring]
    obtain ⟨idx_best, hEq, hmin⟩ := finArgminPair_mem_and_min F.card hF.card_pos
      (fun idx ↦ open scoped Matrix.Norms.Frobenius in
        ‖A * ω i - (e idx : Matrix (Fin n) (Fin n) ℝ) * ω i‖)
      (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
    have hval_eq : (finArgminPair F.card hF.card_pos
        (fun idx ↦ open scoped Matrix.Norms.Frobenius in
          ‖A * ω i - (e idx : Matrix (Fin n) (Fin n) ℝ) * ω i‖)
        (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).1 =
        (open scoped Matrix.Norms.Frobenius in
          ‖(A - (e idx_best : Matrix (Fin n) (Fin n) ℝ)) * ω i‖) := by
      rw [hEq, Matrix.sub_mul]
    have hMi_eq : M_i i ω = √(6 * (F.card : ℝ)) *
        (open scoped Matrix.Norms.Frobenius in
          ‖(A - (e idx_best : Matrix (Fin n) (Fin n) ℝ)) * ω i‖) := by
      dsimp only [M_i]; rw [hval_eq]
    have hsqrt_pos : 0 < √(6 * (F.card : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨B_opt, hBopt_mem, hBopt_norm⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
    let idx_opt := e.symm ⟨B_opt, hBopt_mem⟩
    have he_opt : (e idx_opt : Matrix (Fin n) (Fin n) ℝ) = B_opt :=
      congrArg Subtype.val (e.apply_symm_apply ⟨B_opt, hBopt_mem⟩)
    have hlo : optFrob A F ≤ M_i i ω := by
      have hgb := (hω (e idx_best).1 (e idx_best).2).1
      rw [hsqrt_inv] at hgb
      calc optFrob A F
          ≤ (open scoped Matrix.Norms.Frobenius in ‖A - (e idx_best).1‖) :=
            optFrob_le_norm_sub A (e idx_best).2
        _ ≤ √(6 * (F.card : ℝ)) *
            (open scoped Matrix.Norms.Frobenius in ‖(A - (e idx_best).1) * ω i‖) := by
            rw [inv_mul_le_iff₀ hsqrt_pos] at hgb; exact hgb
        _ = M_i i ω := hMi_eq.symm
    have hhi : M_i i ω ≤ 6 * (F.card : ℝ) * optFrob A F := by
      have hmin_opt := hmin idx_opt
      rw [he_opt, ← Matrix.sub_mul, ← Matrix.sub_mul] at hmin_opt
      have hgb := (hω B_opt hBopt_mem).2
      rw [hsqrt_hi, hBopt_norm] at hgb
      calc M_i i ω
          = √(6 * (F.card : ℝ)) *
              (open scoped Matrix.Norms.Frobenius in ‖(A - (e idx_best).1) * ω i‖) := hMi_eq
        _ ≤ √(6 * (F.card : ℝ)) * (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * ω i‖) :=
            mul_le_mul_of_nonneg_left hmin_opt hsqrt_pos.le
        _ ≤ √(6 * (F.card : ℝ)) * (√(6 * (F.card : ℝ)) * optFrob A F) :=
            mul_le_mul_of_nonneg_left hgb hsqrt_pos.le
        _ = 6 * (F.card : ℝ) * optFrob A F := by
            rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
    exact ⟨hlo, hhi⟩
  let X (i : Fin t) (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
    if optFrob A F ≤ M_i i ω ∧ M_i i ω ≤ 6 * (F.card : ℝ) * optFrob A F then 1 else 0
  have hM_meas (i : Fin t) : Measurable (M_i i) := by
    refine measurable_const.mul (measurable_fst.comp (measurable_finArgminPair F.card hF.card_pos
      (fun idx (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) ↦
        open scoped Matrix.Norms.Frobenius in
          ‖A * ω i - (e idx : Matrix (Fin n) (Fin n) ℝ) * ω i‖)
      (fun idx _ ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)) (fun idx ↦ ?_)
      (fun _ ↦ measurable_const)))
    refine measurable_frobeniusNorm _ fun r c ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    refine (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
      (Matrix.measurable_apply.comp (measurable_pi_apply i))).sub
      (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
        (Matrix.measurable_apply.comp (measurable_pi_apply i)))
  have hX_meas (i : Fin t) : Measurable (X i) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_const (hM_meas i)).inter
      (measurableSet_le (hM_meas i) measurable_const)
  have hX_indep : iIndepFun X P := by
    have hcoord : iIndepFun (fun (i : Fin t) (ω : Fin t → Matrix (Fin n) (Fin 2) ℝ) ↦ ω i) P :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    let g (i : Fin t) (S : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
      let m := √(6 * (F.card : ℝ)) *
        (finArgminPair F.card hF.card_pos
          (fun idx ↦ open scoped Matrix.Norms.Frobenius in
            ‖A * S - (e idx : Matrix (Fin n) (Fin n) ℝ) * S‖)
          (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).1
      if optFrob A F ≤ m ∧ m ≤ 6 * (F.card : ℝ) * optFrob A F then 1 else 0
    have hg_meas (i : Fin t) : Measurable (g i) := by
      have hm_S : Measurable (fun S : Matrix (Fin n) (Fin 2) ℝ ↦
          √(6 * (F.card : ℝ)) *
            (finArgminPair F.card hF.card_pos
              (fun idx ↦ open scoped Matrix.Norms.Frobenius in
                ‖A * S - (e idx : Matrix (Fin n) (Fin n) ℝ) * S‖)
              (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).1) := by
        refine measurable_const.mul (measurable_fst.comp
          (measurable_finArgminPair F.card hF.card_pos
            (fun idx (S : Matrix (Fin n) (Fin 2) ℝ) ↦ open scoped Matrix.Norms.Frobenius in
              ‖A * S - (e idx : Matrix (Fin n) (Fin n) ℝ) * S‖)
            (fun idx _ ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)) (fun idx ↦ ?_)
            (fun _ ↦ measurable_const)))
        refine measurable_frobeniusNorm _ fun r c ↦ ?_
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        exact (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
          Matrix.measurable_apply).sub (Finset.measurable_sum Finset.univ fun l _ ↦
            measurable_const.mul Matrix.measurable_apply)
      exact Measurable.ite ((measurableSet_le measurable_const hm_S).inter
        (measurableSet_le hm_S measurable_const)) measurable_const measurable_const
    exact hcoord.comp g hg_meas
  have hX_Icc (i : Fin t) : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all P fun ω ↦ by dsimp only [X]; split_ifs <;> norm_num
  have hX_int (i : Fin t) : (2 / 3 : ℝ) ≤ ∫ ω, X i ω ∂P := by
    let G_i : Set (Fin t → Matrix (Fin n) (Fin 2) ℝ) :=
      {ω | optFrob A F ≤ M_i i ω ∧ M_i i ω ≤ 6 * (F.card : ℝ) * optFrob A F}
    have hGi_meas : MeasurableSet G_i :=
      (measurableSet_le measurable_const (hM_meas i)).inter
        (measurableSet_le (hM_meas i) measurable_const)
    have hX_eq : X i = G_i.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp only [X, G_i, Set.indicator_apply, Set.mem_ofPred_eq]
    have hint : ∫ ω, X i ω ∂P = P.real G_i := by
      rw [hX_eq, integral_indicator hGi_meas, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint]
    exact (hgoodEv_prob i).trans
      (measureReal_mono (fun ω hω ↦ hgood_bounds i ω hω) (measure_ne_top P _))
  let μsum : ℝ := ∑ i : Fin t, ∫ ω, X i ω ∂P
  have hμsum_ge : (2 / 3 : ℝ) * (t : ℝ) ≤ μsum := by
    calc (2 / 3 : ℝ) * (t : ℝ) = ∑ _i : Fin t, (2 / 3 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ μsum := Finset.sum_le_sum fun i _ ↦ hX_int i
  have hchernoff := hX_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (δ := (1 / 4 : ℝ)) (fun i _ ↦ (hX_meas i).aemeasurable)
    (fun i _ ↦ hX_Icc i) (by norm_num)
  have hhalf_le : (t : ℝ) / 2 ≤ (1 - 1 / 4 : ℝ) * μsum := by linarith
  have ht_ge : 72 * Real.log (2 / δ) ≤ (t : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (72 * Real.log (2 / δ))))
  have hexp_le : Real.exp (-μsum * (1 / 4 : ℝ) ^ 2 / 2) < δ := by
    have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hexp_neg : -μsum * (1 / 4 : ℝ) ^ 2 / 2 ≤ -Real.log (2 / δ) := by linarith
    have hexp1 : Real.exp (-μsum * (1 / 4 : ℝ) ^ 2 / 2) ≤ δ / 2 :=
      (Real.exp_le_exp.mpr hexp_neg).trans_eq (by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    linarith
  have hfail_sub :
      {ω | ¬ (optFrob A F ≤ alg.run ω A ∧ alg.run ω A ≤ 6 * (F.card : ℝ) * optFrob A F)} ⊆
      {ω | ∑ i : Fin t, X i ω ≤ (1 - 1 / 4 : ℝ) * μsum} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine le_trans ?_ hhalf_le
    by_contra hgt; push Not at hgt
    have hsum_eq : (∑ i : Fin t, X i ω) =
        ((Finset.univ.filter fun i : Fin t ↦
          optFrob A F ≤ M_i i ω ∧ M_i i ω ≤ 6 * (F.card : ℝ) * optFrob A F).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [X]; split_ifs <;> simp
    rw [hsum_eq] at hgt
    have hmed := centralSampleMedian_mem_Icc_of_card_gt_half (fun i ↦ M_i i ω) hgt
    rw [← hrun_eq] at hmed
    exact hω hmed
  have hsucc_meas : MeasurableSet
      {ω | optFrob A F ≤ alg.run ω A ∧ alg.run ω A ≤ 6 * (F.card : ℝ) * optFrob A F} :=
    let halg_m :=
      (isMeasurable_coarseOptAlg F hF δ).measurable_run.comp (measurable_id.prodMk measurable_const)
    (measurableSet_le measurable_const halg_m).inter (measurableSet_le halg_m measurable_const)
  have hfail_lt : P.real {ω | optFrob A F ≤ alg.run ω A ∧
      alg.run ω A ≤ 6 * (F.card : ℝ) * optFrob A F}ᶜ < δ :=
    (measureReal_mono hfail_sub (measure_ne_top P _)).trans_lt (hchernoff.trans_lt hexp_le)
  rw [measureReal_compl hsucc_meas, probReal_univ] at hfail_lt
  linarith

/-- Existential formulation of the Coarse Upper Bound Claim (`\label{alg:coarse}`, L689). -/
theorem exists_coarse_opt_alg {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (alg : AdaptiveMatvecAlg n m Ω ℝ),
      IsProbabilityMeasure P ∧ alg.IsOneSided ∧ alg.IsMeasurable ∧
      (m : ℝ) ≤ 149 * Real.log (2 / δ) ∧
      (δ ≤ 1 / 2 → (m : ℝ) ≤ 298 * Real.log (1 / δ)) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | optFrob A F ≤ alg.run ω A ∧
          alg.run ω A ≤ 6 * (F.card : ℝ) * optFrob A F} :=
  ⟨coarseOptQueries δ, Fin (coarseOptRounds δ) → Matrix (Fin n) (Fin 2) ℝ, inferInstance,
    coarseOptMeasure n δ, coarseOptAlg F hF δ, inferInstance,
    isOneSided_coarseOptAlg F hF δ, isMeasurable_coarseOptAlg F hF δ,
    (coarseOptQueries_le hδ0 hδ1).1, (coarseOptQueries_le hδ0 hδ1).2,
    fun A ↦ coarse_upper_bound_claim hF hδ0 hδ1 A⟩

end CoarseAlg

end Papers.arxiv_2507_19290

end
