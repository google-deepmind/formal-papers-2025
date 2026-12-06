module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Zelda B. Zabinsky, "Non-linear
   Multi-objective Optimization with Probabilistic Branch and Bound", arXiv:2506.04554 (v1),
   https://arxiv.org/abs/2506.04554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2506_04554.Defs

/-!
# Multi-Objective Performance Metrics, Stochastic Test Wrapper, and Benchmark Functions

Deb's multi-objective performance metrics $M_1, M_2, M_3$, exponential shrinking-ball radius
schedule, multiplicative Gaussian observation wrapper, and analytical Pareto-set and Pareto-front
characterizations for ZDT1, ZDT2, ZDT3, and Fonseca--Fleming (`arXiv:2506.04554v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04554.metricM1`, `Papers.arxiv_2506_04554.metricM1_eq_zero_iff`,
  `Papers.arxiv_2506_04554.metricM2`, `Papers.arxiv_2506_04554.metricM2_le_card`,
  `Papers.arxiv_2506_04554.metricM3`, `Papers.arxiv_2506_04554.metricM3_mono`,
  `Papers.arxiv_2506_04554.expBallRadius`, `Papers.arxiv_2506_04554.multNoisyObj`.
- `Papers.arxiv_2506_04554.zdtDomain`, `Papers.arxiv_2506_04554.zdtAuxG`,
  `Papers.arxiv_2506_04554.zdt1Obj`, `Papers.arxiv_2506_04554.paretoSet_zdt1Obj`,
  `Papers.arxiv_2506_04554.paretoFront_zdt1Obj`, `Papers.arxiv_2506_04554.zdt2Obj`,
  `Papers.arxiv_2506_04554.paretoSet_zdt2Obj`, `Papers.arxiv_2506_04554.paretoFront_zdt2Obj`,
  `Papers.arxiv_2506_04554.zdt3Obj`, `Papers.arxiv_2506_04554.paretoSet_zdt3Obj`.
- `Papers.arxiv_2506_04554.ffDomain`, `Papers.arxiv_2506_04554.fonsecaFlemingObj`,
  `Papers.arxiv_2506_04554.paretoSet_fonsecaFlemingObj`,
  `Papers.arxiv_2506_04554.not_mem_paretoSet_fonsecaFleming_two_ones`.

## Source correspondence

Anchored to `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`):
Section 4, Deb metrics $M_1$--$M_3$ (lines 891--906, 1019--1037) and Appendix "Test Functions"
(lines 1436--1480; prose comparison in Section 4, lines 885--923).

## Formalization Notes

In Section 4 (line 922), the prose states that for the two-dimensional Fonseca--Fleming test
function, the Pareto optimal set is $x_1 = x_2$ for $x_1, x_2 \in [-1, 1]$. Under the Appendix
formula (lines 1473--1479), the true Pareto optimal set is the diagonal segment with
$u \in [-1/\sqrt{n}, 1/\sqrt{n}]$ (`paretoSet_fonsecaFlemingObj`); for $n = 2$, $(1, 1)$ is
strongly dominated by $(1/\sqrt{2}, 1/\sqrt{2})$ (`not_mem_paretoSet_fonsecaFleming_two_ones`).
-/

public section

namespace Papers.arxiv_2506_04554

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Deb's multi-objective performance metrics and shrinking-ball radius schedule -/

/-- Average minimum Euclidean distance $M_1(NS)$ from `NS` to `Ybar` (`0` if either is empty). -/
@[nolint defsWithUnderscore]
noncomputable def metricM1 {m : ℕ} (NS Ybar : Finset (Fin m → ℝ)) : ℝ :=
  if h : NS.Nonempty ∧ Ybar.Nonempty then (NS.card : ℝ)⁻¹ *
    ∑ f' ∈ NS, Ybar.inf' h.2 fun fBar ↦ dist (WithLp.toLp 2 f') (WithLp.toLp 2 fBar)
  else 0

theorem metricM1_def {m : ℕ} : (@metricM1 m) = fun NS Ybar ↦
    if h : NS.Nonempty ∧ Ybar.Nonempty then (NS.card : ℝ)⁻¹ *
      ∑ f' ∈ NS, Ybar.inf' h.2 fun fBar ↦ dist (WithLp.toLp 2 f') (WithLp.toLp 2 fBar)
    else 0 := by rfl

@[simp, grind =]
theorem metricM1_apply {m : ℕ} {NS Ybar : Finset (Fin m → ℝ)} (hNS : NS.Nonempty)
    (hY : Ybar.Nonempty) : metricM1 NS Ybar = (NS.card : ℝ)⁻¹ *
      ∑ f' ∈ NS, Ybar.inf' hY fun fBar ↦ dist (WithLp.toLp 2 f') (WithLp.toLp 2 fBar) := by
  simp [metricM1_def, hNS, hY]

/-- `metricM1 NS Ybar` is always nonnegative. -/
theorem metricM1_nonneg {m : ℕ} (NS Ybar : Finset (Fin m → ℝ)) : 0 ≤ metricM1 NS Ybar := by
  by_cases h : NS.Nonempty ∧ Ybar.Nonempty
  · rw [metricM1_apply h.1 h.2]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' h.2 _ fun _ _ ↦ dist_nonneg)
  · simp [metricM1_def, h]

/-- For nonempty `NS` and `Ybar`, `metricM1 NS Ybar = 0` if and only if `NS ⊆ Ybar`. -/
theorem metricM1_eq_zero_iff {m : ℕ} {NS Ybar : Finset (Fin m → ℝ)} (hNS : NS.Nonempty)
    (hY : Ybar.Nonempty) : metricM1 NS Ybar = 0 ↔ NS ⊆ Ybar := by
  simp only [metricM1_apply hNS hY, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero, hNS.ne_empty, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.le_inf' hY _ fun _ _ ↦ dist_nonneg)]
  refine ⟨fun h f' hf' ↦ ?_, fun hsub f' hf' ↦ ?_⟩
  · obtain ⟨fBar, hfBar, heq⟩ :=
      Finset.exists_mem_eq_inf' hY (fun fBar ↦ dist (WithLp.toLp 2 f') (WithLp.toLp 2 fBar))
    exact (WithLp.toLp_injective 2 (dist_eq_zero.mp (heq.symm.trans (h f' hf')))) ▸ hfBar
  · refine le_antisymm ?_ (Finset.le_inf' hY _ fun _ _ ↦ dist_nonneg)
    simpa using hsub hf'

/-- Frontier distribution metric $M_2(NS)$ counting pairs at Euclidean distance above `dStar`. -/
@[nolint defsWithUnderscore]
noncomputable def metricM2 {m : ℕ} (dStar : ℝ) (NS : Finset (Fin m → ℝ)) : ℝ :=
  if 2 ≤ NS.card then ((NS.card - 1 : ℕ) : ℝ)⁻¹ * ∑ f' ∈ NS,
    ((NS.filter fun q' ↦ dStar < dist (WithLp.toLp 2 f') (WithLp.toLp 2 q')).card : ℝ)
  else 0

theorem metricM2_def {m : ℕ} : (@metricM2 m) = fun dStar NS ↦
    if 2 ≤ NS.card then ((NS.card - 1 : ℕ) : ℝ)⁻¹ * ∑ f' ∈ NS,
      ((NS.filter fun q' ↦ dStar < dist (WithLp.toLp 2 f') (WithLp.toLp 2 q')).card : ℝ)
    else 0 := by rfl

@[simp, grind =]
theorem metricM2_apply {m : ℕ} (dStar : ℝ) {NS : Finset (Fin m → ℝ)} (hNS : 2 ≤ NS.card) :
    metricM2 dStar NS = ((NS.card - 1 : ℕ) : ℝ)⁻¹ * ∑ f' ∈ NS,
      ((NS.filter fun q' ↦ dStar < dist (WithLp.toLp 2 f') (WithLp.toLp 2 q')).card : ℝ) := by
  simp [metricM2_def, hNS]

/-- `metricM2 dStar NS` is always nonnegative. -/
theorem metricM2_nonneg {m : ℕ} (dStar : ℝ) (NS : Finset (Fin m → ℝ)) :
    0 ≤ metricM2 dStar NS := by
  by_cases hNS : 2 ≤ NS.card
  · rw [metricM2_apply dStar hNS]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · simp [metricM2_def, hNS]

/-- When `2 ≤ NS.card` and `0 ≤ dStar`, self-pairs are excluded so `metricM2 dStar NS ≤ NS.card`. -/
theorem metricM2_le_card {m : ℕ} {dStar : ℝ} {NS : Finset (Fin m → ℝ)} (hNS : 2 ≤ NS.card)
    (hd : 0 ≤ dStar) : metricM2 dStar NS ≤ NS.card := by
  classical
  rw [metricM2_apply dStar hNS]
  have hpos : (0 : ℝ) < ((NS.card - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hNS
  have hterm : ∀ f' ∈ NS,
      ((NS.filter fun q' ↦ dStar < dist (WithLp.toLp 2 f') (WithLp.toLp 2 q')).card : ℝ) ≤
        ((NS.card - 1 : ℕ) : ℝ) := fun f' hf' ↦ by
    have hsub : (NS.filter fun q' ↦ dStar < dist (WithLp.toLp 2 f') (WithLp.toLp 2 q')) ⊆
        NS.erase f' := fun q' hq' ↦ by
      rw [Finset.mem_filter] at hq'
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hq'.1⟩
      subst hEq; simp only [dist_self] at hq'; linarith
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hf')
  have hsum := (Finset.sum_le_sum hterm).trans_eq (by simp :
    ∑ _f' ∈ NS, ((NS.card - 1 : ℕ) : ℝ) = (NS.card : ℝ) * ((NS.card - 1 : ℕ) : ℝ))
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (by field_simp [hpos.ne'])

/-- `metricM2 · NS` is antitone with respect to the threshold `dStar`. -/
theorem antitone_metricM2 {m : ℕ} (NS : Finset (Fin m → ℝ)) :
    Antitone fun dStar ↦ metricM2 dStar NS := fun _ _ hd ↦ by
  by_cases hNS : 2 ≤ NS.card
  · simp only [metricM2_apply _ hNS]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f' _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Nat.cast_le.mpr (Finset.card_le_card fun q' hq' ↦ by
      simp only [Finset.mem_filter] at hq' ⊢; exact ⟨hq'.1, lt_of_le_of_lt hd hq'.2⟩)
  · simp [metricM2_def, hNS]

/-- Frontier extent metric $M_3(NS) = \sqrt{\max_{f', q' \in NS} \|f' - q'\|_2}$ (`0` on `∅`). -/
@[nolint defsWithUnderscore]
noncomputable def metricM3 {m : ℕ} (NS : Finset (Fin m → ℝ)) : ℝ :=
  if hNS : NS.Nonempty then
    √((NS ×ˢ NS).sup' (hNS.product hNS) fun pq ↦ dist (WithLp.toLp 2 pq.1) (WithLp.toLp 2 pq.2))
  else 0

theorem metricM3_def {m : ℕ} : (@metricM3 m) = fun NS ↦
    if hNS : NS.Nonempty then
      √((NS ×ˢ NS).sup' (hNS.product hNS) fun pq ↦ dist (WithLp.toLp 2 pq.1) (WithLp.toLp 2 pq.2))
    else 0 := by rfl

@[simp, grind =]
theorem metricM3_apply {m : ℕ} {NS : Finset (Fin m → ℝ)} (hNS : NS.Nonempty) :
    metricM3 NS = √((NS ×ˢ NS).sup' (hNS.product hNS) fun pq ↦
      dist (WithLp.toLp 2 pq.1) (WithLp.toLp 2 pq.2)) := by
  simp [metricM3_def, hNS]

/-- `metricM3 NS` is always nonnegative. -/
theorem metricM3_nonneg {m : ℕ} (NS : Finset (Fin m → ℝ)) : 0 ≤ metricM3 NS := by
  by_cases hNS : NS.Nonempty
  · rw [metricM3_apply hNS]; exact Real.sqrt_nonneg _
  · simp [metricM3_def, hNS]

/-- `metricM3 {y} = 0` on any singleton set. -/
theorem metricM3_singleton {m : ℕ} (y : Fin m → ℝ) : metricM3 {y} = 0 := by
  rw [metricM3_apply (Finset.singleton_nonempty y)]
  have hsup : (({y} ×ˢ {y} : Finset ((Fin m → ℝ) × (Fin m → ℝ))).sup'
      ((Finset.singleton_nonempty y).product (Finset.singleton_nonempty y)) fun pq ↦
        dist (WithLp.toLp 2 pq.1) (WithLp.toLp 2 pq.2)) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun pq hpq ↦ ?_)
      (Finset.le_sup'_of_le _ (b := (y, y)) (by simp) (by simp))
    rw [Finset.singleton_product_singleton, Finset.mem_singleton] at hpq; rw [hpq]; simp
  rw [hsup, Real.sqrt_zero]

/-- `metricM3` is monotone with respect to subset inclusion `NS₁ ⊆ NS₂`. -/
theorem metricM3_mono {m : ℕ} {NS₁ NS₂ : Finset (Fin m → ℝ)} (hsub : NS₁ ⊆ NS₂) :
    metricM3 NS₁ ≤ metricM3 NS₂ := by
  by_cases h₁ : NS₁.Nonempty
  · have h₂ : NS₂.Nonempty := h₁.mono hsub
    rw [metricM3_apply h₁, metricM3_apply h₂]
    exact Real.sqrt_le_sqrt
      (Finset.sup'_mono _ (Finset.product_subset_product hsub hsub) (h₁.product h₁))
  · have h0 : metricM3 NS₁ = 0 := by simp [metricM3_def, h₁]
    rw [h0]; exact metricM3_nonneg NS₂

/-- Dimension-scaled shrinking-ball radius schedule $r_k = r_0 / B^{k / n}$. -/
@[nolint defsWithUnderscore]
noncomputable def expBallRadius (r₀ : ℝ) (B n k : ℕ) : ℝ := r₀ / (B : ℝ) ^ ((k : ℝ) / (n : ℝ))

theorem expBallRadius_def :
    expBallRadius = fun (r₀ : ℝ) (B n k : ℕ) ↦ r₀ / (B : ℝ) ^ ((k : ℝ) / (n : ℝ)) := by rfl

@[simp, grind =]
theorem expBallRadius_apply (r₀ : ℝ) (B n k : ℕ) :
    expBallRadius r₀ B n k = r₀ / (B : ℝ) ^ ((k : ℝ) / (n : ℝ)) := by rfl

/-- Positivity of `expBallRadius r₀ B n k` when `0 < r₀` and `1 ≤ B`. -/
theorem expBallRadius_pos {r₀ : ℝ} {B n : ℕ} (hr₀ : 0 < r₀) (hB : 1 ≤ B) (k : ℕ) :
    0 < expBallRadius r₀ B n k :=
  div_pos hr₀ (Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_le_iff.mp hB) _)

/-- Strict decrease of `expBallRadius r₀ B n` for `0 < r₀`, `2 ≤ B`, and `1 ≤ n`. -/
theorem strictAnti_expBallRadius {r₀ : ℝ} {B n : ℕ} (hr₀ : 0 < r₀) (hB : 2 ≤ B) (hn : 1 ≤ n) :
    StrictAnti (expBallRadius r₀ B n) := fun _ _ hk ↦ by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_lt_div_of_pos_left hr₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hB1) _)
    (Real.rpow_lt_rpow_of_exponent_lt hB1 (div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) hn0))

/-- Convergence `expBallRadius r₀ B n k → 0` as `k → ∞` when `2 ≤ B` and `1 ≤ n`. -/
theorem tendsto_expBallRadius_atTop {r₀ : ℝ} {B n : ℕ} (hB : 2 ≤ B) (hn : 1 ≤ n) :
    Tendsto (expBallRadius r₀ B n) atTop (𝓝 0) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let q : ℝ := ((B : ℝ) ^ (1 / (n : ℝ)))⁻¹
  have hbase_gt : 1 < (B : ℝ) ^ (1 / (n : ℝ)) := Real.one_lt_rpow hB1 (one_div_pos.mpr hn0)
  have hrew : expBallRadius r₀ B n = fun k : ℕ ↦ r₀ * q ^ k := by
    ext k; rw [expBallRadius_apply, div_eq_mul_inv]; congr 1
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B)]; congr 2; ring
  rw [hrew, ← mul_zero r₀]
  exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hbase_gt.le)) (inv_lt_one_of_one_lt₀ hbase_gt))

/-- `expBallRadius r₀ B n` satisfies `IsShrinkingRadiusSeq` whenever `0 < r₀`, `2 ≤ B`, `1 ≤ n`. -/
theorem isShrinkingRadiusSeq_expBallRadius {r₀ : ℝ} {B n : ℕ} (hr₀ : 0 < r₀) (hB : 2 ≤ B)
    (hn : 1 ≤ n) : IsShrinkingRadiusSeq (expBallRadius r₀ B n) :=
  isShrinkingRadiusSeq_iff.mpr ⟨expBallRadius_pos hr₀ (by omega),
    strictAnti_expBallRadius hr₀ hB hn, tendsto_expBallRadius_atTop hB hn⟩

/-! ### Multiplicative Gaussian stochastic test wrapper -/

/-- Multiplicative noisy objective observation $g_\ell(x, \xi) = f^0_\ell(x) (1 + \xi)$. -/
@[nolint defsWithUnderscore]
def multNoisyObj {X : Type*} {m : ℕ} (f0 : X → Fin m → ℝ) (x : X) (ξ : ℝ) (ℓ : Fin m) : ℝ :=
  f0 x ℓ * (1 + ξ)

theorem multNoisyObj_def {X : Type*} {m : ℕ} :
    (@multNoisyObj X m) = fun f0 x ξ ℓ ↦ f0 x ℓ * (1 + ξ) := by rfl

@[simp, grind =]
theorem multNoisyObj_apply {X : Type*} {m : ℕ} (f0 : X → Fin m → ℝ) (x : X) (ξ : ℝ)
    (ℓ : Fin m) : multNoisyObj f0 x ξ ℓ = f0 x ℓ * (1 + ξ) := by rfl

/-- Under `ξ ~ N(0, v)`, `multNoisyObj f0 x (ξ ·) ℓ` has law `N(f0 x ℓ, (f0 x ℓ)^2 * v)`. -/
theorem hasLaw_multNoisyObj {X Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (f0 : X → Fin m → ℝ)
    (x : X) (ℓ : Fin m) {ξ : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hξ : HasLaw ξ (ProbabilityTheory.gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ multNoisyObj f0 x (ξ ω) ℓ)
      (ProbabilityTheory.gaussianReal (f0 x ℓ) (⟨(f0 x ℓ) ^ 2, sq_nonneg _⟩ * v)) P := by
  have h1 := ProbabilityTheory.gaussianReal_const_add hξ 1; rw [zero_add] at h1
  have h2 := ProbabilityTheory.gaussianReal_const_mul h1 (f0 x ℓ); rwa [mul_one] at h2

/-- Unbiasedness `𝔼[f0 x ℓ * (1 + ξ)] = f0 x ℓ` under any centered Gaussian law `ξ ~ N(0, v)`. -/
theorem integral_multNoisyObj_of_hasLaw {X Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f0 : X → Fin m → ℝ) (x : X) (ℓ : Fin m) {ξ : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hξ : HasLaw ξ (ProbabilityTheory.gaussianReal 0 v) P) :
    ∫ ω, multNoisyObj f0 x (ξ ω) ℓ ∂P = f0 x ℓ := by
  have hLaw := hasLaw_multNoisyObj f0 x ℓ hξ
  calc ∫ ω, multNoisyObj f0 x (ξ ω) ℓ ∂P
    _ = ∫ y, y ∂(P.map (fun ω ↦ multNoisyObj f0 x (ξ ω) ℓ)) :=
      (integral_map hLaw.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = f0 x ℓ := by rw [hLaw.map_eq]; exact ProbabilityTheory.integral_id_gaussianReal

/-! ### ZDT1, ZDT2, and ZDT3 benchmark test functions -/

/-- Unit hypercube domain $[0, 1]^n$ shared by ZDT1, ZDT2, and ZDT3. -/
@[nolint defsWithUnderscore]
def zdtDomain (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

theorem zdtDomain_def (n : ℕ) : zdtDomain n = {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_zdtDomain_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ zdtDomain n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Auxiliary ZDT multiplier $g(x_2, \ldots, x_n) = 1 + 9 \sum_{i=2}^n \frac{x_i}{n - 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def zdtAuxG (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  1 + 9 * ∑ i : Fin n, if i.val = 0 then 0 else x i / ((n - 1 : ℕ) : ℝ)

theorem zdtAuxG_def : zdtAuxG = fun n x ↦
    1 + 9 * ∑ i : Fin n, if i.val = 0 then 0 else x i / ((n - 1 : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem zdtAuxG_apply (n : ℕ) (x : Fin n → ℝ) :
    zdtAuxG n x = 1 + 9 * ∑ i : Fin n, if i.val = 0 then 0 else x i / ((n - 1 : ℕ) : ℝ) := by rfl

/-- On `zdtDomain n`, `1 ≤ zdtAuxG n x`. -/
theorem one_le_zdtAuxG {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ zdtDomain n) : 1 ≤ zdtAuxG n x := by
  rw [zdtAuxG_apply, le_add_iff_nonneg_right]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hi : i.val = 0 <;> simp [hi, div_nonneg (hx i).1 (Nat.cast_nonneg _)]

/-- On `zdtDomain n` with `2 ≤ n`, `zdtAuxG n x = 1` iff `x i = 0` for all `0 < i.val`. -/
theorem zdtAuxG_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ zdtDomain n) :
    zdtAuxG n x = 1 ↔ ∀ i : Fin n, 0 < i.val → x i = 0 := by
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (0 : ℝ) ≤ (if i.val = 0 then 0 else x i / ((n - 1 : ℕ) : ℝ)) := fun i _ ↦ by
    by_cases hi : i.val = 0 <;> simp [hi, div_nonneg (hx i).1 (Nat.cast_nonneg _)]
  simp only [zdtAuxG_apply, add_eq_left, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hdiv := h i (Finset.mem_univ i)
    simp only [hi.ne', ↓reduceIte, div_eq_zero_iff, hn1, or_false] at hdiv; exact hdiv
  · by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp [hi0, h i (Nat.pos_of_ne_zero hi0)]

private def zdtEmbed (n : ℕ) (t : ℝ) : Fin n → ℝ := fun i ↦ if i.val = 0 then t else 0

private theorem zdtEmbed_mem_zdtDomain {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    zdtEmbed n t ∈ zdtDomain n := fun i ↦ by
  by_cases hi : i.val = 0 <;> simp [zdtEmbed, hi, ht.1, ht.2]

private theorem zdtAuxG_zdtEmbed (n : ℕ) (t : ℝ) : zdtAuxG n (zdtEmbed n t) = 1 := by
  rw [zdtAuxG_apply]
  have hsum : (∑ i : Fin n, if i.val = 0 then (0 : ℝ)
      else zdtEmbed n t i / ((n - 1 : ℕ) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i.val = 0 <;> simp [zdtEmbed, hi]
  rw [hsum, mul_zero, add_zero]

private theorem paretoSet_zdt_master {n : ℕ} (hn : 2 ≤ n) (H : ℝ → ℝ → ℝ)
    (hH_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g : ℝ, 1 ≤ g → H t 1 ≤ g * H t g)
    (hH_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g : ℝ, 1 < g → H t 1 < g * H t g) :
    let hn0 : 0 < n := Nat.zero_lt_of_lt hn
    Multiobjective.paretoSet (zdtDomain n)
        (fun x ↦ ![x ⟨0, hn0⟩, zdtAuxG n x * H (x ⟨0, hn0⟩) (zdtAuxG n x)]) =
      {x ∈ zdtDomain n | (∀ i : Fin n, 0 < i.val → x i = 0) ∧
        Multiobjective.IsEfficient (Set.Icc (0 : ℝ) 1) (fun t ↦ ![t, H t 1]) (x ⟨0, hn0⟩)} := by
  intro hn0
  have hEmbF : ∀ t : ℝ,
      ![zdtEmbed n t ⟨0, hn0⟩,
        zdtAuxG n (zdtEmbed n t) * H (zdtEmbed n t ⟨0, hn0⟩) (zdtAuxG n (zdtEmbed n t))] =
        ![t, H t 1] := fun t ↦ by rw [zdtAuxG_zdtEmbed]; simp [zdtEmbed]
  ext x; simp only [Multiobjective.mem_paretoSet_iff, Set.mem_sep_iff]
  refine ⟨fun hxEff ↦ ?_, fun ⟨hxDom, hzero, hψEff⟩ ↦ ⟨hxDom, fun y hyDom hlt ↦ ?_⟩⟩
  · have hxDom : x ∈ zdtDomain n := hxEff.mem
    have hx0 : x ⟨0, hn0⟩ ∈ Set.Icc (0 : ℝ) 1 := hxDom ⟨0, hn0⟩
    have hg1 : zdtAuxG n x = 1 := by_contra fun hne ↦ by
      have hgt : 1 < zdtAuxG n x := lt_of_le_of_ne (one_le_zdtAuxG hxDom) (Ne.symm hne)
      have hstrict : (![zdtEmbed n (x ⟨0, hn0⟩) ⟨0, hn0⟩,
          zdtAuxG n (zdtEmbed n (x ⟨0, hn0⟩)) *
            H (zdtEmbed n (x ⟨0, hn0⟩) ⟨0, hn0⟩) (zdtAuxG n (zdtEmbed n (x ⟨0, hn0⟩)))] :
            Fin 2 → ℝ) 1 < zdtAuxG n x * H (x ⟨0, hn0⟩) (zdtAuxG n x) := by
        rw [hEmbF]; exact hH_lt _ hx0 _ hgt
      refine hxEff.not_lt (zdtEmbed_mem_zdtDomain hx0) (Pi.lt_def.mpr ⟨fun j ↦ ?_, 1, hstrict⟩)
      fin_cases j
      · simp [zdtEmbed]
      · exact hstrict.le
    refine ⟨hxDom, (zdtAuxG_eq_one_iff hn hxDom).mp hg1, hx0, fun s hs hlt ↦ ?_⟩
    have hlt' : (![zdtEmbed n s ⟨0, hn0⟩, zdtAuxG n (zdtEmbed n s) *
        H (zdtEmbed n s ⟨0, hn0⟩) (zdtAuxG n (zdtEmbed n s))] : Fin 2 → ℝ) <
        ![x ⟨0, hn0⟩, zdtAuxG n x * H (x ⟨0, hn0⟩) (zdtAuxG n x)] := by
      rwa [hEmbF, hg1, one_mul]
    exact hxEff.not_lt (zdtEmbed_mem_zdtDomain hs) hlt'
  · have hg1 : zdtAuxG n x = 1 := (zdtAuxG_eq_one_iff hn hxDom).mpr hzero
    have hy0 : y ⟨0, hn0⟩ ∈ Set.Icc (0 : ℝ) 1 := hyDom ⟨0, hn0⟩
    have hyLe : (![y ⟨0, hn0⟩, H (y ⟨0, hn0⟩) 1] : Fin 2 → ℝ) ≤
        ![y ⟨0, hn0⟩, zdtAuxG n y * H (y ⟨0, hn0⟩) (zdtAuxG n y)] := fun j ↦ by
      fin_cases j
      · exact le_rfl
      · exact hH_le _ hy0 _ (one_le_zdtAuxG hyDom)
    dsimp only at hlt
    rw [hg1, one_mul] at hlt
    exact hψEff.not_lt hy0 (lt_of_le_of_lt hyLe hlt)

private theorem zdt_sqrt_gap_eq {t g : ℝ} (ht : 0 ≤ t) (hg : 0 < g) :
    g * (1 - √(t / g)) - (1 - √t) = (√g - 1) * (√g + 1 - √t) := by
  have hsq : g * √(t / g) = √g * √t := by
    rw [Real.sqrt_div ht, ← mul_div_assoc, mul_comm g, mul_div_assoc]
    have hg_div : g / √g = √g := by
      nth_rw 1 [← Real.mul_self_sqrt hg.le]
      exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hg).ne'
    rw [hg_div, mul_comm]
  calc g * (1 - √(t / g)) - (1 - √t)
    _ = √g * √g - √g * √t - 1 + √t := by linear_combination -hsq - Real.mul_self_sqrt hg.le
    _ = (√g - 1) * (√g + 1 - √t) := by ring

private theorem zdt_sqrt_gap_nonneg {t g : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hg : 1 ≤ g) :
    1 - √t ≤ g * (1 - √(t / g)) := by
  have h1 : 1 ≤ √g := by simpa using Real.sqrt_le_sqrt hg
  have ht1 : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  nlinarith [zdt_sqrt_gap_eq ht.1 (zero_lt_one.trans_le hg)]

private theorem zdt_sqrt_gap_pos {t g : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hg : 1 < g) :
    1 - √t < g * (1 - √(t / g)) := by
  have h1 : 1 < √g := by simpa using Real.sqrt_lt_sqrt zero_le_one hg
  have ht1 : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  nlinarith [zdt_sqrt_gap_eq ht.1 (zero_lt_one.trans hg),
    mul_pos (sub_pos.mpr h1) (show 0 < √g + 1 - √t by linarith)]

/-- ZDT1 bi-objective test function $f(x) = (x_1,\, g(x) (1 - \sqrt{x_1 / g(x)}))$. -/
@[nolint defsWithUnderscore]
noncomputable def zdt1Obj (n : ℕ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  let x₀ := if h : 0 < n then x ⟨0, h⟩ else 0
  ![x₀, zdtAuxG n x * (1 - √(x₀ / zdtAuxG n x))]

theorem zdt1Obj_def : zdt1Obj = fun n x ↦
    let x₀ := if h : 0 < n then x ⟨0, h⟩ else 0
    ![x₀, zdtAuxG n x * (1 - √(x₀ / zdtAuxG n x))] := by rfl

@[simp, grind =]
theorem zdt1Obj_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    zdt1Obj n x = ![x ⟨0, hn⟩, zdtAuxG n x * (1 - √(x ⟨0, hn⟩ / zdtAuxG n x))] := by
  simp [zdt1Obj_def, hn]

/-- Exact Pareto optimal set of ZDT1 for `2 ≤ n`: $\{x \in [0, 1]^n : x_2 = \cdots = x_n = 0\}$. -/
theorem paretoSet_zdt1Obj {n : ℕ} (hn : 2 ≤ n) :
    Multiobjective.paretoSet (zdtDomain n) (zdt1Obj n) =
      {x ∈ zdtDomain n | ∀ i : Fin n, 0 < i.val → x i = 0} := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have heff : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      Multiobjective.IsEfficient (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ ![s, 1 - √s]) t :=
    fun {t} ht ↦ Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨ht, fun s hs hle ↦ by
      have h0 : s ≤ t := by simpa using hle 0
      have h1 : 1 - √s ≤ 1 - √t := by simpa using hle 1
      rw [le_antisymm h0 ((Real.sqrt_le_sqrt_iff hs.1).mp (by linarith))]⟩
  rw [funext (zdt1Obj_apply hn0), paretoSet_zdt_master hn (fun t g ↦ 1 - √(t / g))
    (fun t ht g hg ↦ by simpa using zdt_sqrt_gap_nonneg ht hg)
    (fun t ht g hg ↦ by simpa using zdt_sqrt_gap_pos ht hg)]
  ext x; simp only [div_one]
  exact and_congr_right fun hx ↦ and_iff_left (heff (hx ⟨0, hn0⟩))

/-- Exact Pareto front of ZDT1 for `2 ≤ n`: $\{(t, 1 - \sqrt{t}) : t \in [0, 1]\}$. -/
theorem paretoFront_zdt1Obj {n : ℕ} (hn : 2 ≤ n) :
    Multiobjective.paretoFront (zdtDomain n) (zdt1Obj n) =
      (fun t : ℝ ↦ ![t, 1 - √t]) '' Set.Icc 0 1 := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  rw [Multiobjective.paretoFront_def, paretoSet_zdt1Obj hn]
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxDom, hzero⟩, rfl⟩
    refine ⟨x ⟨0, hn0⟩, hxDom ⟨0, hn0⟩, ?_⟩
    rw [zdt1Obj_apply hn0, (zdtAuxG_eq_one_iff hn hxDom).mpr hzero]; simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨zdtEmbed n t, ⟨zdtEmbed_mem_zdtDomain ht, fun i hi ↦ by simp [zdtEmbed, hi.ne']⟩, ?_⟩
    rw [zdt1Obj_apply hn0, zdtAuxG_zdtEmbed]; simp [zdtEmbed]

/-- Convexity of the ZDT1 Pareto-front profile $t \mapsto 1 - \sqrt{t}$ on $[0, 1]$. -/
theorem convexOn_zdt1FrontProfile :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ 1 - √t) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 ≤ a * √x + b * √y :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg x)) (mul_nonneg hb (Real.sqrt_nonneg y))
  have hsq : (a * √x + b * √y) ^ 2 ≤ a * x + b * y := by
    have hb_eq : b = 1 - a := by linarith
    have hdiff : a * x + b * y - (a * √x + b * √y) ^ 2 = a * b * (√x - √y) ^ 2 := by
      subst hb_eq
      calc a * x + (1 - a) * y - (a * √x + (1 - a) * √y) ^ 2
        _ = a * (√x * √x) + (1 - a) * (√y * √y) - (a * √x + (1 - a) * √y) ^ 2 := by
          rw [Real.mul_self_sqrt hx.1, Real.mul_self_sqrt hy.1]
        _ = a * (1 - a) * (√x - √y) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√x - √y))]
  have hsqrt : a * √x + b * √y ≤ √(a * x + b * y) := by
    simpa [Real.sqrt_sq hcomb] using Real.sqrt_le_sqrt hsq
  dsimp only [smul_eq_mul]; linarith

/-- ZDT2 bi-objective test function $f(x) = (x_1,\, g(x) (1 - (x_1 / g(x))^2))$. -/
@[nolint defsWithUnderscore]
noncomputable def zdt2Obj (n : ℕ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  let x₀ := if h : 0 < n then x ⟨0, h⟩ else 0
  ![x₀, zdtAuxG n x * (1 - (x₀ / zdtAuxG n x) ^ 2)]

theorem zdt2Obj_def : zdt2Obj = fun n x ↦
    let x₀ := if h : 0 < n then x ⟨0, h⟩ else 0
    ![x₀, zdtAuxG n x * (1 - (x₀ / zdtAuxG n x) ^ 2)] := by rfl

@[simp, grind =]
theorem zdt2Obj_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    zdt2Obj n x = ![x ⟨0, hn⟩, zdtAuxG n x * (1 - (x ⟨0, hn⟩ / zdtAuxG n x) ^ 2)] := by
  simp [zdt2Obj_def, hn]

/-- Exact Pareto optimal set of ZDT2 for `2 ≤ n`: $\{x \in [0, 1]^n : x_2 = \cdots = x_n = 0\}$. -/
theorem paretoSet_zdt2Obj {n : ℕ} (hn : 2 ≤ n) :
    Multiobjective.paretoSet (zdtDomain n) (zdt2Obj n) =
      {x ∈ zdtDomain n | ∀ i : Fin n, 0 < i.val → x i = 0} := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hid : ∀ (t g : ℝ), g ≠ 0 → g * (1 - (t / g) ^ 2) - (1 - t ^ 2) =
      (g - 1) * (1 + t ^ 2 / g) := fun _ _ hg0 ↦ by field_simp [hg0]; ring
  rw [funext (zdt2Obj_apply hn0), paretoSet_zdt_master hn (fun t g ↦ 1 - (t / g) ^ 2)
    (fun t _ g hg ↦ by
      have hg0 : 0 < g := zero_lt_one.trans_le hg
      rw [div_one]; linarith [hid t g hg0.ne',
        mul_nonneg (sub_nonneg.mpr hg) (add_nonneg zero_le_one (div_nonneg (sq_nonneg t) hg0.le))])
    (fun t _ g hg ↦ by
      have hg0 : 0 < g := zero_lt_one.trans hg
      rw [div_one]; linarith [hid t g hg0.ne', mul_pos (sub_pos.mpr hg)
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg t) hg0.le))])]
  ext x; simp only [div_one]
  exact and_congr_right fun hx ↦ and_iff_left (Multiobjective.isEfficient_parabola_arc (hx _))

/-- Exact Pareto front of ZDT2 for `2 ≤ n`: $\{(t, 1 - t^2) : t \in [0, 1]\}$. -/
theorem paretoFront_zdt2Obj {n : ℕ} (hn : 2 ≤ n) :
    Multiobjective.paretoFront (zdtDomain n) (zdt2Obj n) =
      (fun t : ℝ ↦ ![t, 1 - t ^ 2]) '' Set.Icc 0 1 := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  rw [Multiobjective.paretoFront_def, paretoSet_zdt2Obj hn]
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxDom, hzero⟩, rfl⟩
    refine ⟨x ⟨0, hn0⟩, hxDom ⟨0, hn0⟩, ?_⟩
    rw [zdt2Obj_apply hn0, (zdtAuxG_eq_one_iff hn hxDom).mpr hzero]; simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨zdtEmbed n t, ⟨zdtEmbed_mem_zdtDomain ht, fun i hi ↦ by simp [zdtEmbed, hi.ne']⟩, ?_⟩
    rw [zdt2Obj_apply hn0, zdtAuxG_zdtEmbed]; simp [zdtEmbed]

/-- Non-convexity of the ZDT2 Pareto-front profile $t \mapsto 1 - t^2$ on $[0, 1]$. -/
theorem not_convexOn_zdt2FrontProfile :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ 1 - t ^ 2) := fun hconv ↦ by
  have hmid := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at hmid

/-- ZDT3 bi-objective test function
$f(x) = (x_1,\, g(x) (1 - \sqrt{x_1 / g(x)} - (x_1 / g(x)) \sin(10 \pi x_1)))$. -/
@[nolint defsWithUnderscore]
noncomputable def zdt3Obj (n : ℕ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  let x₀ := if h : 0 < n then x ⟨0, h⟩ else 0
  ![x₀, zdtAuxG n x *
    (1 - √(x₀ / zdtAuxG n x) - (x₀ / zdtAuxG n x) * Real.sin (10 * Real.pi * x₀))]

theorem zdt3Obj_def : zdt3Obj = fun n x ↦
    let x₀ := if h : 0 < n then x ⟨0, h⟩ else 0
    ![x₀, zdtAuxG n x *
      (1 - √(x₀ / zdtAuxG n x) - (x₀ / zdtAuxG n x) * Real.sin (10 * Real.pi * x₀))] := by rfl

@[simp, grind =]
theorem zdt3Obj_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    zdt3Obj n x = ![x ⟨0, hn⟩, zdtAuxG n x * (1 - √(x ⟨0, hn⟩ / zdtAuxG n x) -
      (x ⟨0, hn⟩ / zdtAuxG n x) * Real.sin (10 * Real.pi * x ⟨0, hn⟩))] := by
  simp [zdt3Obj_def, hn]

/-- Exact Pareto optimal set of ZDT3 for `2 ≤ n`: points $x \in [0, 1]^n$ with $g(x) = 1$ whose
first coordinate is Pareto-efficient on $[0, 1]$ for
$t \mapsto (t, 1 - \sqrt{t} - t \sin(10\pi t))$. -/
theorem paretoSet_zdt3Obj {n : ℕ} (hn : 2 ≤ n) :
    Multiobjective.paretoSet (zdtDomain n) (zdt3Obj n) =
      {x ∈ zdtDomain n | (∀ i : Fin n, 0 < i.val → x i = 0) ∧
        Multiobjective.IsEfficient (Set.Icc (0 : ℝ) 1)
          (fun t : ℝ ↦ ![t, 1 - √t - t * Real.sin (10 * Real.pi * t)])
          (x ⟨0, Nat.zero_lt_of_lt hn⟩)} := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hcancel : ∀ (t g : ℝ), g ≠ 0 →
      g * (1 - √(t / g) - (t / g) * Real.sin (10 * Real.pi * t)) =
        g * (1 - √(t / g)) - t * Real.sin (10 * Real.pi * t) := fun _ _ hg0 ↦ by
    field_simp [hg0]
  rw [funext (zdt3Obj_apply hn0), paretoSet_zdt_master hn
    (fun t g ↦ 1 - √(t / g) - (t / g) * Real.sin (10 * Real.pi * t))
    (fun t ht g hg ↦ by
      rw [div_one, hcancel t g (zero_lt_one.trans_le hg).ne']
      linarith [zdt_sqrt_gap_nonneg ht hg])
    (fun t ht g hg ↦ by
      rw [div_one, hcancel t g (zero_lt_one.trans hg).ne']
      linarith [zdt_sqrt_gap_pos ht hg])]
  simp only [div_one]

/-! ### Fonseca--Fleming (FF) benchmark test function -/

/-- Box domain $[-4, 4]^n$ of the Fonseca--Fleming benchmark function. -/
@[nolint defsWithUnderscore]
def ffDomain (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i : Fin n, x i ∈ Set.Icc (-4 : ℝ) 4}

theorem ffDomain_def (n : ℕ) : ffDomain n = {x | ∀ i : Fin n, x i ∈ Set.Icc (-4 : ℝ) 4} := by rfl

@[simp, grind =]
theorem mem_ffDomain_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ ffDomain n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-4 : ℝ) 4 := Iff.rfl

/-- Fonseca--Fleming bi-objective benchmark function
$f(x) = (1 - \exp(-\sum_i (x_i - 1/\sqrt{n})^2),\, 1 - \exp(-\sum_i (x_i + 1/\sqrt{n})^2))$. -/
@[nolint defsWithUnderscore]
noncomputable def fonsecaFlemingObj (n : ℕ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  ![1 - Real.exp (-∑ i : Fin n, (x i - 1 / √(n : ℝ)) ^ 2),
    1 - Real.exp (-∑ i : Fin n, (x i + 1 / √(n : ℝ)) ^ 2)]

theorem fonsecaFlemingObj_def : fonsecaFlemingObj = fun n x ↦
    ![1 - Real.exp (-∑ i : Fin n, (x i - 1 / √(n : ℝ)) ^ 2),
      1 - Real.exp (-∑ i : Fin n, (x i + 1 / √(n : ℝ)) ^ 2)] := by rfl

@[simp, grind =]
theorem fonsecaFlemingObj_apply (n : ℕ) (x : Fin n → ℝ) :
    fonsecaFlemingObj n x =
      ![1 - Real.exp (-∑ i : Fin n, (x i - 1 / √(n : ℝ)) ^ 2),
        1 - Real.exp (-∑ i : Fin n, (x i + 1 / √(n : ℝ)) ^ 2)] := by rfl

private noncomputable def ffQuadObj (n : ℕ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  ![∑ i : Fin n, (x i - 1 / √(n : ℝ)) ^ 2, ∑ i : Fin n, (x i + 1 / √(n : ℝ)) ^ 2]

private theorem strictMono_one_sub_exp_neg : StrictMono fun s : ℝ ↦ 1 - Real.exp (-s) :=
  fun _ _ h ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) 1

private theorem isEfficient_fonsecaFlemingObj_iff (n : ℕ) {x : Fin n → ℝ} :
    Multiobjective.IsEfficient (ffDomain n) (fonsecaFlemingObj n) x ↔
      Multiobjective.IsEfficient (ffDomain n) (ffQuadObj n) x := by
  let φ : ℝ ↪o ℝ := OrderEmbedding.ofStrictMono _ strictMono_one_sub_exp_neg
  have hcomp : fonsecaFlemingObj n = fun y j ↦ φ (ffQuadObj n y j) := by
    ext y j; fin_cases j <;> simp [fonsecaFlemingObj_apply, ffQuadObj, φ]
  rw [hcomp, Multiobjective.isEfficient_comp_orderEmbedding_iff]

private theorem sum_sq_sub_eq_var_add {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (a : ℝ) :
    ∑ i : Fin n, (x i - a) ^ 2 = (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2) +
      (n : ℝ) * ((∑ j : Fin n, x j) / (n : ℝ) - a) ^ 2 := by
  let μ : ℝ := (∑ j : Fin n, x j) / (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
  have hsum_sub : ∑ i : Fin n, (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ]; field_simp [hn0]; ring
  calc ∑ i : Fin n, (x i - a) ^ 2
    _ = ∑ i : Fin n, ((x i - μ) ^ 2 + 2 * (μ - a) * (x i - μ) + (μ - a) ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i : Fin n, (x i - μ) ^ 2) + 2 * (μ - a) * (∑ i : Fin n, (x i - μ)) +
          (n : ℝ) * (μ - a) ^ 2 := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ i : Fin n, (x i - μ) ^ 2) + (n : ℝ) * (μ - a) ^ 2 := by rw [hsum_sub]; ring

private theorem sum_sq_add_eq_var_add {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (a : ℝ) :
    ∑ i : Fin n, (x i + a) ^ 2 = (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2) +
      (n : ℝ) * ((∑ j : Fin n, x j) / (n : ℝ) + a) ^ 2 := by
  simpa only [sub_neg_eq_add] using sum_sq_sub_eq_var_add hn x (-a)

/-- Exact Pareto optimal set of the Fonseca--Fleming benchmark for `1 ≤ n`:
$\{x \in [-4, 4]^n : \exists u \in [-1/\sqrt{n}, 1/\sqrt{n}],\, \forall i, x_i = u\}$. -/
theorem paretoSet_fonsecaFlemingObj {n : ℕ} (hn : 1 ≤ n) :
    Multiobjective.paretoSet (ffDomain n) (fonsecaFlemingObj n) =
      {x ∈ ffDomain n | ∃ u ∈ Set.Icc (-(1 / √(n : ℝ))) (1 / √(n : ℝ)),
        ∀ i : Fin n, x i = u} := by
  let c : ℝ := 1 / √(n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_ge : 1 ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hc_pos : 0 < c := div_pos one_pos (zero_lt_one.trans_le hsqrt_ge)
  have hc_le_one : c ≤ 1 := div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg _)
  have hconst_mem : ∀ u ∈ Set.Icc (-c) c, (fun _ : Fin n ↦ u) ∈ ffDomain n :=
    fun u hu _ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hQ0_c : ∀ u : ℝ, ffQuadObj n (fun _ ↦ u) 0 = (n : ℝ) * (u - c) ^ 2 :=
    fun u ↦ by simp [ffQuadObj, c, nsmul_eq_mul]
  have hQ1_c : ∀ u : ℝ, ffQuadObj n (fun _ ↦ u) 1 = (n : ℝ) * (u + c) ^ 2 :=
    fun u ↦ by simp [ffQuadObj, c, nsmul_eq_mul]
  ext x
  simp only [Multiobjective.mem_paretoSet_iff, isEfficient_fonsecaFlemingObj_iff, Set.mem_sep_iff]
  let μ : ℝ := (∑ j : Fin n, x j) / (n : ℝ)
  let V : ℝ := ∑ i : Fin n, (x i - μ) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨fun hxEff ↦ ⟨hxEff.mem, ?_⟩, fun ⟨hxDom, u, hu, hxu⟩ ↦ ?_⟩
  · have hQ0_x : ffQuadObj n x 0 = V + (n : ℝ) * (μ - c) ^ 2 := sum_sq_sub_eq_var_add hn x c
    have hQ1_x : ffQuadObj n x 1 = V + (n : ℝ) * (μ + c) ^ 2 := sum_sq_add_eq_var_add hn x c
    have hnot_dom : ∀ v ∈ Set.Icc (-c) c, ¬ ((n : ℝ) * (v - c) ^ 2 < V + (n : ℝ) * (μ - c) ^ 2 ∧
        (n : ℝ) * (v + c) ^ 2 < V + (n : ℝ) * (μ + c) ^ 2) := fun v hv ⟨h0, h1⟩ ↦ by
      rw [← hQ0_c v, ← hQ0_x] at h0; rw [← hQ1_c v, ← hQ1_x] at h1
      exact hxEff.isWeaklyEfficient.not_stronglyDominates (hconst_mem v hv)
        (Multiobjective.stronglyDominates_fin_two.mpr ⟨h0, h1⟩)
    have hμ_mem : μ ∈ Set.Icc (-c) c := ⟨by_contra fun hlt ↦ by
        push Not at hlt
        exact hnot_dom (-c) ⟨le_rfl, by linarith⟩
          ⟨by linarith [mul_lt_mul_of_pos_left (show (-c - c) ^ 2 < (μ - c) ^ 2 by nlinarith)
                hn_pos],
           by linarith [mul_lt_mul_of_pos_left (show (-c + c) ^ 2 < (μ + c) ^ 2 by nlinarith)
                hn_pos]⟩,
      by_contra fun hgt ↦ by
        push Not at hgt
        exact hnot_dom c ⟨by linarith, le_rfl⟩
          ⟨by linarith [mul_lt_mul_of_pos_left (show (c - c) ^ 2 < (μ - c) ^ 2 by nlinarith)
                hn_pos],
           by linarith [mul_lt_mul_of_pos_left (show (c + c) ^ 2 < (μ + c) ^ 2 by nlinarith)
                hn_pos]⟩⟩
    have hV_zero : V = 0 := by_contra fun hV_ne ↦ by
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV_ne)
      exact hnot_dom μ hμ_mem ⟨by linarith, by linarith⟩
    refine ⟨μ, hμ_mem, fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j - μ))).mp hV_zero
      i (Finset.mem_univ i)
  · refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxDom, fun y _ hle ↦ ?_⟩
    let μy : ℝ := (∑ j : Fin n, y j) / (n : ℝ)
    let Vy : ℝ := ∑ i : Fin n, (y i - μy) ^ 2
    have hVy_nn : 0 ≤ Vy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hx_eq : x = fun _ ↦ u := funext hxu
    have hy0 : ffQuadObj n y 0 = Vy + (n : ℝ) * (μy - c) ^ 2 := sum_sq_sub_eq_var_add hn y c
    have hy1 : ffQuadObj n y 1 = Vy + (n : ℝ) * (μy + c) ^ 2 := sum_sq_add_eq_var_add hn y c
    have h0 : Vy + (n : ℝ) * (μy - c) ^ 2 ≤ (n : ℝ) * (u - c) ^ 2 := by
      have hle0 := hle 0; rwa [hx_eq, hy0, hQ0_c] at hle0
    have h1 : Vy + (n : ℝ) * (μy + c) ^ 2 ≤ (n : ℝ) * (u + c) ^ 2 := by
      have hle1 := hle 1; rwa [hx_eq, hy1, hQ1_c] at hle1
    have hsq0 : (c - μy) ^ 2 ≤ (c - u) ^ 2 := by
      have h := le_of_mul_le_mul_left
        (show (n : ℝ) * (μy - c) ^ 2 ≤ (n : ℝ) * (u - c) ^ 2 by linarith) hn_pos
      nlinarith
    have hsq1 : (μy + c) ^ 2 ≤ (u + c) ^ 2 := le_of_mul_le_mul_left (by linarith) hn_pos
    have hμ_eq : μy = u := le_antisymm
      (by linarith [(abs_le_of_sq_le_sq' hsq1 (by linarith [hu.1])).2])
      (by linarith [(abs_le_of_sq_le_sq' hsq0 (sub_nonneg.mpr hu.2)).2])
    have hVy_zero : Vy = 0 := by rw [hμ_eq] at h0; linarith
    ext j; fin_cases j
    · change ffQuadObj n y 0 = ffQuadObj n x 0
      rw [hx_eq, hy0, hQ0_c, hVy_zero, hμ_eq, zero_add]
    · change ffQuadObj n y 1 = ffQuadObj n x 1
      rw [hx_eq, hy1, hQ1_c, hVy_zero, hμ_eq, zero_add]

/-- In dimension $n = 2$, $(1, 1) \in [-4, 4]^2$ with $1 \in [-1, 1]$ is strongly dominated by
$(1/\sqrt{2}, 1/\sqrt{2})$ and does not belong to the Fonseca--Fleming Pareto optimal set. -/
theorem not_mem_paretoSet_fonsecaFleming_two_ones :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ ffDomain 2 ∧ (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      Multiobjective.StronglyDominates (fonsecaFlemingObj 2 (fun _ ↦ 1 / √(2 : ℝ)))
        (fonsecaFlemingObj 2 (fun _ ↦ (1 : ℝ))) ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ Multiobjective.paretoSet (ffDomain 2) (fonsecaFlemingObj 2) := by
  have hsqrt2_gt : 1 < √(2 : ℝ) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  have hc_pos : 0 < 1 / √(2 : ℝ) := div_pos one_pos (zero_lt_one.trans hsqrt2_gt)
  have hc_lt_one : 1 / √(2 : ℝ) < 1 :=
    (div_lt_one (zero_lt_one.trans hsqrt2_gt)).mpr hsqrt2_gt
  have hdom : Multiobjective.StronglyDominates
      (fonsecaFlemingObj 2 (fun _ ↦ 1 / √(2 : ℝ))) (fonsecaFlemingObj 2 (fun _ ↦ (1 : ℝ))) := by
    refine Multiobjective.stronglyDominates_fin_two.mpr ⟨?_, ?_⟩
    · simp only [fonsecaFlemingObj_apply, Matrix.cons_val_zero]
      refine strictMono_one_sub_exp_neg ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hc_lt_one)]
    · simp only [fonsecaFlemingObj_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine strictMono_one_sub_exp_neg ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
  have hxStar_mem : (fun _ : Fin 2 ↦ 1 / √(2 : ℝ)) ∈ ffDomain 2 :=
    fun _ ↦ ⟨by linarith, by linarith⟩
  refine ⟨fun _ ↦ by norm_num, by norm_num, hdom, fun hEff ↦ ?_⟩
  exact (Multiobjective.mem_paretoSet_iff.mp hEff).isWeaklyEfficient.not_stronglyDominates
    hxStar_mem hdom

end Papers.arxiv_2506_04554
