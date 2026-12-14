/-
Copyright (c) 2026 Marcio Diaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Zandieh, Majid Daliri, Majid Hadian,
   Vahab Mirrokni, "TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate",
   arXiv:2504.19874 (v1), https://arxiv.org/abs/2504.19874. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.InformationTheory.RateDistortion.BitMeasures
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import Papers.arxiv_2504_19874.LowerBounds
public import Papers.arxiv_2504_19874.QJL
public import Papers.arxiv_2504_19874.ScalarQuantizer
public import Papers.arxiv_2504_19874.SphereCoord
public import Papers.arxiv_2504_19874.TurboQuant
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.InformationTheory.RateDistortion.BasicExtra

/-!
# Counterexamples to Literal Lemma 3 & Theorem 3 and Non-Vacuity Witnesses

Documents two finite-dimensional discrepancies in Section 2.2 (Lemma 3 `lem_slb_random_sphere`)
and Section 3.3 (Theorem 3 `thrm_lower_bound`) of `arXiv:2504.19874v1`, and provides concrete
unconditional non-vacuity witnesses for all headline theorems of the formalization.

## Counterexamples to literal finite-dimensional statements

The literal statements of Lemma 3 ($D(B) \ge 2^{-2B/d}$) and Theorem 3
($D_{\mathrm{mse}} \ge 4^{-b}$ and $D_{\mathrm{prod}} \ge d^{-1} 4^{-b}$) treat $S^{d-1}$ as
$d$-dimensional rather than $(d - 1)$-dimensional. We formally disprove them under standard Lean
axioms:

- **Dimension `d = 1`**:
  - `counterexample_lemma_slb_random_sphere_dim_one`: for every $B \ge 1$, the identity coupling
    on $S^0 = \{-1, +1\}$ has $I_2(X; Y) \le 1 \le B$ and zero MSE ($0 < 2^{-2B}$).
  - `counterexample_theorem_lower_bound_dim_one`: for every $b \ge 1$, a deterministic $b$-bit
    quantizer on $S^0$ attains $D_{\mathrm{mse}} = 0 < 4^{-b}$ and
    $D_{\mathrm{prod}} = 0 < 4^{-b}$ for every $x, y \in S^0$.
- **Dimension `d = 2`**:
  - `counterexample_lemma_slb_random_sphere_dim_two`: for every $b \ge 1$ ($B = 2b$), the regular
    $4^b$-gon quantizer on $S^1$ has $I_2(X; Y) \le 2b = B$ and expected MSE at most
    $\pi^2 / (3 \cdot 16^b) < 4^{-b} = 2^{-2B/2}$ (e.g., at $B = 2$: $\pi^2/48 < 1/4$).
  - `counterexample_theorem_lower_bound_mse_dim_two`: for every $b \ge 1$, a Haar-rotated
    $4^b$-gon quantizer on $S^1$ achieves $D_{\mathrm{mse}}(Q, x) < 4^{-b}$ for *every*
    $x \in S^1$.
  - `counterexample_theorem_lower_bound_dim_two`: for every $b \ge 2$ (e.g., $b = 2$), the same
    Haar-rotated $4^b$-gon quantizer simultaneously achieves $D_{\mathrm{mse}}(Q, x) < 4^{-b}$
    and $D_{\mathrm{prod}}(Q, x, y) < \frac{1}{2} 4^{-b}$ for *every* $x, y \in S^1$.

See `LowerBounds.lean` for the repaired $(d - 1)$-dimensional lower bounds that hold for all
$d \ge 2$ and recover the paper's exact constants in the $d \to \infty$ limit.

## Non-vacuity witnesses

- `witness_sphereCoord_and_scalarQuant_dim_three`: exact $d = 3$ values of Lemma 1 and Equation (4).
- `witness_qjl_and_turboQuant_dim_three`: concrete $d = 3, b = 2$ joint witness for Lemma 4,
  Theorem 1, the Section 3.2 1-bit inner-product bias ($3/4 < 1$), and Theorem 2.
- `witness_slb_and_repaired_lower_bound`: concrete $d = 2$ unit-ball SLB witness and a repaired
  Theorem 3 witness using a Haar-rotated square ($d = 2, b = 1$).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_19874

local instance instFactTwoPiPosCounterexamples : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Formal Disproofs of Literal Lemma 3 & Theorem 3 in Dimension `d = 1` -/

/-- **Formal counterexample to literal Lemma 3 (`lem_slb_random_sphere`) in dimension `d = 1`**:
For every bit budget `B ≥ 1`, there exists a joint probability law `P` on `S⁰ × ℝ¹` whose first
marginal is `uniformSphereMeasure`, with base-2 mutual information `I_2(X; Y) ≤ B` and expected
MSE strictly below `2 ^ (-2B / 1)` (in fact equal to `0`). -/
theorem counterexample_lemma_slb_random_sphere_dim_one {B : ℝ} (hB : 1 ≤ B) :
    ∃ P : Measure (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧
      P.fst = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) ∧
      InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal B ∧
      Integrable (fun p ↦ ‖p.1.1 - p.2‖ ^ 2) P ∧
      ∫ p, ‖p.1.1 - p.2‖ ^ 2 ∂P < (2 : ℝ) ^ (-(2 * B / (1 : ℝ))) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
  let enc : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → Bool := fun x ↦ decide (0 ≤ x.1 0)
  let dec : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ if b then EuclideanSpace.single 0 (1 : ℝ) else -EuclideanSpace.single 0 (1 : ℝ)
  have henc_meas : Measurable enc := by
    intro s _
    have hsing : ∀ b : Bool, MeasurableSet (enc ⁻¹' {b}) := by
      intro b
      cases b
      · have heq : enc ⁻¹' {false} = {x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | x.1 0 < 0} := by
          ext x; simp [enc, not_le]
        rw [heq]
        exact measurableSet_lt
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
            continuous_subtype_val).measurable) measurable_const
      · have heq : enc ⁻¹' {true} = {x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | 0 ≤ x.1 0} := by
          ext x; simp [enc]
        rw [heq]
        exact measurableSet_le measurable_const
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
            continuous_subtype_val).measurable)
    have hdecomp : enc ⁻¹' s = ⋃ b ∈ s, enc ⁻¹' {b} := by ext x; simp
    rw [hdecomp]
    exact MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ hsing b
  have hdec_enc : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, dec (enc x) = x.1 := by
    intro x
    have hnorm := mem_sphere_zero_iff_norm.mp x.2
    have hsq : (x.1 0) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [one_pow, EuclideanSpace.norm_sq_eq] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    ext i
    fin_cases i
    rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · simp [enc, dec, h1]
    · simp [enc, dec, hneg1]; norm_num
  let P₀ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × Bool) :=
    σ.map fun x ↦ (x, enc x)
  let P : Measure (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)) :=
    P₀.map (Prod.map id dec)
  have hpair_meas : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (x, enc x)) :=
    measurable_id.prodMk henc_meas
  have hdiag_meas : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (x, x.1)) :=
    measurable_id.prodMk continuous_subtype_val.measurable
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by
      rw [Measure.map_apply (measurable_id.prodMap (measurable_of_countable dec))
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_eq : P = σ.map (fun x ↦ (x, x.1)) := by
    dsimp only [P, P₀]
    rw [Measure.map_map (measurable_id.prodMap (measurable_of_countable dec)) hpair_meas]
    congr 1; funext x; exact Prod.ext rfl (hdec_enc x)
  have hfst : P.fst = σ := by
    rw [Measure.fst, hP_eq, Measure.map_map measurable_fst hdiag_meas]
    exact Measure.map_id
  have hI : InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal B := by
    have hdpi : bitMutualInfo P ≤ bitMutualInfo P₀ :=
      bitMutualInfo_map_prodMap_le P₀ measurable_id (measurable_of_countable dec)
    have hcard : mutualInfo P₀ ≤ ENNReal.ofReal (Real.log (Fintype.card Bool : ℝ)) :=
      InformationTheory.RateDistortion.mutualInfo_le_log_card P₀
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hP₀_le : bitMutualInfo P₀ ≤ 1 := by
      rw [bitMutualInfo_def]
      calc
        mutualInfo P₀ / ENNReal.ofReal (Real.log 2)
          ≤ ENNReal.ofReal (Real.log (Fintype.card Bool : ℝ)) / ENNReal.ofReal (Real.log 2) :=
            ENNReal.div_le_div_right hcard _
        _ = ENNReal.ofReal (Real.log 2) / ENNReal.ofReal (Real.log 2) := by
            simp [Fintype.card_bool]
        _ = 1 := ENNReal.div_self (ENNReal.ofReal_pos.mpr hlog2_pos).ne' ENNReal.ofReal_ne_top
    calc
      bitMutualInfo P ≤ bitMutualInfo P₀ := hdpi
      _ ≤ 1 := hP₀_le
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hB
  have hzero_ae : ∀ᵐ p ∂P, ‖p.1.1 - p.2‖ ^ 2 = 0 := by
    have hset_meas : MeasurableSet
        {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1) |
          ‖p.1.1 - p.2‖ ^ 2 = 0} :=
      measurableSet_eq_fun
        (((continuous_subtype_val.comp continuous_fst).sub continuous_snd).norm.pow 2).measurable
        measurable_const
    rw [hP_eq, ae_map_iff hdiag_meas.aemeasurable hset_meas]
    exact Eventually.of_forall fun x ↦ by simp
  have hint : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ×
      EuclideanSpace ℝ (Fin 1) ↦ ‖p.1.1 - p.2‖ ^ 2) P :=
    (integrable_const (0 : ℝ)).congr (hzero_ae.mono fun _ h ↦ h.symm)
  have hval : ∫ p, ‖p.1.1 - p.2‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hzero_ae, integral_zero]
  refine ⟨P, hP_prob, hfst, hI, hint, ?_⟩
  rw [hval]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- **Formal counterexample to literal Theorem 3 (`thrm_lower_bound`) in dimension `d = 1`**:
For every `b ≥ 1`, there exists a deterministic `b`-bit quantizer `(Q, Q⁻¹)` on `S⁰` achieving
zero MSE and zero inner-product distortion on EVERY `x, y ∈ S⁰`, strictly violating both
`D_mse ≥ 1 / 4^b` and `D_prod ≥ (1 / d) * (1 / 4^b)`. -/
theorem counterexample_theorem_lower_bound_dim_one {b : ℕ} (hb : 1 ≤ b) :
    ∃ (Q : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → (Fin (b * 1) → Bool))
      (QInv : (Fin (b * 1) → Bool) → EuclideanSpace ℝ (Fin 1)),
      ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖x.1 - QInv (Q x)‖ ^ 2 < (1 : ℝ) / (4 : ℝ) ^ b ∧
        (⟪y.1, x.1⟫ - ⟪y.1, QInv (Q x)⟫) ^ 2 < (1 / (1 : ℝ)) * ((1 : ℝ) / (4 : ℝ) ^ b) := by
  let Q : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → (Fin (b * 1) → Bool) :=
    fun x _ ↦ decide (0 ≤ x.1 0)
  let QInv : (Fin (b * 1) → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun code ↦ if code ⟨0, by omega⟩ then EuclideanSpace.single 0 (1 : ℝ)
      else -EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨Q, QInv, fun x y ↦ ?_⟩
  have hrec : QInv (Q x) = x.1 := by
    have hnorm := mem_sphere_zero_iff_norm.mp x.2
    have hsq : (x.1 0) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [one_pow, EuclideanSpace.norm_sq_eq] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    ext i; fin_cases i
    rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · simp [Q, QInv, h1]
    · simp [Q, QInv, hneg1]; norm_num
  rw [hrec, sub_self, norm_zero, zero_pow (by norm_num), sub_self, zero_pow (by norm_num)]
  exact ⟨by positivity, by positivity⟩

/-! ### Section 2: Formal Disproofs of Literal Lemma 3 & Theorem 3 in Dimension `d = 2` -/

/-- Vertex `k` of the regular `M`-gon inscribed in `S¹ ⊆ ℝ²` at midpoint angles
`2π (k + 1/2) / M`. -/
def circleRegularVertex (M : ℕ) (k : Fin M) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  TauCeti.circleSphereHomeomorph
    (((2 * Real.pi * ((k.val : ℝ) + 1 / 2) / (M : ℝ) : ℝ) : AddCircle (2 * Real.pi)))

/-- Minimum squared Euclidean distance from `x ∈ S¹` to the regular `M`-gon vertices. -/
private def circleRegularDist (M : ℕ) [NeZero M] (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin M ↦ ‖x.1 - (circleRegularVertex M k).1‖ ^ 2

private lemma continuous_circleRegularDist (M : ℕ) [NeZero M] :
    Continuous (circleRegularDist M) := by
  unfold circleRegularDist
  have h : ∀ (s : Finset (Fin M)) (hs : s.Nonempty),
      Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        s.inf' hs fun k ↦ ‖x.1 - (circleRegularVertex M k).1‖ ^ 2) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.inf'_singleton]
      exact ((continuous_subtype_val.sub continuous_const).norm).pow 2
    | cons a s ha hs ih =>
      simp only [Finset.inf'_cons hs]
      exact Continuous.min (((continuous_subtype_val.sub continuous_const).norm).pow 2) ih
  exact h Finset.univ Finset.univ_nonempty

/-- Deterministic smallest-index nearest vertex on the regular `M`-gon in `S¹`. -/
private def circleRegularIdx (M : ℕ) [NeZero M] (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Fin M :=
  (Finset.univ.filter fun k : Fin M ↦
    ‖x.1 - (circleRegularVertex M k).1‖ ^ 2 = circleRegularDist M x).min' (by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k : Fin M ↦ ‖x.1 - (circleRegularVertex M k).1‖ ^ 2)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩)

private lemma sq_norm_sub_circleRegularVertex_eq (M : ℕ) [NeZero M]
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖x.1 - (circleRegularVertex M (circleRegularIdx M x)).1‖ ^ 2 = circleRegularDist M x := by
  unfold circleRegularIdx
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦
      ‖x.1 - (circleRegularVertex M k).1‖ ^ 2 = circleRegularDist M x) _)).2

private lemma measurable_circleRegularIdx (M : ℕ) [NeZero M] :
    Measurable (circleRegularIdx M) := by
  intro s _
  have hsing : ∀ i : Fin M, MeasurableSet (circleRegularIdx M ⁻¹' {i}) := by
    intro i
    have hpre : circleRegularIdx M ⁻¹' {i} =
        {x | ‖x.1 - (circleRegularVertex M i).1‖ ^ 2 = circleRegularDist M x} ∩
          ⋂ (j : Fin M) (_ : j < i),
            {x | circleRegularDist M x < ‖x.1 - (circleRegularVertex M j).1‖ ^ 2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h
        refine ⟨h ▸ sq_norm_sub_circleRegularVertex_eq M x, fun j hj ↦ ?_⟩
        refine lt_of_le_of_ne (Finset.inf'_le _ (Finset.mem_univ j)) fun heq ↦ ?_
        have hmem : j ∈ Finset.univ.filter fun k : Fin M ↦
            ‖x.1 - (circleRegularVertex M k).1‖ ^ 2 = circleRegularDist M x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩
        have hle : circleRegularIdx M x ≤ j := Finset.min'_le _ j hmem
        rw [h] at hle
        exact hj.not_ge hle
      · rintro ⟨hi, hlt⟩
        have hmem : i ∈ Finset.univ.filter fun k : Fin M ↦
            ‖x.1 - (circleRegularVertex M k).1‖ ^ 2 = circleRegularDist M x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        apply le_antisymm (Finset.min'_le _ i hmem)
        by_contra hnot
        push Not at hnot
        exact (hlt _ hnot).ne (sq_norm_sub_circleRegularVertex_eq M x).symm
    rw [hpre]
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun
        (((continuous_subtype_val.sub continuous_const).norm).pow 2).measurable
        (continuous_circleRegularDist M).measurable
    · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_circleRegularDist M).measurable
          (((continuous_subtype_val.sub continuous_const).norm).pow 2).measurable
  have hdecomp : circleRegularIdx M ⁻¹' s = ⋃ i ∈ s, circleRegularIdx M ⁻¹' {i} := by
    ext x; simp
  rw [hdecomp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦ hsing i

/-- Chordal-to-arc-length bound on `S¹`:
`‖(cos θ, sin θ) - (cos φ, sin φ)‖² ≤ (θ - φ)²` for all `θ, φ ∈ ℝ`. -/
private lemma norm_sq_circleSphereHomeomorph_sub_le (θ φ : ℝ) :
    ‖(TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))).1 -
        (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * Real.pi))).1‖ ^ 2 ≤
      (θ - φ) ^ 2 := by
  rw [TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have htrig : (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 =
      4 * Real.sin ((θ - φ) / 2) ^ 2 := by
    have hcos_sub : Real.cos (θ - φ) = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ :=
      Real.cos_sub θ φ
    have hhalf : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((θ - φ) / 2)
      rw [show 2 * ((θ - φ) / 2) = θ - φ by ring] at h
      linarith [Real.sin_sq_add_cos_sq ((θ - φ) / 2)]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]
  rw [htrig]
  have hsin_le : |Real.sin ((θ - φ) / 2)| ≤ |(θ - φ) / 2| := Real.abs_sin_le_abs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  rw [sq_abs, sq_abs] at hsq
  nlinarith

/-- Uniform spherical MSE of the regular `M`-gon quantizer on `S¹`:
`E_{X ∼ Unif(S¹)}[min_k ‖X - v_k‖²] ≤ π² / (3 * M²)` for every `M ≥ 1`. -/
private lemma integral_circleRegularDist_le {M : ℕ} [NeZero M] :
    ∫ x, circleRegularDist M x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) ≤
      Real.pi ^ 2 / (3 * (M : ℝ) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [MvPolynomial.integral_uniformSphereMeasure_fin_two_eq]
  have hcont : Continuous (fun θ : ℝ ↦
      circleRegularDist M (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))) :=
    (continuous_circleRegularDist M).comp
      (TauCeti.circleSphereHomeomorph.continuous.comp (QuotientAddGroup.continuous_mk))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun θ : ℝ ↦
      circleRegularDist M (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))))
    (μ := volume)
    (a := fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / (M : ℝ)) (n := M)
    (fun k _ ↦ hcont.intervalIntegrable _ _)
  have h0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
  have hM' : 2 * Real.pi * (M : ℝ) / (M : ℝ) = 2 * Real.pi := by
    rw [mul_div_cancel_right₀ _ hM_pos.ne']
  rw [h0, hM'] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  have hcell : ∀ k : Fin M,
      ∫ θ in (2 * Real.pi * (k.val : ℝ) / (M : ℝ))..
          (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)),
        circleRegularDist M (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) ≤
        2 * Real.pi ^ 3 / (3 * (M : ℝ) ^ 3) := by
    intro k
    let a : ℝ := 2 * Real.pi * (k.val : ℝ) / (M : ℝ)
    let b' : ℝ := 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)
    let m : ℝ := 2 * Real.pi * ((k.val : ℝ) + 1 / 2) / (M : ℝ)
    have hab : a ≤ b' := by
      dsimp only [a, b']
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k.val) (by positivity))
        hM_pos.le
    have hpw : ∀ θ ∈ Icc a b',
        circleRegularDist M (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) ≤
          (θ - m) ^ 2 := fun θ _ ↦
      (Finset.inf'_le _ (Finset.mem_univ k)).trans (norm_sq_circleSphereHomeomorph_sub_le θ m)
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (g := fun θ ↦ (θ - m) ^ 2) hab (hcont.intervalIntegrable a b')
      ((by fun_prop : Continuous fun θ : ℝ ↦ (θ - m) ^ 2).intervalIntegrable a b') hpw
    refine hmono.trans_eq ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ ↦ (θ - m) ^ 3 / 3) (f' := fun θ ↦ (θ - m) ^ 2) (a := a) (b := b')
      (fun θ _ ↦ by
        have h1 : HasDerivAt (fun t ↦ t - m) 1 θ := (hasDerivAt_id' θ).sub_const m
        convert (h1.pow 3).div_const 3 using 1; ring)
      ((by fun_prop : Continuous fun θ : ℝ ↦ (θ - m) ^ 2).intervalIntegrable a b')
    rw [hftc]
    have hbm : b' - m = Real.pi / (M : ℝ) := by dsimp only [b', m]; push_cast; ring
    have ham : a - m = -(Real.pi / (M : ℝ)) := by dsimp only [a, m]; ring
    rw [hbm, ham]
    ring
  calc
    (2 * Real.pi)⁻¹ * ∑ k : Fin M,
        ∫ θ in (2 * Real.pi * (k.val : ℝ) / (M : ℝ))..
            (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)),
          circleRegularDist M (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))
      ≤ (2 * Real.pi)⁻¹ * ∑ _k : Fin M, 2 * Real.pi ^ 3 / (3 * (M : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcell k) (by positivity)
    _ = (2 * Real.pi)⁻¹ * ((M : ℝ) * (2 * Real.pi ^ 3 / (3 * (M : ℝ) ^ 3))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.pi ^ 2 / (3 * (M : ℝ) ^ 2) := by
        field_simp [Real.pi_pos.ne', hM_pos.ne']

/-- **Formal counterexample to literal Lemma 3 (`lem_slb_random_sphere`) in dimension `d = 2`**:
For every integer `b ≥ 1` (in particular `b = 1`, `B = 2`), the deterministic regular `4^b`-gon
quantizer on `S¹` has `I_2(X; Y) ≤ 2b` and expected MSE strictly below `2 ^ (-2(2b) / 2) = 1 / 4^b`
(specifically `≤ π² / (3 * 16^b) < 1 / 4^b`). -/
theorem counterexample_lemma_slb_random_sphere_dim_two {b : ℕ} (hb : 1 ≤ b) :
    let B : ℝ := 2 * (b : ℝ)
    ∃ P : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      P.fst = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) ∧
      InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal B ∧
      Integrable (fun p ↦ ‖p.1.1 - p.2‖ ^ 2) P ∧
      ∫ p, ‖p.1.1 - p.2‖ ^ 2 ∂P < (2 : ℝ) ^ (-(2 * B / (2 : ℝ))) := by
  dsimp only
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let M : ℕ := 4 ^ b
  have : NeZero M := ⟨by positivity⟩
  let enc : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Fin M := circleRegularIdx M
  let dec : Fin M → EuclideanSpace ℝ (Fin 2) := fun k ↦ (circleRegularVertex M k).1
  let P₀ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Fin M) :=
    σ.map fun x ↦ (x, enc x)
  let P : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    P₀.map (Prod.map id dec)
  have hpair_meas : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (x, enc x)) :=
    measurable_id.prodMk (measurable_circleRegularIdx M)
  have hpair2_meas : Measurable
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (x, dec (enc x))) :=
    measurable_id.prodMk ((measurable_of_countable dec).comp (measurable_circleRegularIdx M))
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by
      rw [Measure.map_apply (measurable_id.prodMap (measurable_of_countable dec))
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_eq : P = σ.map fun x ↦ (x, dec (enc x)) := by
    dsimp only [P, P₀]
    rw [Measure.map_map (measurable_id.prodMap (measurable_of_countable dec)) hpair_meas]
    rfl
  have hfst : P.fst = σ := by
    rw [Measure.fst, hP_eq, Measure.map_map measurable_fst hpair2_meas]
    exact Measure.map_id
  have hI : InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal (2 * (b : ℝ)) := by
    have hdpi : bitMutualInfo P ≤ bitMutualInfo P₀ :=
      bitMutualInfo_map_prodMap_le P₀ measurable_id (measurable_of_countable dec)
    have hcard : mutualInfo P₀ ≤ ENNReal.ofReal (Real.log (Fintype.card (Fin M) : ℝ)) :=
      InformationTheory.RateDistortion.mutualInfo_le_log_card P₀
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM : Real.log (Fintype.card (Fin M) : ℝ) = (2 * (b : ℝ)) * Real.log 2 := by
      simp only [Fintype.card_fin, M, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [hlogM] at hcard
    have hP₀_le : bitMutualInfo P₀ ≤ ENNReal.ofReal (2 * (b : ℝ)) := by
      rw [bitMutualInfo_def]
      calc
        mutualInfo P₀ / ENNReal.ofReal (Real.log 2)
          ≤ ENNReal.ofReal ((2 * (b : ℝ)) * Real.log 2) / ENNReal.ofReal (Real.log 2) :=
            ENNReal.div_le_div_right hcard _
        _ = ENNReal.ofReal (2 * (b : ℝ)) * ENNReal.ofReal (Real.log 2) /
              ENNReal.ofReal (Real.log 2) := by
            rw [ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (2 * (b : ℝ)) :=
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hlog2_pos).ne'
              ENNReal.ofReal_ne_top
    exact hdpi.trans hP₀_le
  have hD_int : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      EuclideanSpace ℝ (Fin 2) ↦ ‖p.1.1 - p.2‖ ^ 2) P := by
    rw [hP_eq]
    have hcont_err : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ ‖p.1.1 - p.2‖ ^ 2 :=
      ((continuous_subtype_val.comp continuous_fst).sub continuous_snd).norm.pow 2
    refine integrable_map_measure hcont_err.measurable.aestronglyMeasurable
      hpair2_meas.aemeasurable |>.mpr ?_
    refine Integrable.of_bound ?_ 4 (Eventually.of_forall fun x ↦ ?_)
    · exact ((continuous_subtype_val.measurable.sub
        ((measurable_of_countable dec).comp (measurable_circleRegularIdx M))).norm.pow_const
        2).aestronglyMeasurable
    · dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖x.1 - dec (enc x)‖ ≤ 2 := by
        calc
          ‖x.1 - dec (enc x)‖ ≤ ‖x.1‖ + ‖dec (enc x)‖ := norm_sub_le _ _
          _ = 2 := by
              rw [mem_sphere_zero_iff_norm.mp x.2,
                mem_sphere_zero_iff_norm.mp (circleRegularVertex M (enc x)).2]
              norm_num
      nlinarith [norm_nonneg (x.1 - dec (enc x))]
  have hD_eq : ∫ p, ‖p.1.1 - p.2‖ ^ 2 ∂P = ∫ x, circleRegularDist M x ∂σ := by
    have hcont_err : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ ‖p.1.1 - p.2‖ ^ 2 :=
      ((continuous_subtype_val.comp continuous_fst).sub continuous_snd).norm.pow 2
    rw [hP_eq, integral_map hpair2_meas.aemeasurable hcont_err.measurable.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact sq_norm_sub_circleRegularVertex_eq M x
  refine ⟨P, hP_prob, hfst, hI, hD_int, ?_⟩
  rw [hD_eq]
  refine (integral_circleRegularDist_le (M := M)).trans_lt ?_
  have htarget : (2 : ℝ) ^ (-(2 * (2 * (b : ℝ)) / (2 : ℝ))) = (1 : ℝ) / (4 : ℝ) ^ b := by
    rw [show -(2 * (2 * (b : ℝ)) / (2 : ℝ)) = -(2 * (b : ℝ)) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [htarget]
  have hpi_sq : Real.pi ^ 2 < 12 := by
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ b := by
    have : 4 ^ 1 ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa using (show ((4 ^ 1 : ℕ) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) by exact_mod_cast this)
  have hM_cast : (M : ℝ) = (4 : ℝ) ^ b := by dsimp only [M]; push_cast; rfl
  rw [hM_cast, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) b]

private def circleRegularCode (b : ℕ) : (Fin (b * 2) → Bool) ≃ Fin (4 ^ b) :=
  Fintype.equivFinOfCardEq (by
    simp [show 2 ^ (b * 2) = 4 ^ b by rw [mul_comm, pow_mul]; norm_num])

/-- Encode the nearest vertex of the regular `4^b`-gon after rotating the input by `R`. -/
def circleRegularQuant (b : ℕ) (R : Matrix.orthogonalGroup (Fin 2) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : Fin (b * 2) → Bool :=
  (circleRegularCode b).symm (circleRegularIdx (4 ^ b) (rotateUnitVec R x))

/-- Rotate the decoded vertex back to the original coordinates. -/
def circleRegularDeQuant (b : ℕ) (R : Matrix.orthogonalGroup (Fin 2) ℝ)
    (code : Fin (b * 2) → Bool) : EuclideanSpace ℝ (Fin 2) :=
  (rotateUnitVec R⁻¹ (circleRegularVertex (4 ^ b) (circleRegularCode b code))).1

private lemma continuous_rotateUnitVec_joint :
    Continuous (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ rotateUnitVec p.1 p.2) := by
  apply continuous_induced_rng.2
  simp only [Function.comp_def, coe_rotateUnitVec, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd)))

private lemma measurable_circleRegularQuant (b : ℕ) :
    let Q := circleRegularQuant b
    let QInv := circleRegularDeQuant b
    (∀ R, Measurable (Q R)) ∧
    Measurable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ QInv p.1 (Q p.1 p.2)) := by
  dsimp only
  have hidx := (measurable_circleRegularIdx (4 ^ b)).comp
    continuous_rotateUnitVec_joint.measurable
  constructor
  · intro R
    have hr : Measurable (rotateUnitVec R) :=
      continuous_rotateUnitVec_joint.measurable.comp
        ((measurable_const (a := R)).prodMk measurable_id)
    change Measurable ((circleRegularCode b).symm ∘ (circleRegularIdx (4 ^ b) ∘ rotateUnitVec R))
    exact (measurable_of_countable (circleRegularCode b).symm).comp
      ((measurable_circleRegularIdx (4 ^ b)).comp hr)
  · dsimp only [circleRegularQuant, circleRegularDeQuant]
    simp_rw [Equiv.apply_symm_apply]
    exact continuous_subtype_val.measurable.comp (continuous_rotateUnitVec_joint.measurable.comp
      (continuous_fst.inv.measurable.prodMk
        ((measurable_of_countable (circleRegularVertex (4 ^ b))).comp hidx)))

-- The selected vertex can jump at ties, but its squared distance is continuous.
private lemma circleRegular_error_eq (b : ℕ)
    (R : Matrix.orthogonalGroup (Fin 2) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖x.1 - circleRegularDeQuant b R (circleRegularQuant b R x)‖ ^ 2 =
      circleRegularDist (4 ^ b) (rotateUnitVec R x) := by
  unfold circleRegularDeQuant circleRegularQuant
  rw [Equiv.apply_symm_apply, coe_rotateUnitVec,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
    ← (Matrix.UnitaryGroup.toLinearIsometryEquiv R).norm_map, map_sub,
    LinearIsometryEquiv.apply_symm_apply, ← coe_rotateUnitVec]
  exact sq_norm_sub_circleRegularVertex_eq (4 ^ b) (rotateUnitVec R x)

/-- The Haar-rotated polygon satisfies the hypotheses of the repaired lower bound.
Both pointwise errors are integrable and have expectation at most `π² / (3 * 16^b)`. -/
private lemma haarRotated_circleRegular_bounds (b : ℕ) :
    let Q := circleRegularQuant b
    let QInv := circleRegularDeQuant b
    (∀ R, Measurable (Q R)) ∧
    Measurable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      QInv p.1 (Q p.1 p.2)) ∧
    Integrable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ‖p.2.1 - QInv p.1 (Q p.1 p.2)‖ ^ 2)
      ((ProbabilityTheory.haarOrthogonalMeasure 2).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Integrable (fun R ↦ ‖x.1 - QInv R (Q R x)‖ ^ 2)
        (ProbabilityTheory.haarOrthogonalMeasure 2)) ∧
    (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Integrable (fun R ↦ (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2)
        (ProbabilityTheory.haarOrthogonalMeasure 2)) ∧
    ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∫ R, ‖x.1 - QInv R (Q R x)‖ ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 ≤
        Real.pi ^ 2 / (3 * (4 : ℝ) ^ (2 * b)) ∧
      ∫ R, (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 ≤
        Real.pi ^ 2 / (3 * (4 : ℝ) ^ (2 * b)) := by
  let Q := circleRegularQuant b
  let QInv := circleRegularDeQuant b
  obtain ⟨hQ, hrec⟩ := measurable_circleRegularQuant b
  have hmse_pt : ∀ (R : Matrix.orthogonalGroup (Fin 2) ℝ)
      (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ‖x.1 - QInv R (Q R x)‖ ^ 2 = circleRegularDist (4 ^ b) (rotateUnitVec R x) :=
    circleRegular_error_eq b
  have hint_mse : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Integrable (fun R ↦ ‖x.1 - QInv R (Q R x)‖ ^ 2)
        (ProbabilityTheory.haarOrthogonalMeasure 2) := by
    intro x
    simp_rw [hmse_pt]
    exact ((continuous_circleRegularDist (4 ^ b)).comp
      (continuous_rotateUnitVec x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdom : ∀ (x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) R,
      (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2 ≤ ‖x.1 - QInv R (Q R x)‖ ^ 2 := by
    intro x y R
    rw [← inner_sub_right, ← sq_abs]
    have hcs := abs_real_inner_le_norm y.1 (x.1 - QInv R (Q R x))
    rw [mem_sphere_zero_iff_norm.mp y.2, one_mul] at hcs
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hint_prod : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Integrable (fun R ↦ (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2)
        (ProbabilityTheory.haarOrthogonalMeasure 2) := by
    intro x y
    have hm : Measurable (fun R ↦ QInv R (Q R x)) :=
      hrec.comp (measurable_id.prodMk measurable_const)
    refine (hint_mse x).mono' ((measurable_const.sub
      ((continuous_const.inner continuous_id).measurable.comp hm)).pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun R ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdom x y R
  refine ⟨hQ, hrec, ?_, hint_mse, hint_prod, ?_⟩
  · simp_rw [circleRegular_error_eq]
    exact ((continuous_circleRegularDist (4 ^ b)).comp
      continuous_rotateUnitVec_joint).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro x y
  have hmse_le : ∫ R, ‖x.1 - QInv R (Q R x)‖ ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 ≤
      Real.pi ^ 2 / (3 * (4 : ℝ) ^ (2 * b)) := by
    simp_rw [hmse_pt]
    have hmap := map_rotateUnitVec_haarOrthogonalMeasure (by norm_num : 1 ≤ 2) x
    have hchg : ∫ R, circleRegularDist (4 ^ b) (rotateUnitVec R x)
          ∂ProbabilityTheory.haarOrthogonalMeasure 2 =
        ∫ u, circleRegularDist (4 ^ b) u
          ∂((ProbabilityTheory.haarOrthogonalMeasure 2).map (fun R ↦ rotateUnitVec R x)) := by
      symm
      exact integral_map (continuous_rotateUnitVec x).aemeasurable
        (continuous_circleRegularDist (4 ^ b)).aestronglyMeasurable
    rw [hchg, hmap]
    have h1 := integral_circleRegularDist_le (M := 4 ^ b)
    refine h1.trans_eq ?_
    push_cast
    rw [← pow_mul, mul_comm b 2]
  exact ⟨hmse_le, (integral_mono (hint_prod x y) (hint_mse x) (hdom x y)).trans hmse_le⟩

/-- **Formal counterexample to literal Theorem 3 (MSE bound) in dimension `d = 2` for every
`b ≥ 1`**: The Haar-rotated regular `4^b`-gon randomized quantizer achieves `D_mse < 1 / 4^b`
simultaneously for EVERY `x ∈ S¹`. -/
theorem counterexample_theorem_lower_bound_mse_dim_two {b : ℕ} (hb : 1 ≤ b) :
    ∃ (Q : Matrix.orthogonalGroup (Fin 2) ℝ →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (Fin (b * 2) → Bool))
      (QInv : Matrix.orthogonalGroup (Fin 2) ℝ →
        (Fin (b * 2) → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ R, Measurable (Q R)) ∧
      Measurable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        QInv p.1 (Q p.1 p.2)) ∧
      Integrable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ‖p.2.1 - QInv p.1 (Q p.1 p.2)‖ ^ 2)
        ((ProbabilityTheory.haarOrthogonalMeasure 2).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Integrable (fun R ↦ ‖x.1 - QInv R (Q R x)‖ ^ 2)
          (ProbabilityTheory.haarOrthogonalMeasure 2)) ∧
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Integrable (fun R ↦ (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2)
          (ProbabilityTheory.haarOrthogonalMeasure 2)) ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫ R, ‖x.1 - QInv R (Q R x)‖ ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 <
          (1 : ℝ) / (4 : ℝ) ^ b := by
  obtain ⟨hQ, hrec, hint, hmse, hprod, hbounds⟩ := haarRotated_circleRegular_bounds b
  refine ⟨circleRegularQuant b, circleRegularDeQuant b, hQ, hrec, hint, hmse, hprod,
    fun x ↦ ?_⟩
  refine (hbounds x x).1.trans_lt ?_
  have hpi_sq : Real.pi ^ 2 < 12 := by
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ b := by
    have : 4 ^ 1 ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa using (show ((4 ^ 1 : ℕ) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) by exact_mod_cast this)
  rw [show (4 : ℝ) ^ (2 * b) = (4 : ℝ) ^ b * (4 : ℝ) ^ b by rw [two_mul, pow_add],
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) b]

/-- **Formal counterexample to BOTH conclusions of literal Theorem 3 in dimension `d = 2` for every
`b ≥ 2` (in particular `b = 2`)**:
The Haar-rotated regular `4^b`-gon randomized quantizer simultaneously achieves
`D_mse(Q, x) < 1 / 4^b` AND `D_prod(Q, x, y) < (1 / 2) * (1 / 4^b)` for EVERY `x, y ∈ S¹`! -/
theorem counterexample_theorem_lower_bound_dim_two {b : ℕ} (hb : 2 ≤ b) :
    ∃ (Q : Matrix.orthogonalGroup (Fin 2) ℝ →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (Fin (b * 2) → Bool))
      (QInv : Matrix.orthogonalGroup (Fin 2) ℝ →
        (Fin (b * 2) → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ R, Measurable (Q R)) ∧
      Measurable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        QInv p.1 (Q p.1 p.2)) ∧
      Integrable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ‖p.2.1 - QInv p.1 (Q p.1 p.2)‖ ^ 2)
        ((ProbabilityTheory.haarOrthogonalMeasure 2).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Integrable (fun R ↦ ‖x.1 - QInv R (Q R x)‖ ^ 2)
          (ProbabilityTheory.haarOrthogonalMeasure 2)) ∧
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Integrable (fun R ↦ (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2)
          (ProbabilityTheory.haarOrthogonalMeasure 2)) ∧
      ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫ R, ‖x.1 - QInv R (Q R x)‖ ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 <
          (1 : ℝ) / (4 : ℝ) ^ b ∧
        ∫ R, (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 <
          (1 / (2 : ℝ)) * ((1 : ℝ) / (4 : ℝ) ^ b) := by
  obtain ⟨hQ, hrec, hint, hmse, hprod, hbounds⟩ := haarRotated_circleRegular_bounds b
  refine ⟨circleRegularQuant b, circleRegularDeQuant b, hQ, hrec, hint, hmse, hprod,
    fun x y ↦ ?_⟩
  have hboth := hbounds x y
  have hpi_sq : Real.pi ^ 2 < 24 := by
    have hpi := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have h4ge : (16 : ℝ) ≤ (4 : ℝ) ^ b := by
    have : 4 ^ 2 ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa using (show ((4 ^ 2 : ℕ) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) by exact_mod_cast this)
  have hlt_half : Real.pi ^ 2 / (3 * (4 : ℝ) ^ (2 * b)) <
      (1 / (2 : ℝ)) * ((1 : ℝ) / (4 : ℝ) ^ b) := by
    rw [show (4 : ℝ) ^ (2 * b) = (4 : ℝ) ^ b * (4 : ℝ) ^ b by rw [two_mul, pow_add],
      one_div_mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) b]
  have hlt_full : Real.pi ^ 2 / (3 * (4 : ℝ) ^ (2 * b)) < (1 : ℝ) / (4 : ℝ) ^ b :=
    hlt_half.trans (by
      have : (0 : ℝ) < (1 : ℝ) / (4 : ℝ) ^ b := by positivity
      linarith)
  exact ⟨hboth.1.trans_lt hlt_full, hboth.2.trans_lt hlt_half⟩

/-! ### Section 3: Non-Vacuity Witnesses for Headline Theorems -/

/-- **Non-vacuity witness (Lemma 1 & Equation (4) in `d = 3`)**:
In dimension `d = 3` (Archimedes' hat-box theorem), `sphereCoordConst 3 = 1 / 2`,
`oneBitCentroid 3 = 1 / 2`, `optimalScalarCost 3 0 = 1 / 3`, and
`3 * optimalScalarCost 3 1 ≤ 1 - 2 / π`. -/
theorem witness_sphereCoord_and_scalarQuant_dim_three :
    sphereCoordConst 3 = 1 / 2 ∧
    oneBitCentroid 3 = 1 / 2 ∧
    optimalScalarCost 3 0 = 1 / 3 ∧
    (3 : ℝ) * optimalScalarCost 3 1 ≤ 1 - 2 / Real.pi := by
  have hC3 : sphereCoordConst 3 = 1 / 2 := by
    rw [sphereCoordConst_eq]
    have h1 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have h2 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
    rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one, mul_one]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
  have hc3 : oneBitCentroid 3 = 1 / 2 := by
    rw [oneBitCentroid_eq, hC3]; norm_num
  refine ⟨hC3, hc3, ?_, d_mul_optimalScalarCost_one_le (by norm_num)⟩
  simpa using optimalScalarCost_zero (d := 3) (by norm_num)

/-- **Non-vacuity witness (Lemma 4, Theorem 1, Section 3.2 bias, Theorem 2 in `d = 3`, `b = 2`)**:
Simultaneously witnesses QJL unbiasedness and variance bound, `TurboQuant_mse` distortion bound,
exact 1-bit inner-product bias `(3/4) * 1 = 3/4 ≠ 1`, and `TurboQuant_prod` unbiasedness and
inner-product distortion bound on the concrete unit vector `e₀ ∈ S²`. -/
theorem witness_qjl_and_turboQuant_dim_three :
    let e0 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ),
        mem_sphere_zero_iff_norm.mpr (by rw [EuclideanSpace.norm_eq]; simp)⟩
    (∫ S, ⟪e0.1, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) e0.1)⟫ ∂qjlMatrixMeasure 3 = 1) ∧
    (∫ Q, ‖e0.1 - turboQuantMseReconstruct 2 Q e0.1‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure 3 ≤
      (Real.sqrt 3 * Real.pi / 2) / 16) ∧
    (∫ Q, ⟪e0.1, turboQuantMseDeQuant 1 Q (oneBitCodebook 3)
          (turboQuantMseQuant 1 Q (oneBitCodebook 3) e0.1)⟫
        ∂ProbabilityTheory.haarOrthogonalMeasure 3 = 3 / 4) ∧
    (∫ p, ⟪e0.1, turboQuantProdReconstruct 2 p.1 p.2 e0.1⟫ ∂turboQuantProdMeasure 3 = 1) ∧
    (∫ p, (⟪e0.1, e0.1⟫ - ⟪e0.1, turboQuantProdReconstruct 2 p.1 p.2 e0.1⟫) ^ 2
        ∂turboQuantProdMeasure 3 ≤ (Real.pi - 2) / 6) := by
  dsimp only
  let e0 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by rw [EuclideanSpace.norm_eq]; simp)⟩
  have he0_norm : ‖e0.1‖ = 1 := mem_sphere_zero_iff_norm.mp e0.2
  have he0_inner : ⟪e0.1, e0.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lemma_qjl_unbiased (by norm_num) he0_norm e0.1, he0_inner]
  · simpa [show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using
      theorem_turboQuant_mse (d := 3) (by norm_num) 2 e0
  · rw [turboQuantMse_oneBit_inner_bias (by norm_num) e0 e0.1,
      witness_sphereCoord_and_scalarQuant_dim_three.2.1, he0_inner]
    norm_num
  · rw [theorem_turboQuant_prod_unbiased (by norm_num) (by norm_num) e0 e0.1, he0_inner]
  · have h2 := theorem_turboQuant_prod_twoBit (d := 3) (by norm_num) e0 e0.1
    rw [he0_norm, one_pow, mul_one] at h2
    refine h2.trans_eq ?_
    norm_num

/-- **Non-vacuity witness for Lemma 2 and repaired Theorem 3**.
The unit disk has a positive SLB at `B = 1`. For the Haar-rotated square (`d = 2, b = 1`),
the repaired bounds are `1 / 12` for MSE and `1 / 24` for inner-product distortion. -/
theorem witness_slb_and_repaired_lower_bound :
    let Q := circleRegularQuant 1
    let QInv := circleRegularDeQuant 1
    (1 / (2 * Real.exp 1) ≤ mseDistortionRate (uniformUnitBallMeasure 2) 1) ∧
    (0 < (1 : ℝ) / (2 * Real.exp 1)) ∧
    (∃ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 / 12 : ℝ) ≤ ∫ R, ‖x.1 - QInv R (Q R x)‖ ^ 2 ∂ProbabilityTheory.haarOrthogonalMeasure 2 ∧
      ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 / 24 : ℝ) ≤ ∫ R, (⟪y.1, x.1⟫ - ⟪y.1, QInv R (Q R x)⟫) ^ 2
          ∂ProbabilityTheory.haarOrthogonalMeasure 2) := by
  refine ⟨?_, by positivity, ?_⟩
  · have h := lemma_slb_uniformBall (d := 2) (by norm_num) (B := 1) (by norm_num)
    refine le_trans ?_ h
    apply le_of_eq
    rw [Metric.unitBallVolume_two]
    have h1 : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : -(2 * (1 : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by norm_num
    rw [h1, h2, Real.rpow_one, Real.rpow_neg_one]
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
    norm_num
  · obtain ⟨hQ, hrec, hint, _⟩ := haarRotated_circleRegular_bounds 1
    have h := theorem_lower_bound_repaired (P := ProbabilityTheory.haarOrthogonalMeasure 2)
      (d := 2) (by norm_num) (b := 1) (by norm_num)
      (circleRegularQuant 1) (circleRegularDeQuant 1) hQ hrec hint
    dsimp only at h
    have hL : (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1) *
        (2 : ℝ) ^ (-(2 * (((1 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 1))) / (4 : ℝ) ^ (1 : ℕ) =
        (1 / 12 : ℝ) := by norm_num
    rw [hL, show (1 / 12 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 24 by norm_num] at h
    exact h

end Papers.arxiv_2504_19874
