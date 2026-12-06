module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geraldo A. Barbosa, "Polar Coding and
   Linear Decoding", arXiv:2507.19695, https://arxiv.org/abs/2507.19695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FinCases

/-!
# BEC, BPSK-AWGN, and Discrete Mutual Information Models

This module formalizes the channel models, mutual-information identities, Gaussian bit-flip
overlap integrals, and source-discrepancy counterexamples from Geraldo A. Barbosa, *"Polar Coding
and Linear Decoding"* (`arXiv:2507.19695`, `paper.md`, lines
194–254, 465–613, 809–824, Eqs. (8)–(10), (22)–(32), (34)–(35)), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2507_19695.channelJoint`: joint distribution $(X, Y)$ of an input distribution
  and discrete memoryless channel kernel.
* `Papers.arxiv_2507_19695.becKernel`: Binary Erasure Channel transition kernel over
  `ZMod 2 → PMF (Option (ZMod 2))` (Eq. (8)).
* `Papers.arxiv_2507_19695.bpskPdf`, `Papers.arxiv_2507_19695.awgnFlipProb`:
  BPSK-AWGN Gaussian densities $p_{\pm 1}(y)$ (Eq. (28)) and exact bit-flip probability
  $P_e(\sigma) = \frac{1}{2}\mathrm{erfc}(1 / (\sigma \sqrt{2}))$ (Eqs. (29)–(32)).

## Main results

* `Papers.arxiv_2507_19695.mutualInfo_eq_entropy_fst_sub_condEntropy_swap`,
  `Papers.arxiv_2507_19695.mutualInfo_symm`,
  `Papers.arxiv_2507_19695.mutualInfo_eq_double_sum`,
  `Papers.arxiv_2507_19695.mutualInfo_channelJoint_eq_sum`,
  `Papers.arxiv_2507_19695.mutualInfo_uniform_binary_of_output_sum_one`:
  base-2 mutual-information identities (Eqs. (22)–(27)) on `Cslib.Probability.PMF.mutualInfo`.
* `Papers.arxiv_2507_19695.mutualInfo_becKernel`: exact BEC mutual information
  $I(X; Y) = 1 - p_e$ (repaired Eq. (9)).
* `Papers.arxiv_2507_19695.awgn_pos_bit_flip_prob`,
  `Papers.arxiv_2507_19695.awgn_neg_bit_flip_prob`,
  `Papers.arxiv_2507_19695.awgn_total_flip_prob`,
  `Papers.arxiv_2507_19695.existsUnique_sigma_awgnFlipProb`,
  `Papers.arxiv_2507_19695.existsUnique_sigma_erfc_eq`:
  exact BPSK-AWGN overlap integrals (Eqs. (29)–(30)), repaired total flip probability
  (Eq. (32)), and unique $\sigma \leftrightarrow \epsilon$ calibration (line 816).
* `Papers.arxiv_2507_19695.eq9_literal_counterexample`,
  `Papers.arxiv_2507_19695.eq25_line2_literal_counterexample`,
  `Papers.arxiv_2507_19695.eq26_second_equality_counterexample`,
  `Papers.arxiv_2507_19695.eq27_literal_counterexample`,
  `Papers.arxiv_2507_19695.eq32_literal_disproof`:
  verified counterexamples to typographical discrepancies in Eqs. (9), (25), (26), (27), and (32).
-/

public section

noncomputable section

open Cslib.Probability.PMF Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_19695

/-! ### 1. Discrete channel joint laws and mutual information (Eqs. (22)–(27)) -/

/-- Joint probability mass function of `(X, Y)` induced by an input distribution `p : PMF X` and a
channel transition kernel `W : X → PMF Y`. -/
def channelJoint {X Y : Type*} (p : PMF X) (W : X → PMF Y) : PMF (X × Y) :=
  p.bind fun x ↦ (W x).map (x, ·)

/-- Pointwise mass of `channelJoint p W` equals `p x * W x y`. -/
@[simp]
theorem channelJoint_apply {X Y : Type*} (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    channelJoint p W (x, y) = p x * W x y := by
  classical
  rw [channelJoint, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [hy'.symm]
  · intro x' hx'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hx'.symm], mul_zero]

/-- Real-valued pointwise mass of `channelJoint p W`. -/
theorem toReal_channelJoint_apply {X Y : Type*} (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    (channelJoint p W (x, y)).toReal = (p x).toReal * (W x y).toReal := by
  rw [channelJoint_apply, ENNReal.toReal_mul]

/-- The input marginal of `channelJoint p W` is `p`. -/
@[simp]
theorem channelJoint_map_fst {X Y : Type*} (p : PMF X) (W : X → PMF Y) :
    (channelJoint p W).map Prod.fst = p := by
  rw [channelJoint, PMF.map_bind]
  have h : (fun x ↦ ((W x).map (x, ·)).map Prod.fst) = fun x ↦ PMF.pure x := by
    funext x
    rw [PMF.map_comp]
    exact PMF.map_const (W x) x
  rw [h, PMF.bind_pure]

/-- The output marginal of `channelJoint p W` is `p.bind W`. -/
@[simp]
theorem channelJoint_map_snd {X Y : Type*} (p : PMF X) (W : X → PMF Y) :
    (channelJoint p W).map Prod.snd = p.bind W := by
  rw [channelJoint, PMF.map_bind]
  have h : (fun x ↦ ((W x).map (x, ·)).map Prod.snd) = W := by
    funext x
    rw [PMF.map_comp]
    exact PMF.map_id (W x)
  rw [h]

/-- **Eq. (24), line 2** (`paper.md`, line 489): $P(y \mid x) = P(x, y) / P(x)$ whenever
$P(x) \neq 0$. -/
theorem channelJoint_cond_snd {X Y : Type*} (p : PMF X) (W : X → PMF Y) {x : X}
    (hx : (p x).toReal ≠ 0) (y : Y) :
    (channelJoint p W (x, y)).toReal / (p x).toReal = (W x y).toReal := by
  rw [toReal_channelJoint_apply, mul_div_cancel_left₀ _ hx]

/-- Real-valued output marginal of `channelJoint p W` on a finite input alphabet `X`. -/
theorem toReal_channelJoint_map_snd_apply {X Y : Type*} [Fintype X] (p : PMF X) (W : X → PMF Y)
    (y : Y) :
    ((channelJoint p W).map Prod.snd y).toReal = ∑ x : X, (p x).toReal * (W x y).toReal := by
  rw [channelJoint_map_snd, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

/-- **Eq. (22)** (`paper.md`, line 476): $I(X; Y) = H(X) - H(X \mid Y)$. -/
theorem mutualInfo_eq_entropy_fst_sub_condEntropy_swap {X Y : Type*} [Finite X] [Finite Y]
    (joint : PMF (X × Y)) :
    mutualInfo joint = entropy (joint.map Prod.fst) - conditionalEntropy (joint.map Prod.swap) := by
  rw [← mutualInfo_map_swap joint, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    PMF.map_comp]
  rfl

/-- **Symmetry in Eq. (23)** (`paper.md`, line 482): $I(X; Y) = I(Y; X)$. -/
theorem mutualInfo_symm {X Y : Type*} [Finite X] [Finite Y] (joint : PMF (X × Y)) :
    mutualInfo joint = mutualInfo (joint.map Prod.swap) :=
  (mutualInfo_map_swap joint).symm

private lemma toReal_map_fst_apply {X Y : Type*} [Fintype Y] (joint : PMF (X × Y)) (x : X) :
    ((joint.map Prod.fst) x).toReal = ∑ y : Y, (joint (x, y)).toReal := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ.image fun y : Y ↦ (x, y))]
  · rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
    simp only [↓reduceIte]
    exact ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hp
    have hne : x ≠ p.1 := fun h ↦ hp p.2 (Prod.ext h rfl)
    simp [hne]

private lemma toReal_map_snd_apply {X Y : Type*} [Fintype X] (joint : PMF (X × Y)) (y : Y) :
    ((joint.map Prod.snd) y).toReal = ∑ x : X, (joint (x, y)).toReal := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ.image fun x : X ↦ (x, y))]
  · rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
    simp only [↓reduceIte]
    exact ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top _ _
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hp
    have hne : y ≠ p.2 := fun h ↦ hp p.1 (Prod.ext rfl h)
    simp [hne]

private lemma toReal_map_fst_pos_of_joint_pos {X Y : Type*} [Finite Y] (joint : PMF (X × Y))
    {x : X} {y : Y} (hxy : 0 < (joint (x, y)).toReal) :
    0 < ((joint.map Prod.fst) x).toReal := by
  let := Fintype.ofFinite Y
  rw [toReal_map_fst_apply]
  exact lt_of_lt_of_le hxy
    (Finset.single_le_sum (f := fun y' : Y ↦ (joint (x, y')).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y))

private lemma toReal_map_snd_pos_of_joint_pos {X Y : Type*} [Finite X] (joint : PMF (X × Y))
    {x : X} {y : Y} (hxy : 0 < (joint (x, y)).toReal) :
    0 < ((joint.map Prod.snd) y).toReal := by
  let := Fintype.ofFinite X
  rw [toReal_map_snd_apply]
  exact lt_of_lt_of_le hxy
    (Finset.single_le_sum (f := fun x' : X ↦ (joint (x', y)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x))

/-- **Eq. (23)** (`paper.md`, line 482): double-sum formula for mutual information in bits,
$I(X; Y) = \sum_{x, y} P(x, y) \log_2 \frac{P(x, y)}{P(x) P(y)}$. -/
theorem mutualInfo_eq_double_sum {X Y : Type*} [Fintype X] [Fintype Y] (joint : PMF (X × Y)) :
    mutualInfo joint =
      ∑ x : X, ∑ y : Y,
        (joint (x, y)).toReal *
          Real.logb 2 ((joint (x, y)).toReal /
            (((joint.map Prod.fst) x).toReal * ((joint.map Prod.snd) y).toReal)) := by
  have hmi : mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy]
    ring
  rw [hmi, entropy_eq_sum_surprisal, entropy_eq_sum_surprisal, entropy_eq_sum_surprisal,
    Fintype.sum_prod_type]
  have h1 : ∑ x : X, ((joint.map Prod.fst) x).toReal * surprisal (joint.map Prod.fst) x =
      ∑ x : X, ∑ y : Y, (joint (x, y)).toReal * surprisal (joint.map Prod.fst) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toReal_map_fst_apply, Finset.sum_mul]
  have h2 : ∑ y : Y, ((joint.map Prod.snd) y).toReal * surprisal (joint.map Prod.snd) y =
      ∑ x : X, ∑ y : Y, (joint (x, y)).toReal * surprisal (joint.map Prod.snd) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [toReal_map_snd_apply, Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := joint (x, y))) with h0 | hpos
  · rw [← h0]; simp
  · have hxpos := toReal_map_fst_pos_of_joint_pos joint hpos
    have hypos := toReal_map_snd_pos_of_joint_pos joint hpos
    simp only [surprisal]
    rw [Real.logb_div hpos.ne' (mul_pos hxpos hypos).ne', Real.logb_mul hxpos.ne' hypos.ne']
    ring

/-- **Eq. (25), line 1** (`paper.md`, line 495): conditioning on $Y$ yields
$I(X; Y) = \sum_{x, y} P(x \mid y) P(y) \log_2 \frac{P(x \mid y)}{P(x)}$, where
$P(x \mid y) = P(x, y) / P(y)$. -/
theorem mutualInfo_eq_sum_cond_fst {X Y : Type*} [Fintype X] [Fintype Y] (joint : PMF (X × Y)) :
    mutualInfo joint =
      ∑ x : X, ∑ y : Y,
        ((joint (x, y)).toReal / ((joint.map Prod.snd) y).toReal) *
          ((joint.map Prod.snd) y).toReal *
          Real.logb 2 (((joint (x, y)).toReal / ((joint.map Prod.snd) y).toReal) /
            ((joint.map Prod.fst) x).toReal) := by
  rw [mutualInfo_eq_double_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := joint (x, y))) with h0 | hpos
  · rw [← h0]; simp
  · have hypos := toReal_map_snd_pos_of_joint_pos joint hpos
    rw [div_mul_cancel₀ _ hypos.ne', div_div, mul_comm (((joint.map Prod.snd) y).toReal)]

/-- **Repaired Eq. (25), line 2** (`paper.md`, line 496): conditioning on $X$ yields
$I(X; Y) = \sum_{x, y} P(y \mid x) P(x) \log_2 \frac{P(y \mid x)}{P(y)}$. -/
theorem mutualInfo_channelJoint_eq_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) :
    mutualInfo (channelJoint p W) =
      ∑ x : X, ∑ y : Y,
        (W x y).toReal * (p x).toReal *
          Real.logb 2 ((W x y).toReal / ((channelJoint p W).map Prod.snd y).toReal) := by
  rw [mutualInfo_eq_double_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_channelJoint_apply, channelJoint_map_fst]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hppos
  · rw [← hp0]; simp
  · rw [mul_div_mul_left _ _ hppos.ne', mul_comm (p x).toReal]

private lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair h01]

/-- **Eq. (26), first equality** (`paper.md`, line 506): under a uniform binary input,
$P(y) = \frac{1}{2}(P(y \mid 0) + P(y \mid 1))$. -/
theorem uniform_binary_output_marginal {Y : Type*} (W : ZMod 2 → PMF Y) (y : Y) :
    ((channelJoint (uniformOfFintype (ZMod 2)) W).map Prod.snd y).toReal =
      (1 / 2 : ℝ) * ((W 0 y).toReal + (W 1 y).toReal) := by
  rw [toReal_channelJoint_map_snd_apply, sum_zmod2]
  simp only [uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

/-- **Repaired Eq. (27)** (`paper.md`, line 512): for a uniform binary input on a channel
satisfying $P(y \mid 0) + P(y \mid 1) = 1$ (so $P(y) = 1/2$),
$I(X; Y) = \frac{1}{2} \sum_{x, y} P(y \mid x) \log_2 (2 P(y \mid x))$. -/
theorem mutualInfo_uniform_binary_of_output_sum_one {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) (hsym : ∀ y : Y, (W 0 y).toReal + (W 1 y).toReal = 1) :
    mutualInfo (channelJoint (uniformOfFintype (ZMod 2)) W) =
      (1 / 2 : ℝ) * ∑ x : ZMod 2, ∑ y : Y,
        (W x y).toReal * Real.logb 2 (2 * (W x y).toReal) := by
  rw [mutualInfo_channelJoint_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [uniform_binary_output_marginal W y, hsym y, mul_one]
  simp only [uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  have hdiv : (W x y).toReal / (1 / 2 : ℝ) = 2 * (W x y).toReal := by ring
  rw [hdiv]
  ring

/-! ### 2. Binary Erasure Channel (Eqs. (8)–(9)) -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

/-- **Eq. (8)** (`paper.md`, lines 226–232): Binary Erasure Channel (BEC) kernel with erasure
probability `ε ∈ [0, 1]`, mapping `x : ZMod 2` to `some x` with probability `1 - ε` and `none`
(erasure `e`) with probability `ε`. -/
def becKernel (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : ZMod 2) : PMF (Option (ZMod 2)) :=
  PMF.ofFintype
    (fun o ↦ match o with
      | none => ENNReal.ofReal ε
      | some y => if y = x then ENNReal.ofReal (1 - ε) else 0)
    (by
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [Fintype.sum_option, sum_zmod2]
      rcases zmod2_cases x with rfl | rfl
      · simp only [↓reduceIte, h10, add_zero]
        rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]
      · simp only [h01, ↓reduceIte, zero_add]
        rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one])

/-- BEC erasure probability $P[Y = e \mid X = x] = \epsilon$ (Eq. (8), lines 5–6). -/
@[simp]
theorem becKernel_apply_none (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : ZMod 2) :
    (becKernel ε h0 h1 x none).toReal = ε := by
  simp [becKernel, ENNReal.toReal_ofReal h0]

/-- BEC faithful-transmission probability $P[Y = x \mid X = x] = 1 - \epsilon$
(Eq. (8), lines 1 and repaired line 4). -/
@[simp]
theorem becKernel_apply_some_self (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : ZMod 2) :
    (becKernel ε h0 h1 x (some x)).toReal = 1 - ε := by
  simp [becKernel, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

/-- BEC crossover probability $P[Y = y \mid X = x] = 0$ for $y \neq x$ (Eq. (8), lines 2–3). -/
@[simp]
theorem becKernel_apply_some_ne (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {x y : ZMod 2} (hne : y ≠ x) :
    (becKernel ε h0 h1 x (some y)).toReal = 0 := by
  simp [becKernel, hne]

/-- **Repaired Eq. (9)** (`paper.md`, line 238): for a uniform binary input on the BEC with
erasure probability $\epsilon \in [0, 1]$,
$I(X; Y) = 1 - P[Y = e \mid X = 0] = 1 - \epsilon$. -/
theorem mutualInfo_becKernel (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    mutualInfo (channelJoint (uniformOfFintype (ZMod 2)) (becKernel ε h0 h1)) = 1 - ε := by
  rw [mutualInfo_channelJoint_eq_sum]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hout_none :
      ((channelJoint (uniformOfFintype (ZMod 2)) (becKernel ε h0 h1)).map Prod.snd none).toReal
        = ε := by
    rw [uniform_binary_output_marginal]; simp; ring
  have hout_zero :
      ((channelJoint (uniformOfFintype (ZMod 2)) (becKernel ε h0 h1)).map Prod.snd
        (some 0)).toReal = (1 - ε) / 2 := by
    rw [uniform_binary_output_marginal, becKernel_apply_some_self,
      becKernel_apply_some_ne ε h0 h1 h01]
    ring
  have hout_one :
      ((channelJoint (uniformOfFintype (ZMod 2)) (becKernel ε h0 h1)).map Prod.snd
        (some 1)).toReal = (1 - ε) / 2 := by
    rw [uniform_binary_output_marginal, becKernel_apply_some_ne ε h0 h1 h10,
      becKernel_apply_some_self]
    ring
  have hp : ∀ x : ZMod 2, (uniformOfFintype (ZMod 2) x).toReal = 1 / 2 := fun x ↦ by
    simp only [uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  rw [sum_zmod2]
  simp only [Fintype.sum_option, sum_zmod2, hp, hout_none, hout_zero, hout_one,
    becKernel_apply_none, becKernel_apply_some_self, becKernel_apply_some_ne ε h0 h1 h01,
    becKernel_apply_some_ne ε h0 h1 h10, zero_mul, zero_div, Real.logb_zero, mul_zero,
    add_zero, zero_add]
  rcases eq_or_lt_of_le h0 with rfl | hε_pos
  · have hdiv2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    simp only [sub_zero, hdiv2, hlog2]
    ring
  · rw [div_self hε_pos.ne', Real.logb_one, mul_zero, zero_add]
    rcases eq_or_lt_of_le (sub_nonneg.mpr h1) with h1ε | h1ε_pos
    · rw [← h1ε]; simp
    · have hdiv2 : (1 - ε) / ((1 - ε) / 2) = 2 := by field_simp [h1ε_pos.ne']
      rw [hdiv2, hlog2]
      ring

/-- **Counterexample to literal Eq. (9)** (`paper.md`, line 238): for any $\epsilon \in [0, 1]$
with $\epsilon \neq 1 / 2$ (in particular $\epsilon = 0$), $I(X; Y) = 1 - \epsilon \neq \epsilon$,
refuting the final equality in Eq. (9). -/
theorem eq9_literal_counterexample :
    ∃ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      mutualInfo (channelJoint (uniformOfFintype (ZMod 2)) (becKernel ε h0 h1)) = 1 - ε ∧
      mutualInfo (channelJoint (uniformOfFintype (ZMod 2)) (becKernel ε h0 h1)) ≠ ε := by
  refine ⟨0, le_rfl, zero_le_one, mutualInfo_becKernel 0 le_rfl zero_le_one, ?_⟩
  rw [mutualInfo_becKernel]
  norm_num

/-- **Counterexample to literal Eq. (25), line 2** (`paper.md`, line 496): on the noiseless binary
channel ($W = \mathrm{PMF.pure}$ with uniform input), $I(X; Y) = 1$, whereas
$\sum_{x, y} P(y \mid x) P(y) \log_2 (P(x, y) / P(y)) = 0 \neq 1$. -/
theorem eq25_line2_literal_counterexample :
    let p : PMF (ZMod 2) := uniformOfFintype (ZMod 2)
    let W : ZMod 2 → PMF (ZMod 2) := PMF.pure
    let joint := channelJoint p W
    mutualInfo joint = 1 ∧
    (∑ x : ZMod 2, ∑ y : ZMod 2,
      (W x y).toReal * ((joint.map Prod.snd) y).toReal *
        Real.logb 2 ((joint (x, y)).toReal / ((joint.map Prod.snd) y).toReal)) = 0 := by
  intro p W joint
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsym : ∀ y : ZMod 2, (W 0 y).toReal + (W 1 y).toReal = 1 := fun y ↦ by
    rcases zmod2_cases y with rfl | rfl
    · simp [W, PMF.pure_apply, h01]
    · simp [W, PMF.pure_apply, h10]
  have hout : ∀ y : ZMod 2, ((joint.map Prod.snd) y).toReal = 1 / 2 := fun y ↦ by
    change ((channelJoint p W).map Prod.snd y).toReal = 1 / 2
    rw [uniform_binary_output_marginal, hsym y, mul_one]
  have hmi : mutualInfo joint = 1 := by
    change mutualInfo (channelJoint p W) = 1
    rw [mutualInfo_uniform_binary_of_output_sum_one W hsym, sum_zmod2]
    simp only [sum_zmod2, W, PMF.pure_apply, ↓reduceIte, h01, h10, ENNReal.toReal_one,
      ENNReal.toReal_zero, mul_one, mul_zero, Real.logb_zero, add_zero, zero_add,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  refine ⟨hmi, ?_⟩
  rw [sum_zmod2]
  simp only [sum_zmod2, hout, joint, toReal_channelJoint_apply, p, W, PMF.pure_apply, ↓reduceIte,
    h01, h10, ENNReal.toReal_one, ENNReal.toReal_zero, uniformOfFintype_apply, ZMod.card,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, mul_one, mul_zero,
    zero_mul, zero_div, Real.logb_zero, div_self (by norm_num : (2 : ℝ)⁻¹ ≠ 0), Real.logb_one,
    add_zero]

/-- **Counterexample to Eq. (26), second equality** (`paper.md`, line 506): on the BEC with
$\epsilon = 1 / 4$, the output erasure probability is $P(Y = e) = 1 / 4 \neq 1 / 2$. -/
theorem eq26_second_equality_counterexample :
    ((channelJoint (uniformOfFintype (ZMod 2))
      (becKernel (1 / 4) (by norm_num) (by norm_num))).map Prod.snd none).toReal ≠ 1 / 2 := by
  rw [uniform_binary_output_marginal]
  simp
  norm_num

/-- **Counterexample to literal Eq. (27)** (`paper.md`, line 512): on the noiseless binary channel
(which satisfies Eq. (26)'s $P(y) = 1 / 2$), $I(X; Y) = 1$, whereas the literal sum
$\sum_{x, y} P(y \mid x) \log_2 (2 P(y \mid x))$ without the factor $1 / 2$ equals $2 \neq 1$. -/
theorem eq27_literal_counterexample :
    let W : ZMod 2 → PMF (ZMod 2) := PMF.pure
    (∀ y : ZMod 2, (W 0 y).toReal + (W 1 y).toReal = 1) ∧
    mutualInfo (channelJoint (uniformOfFintype (ZMod 2)) W) = 1 ∧
    (∑ x : ZMod 2, ∑ y : ZMod 2, (W x y).toReal * Real.logb 2 (2 * (W x y).toReal)) = 2 := by
  intro W
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsym : ∀ y : ZMod 2, (W 0 y).toReal + (W 1 y).toReal = 1 := fun y ↦ by
    rcases zmod2_cases y with rfl | rfl
    · simp [W, PMF.pure_apply, h01]
    · simp [W, PMF.pure_apply, h10]
  have hsum : (∑ x : ZMod 2, ∑ y : ZMod 2,
      (W x y).toReal * Real.logb 2 (2 * (W x y).toReal)) = 2 := by
    rw [sum_zmod2]
    simp only [sum_zmod2, W, PMF.pure_apply, ↓reduceIte, h01, h10, ENNReal.toReal_one,
      ENNReal.toReal_zero, mul_one, mul_zero, Real.logb_zero, add_zero, zero_add,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  refine ⟨hsym, ?_, hsum⟩
  rw [mutualInfo_uniform_binary_of_output_sum_one W hsym, hsum]
  norm_num

/-! ### 3. BPSK-AWGN bit-flip probability and calibration (Eqs. (28)–(32), line 816) -/

/-- **Eq. (28)** (`paper.md`, line 519): BPSK-AWGN received-signal density $p_{+1}(y)$ (`b = true`,
mean $+1$) and $p_{-1}(y)$ (`b = false`, mean $-1$) with noise standard deviation $\sigma$. -/
def bpskPdf (b : Bool) (σ y : ℝ) : ℝ :=
  gaussianPDFReal (if b then 1 else -1) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) y

/-- Explicit formula of Eq. (28) for `b = true` (transmitted bit $+1$) when $\sigma > 0$:
$p_{+1}(y) = \frac{1}{\sigma \sqrt{2\pi}} e^{-(y - 1)^2 / (2\sigma^2)}$. -/
theorem bpskPdf_true_eq {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bpskPdf true σ y = (σ * √(2 * Real.pi))⁻¹ * Real.exp (-(y - 1) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hfun : bpskPdf true σ y = gaussianPDFReal 1 v y := rfl
  rw [hfun, gaussianPDFReal_def]
  have hsqrt : √(2 * Real.pi * (v : ℝ)) = σ * √(2 * Real.pi) := by
    change √(2 * Real.pi * σ ^ 2) = σ * √(2 * Real.pi)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  rw [hsqrt]
  rfl

/-- Explicit formula of Eq. (28) for `b = false` (transmitted bit $-1$) when $\sigma > 0$:
$p_{-1}(y) = \frac{1}{\sigma \sqrt{2\pi}} e^{-(y + 1)^2 / (2\sigma^2)}$. -/
theorem bpskPdf_false_eq {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bpskPdf false σ y = (σ * √(2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hfun : bpskPdf false σ y = gaussianPDFReal (-1) v y := rfl
  rw [hfun, gaussianPDFReal_def]
  have hsqrt : √(2 * Real.pi * (v : ℝ)) = σ * √(2 * Real.pi) := by
    change √(2 * Real.pi * σ ^ 2) = σ * √(2 * Real.pi)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  rw [hsqrt]
  simp only [sub_neg_eq_add]
  rfl

/-- Exact BPSK-AWGN bit-flip probability $P_e(\sigma) = \frac{1}{2}\mathrm{erfc}(1 / (\sigma
\sqrt{2}))$ for Gaussian noise standard deviation $\sigma > 0$. -/
def awgnFlipProb (σ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2))

private lemma intervalIntegral_gaussianPDFReal_sq (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ∫ t in a..b, gaussianPDFReal m (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) t =
      (TauCeti.Real.erf ((b - m) / (σ * √2)) - TauCeti.Real.erf ((a - m) / (σ * √2))) / 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set c : ℝ := σ * √2
  have hc : 0 < c := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ TauCeti.Real.erf ((y - m) / c) / 2)
        (gaussianPDFReal m v t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - m) / c) (1 / c) t := by
      simpa using ((hasDerivAt_id t).sub_const m).div_const c
    have herf : HasDerivAt (fun y : ℝ ↦ TauCeti.Real.erf ((y - m) / c))
        (2 / √Real.pi * Real.exp (-((t - m) / c) ^ 2) * (1 / c)) t := by
      simpa [Function.comp_def] using (TauCeti.Real.hasDerivAt_erf ((t - m) / c)).comp t hlin
    have hhalf := herf.div_const 2
    have hval : 2 / √Real.pi * Real.exp (-((t - m) / c) ^ 2) * (1 / c) / 2 =
        gaussianPDFReal m v t := by
      rw [gaussianPDFReal_def]
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [hv_coe]
      have hsq : c ^ 2 = 2 * σ ^ 2 := by
        dsimp [c]
        rw [mul_pow, Real.sq_sqrt zero_le_two, mul_comm]
      have hpi : √(2 * Real.pi * σ ^ 2) = √Real.pi * c := by
        dsimp [c]
        rw [show 2 * Real.pi * σ ^ 2 = Real.pi * (σ ^ 2 * 2) by ring,
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      have hexp : -((t - m) / c) ^ 2 = -(t - m) ^ 2 / (2 * σ ^ 2) := by
        rw [div_pow, hsq, neg_div]
      rw [hexp, hpi]
      have hsqpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hc.ne', hsqpi]
    rwa [hval] at hhalf
  have hint : IntervalIntegrable (gaussianPDFReal m v) volume a b :=
    (integrable_gaussianPDFReal m v).intervalIntegrable
  change ∫ t in a..b, gaussianPDFReal m v t = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Eq. (29)** (`paper.md`, line 538): overlap integral for transmitted bit $+1$,
$P_{+1\text{ flip}} = \int_{-\infty}^{0} p_{+1}(y)\,dy =
\frac{1}{2}\mathrm{erfc}\!\left(\frac{1}{\sigma\sqrt{2}}\right)$. -/
theorem awgn_pos_bit_flip_prob {σ : ℝ} (hσ : 0 < σ) :
    ∫ y in Iic (0 : ℝ), bpskPdf true σ y = (1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hc : 0 < σ * √2 := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume)
    (f := gaussianPDFReal 1 v) 0 (integrable_gaussianPDFReal 1 v).integrableOn
    (a := id) tendsto_id
  have hy : Tendsto (fun y : ℝ ↦ (y - 1) / (σ * √2)) atBot atBot :=
    Tendsto.atBot_div_const hc <| by
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_right (f := fun y : ℝ ↦ y) (l := atBot) (-1) tendsto_id
  have hlim' : Tendsto (fun y : ℝ ↦ ∫ t in y..0, gaussianPDFReal 1 v t) atBot
      (𝓝 ((1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)))) := by
    have h := ((tendsto_const_nhds (x := TauCeti.Real.erf ((0 - 1) / (σ * √2))) (f := atBot)).sub
      (TauCeti.Real.tendsto_erf_atBot.comp hy)).div_const 2
    have htarget : (TauCeti.Real.erf ((0 - 1) / (σ * √2)) - -1) / 2 =
        (1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)) := by
      simp only [zero_sub, neg_div, TauCeti.Real.erf_neg, TauCeti.Real.erfc_def]
      ring
    rw [htarget] at h
    exact h.congr fun y ↦ (intervalIntegral_gaussianPDFReal_sq 1 hσ y 0).symm
  change ∫ y in Iic (0 : ℝ), gaussianPDFReal 1 v y = _
  exact tendsto_nhds_unique hlim hlim'

/-- **Eq. (30)** (`paper.md`, line 544): overlap integral for transmitted bit $-1$,
$P_{-1\text{ flip}} = \int_{0}^{\infty} p_{-1}(y)\,dy =
\frac{1}{2}\mathrm{erfc}\!\left(\frac{1}{\sigma\sqrt{2}}\right)$. -/
theorem awgn_neg_bit_flip_prob {σ : ℝ} (hσ : 0 < σ) :
    ∫ y in Ioi (0 : ℝ), bpskPdf false σ y = (1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hc : 0 < σ * √2 := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
    (f := gaussianPDFReal (-1) v) 0 (integrable_gaussianPDFReal (-1) v).integrableOn
    (b := id) tendsto_id
  have hy : Tendsto (fun y : ℝ ↦ (y - (-1)) / (σ * √2)) atTop atTop :=
    Tendsto.atTop_div_const hc <| by
      simpa [sub_neg_eq_add] using
        tendsto_atTop_add_const_right (f := fun y : ℝ ↦ y) (l := atTop) 1 tendsto_id
  have hlim' : Tendsto (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, gaussianPDFReal (-1) v t)
      atTop (𝓝 ((1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)))) := by
    have h := ((TauCeti.Real.tendsto_erf_atTop.comp hy).sub
      (tendsto_const_nhds (x := TauCeti.Real.erf ((0 - (-1)) / (σ * √2))) (f := atTop))).div_const 2
    have htarget : (1 - TauCeti.Real.erf ((0 - (-1)) / (σ * √2))) / 2 =
        (1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)) := by
      simp only [sub_neg_eq_add, zero_add, TauCeti.Real.erfc_def]
      ring
    rw [htarget] at h
    exact h.congr fun y ↦ (intervalIntegral_gaussianPDFReal_sq (-1) hσ 0 y).symm
  change ∫ y in Ioi (0 : ℝ), gaussianPDFReal (-1) v y = _
  exact tendsto_nhds_unique hlim hlim'

/-- **Eq. (31) and repaired Eq. (32)** (`paper.md`, lines 550–557): for equiprobable BPSK bits
$\pm 1$ under $\mathcal{N}(0, \sigma^2)$ noise ($\sigma > 0$), the total bit-flip probability is
$P_e(\sigma) = \frac{1}{2} P_{+1\text{ flip}} + \frac{1}{2} P_{-1\text{ flip}} =
\frac{1}{2}\mathrm{erfc}\!\left(\frac{1}{\sigma\sqrt{2}}\right)$. -/
theorem awgn_total_flip_prob {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * (∫ y in Iic (0 : ℝ), bpskPdf true σ y) +
      (1 / 2 : ℝ) * (∫ y in Ioi (0 : ℝ), bpskPdf false σ y) = awgnFlipProb σ := by
  rw [awgn_pos_bit_flip_prob hσ, awgn_neg_bit_flip_prob hσ, awgnFlipProb]
  ring

/-- **Disproof of literal Eq. (32)** (`paper.md`, line 557): for every $\sigma > 0$, the exact
average $\frac{1}{2} P_{+1\text{ flip}} + \frac{1}{2} P_{-1\text{ flip}}$ equals
$\frac{1}{2}\mathrm{erfc}(1/(\sigma\sqrt{2}))$ and is strictly smaller than
$\mathrm{erfc}(1/(\sigma\sqrt{2}))$ (refuting the dropped factor of $1/2$ in Eq. (32)). -/
theorem eq32_literal_disproof {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * (∫ y in Iic (0 : ℝ), bpskPdf true σ y) +
      (1 / 2 : ℝ) * (∫ y in Ioi (0 : ℝ), bpskPdf false σ y) ≠
      TauCeti.Real.erfc (1 / (σ * √2)) := by
  rw [awgn_total_flip_prob hσ, awgnFlipProb]
  have hpos : 0 < TauCeti.Real.erfc (1 / (σ * √2)) := TauCeti.Real.erfc_pos _
  linarith

/-- For $\sigma > 0$, `awgnFlipProb σ` lies strictly in $(0, 1 / 2)$. -/
theorem awgnFlipProb_mem_Ioo {σ : ℝ} (hσ : 0 < σ) :
    0 < awgnFlipProb σ ∧ awgnFlipProb σ < 1 / 2 := by
  rw [awgnFlipProb]
  have hpos : 0 < 1 / (σ * √2) := by positivity
  have hlt1 : TauCeti.Real.erfc (1 / (σ * √2)) < 1 :=
    lt_of_lt_of_eq (TauCeti.Real.strictAnti_erfc hpos) TauCeti.Real.erfc_zero
  exact ⟨mul_pos (by norm_num) (TauCeti.Real.erfc_pos _), by linarith⟩

/-- `awgnFlipProb` is strictly increasing in the noise standard deviation $\sigma > 0$. -/
theorem strictMonoOn_awgnFlipProb : StrictMonoOn awgnFlipProb (Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  rw [awgnFlipProb, awgnFlipProb]
  have harg : 1 / (σ₂ * √2) < 1 / (σ₁ * √2) :=
    one_div_lt_one_div_of_lt (mul_pos hσ₁ (Real.sqrt_pos.mpr zero_lt_two))
      (mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr zero_lt_two))
  linarith [TauCeti.Real.strictAnti_erfc harg]

/-- As $\sigma \to \infty$, the BPSK-AWGN flip probability converges to $1 / 2$. -/
theorem tendsto_awgnFlipProb_atTop :
    Tendsto awgnFlipProb atTop (𝓝 (1 / 2 : ℝ)) := by
  have harg : Tendsto (fun σ : ℝ ↦ 1 / (σ * √2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun σ : ℝ ↦ σ * √2) atTop atTop :=
      Tendsto.atTop_mul_const (Real.sqrt_pos.mpr zero_lt_two) tendsto_id
    exact tendsto_const_nhds.div_atTop hmul
  have herfc : Tendsto (fun σ : ℝ ↦ TauCeti.Real.erfc (1 / (σ * √2))) atTop (𝓝 1) := by
    have hcomp := (TauCeti.Real.continuous_erfc.tendsto 0).comp harg
    rw [TauCeti.Real.erfc_zero] at hcomp
    exact hcomp
  have hfun : awgnFlipProb = fun σ : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (1 / (σ * √2)) :=
    funext fun _ ↦ rfl
  rw [hfun]
  simpa using herfc.const_mul (1 / 2 : ℝ)

/-- **$\sigma \leftrightarrow \epsilon$ Calibration (Exact Flip Probability)**: for every target
error probability $\epsilon \in (0, 1 / 2)$, there exists a unique $\sigma > 0$ solving
$P_e(\sigma) = \frac{1}{2}\mathrm{erfc}(1 / (\sigma \sqrt{2})) = \epsilon$. -/
theorem existsUnique_sigma_awgnFlipProb {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ∃! σ : ℝ, 0 < σ ∧ awgnFlipProb σ = ε := by
  have hy : 1 - 2 * ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy' : 1 - 2 * ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hinv_pos : 0 < Real.erfInv (1 - 2 * ε) := Real.erfInv_pos_iff.mpr hy
  set σ₀ := 1 / (Real.erfInv (1 - 2 * ε) * √2)
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hσ₀_eq : awgnFlipProb σ₀ = ε := by
    rw [awgnFlipProb]
    have harg : 1 / (σ₀ * √2) = Real.erfInv (1 - 2 * ε) := by
      have hsq2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      dsimp [σ₀]
      field_simp [hinv_pos.ne', hsq2]
    rw [harg, TauCeti.Real.erfc_def, Real.erf_erfInv hy']
    ring
  refine ⟨σ₀, ⟨hσ₀_pos, hσ₀_eq⟩, ?_⟩
  rintro σ ⟨hσ_pos, hσ_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictMonoOn_awgnFlipProb hσ_pos hσ₀_pos hlt
    linarith
  · have := strictMonoOn_awgnFlipProb hσ₀_pos hσ_pos hgt
    linarith

/-- **$\sigma \leftrightarrow \epsilon$ Calibration (Paper Eq., line 816)**: for every
$\epsilon \in (0, 1)$, there exists a unique $\sigma > 0$ solving
$\mathrm{erfc}(1 / (\sigma \sqrt{2})) = \epsilon$. -/
theorem existsUnique_sigma_erfc_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃! σ : ℝ, 0 < σ ∧ TauCeti.Real.erfc (1 / (σ * √2)) = ε := by
  have heq : ∀ σ : ℝ, TauCeti.Real.erfc (1 / (σ * √2)) = ε ↔ awgnFlipProb σ = ε / 2 := fun σ ↦ by
    rw [awgnFlipProb]
    constructor <;> intro h <;> linarith
  simp_rw [heq]
  exact existsUnique_sigma_awgnFlipProb (by linarith) (by linarith)

/-! ### 4. Expected number of erased or flipped channels (Eqs. (10), (34), (35)) -/

/-- Under $N$ independent Bernoulli($p$) channel-error events (e.g., BEC with $p = \epsilon$ or
BPSK-AWGN with $p = P_e(\sigma)$), the expected number of affected coordinates equals $N \cdot p$
(`paper.md`, Eqs. (10), (34), (35)). -/
theorem expected_affected_channels (N : ℕ) (p : ℝ) :
    ∑ S : Finset (Fin N),
      (S.card : ℝ) * (p ^ S.card * (1 - p) ^ (N - S.card)) = (N : ℝ) * p := by
  induction N with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv]
    simp
  | succ N ih =>
    have hsplit : ∀ f : Finset (Fin (N + 1)) → ℝ,
        ∑ S : Finset (Fin (N + 1)), f S =
          (∑ T : Finset (Fin N), f (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)) +
          (∑ T : Finset (Fin N),
            f (insert (Fin.last N) (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩))) := by
      intro f
      let emb : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective N⟩
      have hlast_notMem : ∀ T : Finset (Fin N), Fin.last N ∉ T.map emb := fun T hmem ↦ by
        rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
        exact (Fin.castSucc_lt_last i).ne hi
      let e : Finset (Fin N) ⊕ Finset (Fin N) ≃ Finset (Fin (N + 1)) :=
        { toFun := Sum.elim (fun T ↦ T.map emb) (fun T ↦ insert (Fin.last N) (T.map emb))
          invFun := fun S ↦
            if Fin.last N ∈ S then
              Sum.inr (Finset.univ.filter fun i : Fin N ↦ i.castSucc ∈ S)
            else
              Sum.inl (Finset.univ.filter fun i : Fin N ↦ i.castSucc ∈ S)
          left_inv := fun s ↦ by
            cases s with
            | inl T =>
              simp only [Sum.elim_inl, hlast_notMem T, ↓reduceIte, Sum.inl.injEq]
              ext i
              simp [emb]
            | inr T =>
              simp only [Sum.elim_inr, Finset.mem_insert_self, ↓reduceIte, Sum.inr.injEq]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_map, emb, Function.Embedding.coeFn_mk]
              constructor
              · rintro (hlast | ⟨j, hj, hjeq⟩)
                · exact ((Fin.castSucc_lt_last i).ne hlast).elim
                · rwa [← Fin.castSucc_injective N hjeq]
              · intro hi
                exact Or.inr ⟨i, hi, rfl⟩
          right_inv := fun S ↦ by
            by_cases hmem : Fin.last N ∈ S
            · simp only [hmem, ↓reduceIte, Sum.elim_inr]
              ext x
              simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, emb, Function.Embedding.coeFn_mk]
              refine Fin.lastCases ?_ (fun i ↦ ?_) x
              · simp [hmem]
              · constructor
                · rintro (hl | ⟨j, hj, hjeq⟩)
                  · exact ((Fin.castSucc_lt_last i).ne hl).elim
                  · rwa [← Fin.castSucc_injective N hjeq]
                · intro hi
                  exact Or.inr ⟨i, hi, rfl⟩
            · simp only [hmem, ↓reduceIte, Sum.elim_inl]
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
                Function.Embedding.coeFn_mk]
              refine Fin.lastCases ?_ (fun i ↦ ?_) x
              · simp only [hmem, iff_false, not_exists, not_and]
                intro j _
                exact (Fin.castSucc_lt_last j).ne
              · constructor
                · rintro ⟨j, hj, hjeq⟩
                  rwa [← Fin.castSucc_injective N hjeq]
                · intro hi
                  exact ⟨i, hi, rfl⟩ }
      rw [← e.sum_comp, Fintype.sum_sum_type]
      rfl
    have hprob_sum : ∑ T : Finset (Fin N), p ^ T.card * (1 - p) ^ (N - T.card) = 1 := by
      have hbin := add_pow p (1 - p) N
      rw [add_sub_cancel, one_pow] at hbin
      have hcard_sum :
          ∑ T : Finset (Fin N), p ^ T.card * (1 - p) ^ (N - T.card) =
            ∑ k ∈ Finset.range (N + 1),
              (N.choose k : ℝ) * (p ^ k * (1 - p) ^ (N - k)) := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Finset (Fin N))))
          (t := Finset.range (N + 1))
          (g := fun T : Finset (Fin N) ↦ T.card)
          (f := fun T : Finset (Fin N) ↦ p ^ T.card * (1 - p) ^ (N - T.card))
          (fun T _ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (by simp))))
        rw [← hfib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconst : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = k),
            p ^ T.card * (1 - p) ^ (N - T.card) = p ^ k * (1 - p) ^ (N - k) := by
          intro T hT
          rw [(Finset.mem_filter.mp hT).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hpowcard :
            (Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = k)).card = N.choose k := by
          have hpow : Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card = k) =
              Finset.powersetCard k (Finset.univ : Finset (Fin N)) := by
            ext T
            simp [Finset.mem_powersetCard]
          rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hpowcard]
      rw [hcard_sum]
      refine Eq.trans ?_ hbin.symm
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    have hlast_notMem : ∀ T : Finset (Fin N),
        Fin.last N ∉ T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩ := fun T hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
      exact (Fin.castSucc_lt_last i).ne hi
    have h1 :
        ∑ T : Finset (Fin N),
          ((T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩).card : ℝ) *
            (p ^ (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩).card *
              (1 - p) ^ (N + 1 - (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩).card)) =
          (1 - p) * ((N : ℝ) * p) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hle : T.card ≤ N := (Finset.card_le_univ T).trans_eq (by simp)
      have hsub : N + 1 - T.card = (N - T.card) + 1 := by omega
      rw [Finset.card_map, hsub, pow_succ]
      ring
    have h2 :
        ∑ T : Finset (Fin N),
          ((insert (Fin.last N)
              (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)).card : ℝ) *
            (p ^ (insert (Fin.last N)
                (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)).card *
              (1 - p) ^ (N + 1 - (insert (Fin.last N)
                (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)).card)) =
          p * ((N : ℝ) * p + 1) := by
      have hterm : ∀ T : Finset (Fin N),
          ((insert (Fin.last N)
              (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)).card : ℝ) *
            (p ^ (insert (Fin.last N)
                (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)).card *
              (1 - p) ^ (N + 1 - (insert (Fin.last N)
                (T.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩)).card)) =
            p * ((T.card : ℝ) * (p ^ T.card * (1 - p) ^ (N - T.card))) +
            p * (p ^ T.card * (1 - p) ^ (N - T.card)) := fun T ↦ by
        rw [Finset.card_insert_of_notMem (hlast_notMem T), Finset.card_map,
          Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ih, hprob_sum]
      ring
    rw [h1, h2, Nat.cast_add, Nat.cast_one]
    ring

end Papers.arxiv_2507_19695
