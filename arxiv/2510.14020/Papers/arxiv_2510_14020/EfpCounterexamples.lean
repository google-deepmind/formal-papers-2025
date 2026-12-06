module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Shenoy, "The discrete renewal theorem
   with bounded interevent times", arXiv:2510.14020 (v1), https://arxiv.org/abs/2510.14020, DOI:
   https://doi.org/10.1017/mag.2023.73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14020.Background
public import Papers.arxiv_2510_14020.PeriodicCounterexamples

import Mathlib.Analysis.PSeries
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Unbounded-Support Counterexamples and Boundary Witnesses for Discrete Renewal

This module formalizes the unbounded-support counterexample (`periodicEvenGeom*`), universal
aperiodicity refutation (`not_erdos_feller_pollard_without_aperiodicity`), constant-unit witness
(`constantOne*`), heavy-tailed infinite-mean witness (`heavyTail*`), and periodic infinite-mean
witness (`periodicEvenHeavyTail*`) on canonical product spaces
(`Papers.«arxiv-2510.14020».pmfProductMeasure`).

## Main declarations

* `Papers.«arxiv-2510.14020».periodicEvenGeomPMF`,
  `Papers.«arxiv-2510.14020».periodicEvenGeomMeasure`,
  `Papers.«arxiv-2510.14020».periodicEvenGeomJump`,
  `Papers.«arxiv-2510.14020».erratum_efp_periodic`,
  `Papers.«arxiv-2510.14020».not_erdos_feller_pollard_without_aperiodicity`: unbounded period-`2`
  geometric counterexample (`f_{2m} = 2^{-m}`, `𝔼[X₀] = 4`) refuting the unguarded
  Erdős–Feller–Pollard limit claim (`3.Background_and_History.tex`, lines 1--5).
* `Papers.«arxiv-2510.14020».constantOnePMF`, `Papers.«arxiv-2510.14020».constantOneMeasure`,
  `Papers.«arxiv-2510.14020».constantOneJump`, `Papers.«arxiv-2510.14020».renewalProb_constantOne`:
  constant-`1` renewal witness (`2.Convergence.tex`, lines 11--12).
* `Papers.«arxiv-2510.14020».heavyTailPMF`, `Papers.«arxiv-2510.14020».heavyTailMeasure`,
  `Papers.«arxiv-2510.14020».heavyTailJump`,
  `Papers.«arxiv-2510.14020».heavyTail_jumpMeanENN_eq_top`,
  `Papers.«arxiv-2510.14020».heavyTail_tendsto_zero`: heavy-tailed infinite-mean aperiodic witness
  (`fⱼ = (j * (j + 1))⁻¹`, `uₙ → 0`).
* `Papers.«arxiv-2510.14020».periodicEvenHeavyTailPMF`,
  `Papers.«arxiv-2510.14020».periodicEvenHeavyTailMeasure`,
  `Papers.«arxiv-2510.14020».periodicEvenHeavyTailJump`,
  `Papers.«arxiv-2510.14020».not_isAperiodicJump_periodicEvenHeavyTail`,
  `Papers.«arxiv-2510.14020».periodicEvenHeavyTail_jumpMeanENN_eq_top`,
  `Papers.«arxiv-2510.14020».periodicEvenHeavyTail_tendsto_zero`,
  `Papers.«arxiv-2510.14020».periodicEvenHeavyTail_witness`: periodic (`f_{2m} = (m * (m + 1))⁻¹`,
  `f_{2m+1} = 0`) infinite-mean witness showing `uₙ → 0` holds without `IsAperiodicJump`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2510_14020

section PeriodicEvenGeom

private lemma hasSum_periodicEvenGeom_aux :
    HasSum (fun j : ℕ ↦ if Even j ∧ 0 < j then ((2 : ℝ≥0∞)⁻¹) ^ (j / 2) else 0) 1 := by
  refine CompleteLattice.summable.hasSum_iff.2 ?_
  let f : ℕ → ℕ := fun k ↦ 2 * (k + 1)
  have hfinj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
  have hsupp : Function.support
      (fun j : ℕ ↦ if Even j ∧ 0 < j then ((2 : ℝ≥0∞)⁻¹) ^ (j / 2) else 0) ⊆
        Set.range f := by
    intro j hj
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
    rcases hj with ⟨⟨⟨m, hm⟩, _⟩, _⟩
    exact ⟨m - 1, by dsimp [f]; omega⟩
  rw [← Function.Injective.tsum_eq hfinj hsupp]
  have heq : ∀ k : ℕ,
      (if Even (f k) ∧ 0 < f k then ((2 : ℝ≥0∞)⁻¹) ^ (f k / 2) else 0) =
        ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦ by
    have hev : Even (f k) ∧ 0 < f k := ⟨⟨k + 1, by dsimp [f]; omega⟩, by dsimp [f]; omega⟩
    rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hev))]
    congr 1; dsimp [f]; omega
  simp_rw [heq, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Geometric probability mass function supported on positive even integers, with
`p (2 * m) = 2⁻¹ ^ m` for `m ≥ 1`. -/
@[nolint defsWithUnderscore]
def periodicEvenGeomPMF : PMF ℕ :=
  ⟨fun j ↦ if Even j ∧ 0 < j then ((2 : ℝ≥0∞)⁻¹) ^ (j / 2) else 0, hasSum_periodicEvenGeom_aux⟩

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicEvenGeomPMF`. -/
theorem periodicEvenGeomPMF_apply (j : ℕ) :
    periodicEvenGeomPMF j = if Even j ∧ 0 < j then ((2 : ℝ≥0∞)⁻¹) ^ (j / 2) else 0 := (rfl)

/-- Canonical product probability measure for i.i.d. geometric jumps on positive even integers. -/
@[nolint defsWithUnderscore]
def periodicEvenGeomMeasure : Measure (ℕ → ℕ) := pmfProductMeasure periodicEvenGeomPMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicEvenGeomMeasure`. -/
theorem periodicEvenGeomMeasure_def :
    periodicEvenGeomMeasure = pmfProductMeasure periodicEvenGeomPMF := (rfl)

/-- `periodicEvenGeomMeasure` is a probability measure. -/
instance isProbabilityMeasure_periodicEvenGeomMeasure :
    IsProbabilityMeasure periodicEvenGeomMeasure := by
  rw [periodicEvenGeomMeasure_def]; infer_instance

/-- The `n`-th jump of the geometric positive-even renewal process. -/
@[nolint defsWithUnderscore]
def periodicEvenGeomJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicEvenGeomJump`. -/
theorem periodicEvenGeomJump_def (n : ℕ) (w : ℕ → ℕ) : periodicEvenGeomJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicEvenGeomJump`. -/
@[simp]
theorem periodicEvenGeomJump_apply (n : ℕ) (w : ℕ → ℕ) : periodicEvenGeomJump n w = w n := (rfl)

/-- Measurability of the `n`-th geometric positive-even jump coordinate. -/
@[fun_prop]
theorem measurable_periodicEvenGeomJump (n : ℕ) : Measurable (periodicEvenGeomJump n) :=
  measurable_pi_apply n

/-- The geometric positive-even jump lengths are mutually independent under
`periodicEvenGeomMeasure`. -/
theorem iIndepFun_periodicEvenGeomJump :
    iIndepFun periodicEvenGeomJump periodicEvenGeomMeasure :=
  iIndepFun_eval_pmfProductMeasure periodicEvenGeomPMF

/-- Any two geometric positive-even jump lengths are identically distributed under
`periodicEvenGeomMeasure`. -/
theorem identDistrib_periodicEvenGeomJump (n m : ℕ) :
    IdentDistrib (periodicEvenGeomJump n) (periodicEvenGeomJump m)
      periodicEvenGeomMeasure periodicEvenGeomMeasure :=
  identDistrib_eval_pmfProductMeasure periodicEvenGeomPMF n m

/-- The geometric positive-even jump vanishes with probability `0`. -/
theorem periodicEvenGeom_zero_prob :
    periodicEvenGeomMeasure {w : ℕ → ℕ | periodicEvenGeomJump 0 w = 0} = 0 :=
  pmfProductMeasure_eval_zero_eq_zero (p := periodicEvenGeomPMF)
    (by simp [periodicEvenGeomPMF_apply])

/-- Single-jump probability of the geometric positive-even process: `(1 / 2) ^ (j / 2)` for
positive even `j` and `0` otherwise. -/
theorem jumpProb_periodicEvenGeom (j : ℕ) :
    jumpProb periodicEvenGeomMeasure periodicEvenGeomJump j =
      if Even j ∧ 0 < j then (1 / 2 : ℝ) ^ (j / 2) else 0 := by
  change jumpProb (pmfProductMeasure periodicEvenGeomPMF) (fun n w ↦ w n) j = _
  rw [jumpProb_pmfProductMeasure, periodicEvenGeomPMF_apply]
  split_ifs <;> simp [one_div]

/-- The geometric positive-even jump distribution does not have bounded support. -/
theorem not_hasBoundedJumpSupport_periodicEvenGeom (S : ℕ) :
    ¬ HasBoundedJumpSupport periodicEvenGeomMeasure periodicEvenGeomJump S := by
  intro hbdd
  have h0 : jumpProb periodicEvenGeomMeasure periodicEvenGeomJump (2 * (S + 1)) = 0 :=
    hasBoundedJumpSupport_iff.1 hbdd (2 * (S + 1)) (by omega)
  have hpos : 0 < jumpProb periodicEvenGeomMeasure periodicEvenGeomJump (2 * (S + 1)) := by
    have hev : Even (2 * (S + 1)) ∧ 0 < 2 * (S + 1) := ⟨⟨S + 1, by omega⟩, by omega⟩
    rw [jumpProb_periodicEvenGeom, ite_eq_left_iff.2 (fun h ↦ False.elim (h hev))]
    positivity
  linarith

/-- The geometric positive-even jump distribution is not aperiodic. -/
theorem not_isAperiodicJump_periodicEvenGeom :
    ¬ IsAperiodicJump periodicEvenGeomMeasure periodicEvenGeomJump := by
  refine not_isAperiodicJump_of_even fun j hj ↦ ?_
  rw [jumpProb_periodicEvenGeom] at hj
  split_ifs at hj with hev
  · exact hev.1
  · linarith

private lemma ae_pos_even_periodicEvenGeom :
    ∀ᵐ w ∂periodicEvenGeomMeasure, ∀ k : ℕ,
      Even (periodicEvenGeomJump k w) ∧ 0 < periodicEvenGeomJump k w := by
  rw [periodicEvenGeomMeasure_def]
  simpa [periodicEvenGeomJump_def] using
    ae_forall_jump_mem_of_pmf (p := periodicEvenGeomPMF)
      (s := {j : ℕ | Even j ∧ 0 < j}) fun j hj ↦ by
        simp only [Set.mem_ofPred_eq] at hj
        simp [periodicEvenGeomPMF_apply, hj]

/-- Renewal probability of the geometric positive-even process vanishes at every odd square. -/
theorem renewalProb_periodicEvenGeom_odd (k : ℕ) :
    renewalProb periodicEvenGeomMeasure periodicEvenGeomJump (2 * k + 1) = 0 :=
  renewalProb_odd_eq_zero_of_ae_even (ae_pos_even_periodicEvenGeom.mono fun _ hw m ↦ (hw m).1) k

private lemma hasSum_periodicEvenGeom_mean_real :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (periodicEvenGeomPMF j).toReal) 4 := by
  have hgeom : HasSum (fun m : ℕ ↦ (2 : ℝ) * ((m : ℝ) * (2 : ℝ)⁻¹ ^ m)) 4 := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)).mul_left 2
    convert h using 1; norm_num
  let f : ℕ → ℕ := fun m ↦ 2 * m
  have hfinj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
  have hzero : ∀ j ∉ Set.range f, (j : ℝ) * (periodicEvenGeomPMF j).toReal = 0 := by
    intro j hj
    have hnot : ¬ (Even j ∧ 0 < j) := fun ⟨⟨m, hm⟩, _⟩ ↦ hj ⟨m, by dsimp [f]; omega⟩
    simp [periodicEvenGeomPMF_apply, hnot]
  rw [← Function.Injective.hasSum_iff hfinj hzero]
  refine hgeom.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def]
  cases m with
  | zero => simp [f]
  | succ k =>
    have hev : Even (f (k + 1)) ∧ 0 < f (k + 1) :=
      ⟨⟨k + 1, by dsimp [f]; omega⟩, by dsimp [f]; omega⟩
    rw [periodicEvenGeomPMF_apply, ite_eq_left_iff.2 (fun h ↦ False.elim (h hev)),
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      show f (k + 1) / 2 = k + 1 by dsimp [f]; omega]
    dsimp [f]; push_cast; ring

/-- Extended mean of the geometric positive-even jump distribution: `4`. -/
theorem jumpMeanENN_periodicEvenGeom :
    jumpMeanENN periodicEvenGeomMeasure periodicEvenGeomJump = 4 := by
  change jumpMeanENN (pmfProductMeasure periodicEvenGeomPMF) (fun n w ↦ w n) = 4
  rw [jumpMeanENN_pmfProductMeasure]
  have hterm (j : ℕ) : (j : ℝ≥0∞) * periodicEvenGeomPMF j =
      ENNReal.ofReal ((j : ℝ) * (periodicEvenGeomPMF j).toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (periodicEvenGeomPMF.apply_ne_top j)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg)
    hasSum_periodicEvenGeom_mean_real.summable, hasSum_periodicEvenGeom_mean_real.tsum_eq]
  norm_num

/-- Integrability of the real-valued geometric positive-even jump length. -/
theorem integrable_periodicEvenGeom :
    Integrable (fun w : ℕ → ℕ ↦ (periodicEvenGeomJump 0 w : ℝ)) periodicEvenGeomMeasure := by
  refine ⟨(measurable_from_top.comp (measurable_periodicEvenGeomJump 0)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlin : (∫⁻ w : ℕ → ℕ, ‖(periodicEvenGeomJump 0 w : ℝ)‖ₑ ∂periodicEvenGeomMeasure) =
      jumpMeanENN periodicEvenGeomMeasure periodicEvenGeomJump := by
    rw [jumpMeanENN_def]
    exact lintegral_congr fun w ↦ by simp
  rw [hlin, jumpMeanENN_periodicEvenGeom]
  norm_num

/-- Expected value of a single geometric positive-even jump: `4`. -/
theorem integral_periodicEvenGeom :
    ∫ w : ℕ → ℕ, (periodicEvenGeomJump 0 w : ℝ) ∂periodicEvenGeomMeasure = 4 := by
  rw [← jumpMeanENN_toReal_eq_integral integrable_periodicEvenGeom, jumpMeanENN_periodicEvenGeom]
  norm_num

/-- Along even squares, the renewal probability of the geometric positive-even process converges to
`1 / 2`. -/
theorem tendsto_renewalProb_periodicEvenGeom_even :
    Tendsto (fun k ↦ renewalProb periodicEvenGeomMeasure periodicEvenGeomJump (2 * k)) atTop
      (𝓝 (1 / 2)) := by
  have hj2 : 0 < jumpProb periodicEvenGeomMeasure periodicEvenGeomJump 2 := by
    rw [jumpProb_periodicEvenGeom]; norm_num
  rw [jumpProb_def, Measure.real_def, ENNReal.toReal_pos_iff] at hj2
  have hlim := tendsto_renewalProb_even_of_span_two iIndepFun_periodicEvenGeomJump
    (fun n ↦ identDistrib_periodicEvenGeomJump n 0) periodicEvenGeom_zero_prob
    (ae_pos_even_periodicEvenGeom.mono fun _ hw ↦ (hw 0).1) hj2.1
  rw [jumpMeanENN_periodicEvenGeom] at hlim
  convert hlim using 2; norm_num

/-- Disproof of the literal unbounded-support Erdős–Feller–Pollard limit claim without an
aperiodicity hypothesis: the geometric positive-even process satisfies independence, identical
distribution, positivity, unbounded jump support (`∀ S, ¬ HasBoundedJumpSupport _ _ S`), and
finite mean (`jumpMeanENN ≠ ⊤`), yet `renewalProb` vanishes on odd indices and tends to `1 / 2`
on even indices, so it has no limit (and converges neither to `0` nor to `1 / 𝔼[X₀]`). -/
theorem erratum_efp_periodic :
    iIndepFun periodicEvenGeomJump periodicEvenGeomMeasure ∧
      (∀ n, IdentDistrib (periodicEvenGeomJump n) (periodicEvenGeomJump 0)
        periodicEvenGeomMeasure periodicEvenGeomMeasure) ∧
      periodicEvenGeomMeasure {w : ℕ → ℕ | periodicEvenGeomJump 0 w = 0} = 0 ∧
      (∀ S : ℕ, ¬ HasBoundedJumpSupport periodicEvenGeomMeasure periodicEvenGeomJump S) ∧
      jumpMeanENN periodicEvenGeomMeasure periodicEvenGeomJump ≠ ⊤ ∧
      0 < ((jumpMeanENN periodicEvenGeomMeasure periodicEvenGeomJump)⁻¹).toReal ∧
      ¬ Tendsto (renewalProb periodicEvenGeomMeasure periodicEvenGeomJump) atTop (𝓝 0) ∧
      ¬ Tendsto (renewalProb periodicEvenGeomMeasure periodicEvenGeomJump) atTop
          (𝓝 (1 / ∫ w : ℕ → ℕ,
            (periodicEvenGeomJump 0 w : ℝ) ∂periodicEvenGeomMeasure)) ∧
      ¬ ∃ L : ℝ, Tendsto (renewalProb periodicEvenGeomMeasure periodicEvenGeomJump)
          atTop (𝓝 L) := by
  have hne : jumpMeanENN periodicEvenGeomMeasure periodicEvenGeomJump ≠ ⊤ := by
    rw [jumpMeanENN_periodicEvenGeom]; norm_num
  have hpos_inv : 0 < ((jumpMeanENN periodicEvenGeomMeasure periodicEvenGeomJump)⁻¹).toReal := by
    rw [jumpMeanENN_periodicEvenGeom]; norm_num
  have hno : ¬ ∃ L : ℝ, Tendsto (renewalProb periodicEvenGeomMeasure periodicEvenGeomJump)
      atTop (𝓝 L) := by
    refine not_exists_tendsto_of_even_odd (L₁ := 1 / 2) (L₂ := 0) (by norm_num)
      tendsto_renewalProb_periodicEvenGeom_even ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (renewalProb_periodicEvenGeom_odd k).symm)
  refine ⟨iIndepFun_periodicEvenGeomJump, fun n ↦ identDistrib_periodicEvenGeomJump n 0,
    periodicEvenGeom_zero_prob, not_hasBoundedJumpSupport_periodicEvenGeom, hne, hpos_inv,
    fun h ↦ hno ⟨_, h⟩, fun h ↦ hno ⟨_, h⟩, hno⟩

/-- Universally quantified refutation of the unguarded unbounded-support Erdős–Feller–Pollard
convergence claim without aperiodicity: modifying `periodicEvenGeomJump` on the null set where a
coordinate vanishes produces everywhere strictly positive i.i.d. jumps whose renewal sequence has
no real limit. -/
theorem not_erdos_feller_pollard_without_aperiodicity :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℕ),
      iIndepFun X P →
      (∀ k, IdentDistrib (X k) (X 0) P P) →
      (∀ k ω, 0 < X k ω) →
      ∃ L : ℝ, Tendsto (renewalProb P X) atTop (𝓝 L) ∧
        L = ((jumpMeanENN P X)⁻¹).toReal) := by
  intro hclaim
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k w ↦ if w k = 0 then 2 else w k
  have hae_all : ∀ᵐ w ∂periodicEvenGeomMeasure, ∀ k, X k w = periodicEvenGeomJump k w := by
    filter_upwards [ae_pos_even_periodicEvenGeom] with w hw k
    have hpos_k : 0 < w k := (hw k).2
    dsimp only [X]
    rw [periodicEvenGeomJump_apply, ite_eq_right_iff]
    intro h0; omega
  have hX_ae (k : ℕ) : X k =ᵐ[periodicEvenGeomMeasure] periodicEvenGeomJump k :=
    hae_all.mono fun w hw ↦ hw k
  have hX_meas (k : ℕ) : AEMeasurable (X k) periodicEvenGeomMeasure :=
    (measurable_periodicEvenGeomJump k).aemeasurable.congr (hX_ae k).symm
  have hindep : iIndepFun X periodicEvenGeomMeasure :=
    iIndepFun_periodicEvenGeomJump.congr fun k ↦ (hX_ae k).symm
  have hid (k : ℕ) : IdentDistrib (X k) (X 0)
      periodicEvenGeomMeasure periodicEvenGeomMeasure :=
    (IdentDistrib.of_ae_eq (hX_meas k) (hX_ae k)).trans
      ((identDistrib_periodicEvenGeomJump k 0).trans
        (IdentDistrib.of_ae_eq (hX_meas 0) (hX_ae 0)).symm)
  obtain ⟨L, hL, _⟩ := hclaim (ℕ → ℕ) periodicEvenGeomMeasure X hindep hid
    fun k w ↦ by dsimp [X]; split_ifs <;> omega
  have hren : renewalProb periodicEvenGeomMeasure X =
      renewalProb periodicEvenGeomMeasure periodicEvenGeomJump := by
    ext n
    rw [renewalProb_def, renewalProb_def, Measure.real_def, Measure.real_def]
    congr 1
    refine measure_congr (hae_all.mono fun w hw ↦ ?_)
    have hsum_eq (m : ℕ) : jumpSum X m w = jumpSum periodicEvenGeomJump m w := by
      simp only [jumpSum_def]
      exact Finset.sum_congr rfl fun i _ ↦ hw i
    simp only [mem_hitsSquare]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, (hsum_eq m).symm.trans hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, (hsum_eq m).trans hm⟩⟩
  rw [hren] at hL
  exact erratum_efp_periodic.2.2.2.2.2.2.2.2 ⟨L, hL⟩

end PeriodicEvenGeom

section ConstantOne

/-- Point mass distribution concentrated at unit jump size `1`. -/
@[nolint defsWithUnderscore]
def constantOnePMF : PMF ℕ := PMF.pure 1

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».constantOnePMF`. -/
theorem constantOnePMF_apply (j : ℕ) :
    constantOnePMF j = if j = 1 then 1 else 0 := by
  rw [constantOnePMF]
  by_cases hj : j = 1 <;> simp [hj]

/-- Canonical product probability measure for deterministic unit jumps (`X₀ = 1` a.s.). -/
@[nolint defsWithUnderscore]
def constantOneMeasure : Measure (ℕ → ℕ) := pmfProductMeasure constantOnePMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».constantOneMeasure`. -/
theorem constantOneMeasure_def :
    constantOneMeasure = pmfProductMeasure constantOnePMF := (rfl)

/-- `constantOneMeasure` is a probability measure. -/
instance isProbabilityMeasure_constantOneMeasure :
    IsProbabilityMeasure constantOneMeasure := by
  rw [constantOneMeasure_def]; infer_instance

/-- The `n`-th jump of the constant-one renewal process. -/
@[nolint defsWithUnderscore]
def constantOneJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».constantOneJump`. -/
theorem constantOneJump_def (n : ℕ) (w : ℕ → ℕ) : constantOneJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».constantOneJump`. -/
@[simp]
theorem constantOneJump_apply (n : ℕ) (w : ℕ → ℕ) : constantOneJump n w = w n := (rfl)

/-- Measurability of the `n`-th constant-one jump coordinate. -/
@[fun_prop]
theorem measurable_constantOneJump (n : ℕ) : Measurable (constantOneJump n) :=
  measurable_pi_apply n

/-- The constant-one jumps are mutually independent under `constantOneMeasure`. -/
theorem iIndepFun_constantOneJump : iIndepFun constantOneJump constantOneMeasure :=
  iIndepFun_eval_pmfProductMeasure constantOnePMF

/-- Any two constant-one jumps are identically distributed under `constantOneMeasure`. -/
theorem identDistrib_constantOneJump (n m : ℕ) :
    IdentDistrib (constantOneJump n) (constantOneJump m)
      constantOneMeasure constantOneMeasure :=
  identDistrib_eval_pmfProductMeasure constantOnePMF n m

/-- The constant-one jump vanishes with probability `0`. -/
theorem constantOne_zero_prob :
    constantOneMeasure {w : ℕ → ℕ | constantOneJump 0 w = 0} = 0 :=
  pmfProductMeasure_eval_zero_eq_zero (p := constantOnePMF) (by simp [constantOnePMF_apply])

/-- Single-jump probability of the constant-one process: `1` at `1` and `0` elsewhere. -/
theorem jumpProb_constantOne (j : ℕ) :
    jumpProb constantOneMeasure constantOneJump j = if j = 1 then 1 else 0 := by
  change jumpProb (pmfProductMeasure constantOnePMF) (fun n w ↦ w n) j = _
  rw [jumpProb_pmfProductMeasure, constantOnePMF_apply]
  by_cases hj : j = 1 <;> simp [hj]

/-- The constant-one jump distribution has bounded support at most `1`. -/
theorem hasBoundedJumpSupport_constantOne :
    HasBoundedJumpSupport constantOneMeasure constantOneJump 1 := by
  rw [hasBoundedJumpSupport_iff]
  intro j hj
  rw [jumpProb_constantOne, ite_eq_right_iff]
  intro h1; omega

/-- The constant-one jump distribution is aperiodic. -/
theorem isAperiodicJump_constantOne :
    IsAperiodicJump constantOneMeasure constantOneJump :=
  isAperiodicJump_of_pos_one (by rw [jumpProb_constantOne]; norm_num)

/-- Expected value of a single constant-one jump: `1`. -/
theorem integral_constantOne :
    ∫ w : ℕ → ℕ, (constantOneJump 0 w : ℝ) ∂constantOneMeasure = 1 := by
  have hmeas : AEMeasurable (constantOneJump 0) constantOneMeasure :=
    (measurable_constantOneJump 0).aemeasurable
  rw [integral_eq_sum_mul_jumpProb_of_hasBoundedJumpSupport hmeas
    hasBoundedJumpSupport_constantOne]
  norm_num [jumpProb_constantOne]

/-- Renewal probability of the constant-one process is constantly `1`. -/
theorem renewalProb_constantOne (n : ℕ) :
    renewalProb constantOneMeasure constantOneJump n = 1 := by
  have hmem : ∀ᵐ w ∂constantOneMeasure, ∀ k : ℕ, w k ∈ ({1} : Set ℕ) :=
    ae_forall_jump_mem_of_pmf fun j hj ↦ by
      simp [constantOnePMF_apply, show j ≠ 1 by simpa using hj]
  have hmeas : constantOneMeasure (hitsSquare constantOneJump n) = 1 := by
    rw [← measure_univ (μ := constantOneMeasure)]
    refine measure_congr ?_
    filter_upwards [hmem] with w hw
    have hsum (k : ℕ) : jumpSum constantOneJump k w = k := by
      induction k with
      | zero => simp
      | succ k ih => rw [jumpSum_succ, ih, constantOneJump_apply, hw k]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (mem_hitsSquare constantOneJump n w).2 ⟨n, hsum n⟩⟩
  rw [renewalProb_def, Measure.real_def, hmeas, ENNReal.toReal_one]

end ConstantOne

section HeavyTail

private lemma sum_range_heavyTail_real (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℝ) * (k + 2))) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; field_simp; ring

private lemma hasSum_heavyTail_aux :
    HasSum (fun j : ℕ ↦ if 1 ≤ j then ((j * (j + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) 1 := by
  let a : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℝ) * (k + 2))
  have ha_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 1) := by
    simp_rw [a, sum_range_heavyTail_real]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ha_hasSum : HasSum a 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by dsimp [a]; positivity) 1).2 ha_tendsto
  let b : ℕ → ℝ := fun j ↦ if 1 ≤ j then a (j - 1) else 0
  have hb_zero : ∀ j ∉ Set.range Nat.succ, b j = 0 := fun j hj ↦ by
    have hj0 : j = 0 := by by_contra hne; exact hj ⟨j - 1, Nat.succ_pred_eq_of_ne_zero hne⟩
    simp [b, hj0]
  have hb_hasSum : HasSum b 1 :=
    (Function.Injective.hasSum_iff Nat.succ_injective hb_zero).1
      (ha_hasSum.congr_fun fun k ↦ by simp [b])
  refine CompleteLattice.summable.hasSum_iff.2 ?_
  have hterm (j : ℕ) :
      (if 1 ≤ j then ((j * (j + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) = ENNReal.ofReal (b j) := by
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceIte, b, a]
      have hpos_real : (0 : ℝ) < ((j - 1 : ℕ) + 1 : ℝ) * ((j - 1 : ℕ) + 2 : ℝ) := by positivity
      rw [one_div, ENNReal.ofReal_inv_of_pos hpos_real]
      congr 1
      have h1 : ((j - 1 : ℕ) + 1 : ℝ) = j := by exact_mod_cast Nat.sub_add_cancel hj
      have h2 : ((j - 1 : ℕ) + 2 : ℝ) = j + 1 := by
        exact_mod_cast (show j - 1 + 2 = j + 1 by omega)
      rw [← ENNReal.ofReal_natCast, h1, h2, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    · simp [hj, b]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp only [b, a]; split_ifs <;> positivity)
    hb_hasSum.summable, hb_hasSum.tsum_eq, ENNReal.ofReal_one]

/-- Heavy-tailed positive integer probability mass function with `p j = (j * (j + 1))⁻¹` for
`j ≥ 1` and `p 0 = 0`. -/
@[nolint defsWithUnderscore]
def heavyTailPMF : PMF ℕ :=
  ⟨fun j ↦ if 1 ≤ j then ((j * (j + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0, hasSum_heavyTail_aux⟩

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».heavyTailPMF`. -/
theorem heavyTailPMF_apply (j : ℕ) :
    heavyTailPMF j = if 1 ≤ j then ((j * (j + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- Canonical product probability measure for i.i.d. heavy-tailed jumps with law `heavyTailPMF`.
-/
@[nolint defsWithUnderscore]
def heavyTailMeasure : Measure (ℕ → ℕ) := pmfProductMeasure heavyTailPMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».heavyTailMeasure`. -/
theorem heavyTailMeasure_def : heavyTailMeasure = pmfProductMeasure heavyTailPMF := (rfl)

/-- `heavyTailMeasure` is a probability measure. -/
instance isProbabilityMeasure_heavyTailMeasure : IsProbabilityMeasure heavyTailMeasure := by
  rw [heavyTailMeasure_def]; infer_instance

/-- The `n`-th jump of the heavy-tailed renewal process. -/
@[nolint defsWithUnderscore]
def heavyTailJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».heavyTailJump`. -/
theorem heavyTailJump_def (n : ℕ) (w : ℕ → ℕ) : heavyTailJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».heavyTailJump`. -/
@[simp]
theorem heavyTailJump_apply (n : ℕ) (w : ℕ → ℕ) : heavyTailJump n w = w n := (rfl)

/-- Measurability of the `n`-th heavy-tailed jump coordinate. -/
@[fun_prop]
theorem measurable_heavyTailJump (n : ℕ) : Measurable (heavyTailJump n) :=
  measurable_pi_apply n

/-- The heavy-tailed jump lengths are mutually independent under `heavyTailMeasure`. -/
theorem iIndepFun_heavyTailJump : iIndepFun heavyTailJump heavyTailMeasure :=
  iIndepFun_eval_pmfProductMeasure heavyTailPMF

/-- Any two heavy-tailed jump lengths are identically distributed under `heavyTailMeasure`. -/
theorem identDistrib_heavyTailJump (n m : ℕ) :
    IdentDistrib (heavyTailJump n) (heavyTailJump m) heavyTailMeasure heavyTailMeasure :=
  identDistrib_eval_pmfProductMeasure heavyTailPMF n m

/-- The heavy-tailed jump vanishes with probability `0`. -/
theorem heavyTail_zero_prob :
    heavyTailMeasure {w : ℕ → ℕ | heavyTailJump 0 w = 0} = 0 :=
  pmfProductMeasure_eval_zero_eq_zero (p := heavyTailPMF) (by simp [heavyTailPMF_apply])

/-- Single-jump probability of the heavy-tailed process: `(j * (j + 1))⁻¹` for `1 ≤ j` and `0`
at `0`. -/
theorem jumpProb_heavyTail (j : ℕ) :
    jumpProb heavyTailMeasure heavyTailJump j =
      if 1 ≤ j then ((j * (j + 1) : ℕ) : ℝ)⁻¹ else 0 := by
  change jumpProb (pmfProductMeasure heavyTailPMF) (fun n w ↦ w n) j = _
  rw [jumpProb_pmfProductMeasure, heavyTailPMF_apply]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

/-- The heavy-tailed jump distribution is aperiodic (`f₁ = 1 / 2 > 0`). -/
theorem isAperiodicJump_heavyTail : IsAperiodicJump heavyTailMeasure heavyTailJump :=
  isAperiodicJump_of_pos_one (by rw [jumpProb_heavyTail]; norm_num)

/-- The heavy-tailed jump distribution does not have bounded support. -/
theorem not_hasBoundedJumpSupport_heavyTail (S : ℕ) :
    ¬ HasBoundedJumpSupport heavyTailMeasure heavyTailJump S := by
  intro hbdd
  have h0 : jumpProb heavyTailMeasure heavyTailJump (S + 1) = 0 :=
    hasBoundedJumpSupport_iff.1 hbdd (S + 1) (Nat.lt_succ_self S)
  have hpos : 0 < jumpProb heavyTailMeasure heavyTailJump (S + 1) := by
    rw [jumpProb_heavyTail,
      ite_eq_left_iff.2 fun h ↦ absurd (Nat.succ_le_succ (Nat.zero_le S)) h]
    positivity
  linarith

/-- The heavy-tailed jump distribution has infinite extended mean. -/
theorem heavyTail_jumpMeanENN_eq_top :
    jumpMeanENN heavyTailMeasure heavyTailJump = ⊤ := by
  by_contra hne
  change jumpMeanENN (pmfProductMeasure heavyTailPMF) (fun n w ↦ w n) ≠ ⊤ at hne
  rw [jumpMeanENN_pmfProductMeasure] at hne
  have hsum_succ : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ≥0∞) * heavyTailPMF (k + 1)).toReal :=
    (summable_nat_add_iff 1).2 (ENNReal.summable_toReal hne)
  have hsum_inv : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹ := by
    refine hsum_succ.congr fun k ↦ ?_
    rw [heavyTailPMF_apply,
      ite_eq_left_iff.2 fun h ↦ absurd (Nat.succ_le_succ (Nat.zero_le k)) h,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1 hsum_inv)

/-- For the heavy-tailed aperiodic jump process, `renewalProb` converges to `0`. -/
theorem heavyTail_tendsto_zero :
    Tendsto (renewalProb heavyTailMeasure heavyTailJump) atTop (𝓝 0) :=
  erdos_feller_pollard_infinite_mean iIndepFun_heavyTailJump
    (fun n ↦ identDistrib_heavyTailJump n 0) heavyTail_zero_prob heavyTail_jumpMeanENN_eq_top

end HeavyTail

section PeriodicEvenHeavyTail

private lemma hasSum_periodicEvenHeavyTail_aux :
    HasSum
      (fun j : ℕ ↦
        if Even j ∧ 2 ≤ j then (((j / 2) * (j / 2 + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) 1 := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
  have hzero : ∀ j ∉ Set.range (fun m : ℕ ↦ 2 * m),
      (if Even j ∧ 2 ≤ j then (((j / 2) * (j / 2 + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) = 0 := by
    intro j hj
    rw [ite_eq_right_iff]
    rintro ⟨heven, _⟩
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.1 heven
    exact False.elim (hj ⟨m, rfl⟩)
  rw [← Function.Injective.hasSum_iff hinj hzero]
  refine hasSum_heavyTail_aux.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases hm : 1 ≤ m
  · have hcond : Even (2 * m) ∧ 2 ≤ 2 * m := ⟨even_two_mul m, by omega⟩
    rw [ite_eq_left_iff.2 fun h ↦ absurd hcond h, ite_eq_left_iff.2 fun h ↦ absurd hm h,
      Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  · have hm0 : m = 0 := by omega
    simp [hm0]

/-- Periodic (period-`2`) heavy-tailed probability mass function supported on positive even
integers, with `p (2 * m) = (m * (m + 1))⁻¹` for `m ≥ 1`. -/
@[nolint defsWithUnderscore]
def periodicEvenHeavyTailPMF : PMF ℕ :=
  ⟨fun j ↦ if Even j ∧ 2 ≤ j then (((j / 2) * (j / 2 + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0,
    hasSum_periodicEvenHeavyTail_aux⟩

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicEvenHeavyTailPMF`. -/
theorem periodicEvenHeavyTailPMF_apply (j : ℕ) :
    periodicEvenHeavyTailPMF j =
      if Even j ∧ 2 ≤ j then (((j / 2) * (j / 2 + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- Canonical product probability measure for i.i.d. periodic heavy-tailed jumps with law
`periodicEvenHeavyTailPMF`. -/
@[nolint defsWithUnderscore]
def periodicEvenHeavyTailMeasure : Measure (ℕ → ℕ) :=
  pmfProductMeasure periodicEvenHeavyTailPMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicEvenHeavyTailMeasure`. -/
theorem periodicEvenHeavyTailMeasure_def :
    periodicEvenHeavyTailMeasure = pmfProductMeasure periodicEvenHeavyTailPMF := (rfl)

/-- `periodicEvenHeavyTailMeasure` is a probability measure. -/
instance isProbabilityMeasure_periodicEvenHeavyTailMeasure :
    IsProbabilityMeasure periodicEvenHeavyTailMeasure := by
  rw [periodicEvenHeavyTailMeasure_def]; infer_instance

/-- The `n`-th jump of the periodic heavy-tailed renewal process. -/
@[nolint defsWithUnderscore]
def periodicEvenHeavyTailJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicEvenHeavyTailJump`. -/
theorem periodicEvenHeavyTailJump_def (n : ℕ) (w : ℕ → ℕ) :
    periodicEvenHeavyTailJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicEvenHeavyTailJump`. -/
@[simp]
theorem periodicEvenHeavyTailJump_apply (n : ℕ) (w : ℕ → ℕ) :
    periodicEvenHeavyTailJump n w = w n := (rfl)

/-- Measurability of the `n`-th periodic heavy-tailed jump coordinate. -/
@[fun_prop]
theorem measurable_periodicEvenHeavyTailJump (n : ℕ) :
    Measurable (periodicEvenHeavyTailJump n) :=
  measurable_pi_apply n

/-- The periodic heavy-tailed jump lengths are mutually independent under
`periodicEvenHeavyTailMeasure`. -/
theorem iIndepFun_periodicEvenHeavyTailJump :
    iIndepFun periodicEvenHeavyTailJump periodicEvenHeavyTailMeasure :=
  iIndepFun_eval_pmfProductMeasure periodicEvenHeavyTailPMF

/-- Any two periodic heavy-tailed jump lengths are identically distributed under
`periodicEvenHeavyTailMeasure`. -/
theorem identDistrib_periodicEvenHeavyTailJump (n m : ℕ) :
    IdentDistrib (periodicEvenHeavyTailJump n) (periodicEvenHeavyTailJump m)
      periodicEvenHeavyTailMeasure periodicEvenHeavyTailMeasure :=
  identDistrib_eval_pmfProductMeasure periodicEvenHeavyTailPMF n m

/-- The periodic heavy-tailed jump vanishes with probability `0`. -/
theorem periodicEvenHeavyTail_zero_prob :
    periodicEvenHeavyTailMeasure {w : ℕ → ℕ | periodicEvenHeavyTailJump 0 w = 0} = 0 :=
  pmfProductMeasure_eval_zero_eq_zero (p := periodicEvenHeavyTailPMF)
    (by simp [periodicEvenHeavyTailPMF_apply])

/-- Single-jump probability of the periodic heavy-tailed process: `((j / 2) * (j / 2 + 1))⁻¹`
for positive even `j` and `0` otherwise. -/
theorem jumpProb_periodicEvenHeavyTail (j : ℕ) :
    jumpProb periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump j =
      if Even j ∧ 2 ≤ j then (((j / 2) * (j / 2 + 1) : ℕ) : ℝ)⁻¹ else 0 := by
  change jumpProb (pmfProductMeasure periodicEvenHeavyTailPMF) (fun n w ↦ w n) j = _
  rw [jumpProb_pmfProductMeasure, periodicEvenHeavyTailPMF_apply]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

/-- The periodic heavy-tailed jump distribution is not aperiodic (all positive-probability
jumps are even). -/
theorem not_isAperiodicJump_periodicEvenHeavyTail :
    ¬ IsAperiodicJump periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump := by
  refine not_isAperiodicJump_of_even fun j hj ↦ ?_
  rw [jumpProb_periodicEvenHeavyTail] at hj
  split_ifs at hj with h
  · exact h.1
  · linarith

/-- The periodic heavy-tailed jump distribution has infinite extended mean. -/
theorem periodicEvenHeavyTail_jumpMeanENN_eq_top :
    jumpMeanENN periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump = ⊤ := by
  by_contra hne
  change jumpMeanENN (pmfProductMeasure periodicEvenHeavyTailPMF) (fun n w ↦ w n) ≠ ⊤ at hne
  rw [jumpMeanENN_pmfProductMeasure] at hne
  have hsum_all : Summable fun j : ℕ ↦ ((j : ℝ≥0∞) * periodicEvenHeavyTailPMF j).toReal :=
    ENNReal.summable_toReal hne
  have hsum_even :
      Summable fun m : ℕ ↦ (((2 * (m + 1) : ℕ) : ℝ≥0∞) *
        periodicEvenHeavyTailPMF (2 * (m + 1))).toReal :=
    (hsum_all.comp_injective
      (fun a b h ↦ Nat.mul_left_cancel (by norm_num : 0 < 2) h)).comp_injective Nat.succ_injective
  have hsum_inv : Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹ := by
    refine (hsum_even.mul_left (1 / 2 : ℝ)).congr fun m ↦ ?_
    have hcond : Even (2 * (m + 1)) ∧ 2 ≤ 2 * (m + 1) := ⟨even_two_mul (m + 1), by omega⟩
    rw [periodicEvenHeavyTailPMF_apply, ite_eq_left_iff.2 fun h ↦ absurd hcond h,
      Nat.mul_div_cancel_left (m + 1) (by norm_num : 0 < 2),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1 hsum_inv)

/-- For the periodic heavy-tailed infinite-mean jump process, `renewalProb` still converges to
`0` even though `¬ IsAperiodicJump`. -/
theorem periodicEvenHeavyTail_tendsto_zero :
    Tendsto (renewalProb periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump) atTop (𝓝 0) :=
  erdos_feller_pollard_infinite_mean iIndepFun_periodicEvenHeavyTailJump
    (fun n ↦ identDistrib_periodicEvenHeavyTailJump n 0)
    periodicEvenHeavyTail_zero_prob periodicEvenHeavyTail_jumpMeanENN_eq_top

/-- Unconditional joint witness of a periodic infinite-mean jump process satisfying `uₙ → 0`
(`¬ IsAperiodicJump`, `jumpMeanENN = ⊤`, and `Tendsto renewalProb atTop (𝓝 0)`). -/
theorem periodicEvenHeavyTail_witness :
    iIndepFun periodicEvenHeavyTailJump periodicEvenHeavyTailMeasure ∧
      (∀ n, IdentDistrib (periodicEvenHeavyTailJump n) (periodicEvenHeavyTailJump 0)
        periodicEvenHeavyTailMeasure periodicEvenHeavyTailMeasure) ∧
      periodicEvenHeavyTailMeasure {w : ℕ → ℕ | periodicEvenHeavyTailJump 0 w = 0} = 0 ∧
      ¬ IsAperiodicJump periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump ∧
      jumpMeanENN periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump = ⊤ ∧
      Tendsto (renewalProb periodicEvenHeavyTailMeasure periodicEvenHeavyTailJump) atTop (𝓝 0) :=
  ⟨iIndepFun_periodicEvenHeavyTailJump, fun n ↦ identDistrib_periodicEvenHeavyTailJump n 0,
    periodicEvenHeavyTail_zero_prob, not_isAperiodicJump_periodicEvenHeavyTail,
    periodicEvenHeavyTail_jumpMeanENN_eq_top, periodicEvenHeavyTail_tendsto_zero⟩

end PeriodicEvenHeavyTail

end Papers.arxiv_2510_14020
