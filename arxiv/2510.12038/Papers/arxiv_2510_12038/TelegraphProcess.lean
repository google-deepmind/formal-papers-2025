module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Papers.arxiv_2510_12038.FeynmanFormula
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Càdlàg Poisson Counting Processes and Telegraph Skorokhod Path Bundles

This file formalizes the càdlàg Poisson counting process carrier, the canonical exponential-renewal
realization on `ℕ → ℝ≥0`, the continuous-time chirality and integrated telegraph processes
`(Z_t, T_t, Y_t)`, and the càdlàg path bundles in `ProbabilityTheory.SkorokhodSpace ℝ` for both the
continuous-time telegraph system and its discrete rescaled Markov-additive approximations.

## Main declarations

* `Papers.«arxiv-2510.12038».IsCadlagPoissonProcess`: predicate for a càdlàg rate-`λ` Poisson
  counting process `N : ℝ≥0 → Ω → ℕ` starting at `0` with monotone càdlàg paths and independent
  stationary Poisson increments.
* `Papers.«arxiv-2510.12038».canPoissonMeasure`, `Papers.«arxiv-2510.12038».canInterarrival`,
  `Papers.«arxiv-2510.12038».canPoissonCount`,
  `Papers.«arxiv-2510.12038».isCadlagPoissonProcess_canPoissonCount`,
  `Papers.«arxiv-2510.12038».exists_cadlag_poisson_process`: canonical exponential-renewal Poisson
  process realization and non-vacuity existence theorem for every `0 < λ`.
* `Papers.«arxiv-2510.12038».maDirContinuous`, `Papers.«arxiv-2510.12038».telegraphProcess`,
  `Papers.«arxiv-2510.12038».telegraphPos`: continuous-time chirality `(-1)^(N_t) * z`, integrated
  telegraph functional `T_t = ∫_0^t (-1)^(N_s) ds`, and telegraph position `Y_t = y - z T_t`.
* `Papers.«arxiv-2510.12038».poissonSkorokhodPath`, `Papers.«arxiv-2510.12038».telegraphDirPath`,
  `Papers.«arxiv-2510.12038».telegraphPosPath`, `Papers.«arxiv-2510.12038».rescaledSumPath`,
  `Papers.«arxiv-2510.12038».rescaledDirPath`, `Papers.«arxiv-2510.12038».rescaledPosPath`:
  continuous-time and discrete rescaled path bundles in `ProbabilityTheory.SkorokhodSpace ℝ`.

## Source correspondence

Formalizes the continuous-time carriers and discrete rescaled path bundles in Section 4 of
`arXiv:2510.12038v2`:
* Section 4 (`\label{lemma: classical_scaling_limit}`, `\label{cvgD1}`, `\label{cvgD2}`,
  `\label{cvgD3}`, `Section4.tex`, lines 7–20): `IsCadlagPoissonProcess`,
  `exists_cadlag_poisson_process`, `maDirContinuous`, `telegraphProcess`, `telegraphPos`,
  `poissonSkorokhodPath`, `telegraphDirPath`, `telegraphPosPath`, `rescaledSumPath`,
  `rescaledDirPath`, `rescaledPosPath`.

## Formalization notes

In `Section4.tex` lines 15–19 (`\label{lemma: classical_scaling_limit}`, `\label{cvgD3}`), writing
`X^\epsilon_n = \lfloor y/\epsilon \rfloor - \sum_{j=0}^{n-1} (-1)^{S_n^\epsilon}` uses
`S_n^\epsilon` for the running index `S_j^\epsilon` and omits the initial chirality factor
`z \in \{\pm 1\}` from `Z_j = (-1)^{S_j} z` in `\label{defn: MA Model}` (coinciding at `z = 1`),
whereas `\label{thm: quantum_scaling_limit}` (`Section4.tex` lines 52–58) uses `Y_t = y - z T_t` and
`\lfloor y/\epsilon \rfloor - z T_{\lfloor t/\epsilon \rfloor}^\epsilon` for both `z = \pm 1`. Both
`rescaledPosPath` and `telegraphPosPath` are formalized for general `z : ℤˣ`.
-/

public section

open scoped NNReal ENNReal Nat Topology
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Càdlàg Poisson counting processes and continuous-time telegraph functionals -/

/-- Predicate asserting that `N : ℝ≥0 → Ω → ℕ` is a càdlàg Poisson counting process of rate `lam`
with respect to `P`: coordinates are measurable, increments are independent with law
`Poisson(lam * (t - s))`, and every sample path starts at `0`, is monotone, and is càdlàg when
cast to `ℝ`. -/
structure IsCadlagPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) : Prop where
  /-- Coordinate measurability at each time `t ≥ 0`. -/
  measurable_eval : ∀ t, Measurable (N t)
  /-- Independent increments with respect to `P`. -/
  hasIndepIncrements : HasIndepIncrements N P
  /-- Stationary Poisson increment laws of intensity `lam`. -/
  hasLaw_sub : ∀ {s t : ℝ≥0}, s ≤ t →
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P
  /-- Initial value zero on every sample path. -/
  zero_at_zero : ∀ ω, N 0 ω = 0
  /-- Monotonicity of every sample path. -/
  monotone : ∀ ω, Monotone (fun t ↦ N t ω)
  /-- Right-continuity with left limits of every real-cast sample path. -/
  isCadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))

/-- Any probability space carrying an `IsCadlagPoissonProcess` has total mass `1`. -/
theorem IsCadlagPoissonProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (h : IsCadlagPoissonProcess P N lam) :
    IsProbabilityMeasure P :=
  h.hasIndepIncrements.isProbabilityMeasure

/-- At each time `t ≥ 0`, a càdlàg rate-`lam` Poisson process has marginal law
`Poisson(lam * t)`. -/
theorem IsCadlagPoissonProcess.hasLaw_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (h : IsCadlagPoissonProcess P N lam)
    (t : ℝ≥0) : HasLaw (N t) (poissonMeasure (lam * t)) P := by
  have hsub := h.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ t)
  simp only [tsub_zero] at hsub
  exact hsub.congr (Eventually.of_forall fun ω ↦ by simp [h.zero_at_zero ω])

/-- Any two càdlàg Poisson processes of the same rate `lam` have identical full path laws on the
product space `ℝ≥0 → ℕ`. -/
theorem IsCadlagPoissonProcess.identDistrib_path {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ} {lam : ℝ≥0}
    (h₁ : IsCadlagPoissonProcess P₁ N₁ lam) (h₂ : IsCadlagPoissonProcess P₂ N₂ lam) :
    IdentDistrib (fun ω t ↦ N₁ t ω) (fun ω t ↦ N₂ t ω) P₁ P₂ := by
  let _ : OrderBot ℝ≥0 := { bot := 0, bot_le := fun _ ↦ zero_le }
  let Z₁ : ℝ≥0 → Ω₁ → ℤ := fun t ω ↦ (N₁ t ω : ℤ)
  let Z₂ : ℝ≥0 → Ω₂ → ℤ := fun t ω ↦ (N₂ t ω : ℤ)
  have hmZ₁ : ∀ t, Measurable (Z₁ t) :=
    fun t ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (h₁.measurable_eval t)
  have hmZ₂ : ∀ t, Measurable (Z₂ t) :=
    fun t ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (h₂.measurable_eval t)
  have hZ : IdentDistrib (fun ω t ↦ Z₁ t ω) (fun ω t ↦ Z₂ t ω) P₁ P₂ := by
    refine (h₁.hasIndepIncrements.natCast (Eventually.of_forall h₁.monotone)).identDistrib
      (h₂.hasIndepIncrements.natCast (Eventually.of_forall h₂.monotone)) hmZ₁ hmZ₂
      (Eventually.of_forall fun ω ↦ by change (N₁ 0 ω : ℤ) = 0; simp [h₁.zero_at_zero ω])
      (Eventually.of_forall fun ω ↦ by change (N₂ 0 ω : ℤ) = 0; simp [h₂.zero_at_zero ω])
      fun s t hst ↦ ?_
    have hid := ((h₁.hasLaw_sub hst).identDistrib (h₂.hasLaw_sub hst)).comp
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ)))
    have heq₁ : (fun ω ↦ ((N₁ t ω - N₁ s ω : ℕ) : ℤ)) = fun ω ↦ Z₁ t ω - Z₁ s ω :=
      funext fun ω ↦ Int.ofNat_sub (h₁.monotone ω hst)
    have heq₂ : (fun ω ↦ ((N₂ t ω - N₂ s ω : ℕ) : ℤ)) = fun ω ↦ Z₂ t ω - Z₂ s ω :=
      funext fun ω ↦ Int.ofNat_sub (h₂.monotone ω hst)
    simpa only [Function.comp_def, heq₁, heq₂] using hid
  have htoNat : Measurable (fun (z : ℝ≥0 → ℤ) (t : ℝ≥0) ↦ (z t).toNat) :=
    measurable_pi_iff.mpr fun t ↦
      (Measurable.of_discrete (f := Int.toNat)).comp (measurable_pi_apply t)
  convert hZ.comp htoNat using 1 <;> ext ω t <;> simp [Z₁, Z₂]

section TelegraphDefs

variable {Ω : Type*}

/-- Continuous-time chirality process `Z_t = (-1)^(N_t) * z` driven by a counting process `N`. -/
def maDirContinuous (N : ℝ≥0 → Ω → ℕ) (z : ℤˣ) (t : ℝ≥0) (ω : Ω) : ℤˣ :=
  (-1 : ℤˣ) ^ (N t ω) * z

theorem maDirContinuous_def (N : ℝ≥0 → Ω → ℕ) (z : ℤˣ) (t : ℝ≥0) (ω : Ω) :
    maDirContinuous N z t ω = (-1 : ℤˣ) ^ (N t ω) * z := by rfl

@[simp]
theorem coe_maDirContinuous_int (N : ℝ≥0 → Ω → ℕ) (z : ℤˣ) (t : ℝ≥0) (ω : Ω) :
    ((maDirContinuous N z t ω : ℤˣ) : ℤ) = (-1 : ℤ) ^ (N t ω) * (z : ℤ) := by
  simp [maDirContinuous, Units.val_mul]

/-- Real coercion of `maDirContinuous N z t ω`. -/
theorem coe_maDirContinuous_real (N : ℝ≥0 → Ω → ℕ) (z : ℤˣ) (t : ℝ≥0) (ω : Ω) :
    (((maDirContinuous N z t ω : ℤˣ) : ℤ) : ℝ) = (z : ℝ) * (-1 : ℝ) ^ (N t ω) := by
  rw [coe_maDirContinuous_int]; push_cast; ring

/-- The continuous-time integrated telegraph process `T_t = ∫_0^t (-1)^(N_s) ds`. -/
noncomputable def telegraphProcess (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (N s.toNNReal ω)

theorem telegraphProcess_def (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) :
    telegraphProcess N t ω = ∫ s in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (N s.toNNReal ω) := by rfl

@[simp]
theorem telegraphProcess_zero (N : ℝ≥0 → Ω → ℕ) (ω : Ω) : telegraphProcess N 0 ω = 0 := by
  simp [telegraphProcess]

/-- Speed-one cone bound `|T_t(ω)| ≤ t` for the integrated telegraph process. -/
theorem abs_telegraphProcess_le (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) :
    |telegraphProcess N t ω| ≤ (t : ℝ) := by
  rw [telegraphProcess_def, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun _ _ ↦ by simp).trans ?_
  simp [abs_of_nonneg (NNReal.coe_nonneg t)]

/-- Continuous-time telegraph position `Y_t = y - z * T_t` starting at `(y, z)`. -/
noncomputable def telegraphPos (N : ℝ≥0 → Ω → ℕ) (y : ℝ) (z : ℤˣ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  y - ((z : ℤ) : ℝ) * telegraphProcess N t ω

theorem telegraphPos_def (N : ℝ≥0 → Ω → ℕ) (y : ℝ) (z : ℤˣ) (t : ℝ≥0) (ω : Ω) :
    telegraphPos N y z t ω = y - ((z : ℤ) : ℝ) * telegraphProcess N t ω := by rfl

@[simp]
theorem telegraphPos_zero (N : ℝ≥0 → Ω → ℕ) (y : ℝ) (z : ℤˣ) (ω : Ω) :
    telegraphPos N y z 0 ω = y := by
  simp [telegraphPos]

/-! ### Càdlàg path bundles in `ProbabilityTheory.SkorokhodSpace ℝ` -/

private lemma isCadlag_neg_one_pow {n : ℝ≥0 → ℕ} (hn : IsCadlag (fun t : ℝ≥0 ↦ (n t : ℝ))) :
    IsCadlag (fun t : ℝ≥0 ↦ (-1 : ℝ) ^ (n t)) := by
  have heq : (fun t : ℝ≥0 ↦ (-1 : ℝ) ^ (n t)) =
      (fun x : ℝ ↦ Real.cos (x * Real.pi)) ∘ (fun t : ℝ≥0 ↦ (n t : ℝ)) := by
    ext t; simp [Real.cos_nat_mul_pi]
  rw [heq]
  exact hn.continuous_comp (by fun_prop)

/-- For any càdlàg counting path `n : ℝ≥0 → ℕ`, the parity function `s ↦ (-1)^(n s.toNNReal)` is
interval-integrable on every `[a, b]`. -/
theorem intervalIntegrable_neg_one_pow {n : ℝ≥0 → ℕ}
    (hn : IsCadlag (fun t : ℝ≥0 ↦ (n t : ℝ))) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (-1 : ℝ) ^ (n s.toNNReal)) volume a b :=
  (⟨fun t ↦ (-1 : ℝ) ^ (n t), isCadlag_neg_one_pow hn⟩ : SkorokhodSpace ℝ).intervalIntegrable a b

private lemma continuous_telegraphProcess_of_isCadlag {N : ℝ≥0 → Ω → ℕ}
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ telegraphProcess N t ω) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ ?_).continuous
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq, telegraphProcess_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_pow (hcad ω) 0 (t : ℝ))
      (intervalIntegrable_neg_one_pow (hcad ω) (t : ℝ) (s : ℝ)),
    add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun _ _ ↦ by simp).trans ?_
  rw [one_mul, abs_sub_comm]

/-- Continuous-time Poisson counting path `t ↦ (N_t(ω) : ℝ)` in
`ProbabilityTheory.SkorokhodSpace ℝ`. -/
def poissonSkorokhodPath (N : ℝ≥0 → Ω → ℕ)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (ω : Ω) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ (N t ω : ℝ), hcad ω⟩

@[simp]
theorem poissonSkorokhodPath_apply (N : ℝ≥0 → Ω → ℕ)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (ω : Ω) (t : ℝ≥0) :
    poissonSkorokhodPath N hcad ω t = (N t ω : ℝ) := by rfl

/-- Continuous-time chirality path `t ↦ (Z_t(ω) : ℝ) = z * (-1)^(N_t(ω))` in
`ProbabilityTheory.SkorokhodSpace ℝ`. -/
def telegraphDirPath (N : ℝ≥0 → Ω → ℕ)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (z : ℤˣ) (ω : Ω) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ (((maDirContinuous N z t ω : ℤˣ) : ℤ) : ℝ), by
    have heq : (fun t : ℝ≥0 ↦ (((maDirContinuous N z t ω : ℤˣ) : ℤ) : ℝ)) =
        fun t ↦ ((z : ℤ) : ℝ) * (-1 : ℝ) ^ (N t ω) :=
      funext fun t ↦ coe_maDirContinuous_real N z t ω
    rw [heq]; exact IsCadlag.const.mul (isCadlag_neg_one_pow (hcad ω))⟩

@[simp]
theorem telegraphDirPath_apply (N : ℝ≥0 → Ω → ℕ)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (z : ℤˣ) (ω : Ω) (t : ℝ≥0) :
    telegraphDirPath N hcad z ω t = (((maDirContinuous N z t ω : ℤˣ) : ℤ) : ℝ) := by rfl

/-- Continuous-time telegraph position path `t ↦ y - z * T_t(ω)` embedded via
`SkorokhodSpace.ofContinuous` into `ProbabilityTheory.SkorokhodSpace ℝ`. -/
noncomputable def telegraphPosPath (N : ℝ≥0 → Ω → ℕ)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (y : ℝ) (z : ℤˣ) (ω : Ω) :
    SkorokhodSpace ℝ :=
  SkorokhodSpace.ofContinuous
    ⟨fun t ↦ telegraphPos N y z t ω,
      continuous_const.sub (continuous_const.mul (continuous_telegraphProcess_of_isCadlag hcad ω))⟩

@[simp]
theorem telegraphPosPath_apply (N : ℝ≥0 → Ω → ℕ)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (y : ℝ) (z : ℤˣ) (ω : Ω) (t : ℝ≥0) :
    telegraphPosPath N hcad y z ω t = telegraphPos N y z t ω := by rfl

private lemma isCadlag_floor_div {E : Type*} [TopologicalSpace E] (x : ℕ → E) {ε : ℝ}
    (hε : 0 < ε) : IsCadlag (fun t : ℝ≥0 ↦ x ⌊(t : ℝ) / ε⌋₊) := by
  have heq : (fun t : ℝ≥0 ↦ x ⌊(t : ℝ) / ε⌋₊) = fun t : ℝ≥0 ↦ x ⌊(1 / ε) * (t : ℝ)⌋₊ := by
    ext t; rw [one_div_mul_eq_div]
  rw [heq]; exact isCadlag_floor_mul x (by positivity)

/-- Discrete rescaled cumulative-count path `t ↦ ∑_{j < ⌊t / ε⌋₊} N_ε(j)` in
`ProbabilityTheory.SkorokhodSpace ℝ` (equal to `0` for `ε ≤ 0`). -/
noncomputable def rescaledSumPath (N_ε : ℕ → Ω → ℕ) (ε : ℝ) (ω : Ω) : SkorokhodSpace ℝ :=
  if hε : 0 < ε then
    ⟨fun t ↦ (∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, N_ε j ω : ℝ),
      isCadlag_floor_div (fun n ↦ (∑ j ∈ Finset.range n, N_ε j ω : ℝ)) hε⟩
  else 0

@[simp]
theorem rescaledSumPath_apply_of_pos (N_ε : ℕ → Ω → ℕ) {ε : ℝ} (hε : 0 < ε) (ω : Ω) (t : ℝ≥0) :
    rescaledSumPath N_ε ε ω t = (∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, N_ε j ω : ℝ) := by
  simp [rescaledSumPath, hε]

@[simp]
theorem rescaledSumPath_of_not_pos (N_ε : ℕ → Ω → ℕ) {ε : ℝ} (hε : ¬ 0 < ε) (ω : Ω) :
    rescaledSumPath N_ε ε ω = 0 := by
  simp [rescaledSumPath, hε]

/-- Discrete rescaled chirality path `t ↦ Z_{⌊t / ε⌋₊}^ε` in `ProbabilityTheory.SkorokhodSpace ℝ`
(equal to `0` for `ε ≤ 0`). -/
noncomputable def rescaledDirPath (N_ε : ℕ → Ω → ℕ) (z : ℤˣ) (ε : ℝ) (ω : Ω) :
    SkorokhodSpace ℝ :=
  if hε : 0 < ε then
    ⟨fun t ↦ (((maDir N_ε z ⌊(t : ℝ) / ε⌋₊ ω : ℤˣ) : ℤ) : ℝ),
      isCadlag_floor_div (fun n ↦ (((maDir N_ε z n ω : ℤˣ) : ℤ) : ℝ)) hε⟩
  else 0

@[simp]
theorem rescaledDirPath_apply_of_pos (N_ε : ℕ → Ω → ℕ) (z : ℤˣ) {ε : ℝ} (hε : 0 < ε) (ω : Ω)
    (t : ℝ≥0) :
    rescaledDirPath N_ε z ε ω t = (((maDir N_ε z ⌊(t : ℝ) / ε⌋₊ ω : ℤˣ) : ℤ) : ℝ) := by
  simp [rescaledDirPath, hε]

@[simp]
theorem rescaledDirPath_of_not_pos (N_ε : ℕ → Ω → ℕ) (z : ℤˣ) {ε : ℝ} (hε : ¬ 0 < ε) (ω : Ω) :
    rescaledDirPath N_ε z ε ω = 0 := by
  simp [rescaledDirPath, hε]

/-- Discrete rescaled position path `t ↦ ε * X_{⌊t / ε⌋₊}^ε` with initial site `⌊y / ε⌋` and
initial chirality `z` in `ProbabilityTheory.SkorokhodSpace ℝ` (equal to `0` for `ε ≤ 0`). -/
noncomputable def rescaledPosPath (N_ε : ℕ → Ω → ℕ) (y : ℝ) (z : ℤˣ) (ε : ℝ) (ω : Ω) :
    SkorokhodSpace ℝ :=
  if hε : 0 < ε then
    ⟨fun t ↦ ε * (maPos N_ε ⌊y / ε⌋ z ⌊(t : ℝ) / ε⌋₊ ω : ℝ),
      isCadlag_floor_div (fun n ↦ ε * (maPos N_ε ⌊y / ε⌋ z n ω : ℝ)) hε⟩
  else 0

@[simp]
theorem rescaledPosPath_apply_of_pos (N_ε : ℕ → Ω → ℕ) (y : ℝ) (z : ℤˣ) {ε : ℝ} (hε : 0 < ε)
    (ω : Ω) (t : ℝ≥0) :
    rescaledPosPath N_ε y z ε ω t = ε * (maPos N_ε ⌊y / ε⌋ z ⌊(t : ℝ) / ε⌋₊ ω : ℝ) := by
  simp [rescaledPosPath, hε]

@[simp]
theorem rescaledPosPath_of_not_pos (N_ε : ℕ → Ω → ℕ) (y : ℝ) (z : ℤˣ) {ε : ℝ} (hε : ¬ 0 < ε)
    (ω : Ω) : rescaledPosPath N_ε y z ε ω = 0 := by
  simp [rescaledPosPath, hε]

end TelegraphDefs

/-! ### Step-integral approximation and path measurability -/

/-- For any monotone càdlàg counting path `p : ℝ≥0 → ℕ` and step size `h > 0`, the left-endpoint
Riemann sum of `(-1)^p` over `n` steps of length `h` differs from `∫_0^{n h} (-1)^(p_s) ds` by at
most `2 h (p(n h) - p(0))`. -/
theorem abs_sum_mul_sub_integral_neg_one_pow_le {p : ℝ≥0 → ℕ} (hp_mono : Monotone p)
    (hp_cad : IsCadlag (fun t : ℝ≥0 ↦ (p t : ℝ))) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    |h * (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (p (Real.toNNReal ((j : ℝ) * h)))) -
        ∫ s in (0 : ℝ)..((n : ℝ) * h), (-1 : ℝ) ^ (p s.toNNReal)| ≤
      2 * h * ((p (Real.toNNReal ((n : ℝ) * h)) - p 0 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hint1 := intervalIntegrable_neg_one_pow hp_cad 0 ((n : ℝ) * h)
    have hint2 := intervalIntegrable_neg_one_pow hp_cad ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)
    rw [Finset.sum_range_succ, mul_add,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    let a : ℝ≥0 := Real.toNNReal ((n : ℝ) * h)
    let b : ℝ≥0 := Real.toNNReal (((n + 1 : ℕ) : ℝ) * h)
    have h0a : p 0 ≤ p a := hp_mono (zero_le : (0 : ℝ≥0) ≤ a)
    have hab_p : p a ≤ p b := hp_mono (Real.toNNReal_mono (by push_cast; linarith))
    have hlen : ((n + 1 : ℕ) : ℝ) * h - (n : ℝ) * h = h := by push_cast; ring
    have hconst : h * (-1 : ℝ) ^ (p a) =
        ∫ _ in ((n : ℝ) * h)..(((n + 1 : ℕ) : ℝ) * h), (-1 : ℝ) ^ (p a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hstep : |h * (-1 : ℝ) ^ (p a) -
        ∫ s in ((n : ℝ) * h)..(((n + 1 : ℕ) : ℝ) * h), (-1 : ℝ) ^ (p s.toNNReal)| ≤
        2 * h * ((p b - p a : ℕ) : ℝ) := by
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint2,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * ((p b - p a : ℕ) : ℝ)) fun s hs ↦ ?_).trans ?_
      · rw [uIoc_of_le (by push_cast; linarith)] at hs
        rcases Nat.eq_zero_or_pos (p b - p a) with hd0 | hd_pos
        · have heq_s : p s.toNNReal = p a := le_antisymm
            ((show p b = p a by omega) ▸ hp_mono (Real.toNNReal_mono hs.2))
            (hp_mono (Real.toNNReal_mono hs.1.le))
          simp [heq_s, hd0]
        · have hd1 : (1 : ℝ) ≤ ((p b - p a : ℕ) : ℝ) := by exact_mod_cast hd_pos
          calc ‖(-1 : ℝ) ^ (p a) - (-1 : ℝ) ^ (p s.toNNReal)‖
            _ ≤ ‖(-1 : ℝ) ^ (p a)‖ + ‖(-1 : ℝ) ^ (p s.toNNReal)‖ := norm_sub_le _ _
            _ = 2 := by norm_num
            _ ≤ 2 * ((p b - p a : ℕ) : ℝ) := by linarith
      · rw [hlen, abs_of_pos hh]; ring_nf; rfl
    have hnat : ((p a - p 0 : ℕ) : ℝ) + ((p b - p a : ℕ) : ℝ) = ((p b - p 0 : ℕ) : ℝ) := by
      rw [add_comm]; exact_mod_cast Nat.sub_add_sub_cancel hab_p h0a
    exact (le_of_eq (congr_arg abs (by ring))).trans
      ((abs_add_le _ _).trans ((add_le_add ih hstep).trans_eq (by rw [← mul_add, hnat])))

/-- Product-measurable functional on `ℝ≥0 → ℕ` recovering `∫_0^t (-1)^(p_s) ds` on every monotone
càdlàg path `p`. -/
noncomputable def pathTelegraph (t : ℝ≥0) (p : ℝ≥0 → ℕ) : ℝ :=
  limUnder atTop fun m : ℕ ↦
    ((t : ℝ) / ((m : ℝ) + 1)) *
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (p (Real.toNNReal ((j : ℝ) * ((t : ℝ) / ((m : ℝ) + 1)))))

@[fun_prop]
theorem measurable_pathTelegraph (t : ℝ≥0) : Measurable (pathTelegraph t) := by
  refine (StronglyMeasurable.limUnder fun m ↦ ?_).measurable
  refine (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)).stronglyMeasurable
  exact (Measurable.of_discrete (f := fun k : ℕ ↦ (-1 : ℝ) ^ k)).comp (measurable_pi_apply _)

/-- On every monotone càdlàg counting path `p : ℝ≥0 → ℕ`, `pathTelegraph t p` coincides with
`∫_0^t (-1)^(p_s) ds`. -/
theorem pathTelegraph_eq_integral {p : ℝ≥0 → ℕ} (hp_mono : Monotone p)
    (hp_cad : IsCadlag (fun t : ℝ≥0 ↦ (p t : ℝ))) (t : ℝ≥0) :
    pathTelegraph t p = ∫ s in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (p s.toNNReal) := by
  refine Tendsto.limUnder_eq ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (t : ℝ) * (p t : ℝ)) / ε)
    refine ⟨M, fun m hm ↦ ?_⟩
    let h : ℝ := (t : ℝ) / ((m : ℝ) + 1)
    have hh : 0 < h := div_pos (NNReal.coe_pos.mpr ht) (by positivity)
    have hmul : ((m + 1 : ℕ) : ℝ) * h = (t : ℝ) := by
      dsimp only [h]; push_cast; exact mul_div_cancel₀ _ (by positivity)
    have hbound := abs_sum_mul_sub_integral_neg_one_pow_le hp_mono hp_cad hh (m + 1)
    rw [hmul, Real.toNNReal_coe] at hbound
    have hle_pt : ((p t - p 0 : ℕ) : ℝ) ≤ (p t : ℝ) := by exact_mod_cast Nat.sub_le (p t) (p 0)
    rw [Real.dist_eq]
    calc |h * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (p (Real.toNNReal ((j : ℝ) * h))) -
          ∫ s in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (p s.toNNReal)|
      _ ≤ 2 * h * (p t : ℝ) := hbound.trans (by gcongr)
      _ = (2 * (t : ℝ) * (p t : ℝ)) / ((m : ℝ) + 1) := by dsimp only [h]; ring
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hMm : (M : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
        nlinarith [(div_lt_iff₀ hε).mp hM]

/-- For every `IsCadlagPoissonProcess`, `telegraphProcess N t` factors as `pathTelegraph t` of the
sample path. -/
theorem telegraphProcess_eq_pathTelegraph {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (t : ℝ≥0) (ω : Ω) :
    telegraphProcess N t ω = pathTelegraph t (fun s ↦ N s ω) :=
  (pathTelegraph_eq_integral (hN.monotone ω) (hN.isCadlag ω) t).symm

@[fun_prop]
theorem measurable_telegraphProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (t : ℝ≥0) :
    Measurable (telegraphProcess N t) := by
  have heq : telegraphProcess N t = pathTelegraph t ∘ (fun ω s ↦ N s ω) :=
    funext (telegraphProcess_eq_pathTelegraph hN t)
  rw [heq]; exact (measurable_pathTelegraph t).comp (measurable_pi_iff.mpr hN.measurable_eval)

private lemma measurable_toSkorokhodSpace {α : Type*} [MeasurableSpace α]
    {Φ : α → SkorokhodSpace ℝ} (hΦ : ∀ t : ℝ≥0, Measurable (fun a ↦ Φ a t)) :
    Measurable Φ := by
  rw [measurable_iff_comap_le,
    (BorelSpace.measurable_eq (α := SkorokhodSpace ℝ)).trans
      SkorokhodSpace.borel_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hΦ t)

section PathMeasurability

variable {Ω : Type*} [MeasurableSpace Ω]

@[fun_prop]
theorem measurable_poissonSkorokhodPath {N : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (N t))
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) :
    Measurable (poissonSkorokhodPath N hcad) :=
  measurable_toSkorokhodSpace fun t ↦
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hm t)

@[fun_prop]
theorem measurable_telegraphDirPath {N : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (N t))
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (z : ℤˣ) :
    Measurable (telegraphDirPath N hcad z) :=
  measurable_toSkorokhodSpace fun t ↦ by
    simp only [telegraphDirPath_apply, coe_maDirContinuous_real]
    exact measurable_const.mul
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (-1 : ℝ) ^ k)).comp (hm t))

@[fun_prop]
theorem measurable_telegraphPosPath {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0}
    (hN : IsCadlagPoissonProcess P N lam) (y : ℝ) (z : ℤˣ) :
    Measurable (telegraphPosPath N hN.isCadlag y z) :=
  measurable_toSkorokhodSpace fun t ↦ by
    simp only [telegraphPosPath_apply, telegraphPos_def]
    exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess hN t))

@[fun_prop]
theorem measurable_rescaledSumPath {N_ε : ℕ → Ω → ℕ} (hm : ∀ j, Measurable (N_ε j)) (ε : ℝ) :
    Measurable (rescaledSumPath N_ε ε) :=
  measurable_toSkorokhodSpace fun t ↦ by
    by_cases hε : 0 < ε
    · simp only [rescaledSumPath_apply_of_pos _ hε]
      exact Finset.measurable_sum _ fun j _ ↦
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hm j)
    · simp [rescaledSumPath_of_not_pos _ hε]

@[fun_prop]
theorem measurable_rescaledDirPath {N_ε : ℕ → Ω → ℕ} (hm : ∀ j, Measurable (N_ε j)) (z : ℤˣ)
    (ε : ℝ) : Measurable (rescaledDirPath N_ε z ε) :=
  measurable_toSkorokhodSpace fun t ↦ by
    by_cases hε : 0 < ε
    · simp only [rescaledDirPath_apply_of_pos _ _ hε, maDir_eq_neg_one_pow_sum]
      exact (Measurable.of_discrete (f := fun k : ℕ ↦ ((((-1 : ℤˣ) ^ k * z : ℤˣ) : ℤ) : ℝ))).comp
        (Finset.measurable_sum _ fun j _ ↦ hm j)
    · simp [rescaledDirPath_of_not_pos _ _ hε]

@[fun_prop]
theorem measurable_rescaledPosPath {N_ε : ℕ → Ω → ℕ} (hm : ∀ j, Measurable (N_ε j)) (y : ℝ)
    (z : ℤˣ) (ε : ℝ) : Measurable (rescaledPosPath N_ε y z ε) :=
  measurable_toSkorokhodSpace fun t ↦ by
    by_cases hε : 0 < ε
    · simp only [rescaledPosPath_apply_of_pos _ _ _ hε, maPos_def]
      refine measurable_const.mul
        ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_const.sub ?_))
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      simp only [maDir_eq_neg_one_pow_sum]
      exact (Measurable.of_discrete (f := fun k : ℕ ↦ ((-1 : ℤˣ) ^ k * z : ℤ))).comp
        (Finset.measurable_sum _ fun i _ ↦ hm i)
    · simp [rescaledPosPath_of_not_pos _ _ _ hε]

end PathMeasurability

/-! ### Canonical càdlàg Poisson process via positive exponential interarrivals -/

/-- Canonical probability measure `(Exp(lam).map toNNReal)^ℕ` on `ℕ → ℝ≥0`. -/
noncomputable def canPoissonMeasure (lam : ℝ≥0) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)

/-- Strictly positive canonical interarrival gaps on `ℕ → ℝ≥0`, modifying zero coordinates to `1`
on a null set so that `0 < canInterarrival n ω` holds identically for all `n` and `ω`. -/
noncomputable def canInterarrival (n : ℕ) (ω : ℕ → ℝ≥0) : ℝ≥0 :=
  if ω n = 0 then 1 else ω n

/-- Canonical continuous-time Poisson counting process `renewalCountNat canInterarrival`. -/
noncomputable def canPoissonCount : ℝ≥0 → (ℕ → ℝ≥0) → ℕ :=
  renewalCountNat canInterarrival

theorem canPoissonCount_def : canPoissonCount = renewalCountNat canInterarrival := by rfl

/-- Every canonical interarrival gap `canInterarrival n ω` is strictly positive. -/
theorem canInterarrival_pos (n : ℕ) (ω : ℕ → ℝ≥0) : 0 < canInterarrival n ω := by
  dsimp only [canInterarrival]; split_ifs with h
  · exact zero_lt_one
  · exact pos_iff_ne_zero.mpr h

/-- Arrival times of `canInterarrival` are strictly increasing on every sample point `ω`. -/
theorem strictMono_arrival_canInterarrival (ω : ℕ → ℝ≥0) :
    StrictMono (fun n ↦ arrival canInterarrival n ω) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [arrival_succ]; exact lt_add_of_pos_right _ (canInterarrival_pos n ω)

@[fun_prop]
theorem measurable_canInterarrival (n : ℕ) : Measurable (canInterarrival n) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
    measurable_const (measurable_pi_apply n)

/-- For `0 < lam`, `canPoissonMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_canPoissonMeasure {lam : ℝ≥0} (hlam : 0 < lam) :
    IsProbabilityMeasure (canPoissonMeasure lam) := by
  have _ : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (NNReal.coe_pos.mpr hlam)
  unfold canPoissonMeasure; infer_instance

/-- For `0 < lam`, the sequence `canInterarrival` is mutually independent under
`canPoissonMeasure lam`. -/
theorem iIndepFun_canInterarrival {lam : ℝ≥0} (hlam : 0 < lam) :
    iIndepFun canInterarrival (canPoissonMeasure lam) := by
  have _ : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (NNReal.coe_pos.mpr hlam)
  exact (iIndepFun_infinitePi fun _ : ℕ ↦ measurable_id).comp
    (fun _ (x : ℝ≥0) ↦ if x = 0 then 1 else x) fun _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_id

/-- Under `canPoissonMeasure lam` (`0 < lam`), each real-cast gap `(canInterarrival n ω : ℝ)` has
law `expMeasure lam`. -/
theorem hasLaw_canInterarrival {lam : ℝ≥0} (hlam : 0 < lam) (n : ℕ) :
    HasLaw (fun ω ↦ (canInterarrival n ω : ℝ)) (expMeasure (lam : ℝ)) (canPoissonMeasure lam) := by
  have hr : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have _ : IsProbabilityMeasure (expMeasure (lam : ℝ)) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr
  have heval := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)) n).hasLaw
  have hpos_nn : ∀ᵐ x : ℝ≥0 ∂nnrealExpMeasure (lam : ℝ), 0 < x := by
    rw [nnrealExpMeasure_def, ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi]
    filter_upwards [ae_pos_expMeasure (lam : ℝ)] with x hx using Real.toNNReal_pos.mpr hx
  have hcoe : (nnrealExpMeasure (lam : ℝ)).map NNReal.toReal = expMeasure (lam : ℝ) := by
    rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure (lam : ℝ)] with x hx using Real.coe_toNNReal x hx.le
  have hm := (hasLaw_map (P := nnrealExpMeasure (lam : ℝ)) (X := NNReal.toReal)
    measurable_coe_nnreal_real.aemeasurable).fun_comp heval
  rw [hcoe] at hm
  rw [← heval.map_eq, ae_map_iff heval.aemeasurable measurableSet_Ioi] at hpos_nn
  refine hm.congr ?_
  filter_upwards [hpos_nn] with ω hω
  simp [canInterarrival, hω.ne']

/-- Arrival times of `canInterarrival` tend to `∞` almost surely under `canPoissonMeasure lam`. -/
theorem ae_tendsto_arrival_canInterarrival {lam : ℝ≥0} (hlam : 0 < lam) :
    ∀ᵐ ω ∂canPoissonMeasure lam, Tendsto (fun n ↦ arrival canInterarrival n ω) atTop atTop :=
  ae_tendsto_arrival_atTop_of_expMeasure (iIndepFun_canInterarrival hlam)
    (hasLaw_canInterarrival hlam)

private lemma isCadlag_of_monotone_of_rightContinuous {p : ℝ≥0 → ℕ} (hp_mono : Monotone p)
    (hp_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[≥] t, p s = p t) :
    IsCadlag (fun t : ℝ≥0 ↦ (p t : ℝ)) where
  isRightContinuous t := tendsto_const_nhds.congr' <| by
    filter_upwards [nhdsWithin_mono t Ioi_subset_Ici_self (hp_rc t)] with s hs
    exact congr_arg Nat.cast hs.symm
  tendsto_nhdsLT t := by
    classical
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · exact ⟨0, by rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · let S : Finset ℕ := (Finset.Iic (p t)).filter fun k ↦ ∃ s < t, p s = k
      have h0S : p 0 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hp_mono (zero_le : (0 : ℝ≥0) ≤ t)), 0, ht, rfl⟩
      obtain ⟨_, s₀, hs₀_lt, hs₀_eq⟩ := Finset.mem_filter.mp (S.max'_mem ⟨p 0, h0S⟩)
      refine ⟨(S.max' ⟨p 0, h0S⟩ : ℝ), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
      exact congr_arg Nat.cast (le_antisymm (hs₀_eq ▸ hp_mono hs.1.le)
        (S.le_max' (p s) (Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr (hp_mono hs.2.le), s, hs.2, rfl⟩)))

/-- For every `0 < lam`, `canPoissonCount` on `canPoissonMeasure lam` is a càdlàg rate-`lam`
Poisson counting process. -/
theorem isCadlagPoissonProcess_canPoissonCount {lam : ℝ≥0} (hlam : 0 < lam) :
    IsCadlagPoissonProcess (canPoissonMeasure lam) canPoissonCount lam where
  measurable_eval t := measurable_renewalCountNat measurable_canInterarrival t
  hasIndepIncrements := by
    dsimp only [canPoissonCount]
    have _ := isProbabilityMeasure_canPoissonMeasure hlam
    refine (Filtration.stronglyAdapted_natural fun t ↦
      (measurable_renewalCountNat measurable_canInterarrival t).stronglyMeasurable
      ).adapted.hasIndepIncrements fun s t hst ↦ ?_
    have hc := (indepFun_renewalCountNat_future_history_of_expMeasure
      measurable_canInterarrival (iIndepFun_canInterarrival hlam)
      (hasLaw_canInterarrival hlam) s).comp (measurable_pi_apply (t - s)) measurable_id
    have heq : ((fun f : ℝ≥0 → ℕ ↦ f (t - s)) ∘
        fun ω s₁ ↦ renewalCountNat canInterarrival (s + s₁) ω -
          renewalCountNat canInterarrival s ω) =
        renewalCountNat canInterarrival t - renewalCountNat canInterarrival s := by
      funext ω; simp [add_tsub_cancel_of_le hst]
    have hinc : IndepFun
        (renewalCountNat canInterarrival t - renewalCountNat canInterarrival s)
        (fun ω (u : Iic s) ↦ renewalCountNat canInterarrival u.1 ω)
        (canPoissonMeasure lam) := by
      simpa only [heq, Function.id_comp] using hc
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp hinc) ?_
    simp only [Filtration.natural]
    refine iSup₂_le fun u hu ↦ ?_
    rw [show renewalCountNat canInterarrival u =
      (fun f : Iic s → ℕ ↦ f ⟨u, hu⟩) ∘
        (fun ω (v : Iic s) ↦ renewalCountNat canInterarrival v.1 ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨u, hu⟩ : Iic s)).comap_le
  hasLaw_sub {s t} hst := by
    simpa [canPoissonCount, add_tsub_cancel_of_le hst] using
      hasLaw_renewalCountNat_sub_poissonMeasure measurable_canInterarrival
        (iIndepFun_canInterarrival hlam) (hasLaw_canInterarrival hlam) s (t - s)
  zero_at_zero ω := by
    by_cases hω : Tendsto (fun n ↦ arrival canInterarrival n ω) atTop atTop
    · exact (renewalCountNat_eq_iff hω).mpr
        ⟨by simp, by simpa [arrival_succ] using canInterarrival_pos 0 ω⟩
    · exact renewalCountNat_eq_zero_of_not_tendsto canInterarrival hω 0
  monotone ω := monotone_renewalCountNat canInterarrival ω
  isCadlag ω := isCadlag_of_monotone_of_rightContinuous
    (monotone_renewalCountNat canInterarrival ω)
    (fun t ↦ eventually_renewalCountNat_eq_nhdsGE canInterarrival t ω)

/-- Existence of a concrete probability space carrying a càdlàg rate-`lam` Poisson counting
process for every `0 < lam`. -/
theorem exists_cadlag_poisson_process (lam : ℝ≥0) (hlam : 0 < lam) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℝ≥0 → Ω → ℕ), IsCadlagPoissonProcess P N lam :=
  ⟨ℕ → ℝ≥0, inferInstance, canPoissonMeasure lam, isProbabilityMeasure_canPoissonMeasure hlam,
    canPoissonCount, isCadlagPoissonProcess_canPoissonCount hlam⟩

end Papers.arxiv_2510_12038
