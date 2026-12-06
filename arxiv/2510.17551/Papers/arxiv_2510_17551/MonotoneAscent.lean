module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.Model

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monotone Ascent Criteria, Safe Off-Gassing Block Exchange, and Bidirectional Counterexample

Section 4.1 (part 1) of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `IsMonotoneInertPolicy`, `isMonotoneInertPolicy_iff_fO2_antitone`,
  `inspiredInert_mono_of_inertFrac_le`, `inspiredInert_mono_of_monotoneInertPolicy`:
  monotone inert-fraction gas policies along ascent and ordering of inspired inert partial
  pressures with depth (`ass:FI-monotone`).
* `segmentFlow`, `segmentFlow_swap_sub`, `segmentFlow_swap_sub_nonneg`, `segmentFlow_swap_le`:
  affine constant-segment tissue flow and exact terminal-state commutator identity under segment
  swaps (`lem:swap-terminal`).
* `DwellBlock`, `blockInspired`, `blockTrajectory`, `blockFlow`, `blockRisk`,
  `safe_offgas_exchange`, `safe_offgas_exchange_with_suffix`, `blockListFlow`, `blockListCost`,
  `safe_offgas_exchange_blockList`: local exchange dominance for constant dwell blocks in the safe
  off-gassing band and suffix preservation (`prop:safe-offgas-exchange`).
* `bidirectionalProfileInput`, `bidirectionalProfileState`, `bidirectionalTotalRisk`,
  `bidirectionalScalarCost`, `redescentModel`, `redescentDepth`, `redescentProfile`,
  `monotone_scalarCost_ge_on_redescentModel`, `pureProfile_scalarCost_ge_on_redescentModel`,
  `redescentProfile_scalarCost_lt`, `monotonicity_impossible_bidirectional`:
  concrete one-compartment instance and explicit four-piece re-descent profile strictly beating
  every monotone profile at `λ = 24` (`prop:monotonicity-impossible`).

## Source correspondence

* `main.tex`: Section 4.1, lines 632–691 and 741–771
  (`ass:FI-monotone`, `lem:swap-terminal`, `prop:safe-offgas-exchange`,
  `prop:monotonicity-impossible`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

section ModelUnfoldHelpers
variable {G : Type*} (m : DecompressionModel G)

private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inertFrac_val (g : G) : m.inertFrac g = m.fN2 g + m.fHe g := rfl
private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma ppO2_val (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl
private lemma narFrac_val (g : G) : m.narFrac g = m.fN2 g + m.eta * m.fO2 g := rfl
private lemma endDepth_val (g : G) (z : ℝ) : m.endDepth g z =
    (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl
private lemma isFeasibleGas_iff (z : ℝ) (g : G) : m.IsFeasibleGas z g ↔
    m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl
private lemma rateConst_val (i : Fin m.n) : m.rateConst i = Real.log 2 / m.tau i := rfl
private lemma ceiling_val (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma normOversat_val (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma runningPenalty_val (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
end ModelUnfoldHelpers

/-! ## Monotone Inert-Fraction Policies (`ass:FI-monotone`) -/

/-- A depth-indexed gas policy `pol : ℝ → G` has **monotone inert fraction along ascent**
(`ass:FI-monotone`) if deeper holds carry at least as large an inert fraction:
`z_a < z_b → F_I(pol z_a) ≤ F_I(pol z_b)`. -/
@[expose] def IsMonotoneInertPolicy {G : Type*} (m : DecompressionModel G) (pol : ℝ → G) : Prop :=
  ∀ ⦃z_a z_b : ℝ⦄, z_a < z_b → m.inertFrac (pol z_a) ≤ m.inertFrac (pol z_b)

/-- Defining formula for `IsMonotoneInertPolicy`. -/
theorem isMonotoneInertPolicy_def {G : Type*} (m : DecompressionModel G) (pol : ℝ → G) :
    IsMonotoneInertPolicy m pol =
      (∀ ⦃z_a z_b : ℝ⦄, z_a < z_b → m.inertFrac (pol z_a) ≤ m.inertFrac (pol z_b)) := rfl

@[simp, grind =]
theorem isMonotoneInertPolicy_iff {G : Type*} (m : DecompressionModel G) (pol : ℝ → G) :
    IsMonotoneInertPolicy m pol ↔
      ∀ ⦃z_a z_b : ℝ⦄, z_a < z_b → m.inertFrac (pol z_a) ≤ m.inertFrac (pol z_b) := by
  rw [isMonotoneInertPolicy_def m]

/-- Equivalently (`ass:FI-monotone`), a depth-indexed gas policy has monotone inert fraction with
depth if and only if its oxygen fraction `F_{O_2}(pol z)` is nondecreasing along ascent. -/
theorem isMonotoneInertPolicy_iff_fO2_antitone {G : Type*} (m : DecompressionModel G)
    (pol : ℝ → G) :
    IsMonotoneInertPolicy m pol ↔
      ∀ ⦃z_a z_b : ℝ⦄, z_a < z_b → m.fO2 (pol z_b) ≤ m.fO2 (pol z_a) := by
  constructor <;> intro h z_a z_b hz
  · have h1 := h hz; rw [m.inertFrac_eq_one_sub, m.inertFrac_eq_one_sub] at h1; linarith
  · have h1 := h hz; rw [m.inertFrac_eq_one_sub, m.inertFrac_eq_one_sub]; linarith

/-- Non-strict depth monotonicity of `F_I(pol z)` under `IsMonotoneInertPolicy`. -/
theorem IsMonotoneInertPolicy.inertFrac_mono {G : Type*} {m : DecompressionModel G} {pol : ℝ → G}
    (hpol : IsMonotoneInertPolicy m pol) : Monotone (fun z ↦ m.inertFrac (pol z)) :=
  monotone_iff_forall_lt.mpr hpol

/-- Case (i) of `ass:FI-monotone`: any gas alphabet with fixed inert fraction automatically
satisfies `IsMonotoneInertPolicy` for every depth policy. -/
theorem isMonotoneInertPolicy_of_const_inertFrac {G : Type*} (m : DecompressionModel G)
    (hconst : ∀ g₁ g₂ : G, m.inertFrac g₁ = m.inertFrac g₂) (pol : ℝ → G) :
    IsMonotoneInertPolicy m pol :=
  fun z_a z_b _ ↦ (hconst (pol z_a) (pol z_b)).le

/-- Any constant breathing gas policy `fun _ ↦ g₀` satisfies `IsMonotoneInertPolicy`. -/
theorem isMonotoneInertPolicy_const {G : Type*} (m : DecompressionModel G) (g₀ : G) :
    IsMonotoneInertPolicy m (fun _ ↦ g₀) :=
  fun _ _ _ ↦ le_rfl

/-- Segment-pair inspired inert pressure ordering (`ass:FI-monotone`): for nonnegative depths
`0 ≤ z_a ≤ z_b` and gases satisfying `F_I(g_a) ≤ F_I(g_b)`, one has
`P_∞(g_a, z_a) ≤ P_∞(g_b, z_b)`. -/
theorem inspiredInert_mono_of_inertFrac_le {G : Type*} (m : DecompressionModel G)
    {g_a g_b : G} {z_a z_b : ℝ} (hz_a : 0 ≤ z_a) (hz : z_a ≤ z_b)
    (hFI : m.inertFrac g_a ≤ m.inertFrac g_b) :
    m.inspiredInert g_a z_a ≤ m.inspiredInert g_b z_b := by
  rw [inspiredInert_val, inspiredInert_val]
  exact mul_le_mul hFI (sub_le_sub_right (m.ambientPressure_mono hz) m.w)
    (m.ambientPressure_sub_w_pos hz_a).le (m.inertFrac_nonneg g_b)

/-- Under `IsMonotoneInertPolicy m pol`, inspired inert partial pressure `P_∞(pol z, z)` is
nondecreasing with depth on `[0, ∞)` (`ass:FI-monotone`). -/
theorem inspiredInert_mono_of_monotoneInertPolicy {G : Type*} (m : DecompressionModel G)
    {pol : ℝ → G} (hpol : IsMonotoneInertPolicy m pol) {z_a z_b : ℝ} (hz_a : 0 ≤ z_a)
    (hz : z_a ≤ z_b) :
    m.inspiredInert (pol z_a) z_a ≤ m.inspiredInert (pol z_b) z_b :=
  inspiredInert_mono_of_inertFrac_le m hz_a hz (hpol.inertFrac_mono hz)

/-! ## Affine Segment Flow and Terminal Ordering Under Swaps (`lem:swap-terminal`) -/

/-- Affine single-compartment tissue flow `C(x) = q + (x - q) * exp(-k * τ)` over a constant
segment with rate constant `k`, inspired inert pressure `q = P_∞`, duration `τ`, and incoming
tissue tension `x` (`lem:swap-terminal`). -/
@[expose] noncomputable def segmentFlow (k q τ x : ℝ) : ℝ :=
  q + (x - q) * Real.exp (-k * τ)

/-- Defining formula for `segmentFlow`. -/
theorem segmentFlow_def (k q τ x : ℝ) :
    segmentFlow k q τ x = q + (x - q) * Real.exp (-k * τ) := rfl

@[simp, grind =]
theorem segmentFlow_zero_dur (k q x : ℝ) : segmentFlow k q 0 x = x := by simp [segmentFlow]

@[simp, grind =]
theorem segmentFlow_self (k q τ : ℝ) : segmentFlow k q τ q = q := by simp [segmentFlow]

/-- Consistency between `segmentFlow` and `tissueCoord` on a constant driving input. -/
theorem segmentFlow_eq_tissueCoord_const (k q τ x : ℝ) :
    segmentFlow k q τ x = tissueCoord k x (fun _ ↦ q) τ :=
  (tissueCoord_const k x q τ).symm

/-- Semigroup property of `segmentFlow` for consecutive durations at a fixed inspired pressure. -/
theorem segmentFlow_add_dur (k q τ₁ τ₂ x : ℝ) :
    segmentFlow k q τ₂ (segmentFlow k q τ₁ x) = segmentFlow k q (τ₁ + τ₂) x := by
  simp only [segmentFlow]
  have hexp : Real.exp (-k * τ₁) * Real.exp (-k * τ₂) = Real.exp (-k * (τ₁ + τ₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (x - q) * hexp

/-- `segmentFlow k q τ` is monotone in the incoming state `x`. -/
theorem segmentFlow_mono_state (k q τ : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    segmentFlow k q τ x₁ ≤ segmentFlow k q τ x₂ :=
  add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hx q) (Real.exp_pos _).le) q

/-- Convex-combination rewrite `segmentFlow k q τ x = (1 - exp(-k * τ)) * q + exp(-k * τ) * x`. -/
theorem segmentFlow_eq_convex_comb (k q τ x : ℝ) :
    segmentFlow k q τ x = (1 - Real.exp (-k * τ)) * q + Real.exp (-k * τ) * x := by
  rw [segmentFlow]; ring

/-- Off-gassing lower bound: if `q ≤ x`, then `q ≤ segmentFlow k q τ x`. -/
theorem le_segmentFlow_of_le {k q τ x : ℝ} (hqx : q ≤ x) : q ≤ segmentFlow k q τ x :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hqx) (Real.exp_pos _).le)

/-- Off-gassing contraction: if `0 ≤ k`, `0 ≤ τ`, and `q ≤ x`, then `segmentFlow k q τ x ≤ x`. -/
theorem segmentFlow_le_self_of_le {k q τ x : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) (hqx : q ≤ x) :
    segmentFlow k q τ x ≤ x := by
  have hexp : Real.exp (-k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [segmentFlow_eq_convex_comb]; nlinarith [Real.exp_pos (-k * τ)]

/-- Upper bound preservation: if `0 ≤ k`, `0 ≤ τ`, `q ≤ M`, and `x ≤ M`, then
`segmentFlow k q τ x ≤ M`. -/
theorem segmentFlow_le_of_bounds {k q τ x M : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hqM : q ≤ M) (hxM : x ≤ M) : segmentFlow k q τ x ≤ M := by
  have hexp : Real.exp (-k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [segmentFlow_eq_convex_comb]; nlinarith [Real.exp_pos (-k * τ)]

/-- Nonnegativity preservation of `segmentFlow` for `0 ≤ k`, `0 ≤ τ`, `0 ≤ q`, `0 ≤ x`. -/
theorem segmentFlow_nonneg {k q τ x : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    0 ≤ segmentFlow k q τ x := by
  have hexp : Real.exp (-k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [segmentFlow_eq_convex_comb]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hexp) hq) (mul_nonneg (Real.exp_pos _).le hx)

/-- Exact commutator identity for swapped constant segments (`lem:swap-terminal`):
executing `A = (q_a, τ_a)` followed by `B = (q_b, τ_b)` versus `B` followed by `A` shifts the
terminal state by `(1 - exp(-k * τ_a)) * (1 - exp(-k * τ_b)) * (q_b - q_a)`, independent of `x`. -/
theorem segmentFlow_swap_sub (k q_a q_b τ_a τ_b x : ℝ) :
    segmentFlow k q_b τ_b (segmentFlow k q_a τ_a x) -
        segmentFlow k q_a τ_a (segmentFlow k q_b τ_b x) =
      (1 - Real.exp (-k * τ_a)) * (1 - Real.exp (-k * τ_b)) * (q_b - q_a) := by
  simp only [segmentFlow]; ring

/-- Nonnegativity of the segment-swap terminal commutator when `q_a ≤ q_b`, `0 ≤ k`,
`0 ≤ τ_a`, and `0 ≤ τ_b` (`lem:swap-terminal`). -/
theorem segmentFlow_swap_sub_nonneg {k q_a q_b τ_a τ_b : ℝ} (hq : q_a ≤ q_b) (hk : 0 ≤ k)
    (hτ_a : 0 ≤ τ_a) (hτ_b : 0 ≤ τ_b) (x : ℝ) :
    0 ≤ segmentFlow k q_b τ_b (segmentFlow k q_a τ_a x) -
      segmentFlow k q_a τ_a (segmentFlow k q_b τ_b x) := by
  rw [segmentFlow_swap_sub]
  have ha : Real.exp (-k * τ_a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb : Real.exp (-k * τ_b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (sub_nonneg.mpr hq)

/-- Terminal state ordering under swapped constant segments (`lem:swap-terminal`). -/
theorem segmentFlow_swap_le {k q_a q_b τ_a τ_b : ℝ} (hq : q_a ≤ q_b) (hk : 0 ≤ k)
    (hτ_a : 0 ≤ τ_a) (hτ_b : 0 ≤ τ_b) (x : ℝ) :
    segmentFlow k q_a τ_a (segmentFlow k q_b τ_b x) ≤
      segmentFlow k q_b τ_b (segmentFlow k q_a τ_a x) :=
  sub_nonneg.mp (segmentFlow_swap_sub_nonneg hq hk hτ_a hτ_b x)

/-! ## Safe Off-Gassing Exchange for Constant Dwell Blocks (`prop:safe-offgas-exchange`) -/

/-- A constant-depth decompression dwell block `(z, g, τ)` with depth `depth`, breathing gas `gas`,
and dwell duration `dur`. -/
@[ext]
structure DwellBlock (G : Type*) where
  /-- Constant hold depth `z` (m). -/
  depth : ℝ
  /-- Constant breathing gas `g` breathed during the block. -/
  gas : G
  /-- Dwell duration `τ` (min). -/
  dur : ℝ

section DwellBlocks
variable {G : Type*} (m : DecompressionModel G)

/-- Constant inspired inert partial pressure `P_∞(g, z)` of a dwell block `blk`. -/
@[expose] def blockInspired (blk : DwellBlock G) : ℝ := m.inspiredInert blk.gas blk.depth

/-- Defining formula for `blockInspired`. -/
theorem blockInspired_def (blk : DwellBlock G) :
    blockInspired m blk = m.inspiredInert blk.gas blk.depth := rfl

/-- Tissue state vector `P_blk(t; P)` at elapsed time `t` inside constant block `blk`. -/
@[expose] noncomputable def blockTrajectory (blk : DwellBlock G) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 (fun i ↦ segmentFlow (m.rateConst i) (blockInspired m blk) t (P i))

@[simp, grind =]
theorem blockTrajectory_apply (blk : DwellBlock G) (t : ℝ) (P : EuclideanSpace ℝ (Fin m.n))
    (i : Fin m.n) :
    blockTrajectory m blk t P i = segmentFlow (m.rateConst i) (blockInspired m blk) t (P i) := rfl

@[simp]
theorem blockTrajectory_zero (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n)) :
    blockTrajectory m blk 0 P = P := by
  ext i; rw [blockTrajectory_apply m blk]; simp

/-- Terminal tissue state flow `C_blk(P)` after executing constant dwell block `blk` from `P`
(`prop:safe-offgas-exchange`). -/
@[expose] noncomputable def blockFlow (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n)) :
    EuclideanSpace ℝ (Fin m.n) :=
  blockTrajectory m blk blk.dur P

/-- Defining formula for `blockFlow`. -/
theorem blockFlow_def (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n)) :
    blockFlow m blk P = blockTrajectory m blk blk.dur P := rfl

@[simp, grind =]
theorem blockFlow_apply (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    blockFlow m blk P i = segmentFlow (m.rateConst i) (blockInspired m blk) blk.dur (P i) := rfl

/-- Integrated oversaturation risk `I_blk(P)` accrued over constant dwell block `blk` from `P`
(`prop:safe-offgas-exchange`). -/
@[expose] noncomputable def blockRisk (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  ∑ i : Fin m.n, ∫ t in (0 : ℝ)..blk.dur,
    m.phi i (m.normOversat i blk.depth (blockTrajectory m blk t P i))

/-- Defining formula for `blockRisk`. -/
theorem blockRisk_def (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n)) :
    blockRisk m blk P = ∑ i : Fin m.n, ∫ t in (0 : ℝ)..blk.dur,
      m.phi i (m.normOversat i blk.depth (blockTrajectory m blk t P i)) := rfl

private lemma continuous_blockRiskTerm (blk : DwellBlock G) (P : EuclideanSpace ℝ (Fin m.n))
    (i : Fin m.n) :
    Continuous (fun t ↦ m.phi i (m.normOversat i blk.depth (blockTrajectory m blk t P i))) :=
  ((m.hphi_lip i).continuousOn).comp_continuous
    (by
      rw [funext fun t ↦ normOversat_val m i blk.depth (blockTrajectory m blk t P i)]
      exact continuous_const.max (((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
          continuous_const).div_const _))
    fun _ ↦ m.normOversat_nonneg i blk.depth _

/-- Equivalence between `blockRisk` and the interval integral of `m.runningPenalty`. -/
theorem blockRisk_eq_integral_runningPenalty (blk : DwellBlock G)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    blockRisk m blk P =
      ∫ t in (0 : ℝ)..blk.dur, m.runningPenalty blk.depth (blockTrajectory m blk t P) := by
  simp only [blockRisk, runningPenalty_val]
  exact (intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_blockRiskTerm m blk P i).intervalIntegrable 0 blk.dur).symm

/-- `blockFlow` preserves `ODE.nonnegOrthant (Fin m.n)` for nonnegative depth and duration. -/
theorem blockFlow_mem_nonnegOrthant {blk : DwellBlock G} (hz : 0 ≤ blk.depth) (hτ : 0 ≤ blk.dur)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    blockFlow m blk P ∈ ODE.nonnegOrthant (Fin m.n) :=
  fun i ↦ segmentFlow_nonneg (m.rateConst_pos i).le hτ
    (m.inspiredInert_nonneg blk.gas hz) (hP i)

/-- Componentwise monotonicity of `blockFlow` in `P`. -/
theorem blockFlow_mono (blk : DwellBlock G) {P Q : EuclideanSpace ℝ (Fin m.n)}
    (hPQ : ∀ i, P i ≤ Q i) (i : Fin m.n) :
    blockFlow m blk P i ≤ blockFlow m blk Q i :=
  segmentFlow_mono_state (m.rateConst i) (blockInspired m blk) blk.dur (hPQ i)

/-- Nonnegativity of `blockRisk` for `0 ≤ blk.dur`. -/
theorem blockRisk_nonneg {blk : DwellBlock G} (hτ : 0 ≤ blk.dur)
    (P : EuclideanSpace ℝ (Fin m.n)) : 0 ≤ blockRisk m blk P :=
  Finset.sum_nonneg fun i _ ↦ intervalIntegral.integral_nonneg hτ fun t _ ↦
    m.hphi_nonneg i _ (m.normOversat_nonneg i blk.depth (blockTrajectory m blk t P i))

/-- Componentwise monotonicity of `blockRisk` in `P` for `0 ≤ blk.depth` and `0 ≤ blk.dur`. -/
theorem blockRisk_mono {blk : DwellBlock G} (hz : 0 ≤ blk.depth) (hτ : 0 ≤ blk.dur)
    {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) :
    blockRisk m blk P ≤ blockRisk m blk Q :=
  Finset.sum_le_sum fun i _ ↦ intervalIntegral.integral_mono hτ
    ((continuous_blockRiskTerm m blk P i).intervalIntegrable 0 blk.dur)
    ((continuous_blockRiskTerm m blk Q i).intervalIntegrable 0 blk.dur) fun t ↦
    m.hphi_mono i (m.normOversat_nonneg i blk.depth _) (m.normOversat_nonneg i blk.depth _)
      (m.normOversat_mono_pressure i hz
        (segmentFlow_mono_state (m.rateConst i) (blockInspired m blk) t (hPQ i)))

/-- Zero running stress when both `blockInspired m blk` and `P` lie below the block ceiling. -/
theorem blockRisk_eq_zero_of_le_ceiling {blk : DwellBlock G} (hz : 0 ≤ blk.depth)
    (hτ : 0 ≤ blk.dur) (hq_ceil : ∀ i, blockInspired m blk ≤ m.ceiling i blk.depth)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP_ceil : ∀ i, P i ≤ m.ceiling i blk.depth) :
    blockRisk m blk P = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero : EqOn (fun t ↦ m.phi i (m.normOversat i blk.depth (blockTrajectory m blk t P i)))
      (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 blk.dur) := by
    rw [Set.uIcc_of_le hτ]; intro t ht
    have hle := segmentFlow_le_of_bounds (m.rateConst_pos i).le ht.1 (hq_ceil i) (hP_ceil i)
    have hdiv : (blockTrajectory m blk t P i - m.ceiling i blk.depth) / m.ceiling i blk.depth ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (m.ceiling_pos i hz).le
    simp only [normOversat_val, max_eq_left hdiv, m.hphi_zero i]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Safe off-gassing exchange for constant dwell blocks (`prop:safe-offgas-exchange`).
For blocks `A = (z_a, g_a, τ_a)` and `B = (z_b, g_b, τ_b)` with `0 ≤ z_a < z_b` (whence
`m.ceiling i z_a ≤ m.ceiling i z_b` automatically by `DecompressionModel.ceiling_mono`),
`0 ≤ τ_a`, `0 ≤ τ_b`, and `q_a ≤ q_b`, if the incoming state `P` lies in the safe off-gassing
band `q_b ≤ P_i ≤ M_i(z_b)` for all `i`, then executing `B` before `A` weakly lowers both total
block running stress and every terminal compartment tension. -/
theorem safe_offgas_exchange {A B : DwellBlock G} (hz_a : 0 ≤ A.depth) (hz : A.depth < B.depth)
    (hτ_a : 0 ≤ A.dur) (hτ_b : 0 ≤ B.dur) (hq : blockInspired m A ≤ blockInspired m B)
    {P : EuclideanSpace ℝ (Fin m.n)}
    (hband : ∀ i, blockInspired m B ≤ P i ∧ P i ≤ m.ceiling i B.depth) :
    blockRisk m B P + blockRisk m A (blockFlow m B P) ≤
        blockRisk m A P + blockRisk m B (blockFlow m A P) ∧
      ∀ i, blockFlow m A (blockFlow m B P) i ≤ blockFlow m B (blockFlow m A P) i := by
  have hz_b : 0 ≤ B.depth := hz_a.trans hz.le
  have hIB_P : blockRisk m B P = 0 := blockRisk_eq_zero_of_le_ceiling m hz_b hτ_b
    (fun i ↦ (hband i).1.trans (hband i).2) (fun i ↦ (hband i).2)
  have hCB_le_P : ∀ i, blockFlow m B P i ≤ P i := fun i ↦
    segmentFlow_le_self_of_le (m.rateConst_pos i).le hτ_b (hband i).1
  have hIB_CA : blockRisk m B (blockFlow m A P) = 0 := blockRisk_eq_zero_of_le_ceiling m hz_b hτ_b
    (fun i ↦ (hband i).1.trans (hband i).2) fun i ↦
      (segmentFlow_le_self_of_le (m.rateConst_pos i).le hτ_a (hq.trans (hband i).1)).trans
        (hband i).2
  have hIA_mono := blockRisk_mono m hz_a hτ_a hCB_le_P
  exact ⟨by linarith, fun i ↦ segmentFlow_swap_le hq (m.rateConst_pos i).le hτ_a hτ_b (P i)⟩

/-- Specialization of `safe_offgas_exchange` when block gases come from a policy satisfying
`IsMonotoneInertPolicy` (`ass:FI-monotone`). -/
theorem safe_offgas_exchange_of_monotoneInertPolicy {pol : ℝ → G}
    (hpol : IsMonotoneInertPolicy m pol) {z_a z_b τ_a τ_b : ℝ}
    (hz_a : 0 ≤ z_a) (hz : z_a < z_b) (hτ_a : 0 ≤ τ_a) (hτ_b : 0 ≤ τ_b)
    {P : EuclideanSpace ℝ (Fin m.n)}
    (hband : ∀ i, blockInspired m ⟨z_b, pol z_b, τ_b⟩ ≤ P i ∧ P i ≤ m.ceiling i z_b) :
    let A : DwellBlock G := ⟨z_a, pol z_a, τ_a⟩
    let B : DwellBlock G := ⟨z_b, pol z_b, τ_b⟩
    blockRisk m B P + blockRisk m A (blockFlow m B P) ≤
        blockRisk m A P + blockRisk m B (blockFlow m A P) ∧
      ∀ i, blockFlow m A (blockFlow m B P) i ≤ blockFlow m B (blockFlow m A P) i :=
  safe_offgas_exchange m (A := ⟨z_a, pol z_a, τ_a⟩) (B := ⟨z_b, pol z_b, τ_b⟩) hz_a hz hτ_a hτ_b
    (inspiredInert_mono_of_monotoneInertPolicy m hpol hz_a hz.le) hband

/-- Suffix preservation under `safe_offgas_exchange` (`prop:safe-offgas-exchange`): for any
suffix cost functional `suffixCost` componentwise nondecreasing on `ODE.nonnegOrthant`, swapping
`A → B` into `B → A` inside the safe off-gassing band cannot increase block stress plus suffix
cost. -/
theorem safe_offgas_exchange_with_suffix {A B : DwellBlock G}
    (hz_a : 0 ≤ A.depth) (hz : A.depth < B.depth) (hτ_a : 0 ≤ A.dur) (hτ_b : 0 ≤ B.dur)
    (hq : blockInspired m A ≤ blockInspired m B) {P : EuclideanSpace ℝ (Fin m.n)}
    (hband : ∀ i, blockInspired m B ≤ P i ∧ P i ≤ m.ceiling i B.depth)
    {suffixCost : EuclideanSpace ℝ (Fin m.n) → ℝ}
    (hsuf : ∀ ⦃Q₁ Q₂ : EuclideanSpace ℝ (Fin m.n)⦄,
      Q₁ ∈ ODE.nonnegOrthant (Fin m.n) → (∀ i, Q₁ i ≤ Q₂ i) → suffixCost Q₁ ≤ suffixCost Q₂) :
    blockRisk m B P + blockRisk m A (blockFlow m B P) +
        suffixCost (blockFlow m A (blockFlow m B P)) ≤
      blockRisk m A P + blockRisk m B (blockFlow m A P) +
        suffixCost (blockFlow m B (blockFlow m A P)) := by
  obtain ⟨hrisk, hterm⟩ := safe_offgas_exchange m hz_a hz hτ_a hτ_b hq hband
  have hz_b : 0 ≤ B.depth := hz_a.trans hz.le
  have hP_nn : P ∈ ODE.nonnegOrthant (Fin m.n) := fun i ↦
    (m.inspiredInert_nonneg B.gas hz_b).trans (hband i).1
  exact add_le_add hrisk (hsuf (blockFlow_mem_nonnegOrthant m hz_a hτ_a
    (blockFlow_mem_nonnegOrthant m hz_b hτ_b hP_nn)) hterm)

/-- Terminal state after executing a finite sequence `blocks` of constant dwell blocks from `P`. -/
@[expose] noncomputable def blockListFlow :
    List (DwellBlock G) → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n)
  | [], P => P
  | blk :: rest, P => blockListFlow rest (blockFlow m blk P)

/-- Total running stress plus `lam`-weighted terminal cost `Ψ` over a fixed suffix `blocks`. -/
@[expose] noncomputable def blockListCost (blocks : List (DwellBlock G)) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  match blocks with
  | [] => lam * m.psi P
  | blk :: rest => blockRisk m blk P + blockListCost rest lam (blockFlow m blk P)

@[simp]
theorem blockListFlow_nil (P : EuclideanSpace ℝ (Fin m.n)) : blockListFlow m [] P = P := rfl

@[simp]
theorem blockListFlow_cons (blk : DwellBlock G) (rest : List (DwellBlock G))
    (P : EuclideanSpace ℝ (Fin m.n)) :
    blockListFlow m (blk :: rest) P = blockListFlow m rest (blockFlow m blk P) := rfl

@[simp]
theorem blockListCost_nil (lam : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    blockListCost m [] lam P = lam * m.psi P := rfl

@[simp]
theorem blockListCost_cons (blk : DwellBlock G) (rest : List (DwellBlock G)) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    blockListCost m (blk :: rest) lam P =
      blockRisk m blk P + blockListCost m rest lam (blockFlow m blk P) := rfl

/-- Componentwise monotonicity on `ODE.nonnegOrthant` of `blockListCost` for `0 ≤ lam`. -/
theorem blockListCost_mono {blocks : List (DwellBlock G)}
    (hblocks : ∀ b ∈ blocks, 0 ≤ b.depth ∧ 0 ≤ b.dur) {lam : ℝ} (hlam : 0 ≤ lam)
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin m.n)} (hQ₁ : Q₁ ∈ ODE.nonnegOrthant (Fin m.n))
    (hQ : ∀ i, Q₁ i ≤ Q₂ i) :
    blockListCost m blocks lam Q₁ ≤ blockListCost m blocks lam Q₂ := by
  induction blocks generalizing Q₁ Q₂ with
  | nil => exact mul_le_mul_of_nonneg_left (m.hpsi_mono Q₁ Q₂ hQ₁ hQ) hlam
  | cons blk rest ih =>
    obtain ⟨hz, hτ⟩ := hblocks blk List.mem_cons_self
    exact add_le_add (blockRisk_mono m hz hτ hQ) (ih
      (fun b hb ↦ hblocks b (List.mem_cons_of_mem blk hb))
      (blockFlow_mem_nonnegOrthant m hz hτ hQ₁) (blockFlow_mono m blk hQ))

/-- Replacing `(A :: B :: suffix)` by `(B :: A :: suffix)` in the safe off-gassing band never
increases total block running stress plus terminal `lam * Ψ` cost (`prop:safe-offgas-exchange`). -/
theorem safe_offgas_exchange_blockList {A B : DwellBlock G} (hz_a : 0 ≤ A.depth)
    (hz : A.depth < B.depth) (hτ_a : 0 ≤ A.dur) (hτ_b : 0 ≤ B.dur)
    (hq : blockInspired m A ≤ blockInspired m B) {P : EuclideanSpace ℝ (Fin m.n)}
    (hband : ∀ i, blockInspired m B ≤ P i ∧ P i ≤ m.ceiling i B.depth)
    {suffix : List (DwellBlock G)} (hsuffix : ∀ b ∈ suffix, 0 ≤ b.depth ∧ 0 ≤ b.dur)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    blockListCost m (B :: A :: suffix) lam P ≤ blockListCost m (A :: B :: suffix) lam P := by
  simpa only [blockListCost_cons, add_assoc] using
    safe_offgas_exchange_with_suffix m hz_a hz hτ_a hτ_b hq hband
      fun _ _ hQ₁ hQ ↦ blockListCost_mono m hsuffix hlam hQ₁ hQ

end DwellBlocks

/-! ## Bidirectional Extension and Counterexample (`prop:monotonicity-impossible`) -/

section BidirectionalEvaluation
variable {G : Type*} [MeasurableSpace G] {m : DecompressionModel G}

/-- Inspired inert partial pressure along a bidirectional decompression profile `p` at time `t`. -/
@[expose] def bidirectionalProfileInput (p : BidirectionalProfile m) (t : ℝ) : ℝ :=
  m.inspiredInert (p.g t) (p.z t)

/-- Tissue inert gas pressure trajectory along a bidirectional profile `p` at time `t`. -/
@[expose] noncomputable def bidirectionalProfileState (p : BidirectionalProfile m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m.n) :=
  m.tissuePath (bidirectionalProfileInput p) t

/-- Total accumulated running plus terminal risk `R(p)` of a bidirectional profile `p`. -/
@[expose] noncomputable def bidirectionalTotalRisk (p : BidirectionalProfile m) : ℝ :=
  (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (bidirectionalProfileState p t)) +
    m.psi (bidirectionalProfileState p p.horizon)

/-- Scalarized objective `J_λ(p) = T(p) + λ R(p)` of a bidirectional profile `p`. -/
@[expose] noncomputable def bidirectionalScalarCost (p : BidirectionalProfile m) (lam : ℝ) : ℝ :=
  p.horizon + lam * bidirectionalTotalRisk p

@[simp]
theorem bidirectionalProfileInput_toBidirectional (p : PureProfile m) (t : ℝ) :
    bidirectionalProfileInput p.toBidirectional t = p.drivingInput t := rfl

@[simp]
theorem bidirectionalProfileState_toBidirectional (p : PureProfile m) (t : ℝ) :
    bidirectionalProfileState p.toBidirectional t = p.tissueState t := rfl

@[simp]
theorem bidirectionalTotalRisk_toBidirectional (p : PureProfile m) :
    bidirectionalTotalRisk p.toBidirectional = p.totalRisk := rfl

@[simp]
theorem bidirectionalScalarCost_toBidirectional (p : PureProfile m) (lam : ℝ) :
    bidirectionalScalarCost p.toBidirectional lam = p.scalarCost lam := rfl

end BidirectionalEvaluation

/-! ### Verified Taylor Bounds for `log (20 / 11)` and `exp (-4.03802)` -/

/-- Verified rational Taylor enclosure for `Real.log (20 / 11)` obtained from the odd-power
arctanh expansion `Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add` at `x = 9 / 31`
(`(1 + 9 / 31) / (1 - 9 / 31) = 20 / 11`) of order `3`. -/
theorem log_twenty_elevenths_bounds :
    (5977 / 10000 : ℝ) < Real.log (20 / 11) ∧ Real.log (20 / 11) < 5982 / 10000 := by
  have hdiv : ((1 + (9 / 31 : ℝ)) / (1 - (9 / 31 : ℝ))) = (20 / 11 : ℝ) := by norm_num
  have hlo := Real.sum_range_le_log_div (x := (9 / 31 : ℝ)) (by norm_num) (by norm_num) 3
  have hhi := Real.log_div_le_sum_range_add (x := (9 / 31 : ℝ)) (by norm_num) (by norm_num) 3
  rw [hdiv] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith

/-- Verified rational Taylor upper bound for `Real.exp (-403802 / 100000)` (`exp (-4.03802)`),
obtained from `Real.sum_le_exp_of_nonneg` at `1` (`8` terms) and
`Real.quadratic_le_exp_of_nonneg` at `3802 / 100000`. -/
theorem exp_neg_redescentHorizon_lt :
    Real.exp (-403802 / 100000 : ℝ) < 17634 / 1000000 := by
  have he1 : (685 / 252 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have her := Real.quadratic_le_exp_of_nonneg (x := (3802 / 100000 : ℝ)) (by norm_num)
  have hdecomp : Real.exp (403802 / 100000 : ℝ) =
      Real.exp 1 ^ 4 * Real.exp (3802 / 100000 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have hpos_base : (0 : ℝ) < (685 / 252 : ℝ) ^ 4 *
      (1 + (3802 / 100000 : ℝ) + (3802 / 100000 : ℝ) ^ 2 / 2) := by norm_num
  have hprod : (685 / 252 : ℝ) ^ 4 *
      (1 + (3802 / 100000 : ℝ) + (3802 / 100000 : ℝ) ^ 2 / 2) ≤
      Real.exp (403802 / 100000 : ℝ) := by
    rw [hdecomp]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he1 4) her (by norm_num)
      (pow_nonneg (Real.exp_pos 1).le 4)
  rw [show (-403802 / 100000 : ℝ) = -(403802 / 100000 : ℝ) by norm_num, Real.exp_neg]
  exact lt_of_le_of_lt (inv_anti₀ hpos_base hprod) (by norm_num)

/-! ### Concrete One-Compartment Counterexample Instance (`prop:monotonicity-impossible`) -/

/-- Admissible one-compartment pure-oxygen decompression model instance from the proof of
`prop:monotonicity-impossible`: `k = 1` (`τ = log 2`), `P_a(z) = 1 + z`, `w = 1 / 20`,
`ppO_2 ∈ [9 / 10, 3]`, `η = 0`, `END_max = 2`, `Z_max = 2`, `z_start = 1 / 5`,
`z_exit = 1 / 10`, `ż_max = 100`, `a = b = 1 / 2` (`M(z) = 1 + z / 2`), `P(0) = 2`,
`φ(s) = s`, and `Ψ(P) = P_0`. -/
noncomputable def redescentModel : DecompressionModel Unit where
  pSurf := 1
  hpSurf := by norm_num
  gamma := 1
  hgamma := by norm_num
  w := 1 / 20
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 2
  hzMax := by norm_num
  fO2 := fun _ ↦ 1
  fN2 := fun _ ↦ 0
  fHe := fun _ ↦ 0
  hfO2_nonneg := fun _ ↦ by norm_num
  hfN2_nonneg := fun _ ↦ by norm_num
  hfHe_nonneg := fun _ ↦ by norm_num
  hfrac_sum := fun _ ↦ by norm_num
  pMin := 9 / 10
  pMax := 3
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := by norm_num
  endMax := 2
  hendMax := by norm_num
  hfeasible_nonempty := fun z hz ↦ ⟨(), by linarith [hz.1], by linarith [hz.2], by norm_num⟩
  n := 1
  tau := fun _ ↦ Real.log 2
  htau_pos := fun _ ↦ Real.log_pos one_lt_two
  a := fun _ ↦ 1 / 2
  b := fun _ ↦ 1 / 2
  ha_pos := fun _ ↦ by norm_num
  hb_pos := fun _ ↦ by norm_num
  hb_le := fun _ ↦ by norm_num
  pInit := WithLp.toLp 2 (fun _ ↦ 2)
  hpInit_nonneg := fun _ ↦ by norm_num
  zStart := 1 / 5
  hzStart := by norm_num
  zExit := 1 / 10
  hzExit_pos := by norm_num
  hzExit_le := by norm_num
  zDotMax := 100
  hzDotMax := by norm_num
  phi := fun _ s ↦ s
  hphi_nonneg := fun _ _ hs ↦ hs
  hphi_convex := fun _ ↦ convexOn_id (convex_Ici 0)
  hphi_mono := fun _ _ _ _ _ h ↦ h
  hphi_lip := fun _ ↦ LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  hphi_zero := fun _ ↦ rfl
  psi := fun P ↦ P 0
  hpsi_nonneg := fun _ hP ↦ hP 0
  hpsi_cont := (EuclideanSpace.proj 0).continuous.continuousOn
  hpsi_lip := (LipschitzWith.of_dist_le_mul (K := 1) fun P Q ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, PiLp.sub_apply,
      Real.norm_eq_abs] using
      PiLp.norm_apply_le (P - Q) (0 : Fin 1)).locallyLipschitz.locallyLipschitzOn
  hpsi_mono := fun _ _ _ hPQ ↦ hPQ 0

scoped instance instNeZeroRedescentN : NeZero redescentModel.n := ⟨Nat.one_ne_zero⟩

private lemma rm_pSurf : redescentModel.pSurf = 1 := rfl
private lemma rm_gamma : redescentModel.gamma = 1 := rfl
private lemma rm_w : redescentModel.w = 1 / 20 := rfl
private lemma rm_zMax : redescentModel.zMax = 2 := rfl
private lemma rm_fO2 (g : Unit) : redescentModel.fO2 g = 1 := rfl
private lemma rm_fN2 (g : Unit) : redescentModel.fN2 g = 0 := rfl
private lemma rm_fHe (g : Unit) : redescentModel.fHe g = 0 := rfl
private lemma rm_pMin : redescentModel.pMin = 9 / 10 := rfl
private lemma rm_pMax : redescentModel.pMax = 3 := rfl
private lemma rm_eta : redescentModel.eta = 0 := rfl
private lemma rm_endMax : redescentModel.endMax = 2 := rfl
private lemma rm_tau (i : Fin redescentModel.n) : redescentModel.tau i = Real.log 2 := rfl
private lemma rm_a (i : Fin redescentModel.n) : redescentModel.a i = 1 / 2 := rfl
private lemma rm_b (i : Fin redescentModel.n) : redescentModel.b i = 1 / 2 := rfl
private lemma rm_pInit (i : Fin redescentModel.n) : redescentModel.pInit i = 2 := rfl
private lemma rm_zStart : redescentModel.zStart = 1 / 5 := rfl
private lemma rm_zExit : redescentModel.zExit = 1 / 10 := rfl
private lemma rm_zDotMax : redescentModel.zDotMax = 100 := rfl
private lemma rm_phi (i : Fin redescentModel.n) (s : ℝ) : redescentModel.phi i s = s := rfl
private lemma rm_psi (P : EuclideanSpace ℝ (Fin redescentModel.n)) :
    redescentModel.psi P = P 0 := rfl

/-- Pure oxygen `()` is feasible at every depth `z ∈ [0, 2]` in `redescentModel`. -/
theorem redescentModel_isFeasibleGas {z : ℝ} (hz : z ∈ Set.Icc 0 2) :
    redescentModel.IsFeasibleGas z () := by
  rw [isFeasibleGas_iff, ppO2_val, endDepth_val, narFrac_val, ambientPressure_val,
    rm_pMin, rm_pMax, rm_endMax, rm_fO2, rm_fN2, rm_eta, rm_pSurf, rm_gamma, rm_w]
  exact ⟨by linarith [hz.1], by linarith [hz.2], by norm_num⟩

/-- Ceiling formula `M(z) = 1 + z / 2` in `redescentModel`. -/
theorem redescentModel_ceiling (z : ℝ) :
    redescentModel.ceiling 0 z = 1 + z / 2 := by
  rw [ceiling_val, ambientPressure_val, rm_a, rm_b, rm_pSurf, rm_gamma]; ring

/-- Along every bidirectional profile of `redescentModel`, `P(t) = 2 * exp(-t)`. -/
theorem bidirectionalProfileState_redescentModel (p : BidirectionalProfile redescentModel)
    (t : ℝ) : bidirectionalProfileState p t 0 = 2 * Real.exp (-t) := by
  have hrate : redescentModel.rateConst 0 = 1 := by
    rw [rateConst_val, rm_tau]; exact div_self (Real.log_pos one_lt_two).ne'
  have hinp : bidirectionalProfileInput p = fun _ ↦ (0 : ℝ) := by
    ext s
    rw [bidirectionalProfileInput, inspiredInert_val, inertFrac_val, rm_fN2, rm_fHe]
    ring
  simp only [bidirectionalProfileState, DecompressionModel.tissuePath_apply, hrate, hinp,
    rm_pInit, tissueCoord_const]
  ring_nf

/-- Explicit formula for `runningPenalty` in `redescentModel`. -/
theorem runningPenalty_redescentModel (z : ℝ) (P : EuclideanSpace ℝ (Fin redescentModel.n)) :
    redescentModel.runningPenalty z P = max 0 ((P 0 - (1 + z / 2)) / (1 + z / 2)) := by
  have huniv : (Finset.univ : Finset (Fin redescentModel.n)) = {0} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [runningPenalty_val, huniv, Finset.sum_singleton, rm_phi, normOversat_val,
    redescentModel_ceiling]

private lemma runningPenalty_redescentModel_continuousOn (p : BidirectionalProfile redescentModel) :
    ContinuousOn
      (fun t ↦ redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t))
      (Set.Icc 0 p.horizon) := by
  have hz_cont : ContinuousOn (fun t ↦ 1 + p.z t / 2) (Set.Icc 0 p.horizon) :=
    continuousOn_const.add (p.toDepthTrajectory.z_continuousOn.div_const 2)
  have hP_cont : ContinuousOn (fun t ↦ 2 * Real.exp (-t)) (Set.Icc 0 p.horizon) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hne : ∀ t ∈ Set.Icc 0 p.horizon, 1 + p.z t / 2 ≠ 0 := fun t ht ↦ by
    linarith [(p.hz_range t ht).1]
  refine (continuous_max.comp_continuousOn
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _).prodMk
      ((hP_cont.sub hz_cont).div hz_cont hne))).congr fun t _ ↦ ?_
  rw [runningPenalty_redescentModel, bidirectionalProfileState_redescentModel]
  rfl

/-! ### Monotone Profile Risk and Cost Lower Bounds (`prop:monotonicity-impossible`) -/

/-- Every bidirectional profile of `redescentModel` whose depth path `z` is nonincreasing on
`[0, T]` incurs total risk at least `r_0 = 9 / 11 - log (20 / 11)`
(`prop:monotonicity-impossible`). -/
theorem monotone_totalRisk_ge_on_redescentModel (p : BidirectionalProfile redescentModel)
    (hmono : AntitoneOn p.z (Set.Icc 0 p.horizon)) :
    9 / 11 - Real.log (20 / 11) ≤ bidirectionalTotalRisk p := by
  set t₀ : ℝ := Real.log (20 / 11)
  have ht₀_pos : 0 < t₀ := Real.log_pos (by norm_num)
  have hexp_t₀ : Real.exp (-t₀) = 11 / 20 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 20 / 11)]; norm_num
  rcases le_or_gt t₀ p.horizon with hT | hT
  · have hint_full : IntervalIntegrable
        (fun t ↦ redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t))
        volume 0 p.horizon :=
      ((runningPenalty_redescentModel_continuousOn p).mono
        (Set.uIcc_of_le p.hhorizon).subset).intervalIntegrable
    have hint_left : IntervalIntegrable
        (fun t ↦ redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t))
        volume 0 t₀ :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le ht₀_pos.le, Set.uIcc_of_le p.hhorizon]
        exact Set.Icc_subset_Icc_right hT)
    have hint_right : IntervalIntegrable
        (fun t ↦ redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t))
        volume t₀ p.horizon :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le hT, Set.uIcc_of_le p.hhorizon]
        exact Set.Icc_subset_Icc_left ht₀_pos.le)
    have hsplit : (∫ t in (0 : ℝ)..t₀,
          redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t)) ≤
        ∫ t in (0 : ℝ)..p.horizon,
          redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hT fun _ _ ↦ redescentModel.runningPenalty_nonneg _ _)
    have hlow_int : (∫ t in (0 : ℝ)..t₀, ((20 / 11 : ℝ) * Real.exp (-t) - 1)) ≤
        ∫ t in (0 : ℝ)..t₀,
          redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t) := by
      refine intervalIntegral.integral_mono_on ht₀_pos.le
        (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).sub
          continuous_const).intervalIntegrable 0 t₀) hint_left fun t ht ↦ ?_
      have ht_full : t ∈ Set.Icc 0 p.horizon := ⟨ht.1, ht.2.trans hT⟩
      have hz_le : p.z t ≤ 1 / 5 := by
        have h0 := hmono (Set.left_mem_Icc.mpr p.hhorizon) ht_full ht.1
        rwa [p.hz_start, rm_zStart] at h0
      refine le_trans ?_ (redescentModel.runningPenalty_antitone_depth
        (p.hz_range t ht_full).1 hz_le (bidirectionalProfileState p t))
      rw [runningPenalty_redescentModel, bidirectionalProfileState_redescentModel]
      exact (le_of_eq (by ring)).trans (le_max_right 0 _)
    have hftc : (∫ t in (0 : ℝ)..t₀, ((20 / 11 : ℝ) * Real.exp (-t) - 1)) = 9 / 11 - t₀ := by
      have hd : ∀ t ∈ Set.uIcc 0 t₀,
          HasDerivAt (fun s ↦ -(20 / 11 : ℝ) * Real.exp (-s) - s)
            ((20 / 11 : ℝ) * Real.exp (-t) - 1) t := fun t _ ↦ by
        convert (((hasDerivAt_neg t).exp).const_mul (-(20 / 11 : ℝ))).sub (hasDerivAt_id' t)
          using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).sub
          continuous_const).intervalIntegrable 0 t₀), hexp_t₀]
      norm_num; ring
    have hterm_nn : 0 ≤ redescentModel.psi (bidirectionalProfileState p p.horizon) := by
      rw [rm_psi, bidirectionalProfileState_redescentModel]; positivity
    dsimp only [bidirectionalTotalRisk]; linarith
  · have hrun_nn : 0 ≤ ∫ t in (0 : ℝ)..p.horizon,
        redescentModel.runningPenalty (p.z t) (bidirectionalProfileState p t) :=
      intervalIntegral.integral_nonneg p.hhorizon fun _ _ ↦
        redescentModel.runningPenalty_nonneg _ _
    have hexp_gt : (11 / 20 : ℝ) < Real.exp (-p.horizon) :=
      hexp_t₀ ▸ Real.exp_lt_exp.mpr (neg_lt_neg hT)
    have hpsi_gt : (11 / 10 : ℝ) < redescentModel.psi (bidirectionalProfileState p p.horizon) := by
      rw [rm_psi, bidirectionalProfileState_redescentModel]; linarith
    dsimp only [bidirectionalTotalRisk]; linarith

/-- Every bidirectional profile of `redescentModel` with `AntitoneOn p.z (Set.Icc 0 p.horizon)`
satisfies `J_24(p) ≥ 24 * (9 / 11 - log (20 / 11))` (`prop:monotonicity-impossible`). -/
theorem monotone_scalarCost_ge_on_redescentModel (p : BidirectionalProfile redescentModel)
    (hmono : AntitoneOn p.z (Set.Icc 0 p.horizon)) :
    24 * (9 / 11 - Real.log (20 / 11)) ≤ bidirectionalScalarCost p 24 := by
  have hr := monotone_totalRisk_ge_on_redescentModel p hmono
  dsimp only [bidirectionalScalarCost]; linarith [p.hhorizon]

/-- Corollary for globally antitone `z : ℝ → ℝ` on `redescentModel`. -/
theorem monotone_scalarCost_ge_of_antitone (p : BidirectionalProfile redescentModel)
    (hmono : Antitone p.z) :
    24 * (9 / 11 - Real.log (20 / 11)) ≤ bidirectionalScalarCost p 24 :=
  monotone_scalarCost_ge_on_redescentModel p (hmono.antitoneOn _)

/-- Every admissible monotone profile `q : PureProfile redescentModel` satisfies
`q.scalarCost 24 ≥ 24 * (9 / 11 - log (20 / 11))` (`prop:monotonicity-impossible`). -/
theorem pureProfile_scalarCost_ge_on_redescentModel (q : PureProfile redescentModel) :
    24 * (9 / 11 - Real.log (20 / 11)) ≤ q.scalarCost 24 := by
  rw [← bidirectionalScalarCost_toBidirectional]
  exact monotone_scalarCost_ge_on_redescentModel q.toBidirectional
    q.toDepthTrajectory.z_antitoneOn

/-! ### Explicit Four-Piece Re-Descent Profile (`prop:monotonicity-impossible`) -/

/-- Total duration `T_rd = 4.03802 = 403802 / 100000` of the four-piece re-descent profile. -/
noncomputable def redescentHorizon : ℝ := 403802 / 100000

/-- Explicit four-piece depth trajectory (`1 / 5 → 199 / 1000 → 2` hold `4` `→ 0`) from the proof
of `prop:monotonicity-impossible`, moving at rate `-100` on `[0, 0.00001]`, `+100` on
`[0.00001, 0.01802]`, `0` on `[0.01802, 4.01802]`, and `-100` on `[4.01802, 4.03802]`. -/
noncomputable def redescentDepth (t : ℝ) : ℝ :=
  if t ≤ 1 / 100000 then 1 / 5 - 100 * t
  else if t ≤ 1802 / 100000 then 199 / 1000 + 100 * (t - 1 / 100000)
  else if t ≤ 401802 / 100000 then 2
  else 2 - 100 * (t - 401802 / 100000)

/-- Knot values of `redescentDepth` exhibiting `1 / 5 → 199 / 1000 → 2` hold `4` `→ 0`. -/
theorem redescentDepth_knots :
    redescentDepth 0 = 1 / 5 ∧
    redescentDepth (1 / 100000) = 199 / 1000 ∧
    redescentDepth (1802 / 100000) = 2 ∧
    redescentDepth (401802 / 100000) = 2 ∧
    redescentDepth redescentHorizon = 0 := by
  norm_num [redescentDepth, redescentHorizon]

/-- `redescentDepth` is globally `100`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_redescentDepth : LipschitzWith 100 redescentDepth := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, abs_of_nonpos (sub_nonpos.mpr hxy)]
  dsimp only [redescentDepth]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma redescentDepth_deriv_off_knots {t : ℝ} (h1 : t ≠ 1 / 100000)
    (h2 : t ≠ 1802 / 100000) (h3 : t ≠ 401802 / 100000) :
    ∃ v ∈ Set.Icc (-100 : ℝ) 100,
      HasDerivAt redescentDepth v t ∧ (redescentDepth t < 1 / 10 → v = -100) := by
  rcases lt_trichotomy t (1 / 100000) with ht1 | rfl | ht1
  · refine ⟨-100, by norm_num, ?_, fun _ ↦ rfl⟩
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 5 : ℝ) - 100 * s) (-100) t := by
      convert (hasDerivAt_const t (1 / 5 : ℝ)).sub ((hasDerivAt_id' t).const_mul 100) using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with s (hs : s < 1 / 100000)
    dsimp only [redescentDepth]; split_ifs <;> linarith
  · exact absurd rfl h1
  · rcases lt_trichotomy t (1802 / 100000) with ht2 | rfl | ht2
    · refine ⟨100, by norm_num, ?_, fun hlt ↦ ?_⟩
      · have hd : HasDerivAt (fun s : ℝ ↦ (199 / 1000 : ℝ) + 100 * (s - 1 / 100000)) 100 t := by
          convert (hasDerivAt_const t (199 / 1000 : ℝ)).add
            (((hasDerivAt_id' t).sub_const (1 / 100000 : ℝ)).const_mul 100) using 1; ring
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        dsimp only [redescentDepth]; split_ifs <;> linarith [hs.1, hs.2]
      · exfalso; dsimp only [redescentDepth] at hlt; split_ifs at hlt <;> linarith
    · exact absurd rfl h2
    · rcases lt_trichotomy t (401802 / 100000) with ht3 | rfl | ht3
      · refine ⟨0, by norm_num, ?_, fun hlt ↦ ?_⟩
        · refine (hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht2 ht3] with s hs
          dsimp only [redescentDepth]; split_ifs <;> linarith [hs.1, hs.2]
        · exfalso; dsimp only [redescentDepth] at hlt; split_ifs at hlt <;> linarith
      · exact absurd rfl h3
      · refine ⟨-100, by norm_num, ?_, fun _ ↦ rfl⟩
        have hd : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) - 100 * (s - 401802 / 100000)) (-100) t := by
          convert (hasDerivAt_const t (2 : ℝ)).sub
            (((hasDerivAt_id' t).sub_const (401802 / 100000 : ℝ)).const_mul 100) using 1; ring
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht3] with s (hs : 401802 / 100000 < s)
        dsimp only [redescentDepth]; split_ifs <;> linarith

/-- Admissible four-piece bidirectional re-descent profile on `redescentModel`
(`prop:monotonicity-impossible`). -/
noncomputable def redescentProfile : BidirectionalProfile redescentModel where
  horizon := redescentHorizon
  hhorizon := by norm_num [redescentHorizon]
  z := redescentDepth
  hz_ac := lipschitzWith_redescentDepth.lipschitzOnWith.absolutelyContinuousOnInterval
  hz_range := fun t ht ↦ by
    rw [rm_zMax]; dsimp only [redescentDepth, redescentHorizon] at ht ⊢
    split_ifs <;> constructor <;> linarith [ht.1, ht.2]
  hz_start := by rw [rm_zStart]; exact redescentDepth_knots.1
  hz_end := redescentDepth_knots.2.2.2.2
  hz_first_hit := fun t ht ↦ by
    dsimp only [redescentDepth, redescentHorizon] at ht ⊢
    split_ifs <;> linarith [ht.1, ht.2]
  hz_rate := by
    have hne (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hne (1 / 100000), hne (1802 / 100000), hne (401802 / 100000)]
      with t h1 h2 h3 _
    obtain ⟨v, hv, hd, _⟩ := redescentDepth_deriv_off_knots h1 h2 h3
    rw [rm_zDotMax]; exact ⟨hd.deriv.symm ▸ hd, hd.deriv.symm ▸ hv⟩
  hz_exit := by
    have hne (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hne (1 / 100000), hne (1802 / 100000), hne (401802 / 100000)]
      with t h1 h2 h3 _ _ hlt
    rw [rm_zExit] at hlt; rw [rm_zDotMax]
    obtain ⟨v, _, hd, hex⟩ := redescentDepth_deriv_off_knots h1 h2 h3
    exact hd.deriv.trans (hex hlt)
  g := fun _ ↦ ()
  hg_meas := measurable_const
  hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
    redescentModel_isFeasibleGas (by
      dsimp only [redescentDepth, redescentHorizon] at ht ⊢
      split_ifs <;> constructor <;> linarith [ht.1, ht.2])

/-- `redescentProfile` genuinely re-descends and is not antitone on `[0, T_rd]`. -/
theorem not_antitoneOn_redescentProfile :
    ¬AntitoneOn redescentProfile.z (Set.Icc 0 redescentProfile.horizon) := by
  intro hanti
  have hle := @hanti 0 (by norm_num [redescentProfile, redescentHorizon])
    (1802 / 100000) (by norm_num [redescentProfile, redescentHorizon]) (by norm_num)
  change redescentDepth (1802 / 100000) ≤ redescentDepth 0 at hle
  rw [redescentDepth_knots.2.2.1, redescentDepth_knots.1] at hle
  norm_num at hle

/-- Upper bound on the total risk of `redescentProfile` matching display `(760)–(761)` of
`prop:monotonicity-impossible`:
`R_rd ≤ 0.01802 * (1801 / 2199) + 2 * exp(-4.03802)`. -/
theorem redescentProfile_totalRisk_le :
    bidirectionalTotalRisk redescentProfile ≤
      (1802 / 100000 : ℝ) * (1801 / 2199) + 2 * Real.exp (-403802 / 100000) := by
  let t₂ : ℝ := 1802 / 100000
  have ht₂_nn : (0 : ℝ) ≤ t₂ := by norm_num [t₂]
  have ht₂_le : t₂ ≤ redescentProfile.horizon := by
    norm_num [t₂, redescentProfile, redescentHorizon]
  have hint_full : IntervalIntegrable
      (fun t ↦ redescentModel.runningPenalty (redescentProfile.z t)
        (bidirectionalProfileState redescentProfile t))
      volume 0 redescentProfile.horizon :=
    ((runningPenalty_redescentModel_continuousOn redescentProfile).mono
      (Set.uIcc_of_le redescentProfile.hhorizon).subset).intervalIntegrable
  have hint_left : IntervalIntegrable
      (fun t ↦ redescentModel.runningPenalty (redescentProfile.z t)
        (bidirectionalProfileState redescentProfile t)) volume 0 t₂ :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le ht₂_nn, Set.uIcc_of_le redescentProfile.hhorizon]
      exact Set.Icc_subset_Icc_right ht₂_le)
  have hint_right : IntervalIntegrable
      (fun t ↦ redescentModel.runningPenalty (redescentProfile.z t)
        (bidirectionalProfileState redescentProfile t)) volume t₂ redescentProfile.horizon :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le ht₂_le, Set.uIcc_of_le redescentProfile.hhorizon]
      exact Set.Icc_subset_Icc_left ht₂_nn)
  have hright_zero : (∫ t in t₂..redescentProfile.horizon,
      redescentModel.runningPenalty (redescentProfile.z t)
        (bidirectionalProfileState redescentProfile t)) = 0 := by
    have hzero : EqOn (fun t ↦ redescentModel.runningPenalty (redescentProfile.z t)
        (bidirectionalProfileState redescentProfile t)) (fun _ ↦ (0 : ℝ))
        (Set.uIcc t₂ redescentProfile.horizon) := by
      rw [Set.uIcc_of_le ht₂_le]; intro t ht
      dsimp only
      rw [runningPenalty_redescentModel, bidirectionalProfileState_redescentModel]
      change max 0 ((2 * Real.exp (-t) - (1 + redescentDepth t / 2)) /
        (1 + redescentDepth t / 2)) = 0
      have hz_nn : 0 ≤ redescentDepth t := by
        dsimp only [redescentDepth, redescentProfile, redescentHorizon, t₂] at ht ⊢
        split_ifs <;> linarith [ht.1, ht.2]
      have hpos_den : 0 < 1 + redescentDepth t / 2 := by linarith
      have hle_num : 2 * Real.exp (-t) ≤ 1 + redescentDepth t / 2 := by
        by_cases ht3 : t ≤ 401802 / 100000
        · have hz2 : redescentDepth t = 2 := by
            dsimp only [redescentDepth, t₂] at ht ⊢; split_ifs <;> linarith [ht.1]
          have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          linarith
        · push Not at ht3
          have he1_gt : (2 : ℝ) < Real.exp t := by
            have hq := Real.quadratic_le_exp_of_nonneg (x := t) (by linarith)
            nlinarith
          have hexp_lt : 2 * Real.exp (-t) < 1 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
            exact he1_gt
          linarith
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_num) hpos_den.le)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hleft_le : (∫ t in (0 : ℝ)..t₂,
      redescentModel.runningPenalty (redescentProfile.z t)
        (bidirectionalProfileState redescentProfile t)) ≤ t₂ * (1801 / 2199) := by
    have hconst : (∫ _ in (0 : ℝ)..t₂, (1801 / 2199 : ℝ)) = t₂ * (1801 / 2199) := by
      simp [smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht₂_nn hint_left intervalIntegrable_const fun t ht ↦ ?_
    rw [runningPenalty_redescentModel, bidirectionalProfileState_redescentModel]
    change max 0 ((2 * Real.exp (-t) - (1 + redescentDepth t / 2)) /
      (1 + redescentDepth t / 2)) ≤ 1801 / 2199
    have hz_ge : (199 / 1000 : ℝ) ≤ redescentDepth t := by
      dsimp only [redescentDepth, t₂] at ht ⊢; split_ifs <;> linarith [ht.1, ht.2]
    have hexp_le : 2 * Real.exp (-t) ≤ 2 := by
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      linarith
    refine max_le (by norm_num) ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hterm_eq : redescentModel.psi
      (bidirectionalProfileState redescentProfile redescentProfile.horizon) =
      2 * Real.exp (-403802 / 100000) := by
    rw [rm_psi, bidirectionalProfileState_redescentModel]
    change 2 * Real.exp (-redescentHorizon) = _
    norm_num [redescentHorizon]
  dsimp only [bidirectionalTotalRisk]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hright_zero,
    add_zero, hterm_eq]
  dsimp only [t₂] at hleft_le
  linarith

/-- Strict total-risk improvement `R_rd < r_0 = 9 / 11 - log (20 / 11)` of `redescentProfile`
over every monotone profile (`prop:monotonicity-impossible`). -/
theorem redescentProfile_totalRisk_lt :
    bidirectionalTotalRisk redescentProfile < 9 / 11 - Real.log (20 / 11) := by
  linarith [redescentProfile_totalRisk_le, exp_neg_redescentHorizon_lt,
    log_twenty_elevenths_bounds.2]

/-- Strict scalarized cost improvement at `λ = 24`:
`J_24(redescentProfile) < 24 * (9 / 11 - log (20 / 11))` (`prop:monotonicity-impossible`). -/
theorem redescentProfile_scalarCost_lt :
    bidirectionalScalarCost redescentProfile 24 < 24 * (9 / 11 - Real.log (20 / 11)) := by
  have hr := redescentProfile_totalRisk_le
  have hexp := exp_neg_redescentHorizon_lt
  have hlog := log_twenty_elevenths_bounds.2
  dsimp only [bidirectionalScalarCost]
  change redescentHorizon + 24 * bidirectionalTotalRisk redescentProfile < _
  norm_num [redescentHorizon] at hr ⊢
  linarith

/-- Failure of optimality of monotone ascent in the unrestricted bidirectional extension with
integrated oversaturation (`prop:monotonicity-impossible`): on `redescentModel`, the explicit
four-piece re-descent profile `redescentProfile` achieves strictly smaller `J_24` cost than the
universal monotone lower bound `24 * (9 / 11 - log (20 / 11))`, and hence strictly beats every
monotone bidirectional profile and every admissible `PureProfile`. -/
theorem monotonicity_impossible_bidirectional :
    bidirectionalScalarCost redescentProfile 24 < 24 * (9 / 11 - Real.log (20 / 11)) ∧
    (∀ p : BidirectionalProfile redescentModel,
      AntitoneOn p.z (Set.Icc 0 p.horizon) →
      bidirectionalScalarCost redescentProfile 24 < bidirectionalScalarCost p 24) ∧
    (∀ q : PureProfile redescentModel,
      bidirectionalScalarCost redescentProfile 24 < q.scalarCost 24) :=
  ⟨redescentProfile_scalarCost_lt,
   fun p hmono ↦ redescentProfile_scalarCost_lt.trans_le
     (monotone_scalarCost_ge_on_redescentModel p hmono),
   fun q ↦ redescentProfile_scalarCost_lt.trans_le
     (pureProfile_scalarCost_ge_on_redescentModel q)⟩

end Papers.arxiv_2510_17551
end
