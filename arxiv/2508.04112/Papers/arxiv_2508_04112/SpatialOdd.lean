module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.FormalJetCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Odd-Order Spatial Dispersive-Dissipative PDEs and Hyperbolic Relaxations

Formalizes the purely spatial odd-leading-order dispersive-dissipative PDE family, its `m`-component
hyperbolic relaxation, quadratic energy conservation/dissipation, the two-step symbolic jet
construction for arbitrary odd `m = 2p + 1 ≥ 3`, and the sharp repaired Dafermos relative-energy
convergence theorems under standard Lean axioms.

## Main declarations
* `IsSpatialOddLimitSolution`, `isSpatialOddLimitSolution_of_classical`, `gardnerFlux`,
  `IsKdVLimitSolution`, `IsKdVBurgersLimitSolution`, `IsGardnerLimitSolution`.
* `spatialWeights`, `spatialOddFlux`, `spatialOddSource`, `spatialOddEntropyFlux`,
  `spatialOddDissipation`, `IsSpatialOddEntropySolution`,
  `hasDerivAt_spatialOddEnergy_of_classical`, `isSpatialOddEntropySolution_of_classical`.
* `oddApproxJet`, `maxOrder_oddApproxJet`, `tauZeroPart_oddApproxJet_lt`,
  `tauZeroPart_oddApproxJet_last`, `evalJetPoly_oddApproxJet_aux_eq`, `spatialOddWellPreparedInit`,
  `oddFullJet`, `spatialOdd_relEntropy_bound`, `weightedRelEntropyInit_oddFullJet_eq_sum`,
  `spatialOdd_threeTerm_le_of_relEntropy` (asymptotic convergence theorems, counterexamples, and
  witness in `SpatialOddCounterexample.lean`).

## Source correspondence
* Section 3, Eq. (3.2), Eq. (3.3)
  (lines 541–599 of `arXiv:2508.04112v2`); Section 3.1: Eq. (3.6),
  Eq. (3.7), Eq. (3.9), Eq. (3.12),
  Theorem 3.2, Eq. (3.19), Eq. (3.24),
  Eq. (3.28) (lines 692–1106).

## Formalization notes
1. In Eq. (3.9) (line 750), `- \delta_{j,1} \sigma_0 \mu \bar{q}_1` prints an
   extraneous `\sigma_0` relative to Eq. (3.7) (line 715); `oddApproxJet`
   satisfies Eq. (3.7) exactly.
2. In Theorem 3.2 (lines 855–871), unmodified initial data yields
   `O(\sqrt{\tau})` rather than `O(\tau)` when `\mu > 0` and `m ≥ 3`, and fails at `O(1)` when
   `m = 1` and `\mu > 0` (counterexamples and sharp repaired theorems in
   `SpatialOddCounterexample.lean`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace Asymptotics
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Odd-order limit PDE and KdV / KdV-Burgers / Gardner specializations -/

/-- Weak periodic solution on `(0, T) × AddCircle L` of the odd-order spatial PDE
`∂_t u + f'(u) ∂_x u - μ ∂_{xx} u + σ₀ ∂_x^m u = 0` with `L^2` initial trace `u₀`. -/
def IsSpatialOddLimitSolution (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ) (μ σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) : Prop :=
  HasInitialL2Trace L u u₀ ∧
  ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
    weakPartial L T ⊤ m 1 0 u z.1 z.2 + deriv f (u z.1 z.2) * weakPartial L T ⊤ m 0 1 u z.1 z.2 -
      μ * weakPartial L T ⊤ m 0 2 u z.1 z.2 + σ₀ * weakPartial L T ⊤ m 0 m u z.1 z.2 = 0
theorem isSpatialOddLimitSolution_def (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ) (μ σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u = (HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ m 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ m 0 1 u z.1 z.2 -
          μ * weakPartial L T ⊤ m 0 2 u z.1 z.2 + σ₀ * weakPartial L T ⊤ m 0 m u z.1 z.2 = 0) :=
  by rfl
@[simp] theorem isSpatialOddLimitSolution_iff (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ)
    (μ σ₀ : ℝ) (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ m 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ m 0 1 u z.1 z.2 -
          μ * weakPartial L T ⊤ m 0 2 u z.1 z.2 + σ₀ * weakPartial L T ⊤ m 0 m u z.1 z.2 = 0 :=
  by rfl

/-- Classical `C^k` (`max 2 m ≤ k`) periodic solutions satisfy `IsSpatialOddLimitSolution`. -/
theorem isSpatialOddLimitSolution_of_classical {L T : ℝ} [Fact (0 < L)] {m : ℕ} {k : WithTop ℕ∞}
    {f : ℝ → ℝ} {μ σ₀ : ℝ} {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hm : ((max 2 m : ℕ) : WithTop ℕ∞) ≤ k)
    (hu₀ : ∀ x : AddCircle L, u 0 x = u₀ x)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      iteratedPeriodicPartial 1 0 u t x + deriv f (u t x) * iteratedPeriodicPartial 0 1 u t x -
        μ * iteratedPeriodicPartial 0 2 u t x + σ₀ * iteratedPeriodicPartial 0 m u t x = 0) :
    IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u := by
  let M : ℕ := max 2 m
  have htr : HasInitialL2Trace L u u₀ := by
    rw [show u₀ = u 0 from funext fun x ↦ (hu₀ x).symm]; exact hasInitialL2Trace_of_contDiff hu
  have heq (α β : ℕ) (hαβ : α + β ≤ M) :
      Function.uncurry (weakPartial L T ⊤ m α β u) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
        Function.uncurry (iteratedPeriodicPartial α β u) := by
    rw [← weakPartial_eq_iteratedPeriodicPartial_of_contDiff (L := L) (T := T) (p := ⊤) hu hm hαβ]
    exact weakPartial_ae_eq_of_param L T ⊤ m ⊤ M α β u
  refine ⟨htr, ?_⟩
  filter_upwards [heq 1 0 (by omega), heq 0 1 (by omega), heq 0 2 (by omega), heq 0 m (by omega),
    Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)]
    with ⟨t, x⟩ h10 h01 h02 h0m ht
  dsimp only [Function.uncurry] at h10 h01 h02 h0m ⊢; rw [h10, h01, h02, h0m]; exact hpde t ht x

/-- Quadratic-cubic scalar flux `f(a) = σ * a^2 / 2 + a^3 / 3` of the Gardner equation. -/
def gardnerFlux (σ a : ℝ) : ℝ := σ * a ^ 2 / 2 + a ^ 3 / 3
theorem gardnerFlux_def (σ a : ℝ) : gardnerFlux σ a = σ * a ^ 2 / 2 + a ^ 3 / 3 := by rfl
@[simp] theorem gardnerFlux_apply (σ a : ℝ) : gardnerFlux σ a = σ * a ^ 2 / 2 + a ^ 3 / 3 := by rfl
theorem contDiff_gardnerFlux (σ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (gardnerFlux σ) :=
  (((contDiff_id.pow 2).const_smul σ).div_const 2).add ((contDiff_id.pow 3).div_const 3)
theorem deriv_gardnerFlux (σ a : ℝ) : deriv (gardnerFlux σ) a = σ * a + a ^ 2 :=
  (((((hasDerivAt_id a).pow 2).const_mul σ).div_const 2).add
    (((hasDerivAt_id a).pow 3).div_const 3)).congr_deriv (by simp; ring) |>.deriv
theorem memW2InftyLoc_gardnerFlux (σ : ℝ) : MemW2InftyLoc (gardnerFlux σ) :=
  memW2InftyLoc_of_contDiff (contDiff_gardnerFlux σ)

/-- Periodic weak solution of the Korteweg-de Vries equation `∂_t u + u ∂_x u + ∂_x^3 u = 0`. -/
def IsKdVLimitSolution (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop := IsSpatialOddLimitSolution L T 3 burgersFlux 0 1 u₀ u
theorem isKdVLimitSolution_def (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) :
    IsKdVLimitSolution L T u₀ u = IsSpatialOddLimitSolution L T 3 burgersFlux 0 1 u₀ u := by rfl
@[simp] theorem isKdVLimitSolution_iff (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) :
    IsKdVLimitSolution L T u₀ u ↔ IsSpatialOddLimitSolution L T 3 burgersFlux 0 1 u₀ u := by rfl

/-- Periodic weak solution of the KdV-Burgers equation
`∂_t u + u ∂_x u - μ ∂_{xx} u + ∂_x^3 u = 0`. -/
def IsKdVBurgersLimitSolution (L T : ℝ) [Fact (0 < L)] (μ : ℝ) (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop := IsSpatialOddLimitSolution L T 3 burgersFlux μ 1 u₀ u
theorem isKdVBurgersLimitSolution_def (L T : ℝ) [Fact (0 < L)] (μ : ℝ) (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : IsKdVBurgersLimitSolution L T μ u₀ u =
      IsSpatialOddLimitSolution L T 3 burgersFlux μ 1 u₀ u := by rfl
@[simp] theorem isKdVBurgersLimitSolution_iff (L T : ℝ) [Fact (0 < L)] (μ : ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) : IsKdVBurgersLimitSolution L T μ u₀ u ↔
      IsSpatialOddLimitSolution L T 3 burgersFlux μ 1 u₀ u := by rfl

/-- Periodic weak solution of the Gardner equation `∂_t u + (σ u + u^2) ∂_x u + ∂_x^3 u = 0`. -/
def IsGardnerLimitSolution (L T : ℝ) [Fact (0 < L)] (σ : ℝ) (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop := IsSpatialOddLimitSolution L T 3 (gardnerFlux σ) 0 1 u₀ u
theorem isGardnerLimitSolution_def (L T : ℝ) [Fact (0 < L)] (σ : ℝ) (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : IsGardnerLimitSolution L T σ u₀ u =
      IsSpatialOddLimitSolution L T 3 (gardnerFlux σ) 0 1 u₀ u := by rfl
@[simp] theorem isGardnerLimitSolution_iff (L T : ℝ) [Fact (0 < L)] (σ : ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) : IsGardnerLimitSolution L T σ u₀ u ↔
      IsSpatialOddLimitSolution L T 3 (gardnerFlux σ) 0 1 u₀ u := by rfl

/-! ### Section 2: Hyperbolic relaxation system, entropy pair, and classical energy dissipation -/

/-- Quadratic energy weights `(1, τ, ..., τ)` for `m`-component purely spatial hyperbolizations. -/
def spatialWeights (m : ℕ) (τ : ℝ) : Fin m → ℝ := fun j ↦ if j.val = 0 then 1 else τ
theorem spatialWeights_def (m : ℕ) (τ : ℝ) :
    spatialWeights m τ = fun j ↦ if j.val = 0 then 1 else τ := by rfl
@[simp] theorem spatialWeights_apply (m : ℕ) (τ : ℝ) (j : Fin m) :
    spatialWeights m τ j = if j.val = 0 then 1 else τ := by rfl
theorem spatialWeights_nonneg {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin m) :
    0 ≤ spatialWeights m τ j := by rw [spatialWeights_apply]; split_ifs <;> linarith
theorem spatialWeights_pos {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (j : Fin m) :
    0 < spatialWeights m τ j := by rw [spatialWeights_apply]; split_ifs <;> linarith
/-- Flux vector of the `m`-component odd-order spatial hyperbolic relaxation system. -/
def spatialOddFlux (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) : ℝ :=
  if j.val = 0 then f (q j) + σ₀ * q ⟨m - 1, Nat.sub_lt j.pos zero_lt_one⟩
  else τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩
theorem spatialOddFlux_def (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ) : spatialOddFlux m f σ₀ τ = fun j q ↦
    if j.val = 0 then f (q j) + σ₀ * q ⟨m - 1, Nat.sub_lt j.pos zero_lt_one⟩
    else τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl
@[simp] theorem spatialOddFlux_apply (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) :
    spatialOddFlux m f σ₀ τ j q = if j.val = 0 then
      f (q j) + σ₀ * q ⟨m - 1, Nat.sub_lt j.pos zero_lt_one⟩
    else τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl
/-- Source vector of the `m`-component odd-order spatial hyperbolic relaxation system. -/
def spatialOddSource (m : ℕ) (μ σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) : ℝ :=
  if h0 : j.val = 0 then 0
  else τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * q ⟨m - j.val, by have := j.isLt; omega⟩ -
    if j.val = 1 then μ * q j else 0)
theorem spatialOddSource_def (m : ℕ) (μ σ₀ τ : ℝ) : spatialOddSource m μ σ₀ τ = fun j q ↦
    if h0 : j.val = 0 then 0
    else τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * q ⟨m - j.val, by have := j.isLt; omega⟩ -
      if j.val = 1 then μ * q j else 0) := by rfl
@[simp] theorem spatialOddSource_apply (m : ℕ) (μ σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) :
    spatialOddSource m μ σ₀ τ j q = if h0 : j.val = 0 then 0
      else τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * q ⟨m - j.val, by have := j.isLt; omega⟩ -
        if j.val = 1 then μ * q j else 0) := by rfl
/-- Entropy flux pairing `q_j` with `q_{m - 1 - j}` for the odd-order hyperbolic system. -/
def spatialOddEntropyFlux (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ) (q : Fin m → ℝ) : ℝ :=
  (if hm : 0 < m then scalarEntropyFlux f (q ⟨0, hm⟩) else 0) +
    (σ₀ / 2) * ∑ j : Fin m, (-1 : ℝ) ^ j.val * q j * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩
theorem spatialOddEntropyFlux_def (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ) (q : Fin m → ℝ) :
    spatialOddEntropyFlux m f σ₀ q = (if hm : 0 < m then scalarEntropyFlux f (q ⟨0, hm⟩) else 0) +
      (σ₀ / 2) * ∑ j : Fin m, (-1 : ℝ) ^ j.val * q j *
        q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl
@[simp] theorem spatialOddEntropyFlux_apply (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ) (q : Fin m → ℝ) :
    spatialOddEntropyFlux m f σ₀ q = (if hm : 0 < m then scalarEntropyFlux f (q ⟨0, hm⟩) else 0) +
      (σ₀ / 2) * ∑ j : Fin m, (-1 : ℝ) ^ j.val * q j *
        q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl
/-- Quadratic energy dissipation rate `-μ q_1^2` (for `1 < m`) of the odd-order relaxation. -/
def spatialOddDissipation (m : ℕ) (μ : ℝ) (q : Fin m → ℝ) : ℝ :=
  if h : 1 < m then -μ * (q ⟨1, h⟩) ^ 2 else 0
theorem spatialOddDissipation_def (m : ℕ) (μ : ℝ) (q : Fin m → ℝ) :
    spatialOddDissipation m μ q = if h : 1 < m then -μ * (q ⟨1, h⟩) ^ 2 else 0 := by rfl
@[simp] theorem spatialOddDissipation_apply (m : ℕ) (μ : ℝ) (q : Fin m → ℝ) :
    spatialOddDissipation m μ q = if h : 1 < m then -μ * (q ⟨1, h⟩) ^ 2 else 0 := by rfl
theorem spatialOddDissipation_nonpos (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (q : Fin m → ℝ) :
    spatialOddDissipation m μ q ≤ 0 := by
  rw [spatialOddDissipation_apply]; split_ifs with h <;> [nlinarith [sq_nonneg (q ⟨1, h⟩)]; rfl]
/-- Periodic Dafermos entropy solution of the odd-order spatial hyperbolic relaxation system. -/
def IsSpatialOddEntropySolution (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ) (μ σ₀ τ : ℝ)
    (qInit : Fin m → AddCircle L → ℝ) (q : Fin m → ℝ → AddCircle L → ℝ) : Prop :=
  IsPeriodicEntropySolution L T (spatialOddFlux m f σ₀ τ) (spatialOddSource m μ σ₀ τ)
    (weightedQuadraticEntropy (spatialWeights m τ)) (spatialOddEntropyFlux m f σ₀)
    (spatialOddDissipation m μ) qInit q
theorem isSpatialOddEntropySolution_def (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ)
    (μ σ₀ τ : ℝ) (qInit : Fin m → AddCircle L → ℝ) (q : Fin m → ℝ → AddCircle L → ℝ) :
    IsSpatialOddEntropySolution L T m f μ σ₀ τ qInit q =
      IsPeriodicEntropySolution L T (spatialOddFlux m f σ₀ τ) (spatialOddSource m μ σ₀ τ)
        (weightedQuadraticEntropy (spatialWeights m τ)) (spatialOddEntropyFlux m f σ₀)
        (spatialOddDissipation m μ) qInit q := by rfl
@[simp] theorem isSpatialOddEntropySolution_iff (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ)
    (μ σ₀ τ : ℝ) (qInit : Fin m → AddCircle L → ℝ) (q : Fin m → ℝ → AddCircle L → ℝ) :
    IsSpatialOddEntropySolution L T m f μ σ₀ τ qInit q ↔
      IsPeriodicEntropySolution L T (spatialOddFlux m f σ₀ τ) (spatialOddSource m μ σ₀ τ)
        (weightedQuadraticEntropy (spatialWeights m τ)) (spatialOddEntropyFlux m f σ₀)
        (spatialOddDissipation m μ) qInit q := by rfl

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

private lemma neg_one_pow_sub_one_odd {m : ℕ} (hodd : Odd m) (j : Fin m) :
    (-1 : ℝ) ^ (m - 1 - j.val) = (-1 : ℝ) ^ j.val := by
  have hmul : (-1 : ℝ) ^ (m - 1 - j.val) * (-1 : ℝ) ^ j.val = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by have := j.isLt; omega)]
    obtain ⟨p, rfl⟩ := hodd; simp [pow_mul]
  nlinarith [sq_nonneg ((-1 : ℝ) ^ (m - 1 - j.val) - (-1 : ℝ) ^ j.val), neg_one_pow_sq j.val]

private lemma neg_one_pow_sub_odd {m : ℕ} (hodd : Odd m) {j : Fin m} (hj : j.val ≠ 0) :
    (-1 : ℝ) ^ (m - j.val) = -((-1 : ℝ) ^ j.val) := by
  have hmul : (-1 : ℝ) ^ (m - j.val) * (-1 : ℝ) ^ j.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel (by have := j.isLt; omega)]
    obtain ⟨p, rfl⟩ := hodd; simp [pow_add, pow_mul]
  nlinarith [sq_nonneg ((-1 : ℝ) ^ (m - j.val) + (-1 : ℝ) ^ j.val), neg_one_pow_sq j.val]

private lemma sum_odd_rev_symm {m : ℕ} (hodd : Odd m) (a b : Fin m → ℝ) :
    ∑ j : Fin m, (-1 : ℝ) ^ j.val * a ⟨m - 1 - j.val, by have := j.isLt; omega⟩ * b j =
      ∑ j : Fin m, (-1 : ℝ) ^ j.val * a j * b ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by
  refine Finset.sum_bij (fun j _ ↦ ⟨m - 1 - j.val, by have := j.isLt; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ j _ hij ↦ by ext; have := congrArg Fin.val hij; dsimp at this; omega)
    (fun j _ ↦ ⟨⟨m - 1 - j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, by
      ext; dsimp; omega⟩)
    (fun j _ ↦ ?_)
  dsimp only
  rw [neg_one_pow_sub_one_odd hodd j,
    show (⟨m - 1 - (m - 1 - j.val), by have := j.isLt; omega⟩ : Fin m) = j by ext; dsimp; omega]

private lemma sum_odd_comp_skew {m : ℕ} (hodd : Odd m) (g : Fin m → Fin m → ℝ)
    (hgsym : ∀ i j, g i j = g j i) :
    ∑ j : Fin m, (if h0 : j.val = 0 then (0 : ℝ)
      else (-1 : ℝ) ^ j.val * g j ⟨m - j.val, by have := j.isLt; omega⟩) = 0 := by
  let S := ∑ j : Fin m, (if h0 : j.val = 0 then (0 : ℝ)
    else (-1 : ℝ) ^ j.val * g j ⟨m - j.val, by have := j.isLt; omega⟩)
  have hneg : S = -S := by
    dsimp [S]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun j _ ↦ if h0 : j.val = 0 then j else ⟨m - j.val, by have := j.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ j _ hij ↦ by
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
          simp only [hi, hj, ↓reduceDIte] at hij <;>
          first | (ext; omega) | (have := congrArg Fin.val hij; dsimp at this; omega))
      (fun j _ ↦ ⟨if h0 : j.val = 0 then j else ⟨m - j.val, by have := j.isLt; omega⟩,
        Finset.mem_univ _, by
        by_cases hj : j.val = 0
        · simp [hj]
        · have hne : m - j.val ≠ 0 := by have := j.isLt; omega
          simp only [hj, hne, ↓reduceDIte]; ext; dsimp; omega⟩)
      (fun j _ ↦ ?_)
    by_cases hj : j.val = 0
    · simp [hj]
    · have hne : m - j.val ≠ 0 := by have := j.isLt; omega
      simp only [hj, hne, ↓reduceDIte]
      rw [show (⟨m - (m - j.val), by omega⟩ : Fin m) = j by ext; dsimp; omega,
        neg_one_pow_sub_odd hodd hj, hgsym]; ring
  linarith

private lemma contDiff_spatialOddEntropyFlux {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (σ₀ : ℝ) :
    ContDiff ℝ 1 (spatialOddEntropyFlux m f σ₀) := by
  rw [funext (spatialOddEntropyFlux_apply m f σ₀)]
  refine ContDiff.add ?_ (contDiff_const.mul (ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_pi.1 contDiff_id j)).mul
      (contDiff_pi.1 contDiff_id (⟨m - 1 - j.val, by have := j.isLt; omega⟩ : Fin m))))
  split_ifs with hm <;> [exact (contDiff_one_scalarEntropyFlux hf).comp
    (contDiff_pi.1 contDiff_id (⟨0, hm⟩ : Fin m)); exact contDiff_const]

theorem contDiff_weightedQuadraticEntropy {m : ℕ} (w : Fin m → ℝ) :
    ContDiff ℝ 1 (weightedQuadraticEntropy w) := by
  rw [funext (weightedQuadraticEntropy_apply w)]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_pi.1 contDiff_id j).pow 2)

private lemma continuous_spatialOddDissipation (m : ℕ) (μ : ℝ) :
    Continuous (spatialOddDissipation m μ) := by
  rw [funext (spatialOddDissipation_apply m μ)]; split_ifs with h1m
  · exact continuous_const.mul ((continuous_apply (⟨1, h1m⟩ : Fin m)).pow 2)
  · exact continuous_const

private lemma classical_odd_entropy_identity {L : ℝ} {m : ℕ} (hodd : Odd m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {μ σ₀ τ : ℝ} (hτ : τ ≠ 0) {q : Fin m → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin m, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) {t x : ℝ}
    (hbal : ∀ j : Fin m,
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ spatialOddFlux m f σ₀ τ j (fun i ↦ q i t (y : AddCircle L))) x =
        spatialOddSource m μ σ₀ τ j (fun i ↦ q i t (x : AddCircle L))) :
    deriv (fun s ↦ weightedQuadraticEntropy (spatialWeights m τ)
        (fun i ↦ q i s (x : AddCircle L))) t +
      deriv (fun y : ℝ ↦ spatialOddEntropyFlux m f σ₀ (fun i ↦ q i t (y : AddCircle L))) x =
      spatialOddDissipation m μ (fun i ↦ q i t (x : AddCircle L)) := by
  have hm_pos : 0 < m := hodd.pos
  let qv : Fin m → ℝ := fun i ↦ q i t (x : AddCircle L)
  let qt : Fin m → ℝ := fun i ↦ deriv (fun s : ℝ ↦ q i s (x : AddCircle L)) t
  let qx : Fin m → ℝ := fun i ↦ deriv (fun y : ℝ ↦ q i t (y : AddCircle L)) x
  have hdt (i : Fin m) : HasDerivAt (fun s : ℝ ↦ q i s (x : AddCircle L)) (qt i) t :=
    ((hq_c1 i).comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ 1 fun s : ℝ ↦ (s, x))
      |>.differentiable one_ne_zero t).hasDerivAt
  have hdx (i : Fin m) : HasDerivAt (fun y : ℝ ↦ q i t (y : AddCircle L)) (qx i) x :=
    ((hq_c1 i).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 fun y : ℝ ↦ (t, y))
      |>.differentiable one_ne_zero x).hasDerivAt
  have hd_eta : deriv (fun s ↦ weightedQuadraticEntropy (spatialWeights m τ)
      (fun i ↦ q i s (x : AddCircle L))) t = ∑ j : Fin m, spatialWeights m τ j * qv j * qt j := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin m,
        (spatialWeights m τ j / 2) * (q j s (x : AddCircle L)) ^ 2)
        (∑ j : Fin m, spatialWeights m τ j * qv j * qt j) t :=
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ by
        simpa only [Pi.pow_apply] using (((hdt j).pow 2).const_mul
          (spatialWeights m τ j / 2)).congr_deriv (by dsimp [qv, qt]; ring)
    simpa only [weightedQuadraticEntropy_apply] using hsum.deriv
  have hd_psi : deriv (fun y : ℝ ↦ spatialOddEntropyFlux m f σ₀
      (fun i ↦ q i t (y : AddCircle L))) x =
      qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩ +
        σ₀ * ∑ j : Fin m, (-1 : ℝ) ^ j.val * qv j * qx ⟨m - 1 - j.val, by omega⟩ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ if hm : 0 < m then
        scalarEntropyFlux f (q ⟨0, hm⟩ t (y : AddCircle L)) else 0)
        (qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩) x := by
      simp only [hm_pos, ↓reduceDIte]
      exact HasDerivAt.congr_deriv ((hasDerivAt_scalarEntropyFlux hf (qv ⟨0, hm_pos⟩)).comp x
        (hdx ⟨0, hm_pos⟩)) (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (σ₀ / 2) * ∑ j : Fin m, (-1 : ℝ) ^ j.val *
        q j t (y : AddCircle L) * q ⟨m - 1 - j.val, by omega⟩ t (y : AddCircle L))
        ((σ₀ / 2) * ∑ j : Fin m, (-1 : ℝ) ^ j.val *
          (qx j * qv ⟨m - 1 - j.val, by omega⟩ + qv j * qx ⟨m - 1 - j.val, by omega⟩)) x := by
      refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ?_).const_mul (σ₀ / 2)
      exact HasDerivAt.congr_deriv
        (show HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ j.val * q j t ↑y *
            q ⟨m - 1 - j.val, by omega⟩ t ↑y) _ x from
          ((hdx j).const_mul ((-1 : ℝ) ^ j.val)).mul (hdx ⟨m - 1 - j.val, by omega⟩))
        (by dsimp [qv, qx]; ring)
    have h12 : deriv (fun y : ℝ ↦ spatialOddEntropyFlux m f σ₀
        (fun i ↦ q i t (y : AddCircle L))) x =
        qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩ +
          (σ₀ / 2) * ∑ j : Fin m, (-1 : ℝ) ^ j.val *
            (qx j * qv ⟨m - 1 - j.val, by omega⟩ + qv j * qx ⟨m - 1 - j.val, by omega⟩) := by
      simpa only [spatialOddEntropyFlux_apply] using (HasDerivAt.fun_add h1 h2).deriv
    rw [h12]; congr 1; simp only [Finset.sum_add_distrib, mul_add]
    have hrew := sum_odd_rev_symm hodd qx qv; simp only [mul_assoc] at hrew
    have hrew' : ∑ j : Fin m, (-1 : ℝ) ^ j.val * (qx j * qv ⟨m - 1 - j.val, by omega⟩) =
        ∑ j : Fin m, (-1 : ℝ) ^ j.val * (qv j * qx ⟨m - 1 - j.val, by omega⟩) := by
      rw [← hrew]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [← mul_assoc]; simp only [mul_assoc] at hrew' ⊢; rw [hrew']; ring
  have hterm (j : Fin m) : spatialWeights m τ j * qv j * qt j =
      (if j = ⟨0, hm_pos⟩ then -(qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩)
        else 0) - σ₀ * ((-1 : ℝ) ^ j.val * qv j * qx ⟨m - 1 - j.val, by omega⟩) +
      σ₀ * (if h0 : j.val = 0 then (0 : ℝ)
        else (-1 : ℝ) ^ j.val * (qv j * qv ⟨m - j.val, by omega⟩)) -
      (if j.val = 1 then μ * (qv j) ^ 2 else 0) := by
    have hb := hbal j
    have hj0_iff : j.val = 0 ↔ j = ⟨0, hm_pos⟩ := ⟨fun h0 ↦ by ext; exact h0, fun h0 ↦ by simp [h0]⟩
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hm_pos⟩ := hj0_iff.1 hj0; subst hj_eq
      have hdf : HasDerivAt (fun y : ℝ ↦ spatialOddFlux m f σ₀ τ ⟨0, hm_pos⟩
          (fun i ↦ q i t (y : AddCircle L)))
          (deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩ + σ₀ * qx ⟨m - 1, by omega⟩) x := by
        simp only [spatialOddFlux_apply, ↓reduceIte]
        exact ((hf.differentiable one_ne_zero (qv ⟨0, hm_pos⟩)).hasDerivAt.comp x
          (hdx ⟨0, hm_pos⟩)).add ((hdx ⟨m - 1, by omega⟩).const_mul σ₀)
      rw [hdf.deriv] at hb
      simp only [spatialOddSource_apply, spatialWeights_apply, ↓reduceIte, ↓reduceDIte,
        Nat.zero_ne_one, pow_zero, Nat.sub_zero] at hb ⊢
      linear_combination qv ⟨0, hm_pos⟩ * hb
    · have hdf : HasDerivAt (fun y : ℝ ↦ spatialOddFlux m f σ₀ τ j
          (fun i ↦ q i t (y : AddCircle L)))
          (τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val * qx ⟨m - 1 - j.val, by omega⟩) x := by
        simp only [spatialOddFlux_apply, hj0, ↓reduceIte]
        exact (hdx ⟨m - 1 - j.val, by omega⟩).const_mul (τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val)
      rw [hdf.deriv] at hb
      simp only [spatialOddSource_apply, spatialWeights_apply, hj0, mt hj0_iff.2 hj0,
        ↓reduceIte, ↓reduceDIte] at hb ⊢
      have hmul : τ * qt j + σ₀ * (-1 : ℝ) ^ j.val * qx ⟨m - 1 - j.val, by omega⟩ =
          σ₀ * (-1 : ℝ) ^ j.val * qv ⟨m - j.val, by omega⟩ -
            if j.val = 1 then μ * qv j else 0 := by
        have h := congrArg (τ * ·) hb; dsimp [qt] at h ⊢
        have h1 : τ * (τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val * qx ⟨m - 1 - j.val, by omega⟩) =
            σ₀ * (-1 : ℝ) ^ j.val * qx ⟨m - 1 - j.val, by omega⟩ := by field_simp
        have h2 : τ * (τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * qv ⟨m - j.val, by omega⟩ -
            if j.val = 1 then μ * qv j else 0)) =
            σ₀ * (-1 : ℝ) ^ j.val * qv ⟨m - j.val, by omega⟩ -
            if j.val = 1 then μ * qv j else 0 := by field_simp
        linarith
      by_cases hj1 : j.val = 1 <;> simp only [hj1, ↓reduceIte] at hmul ⊢ <;>
        linear_combination qv j * hmul
  have hdiss : (∑ j : Fin m, if j.val = 1 then μ * qv j ^ 2 else 0) =
      if h : 1 < m then μ * qv ⟨1, h⟩ ^ 2 else 0 := by
    split_ifs with h1m
    · simp_rw [show ∀ j : Fin m, (j.val = 1) ↔ j = ⟨1, h1m⟩ from
        fun j ↦ ⟨fun h ↦ by ext; exact h, fun h ↦ by simp [h]⟩]; simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.val ≠ 1 by omega]
  rw [hd_eta, hd_psi, Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, spatialOddDissipation_apply, hdiss,
    sum_odd_comp_skew hodd (fun i j ↦ qv i * qv j) (fun _ _ ↦ mul_comm _ _)]
  split_ifs <;> ring

theorem hasDerivAt_integral_c1_lift {L : ℝ} [Fact (0 < L)] {F : ℝ → AddCircle L → ℝ}
    (hF_lift : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ F z.1 z.2)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L, F t x)
      (∫ x : AddCircle L, periodicTestTimeDeriv F t₀ x) t₀ := by
  let F' : ℝ → AddCircle L → ℝ := fun t x ↦ periodicTestTimeDeriv F t x
  have hq_sp :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
  have hp_quot : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle L)) :=
    (IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples L)))
      |>.isQuotientMap (continuous_id.prodMap (AddCircle.continuous_mk' L))
      (Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective)
  have hF_cont (t : ℝ) : Continuous (F t) :=
    hq_sp.continuous_iff.2 (hF_lift.continuous.comp (continuous_const.prodMk continuous_id))
  have hF'_cont : Continuous (fun q : ℝ × AddCircle L ↦ F' q.1 q.2) := by
    refine hp_quot.continuous_iff.2 ?_
    have heq : (fun q : ℝ × AddCircle L ↦ F' q.1 q.2) ∘
          Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle L) =
        fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ F w.1 w.2) z (1, 0) := by
      ext ⟨t, y⟩; dsimp [F', Prod.map]; rw [periodicTestTimeDeriv_def]
      exact ((hF_lift.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hF_lift.continuous_fderiv one_ne_zero)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ univ) hF'_cont.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ M) (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x t ht ↦ hM (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩) (integrable_const M)
    (.of_forall fun x t _ ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        dsimp only [F']; rw [periodicTestTimeDeriv_apply]
        exact ((hF_lift.comp (contDiff_id.prodMk contDiff_const :
          ContDiff ℝ 1 fun s : ℝ ↦ (s, y))).differentiable one_ne_zero t).hasDerivAt)).2

/-- Classical periodic energy dissipation identity `d/dt ∫ η(q) dx = ∫ D_odd(q) dx` for odd `m`. -/
theorem hasDerivAt_spatialOddEnergy_of_classical {L : ℝ} [Fact (0 < L)] {m : ℕ} (hodd : Odd m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {μ σ₀ τ : ℝ} (hτ : τ ≠ 0)
    {q : Fin m → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin m, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) (t₀ : ℝ)
    (hbal : ∀ (j : Fin m) (t x : ℝ),
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ spatialOddFlux m f σ₀ τ j (fun i ↦ q i t (y : AddCircle L))) x =
        spatialOddSource m μ σ₀ τ j (fun i ↦ q i t (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (spatialWeights m τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, spatialOddDissipation m μ (fun i ↦ q i t₀ x)) t₀ := by
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin m ↦ q i z.1 z.2) := contDiff_pi.2 hq_c1
  let F : ℝ → AddCircle L → ℝ := fun t x ↦
    weightedQuadraticEntropy (spatialWeights m τ) (fun i ↦ q i t x)
  have hd_int := hasDerivAt_integral_c1_lift (F := F)
    ((contDiff_weightedQuadraticEntropy (spatialWeights m τ)).comp hQ_c1) t₀
  let Ψ : AddCircle L → ℝ := fun x ↦ spatialOddEntropyFlux m f σ₀ (fun i ↦ q i t₀ x)
  have hΨ_c1 : ContDiff ℝ 1 (spaceCover Ψ) := by
    rw [spaceCover_def]; exact ((contDiff_spatialOddEntropyFlux hf σ₀).comp hQ_c1).comp
      (contDiff_const.prodMk contDiff_id)
  have hq_sp :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
  have hi_Ψx : Integrable (periodicSpaceDeriv Ψ) volume := by
    refine (hq_sp.continuous_iff.2 ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have heq : periodicSpaceDeriv Ψ ∘ QuotientAddGroup.mk = deriv (spaceCover Ψ) := by
      ext y; exact periodicSpaceDeriv_coe Ψ y
    rw [heq]; exact hΨ_c1.continuous_deriv le_rfl
  have hi_D : Integrable (fun x : AddCircle L ↦ spatialOddDissipation m μ (fun i ↦ q i t₀ x))
      volume := by
    refine ((continuous_spatialOddDissipation m μ).comp (continuous_pi fun i ↦ ?_))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hq_sp.continuous_iff.2
      ((hq_c1 i).continuous.comp (continuous_const.prodMk continuous_id))
  have hint_eq : ∫ x : AddCircle L, periodicTestTimeDeriv F t₀ x =
      ∫ x : AddCircle L, spatialOddDissipation m μ (fun i ↦ q i t₀ x) := by
    have hpt : (fun x : AddCircle L ↦ periodicTestTimeDeriv F t₀ x) =
        fun x : AddCircle L ↦
          spatialOddDissipation m μ (fun i ↦ q i t₀ x) - periodicSpaceDeriv Ψ x := by
      ext x; induction x using QuotientAddGroup.induction_on with
      | H y =>
        rw [periodicTestTimeDeriv_apply, periodicSpaceDeriv_coe, spaceCover_def]
        dsimp [F, Ψ]
        linarith [classical_odd_entropy_identity hodd hf hτ hq_c1 (fun j ↦ hbal j t₀ y)]
    rw [hpt, integral_sub hi_D hi_Ψx, integral_periodicSpaceDeriv_eq_zero hΨ_c1, sub_zero]
  rwa [hint_eq] at hd_int

/-- Every `C^1` periodic classical solution of the odd-order hyperbolic system with `τ ≠ 0` is an
`IsSpatialOddEntropySolution`. -/
theorem isSpatialOddEntropySolution_of_classical {L T : ℝ} [Fact (0 < L)] {m : ℕ} (hodd : Odd m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {μ σ₀ τ : ℝ} (hT : 0 < T) (hτ : τ ≠ 0)
    {qInit : Fin m → AddCircle L → ℝ} {q : Fin m → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin m, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hq_init : ∀ (j : Fin m) (x : AddCircle L), q j 0 x = qInit j x)
    (hbal : ∀ (j : Fin m), ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ spatialOddFlux m f σ₀ τ j (fun i ↦ q i t (y : AddCircle L))) x =
        spatialOddSource m μ σ₀ τ j (fun i ↦ q i t (x : AddCircle L))) :
    IsSpatialOddEntropySolution L T m f μ σ₀ τ qInit q := by
  refine isPeriodicEntropySolution_of_classical hT hq_c1 ?_ ?_
    (contDiff_weightedQuadraticEntropy (spatialWeights m τ))
    (contDiff_spatialOddEntropyFlux hf σ₀) (continuous_spatialOddDissipation m μ) hq_init hbal
    fun t ht x ↦ (classical_odd_entropy_identity hodd hf hτ hq_c1 (fun j ↦ hbal j t ht x)).le
  · intro j; rw [funext (spatialOddFlux_apply m f σ₀ τ j)]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      exact (hf.comp (contDiff_pi.1 contDiff_id j)).add
        (contDiff_const.mul (contDiff_pi.1 contDiff_id _))
    · simp only [hj0, ↓reduceIte]
      exact contDiff_const.mul (contDiff_pi.1 contDiff_id _)
  · intro j; rw [funext (spatialOddSource_apply m μ σ₀ τ j)]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte]; exact continuous_const
    · simp only [hj0, ↓reduceDIte]
      refine continuous_const.mul ((continuous_const.mul (continuous_apply _)).sub ?_)
      by_cases hj1 : j.val = 1 <;> simp only [hj1, ↓reduceIte]
      · exact continuous_const.mul (continuous_apply j)
      · exact continuous_const

/-! ### Section 3: Iterative symbolic jet construction for odd `m = 2p + 1 ≥ 3` -/

private lemma tauZeroPart_add (P Q : JetPoly) :
    (P.add Q).tauZeroPart = (P.tauZeroPart).add Q.tauZeroPart := by
  simp [JetPoly.tauZeroPart_def, JetPoly.add_def, List.filter_append]
private lemma tauZeroPart_map {g : JetMonom → JetMonom}
    (hg : ∀ mon, (g mon).tauPow = mon.tauPow) (P : JetPoly) :
    JetPoly.tauZeroPart (P.map g) = P.tauZeroPart.map g := by
  simp_rw [JetPoly.tauZeroPart_def]
  induction P with
  | nil => rfl
  | cons mon Q ih => simp only [List.map_cons, List.filter_cons, hg mon]; split_ifs <;> simp [ih]
private lemma tauZeroPart_scale (c : ℝ) (P : JetPoly) :
    (P.scale c).tauZeroPart = (P.tauZeroPart).scale c := by
  simpa [JetPoly.scale_def] using
    tauZeroPart_map (g := fun mon ↦ { mon with coeff := c * mon.coeff }) (fun _ ↦ rfl) P
private lemma tauZeroPart_dx (P : JetPoly) : (P.dx).tauZeroPart = (P.tauZeroPart).dx := by
  simpa [JetPoly.dx_def] using
    tauZeroPart_map (g := fun mon ↦ { mon with xOrd := mon.xOrd + 1 }) (fun _ ↦ rfl) P
private lemma tauZeroPart_dt (P : JetPoly) : (P.dt).tauZeroPart = (P.tauZeroPart).dt := by
  simpa [JetPoly.dt_def] using
    tauZeroPart_map (g := fun mon ↦ { mon with tOrd := mon.tOrd + 1 }) (fun _ ↦ rfl) P
private lemma tauZeroPart_antiDx (P : JetPoly) :
    (P.antiDx).tauZeroPart = (P.tauZeroPart).antiDx := by
  simpa [JetPoly.antiDx_def] using
    tauZeroPart_map (g := fun mon ↦ { mon with xOrd := mon.xOrd - 1 }) (fun _ ↦ rfl) P
private lemma tauZeroPart_tauDt (P : JetPoly) : (P.tauDt).tauZeroPart = [] := by
  induction P with
  | nil => rw [JetPoly.tauDt_nil, JetPoly.tauZeroPart_def]; rfl
  | cons mon Q ih =>
    rw [JetPoly.tauDt_cons, JetPoly.tauZeroPart_def, List.filter_cons]
    simpa [← JetPoly.tauZeroPart_def] using ih

/-- Single two-step update of the symbolic jet tuple for odd `m = 2p + 1`. -/
def oddJetStep (p r : ℕ) (μ σ₀ : ℝ) (prev : Fin (2 * p + 1) → JetPoly) :
    Fin (2 * p + 1) → JetPoly :=
  if hr : r < p then
    let jL : Fin (2 * p + 1) := ⟨p - r, by omega⟩; let jR : Fin (2 * p + 1) := ⟨p + r, by omega⟩
    let q1Idx : Fin (2 * p + 1) := ⟨1, by omega⟩
    let qHi : JetPoly := (prev jR).dx.add (((prev jL).tauDt.scale (σ₀ * (-1 : ℝ) ^ (p - r))).add
      (if p - r = 1 then (prev q1Idx).scale (-σ₀ * μ) else []))
    let qLo : JetPoly :=
      ((prev jL).add (qHi.tauDt.scale (-σ₀ * (-1 : ℝ) ^ (p + r + 1)))).antiDx
    fun j ↦ if j.val = p + r + 1 then qHi else if j.val = p - r - 1 then qLo else prev j
  else prev
theorem oddJetStep_def (p r : ℕ) (μ σ₀ : ℝ) (prev : Fin (2 * p + 1) → JetPoly) :
    oddJetStep p r μ σ₀ prev = if hr : r < p then
      let jL : Fin (2 * p + 1) := ⟨p - r, by omega⟩; let jR : Fin (2 * p + 1) := ⟨p + r, by omega⟩
      let q1Idx : Fin (2 * p + 1) := ⟨1, by omega⟩
      let qHi : JetPoly := (prev jR).dx.add (((prev jL).tauDt.scale (σ₀ * (-1 : ℝ) ^ (p - r))).add
        (if p - r = 1 then (prev q1Idx).scale (-σ₀ * μ) else []))
      let qLo : JetPoly :=
        ((prev jL).add (qHi.tauDt.scale (-σ₀ * (-1 : ℝ) ^ (p + r + 1)))).antiDx
      fun j ↦ if j.val = p + r + 1 then qHi else if j.val = p - r - 1 then qLo else prev j
    else prev := by rfl
private def oddJetIter (p : ℕ) (μ σ₀ : ℝ) : ℕ → Fin (2 * p + 1) → JetPoly
  | 0 => fun j ↦ if j.val = p then JetPoly.single 0 0 p 1 else []
  | r + 1 => oddJetStep p r μ σ₀ (oddJetIter p μ σ₀ r)
private lemma oddJetIter_eq_rec (p : ℕ) (μ σ₀ : ℝ) (n : ℕ) :
    oddJetIter p μ σ₀ n = Nat.rec (motive := fun _ ↦ Fin (2 * p + 1) → JetPoly)
      (fun j ↦ if j.val = p then JetPoly.single 0 0 p 1 else [])
      (fun r prev ↦ oddJetStep p r μ σ₀ prev) n := by induction n <;> simp [oddJetIter, *]
/-- Symbolic jet tuple `q̄` of the odd-order hyperbolic system for `m = 2p + 1`. -/
def oddApproxJet (p : ℕ) (μ σ₀ : ℝ) : Fin (2 * p + 1) → JetPoly := oddJetIter p μ σ₀ p
theorem oddApproxJet_def (p : ℕ) (μ σ₀ : ℝ) : oddApproxJet p μ σ₀ =
    Nat.rec (motive := fun _ ↦ Fin (2 * p + 1) → JetPoly)
      (fun j ↦ if j.val = p then JetPoly.single 0 0 p 1 else [])
      (fun r prev ↦ oddJetStep p r μ σ₀ prev) p := oddJetIter_eq_rec p μ σ₀ p

private theorem oddJetIter_spec {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1) :
    ∀ r : ℕ, r ≤ p →
      (∀ j : Fin (2 * p + 1), p - r ≤ j.val → j.val ≤ p + r →
        JetPoly.MinXOrder (p - r) (oddJetIter p μ σ₀ r j) ∧
        JetPoly.MaxOrder (p + r) (oddJetIter p μ σ₀ r j) ∧
        (oddJetIter p μ σ₀ r j).tauZeroPart = (if j.val = 2 * p then
          (JetPoly.single 0 0 (2 * p) 1).add (JetPoly.single 0 0 1 (-σ₀ * μ))
        else JetPoly.single 0 0 j.val 1)) ∧
      (∀ (j : Fin (2 * p + 1))
          (hj : (p - r < j.val ∧ j.val ≤ p) ∨ (p < j.val ∧ j.val ≤ p + r)),
        ∀ (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ t : ℝ) (x : AddCircle L),
          τ * evalJetPoly L T (2 * p + 1) u τ (oddJetIter p μ σ₀ r j).dt t x +
            σ₀ * (-1 : ℝ) ^ j.val * evalJetPoly L T (2 * p + 1) u τ
              (oddJetIter p μ σ₀ r ⟨2 * p - j.val, by have := j.isLt; omega⟩).dx t x =
          σ₀ * (-1 : ℝ) ^ j.val * evalJetPoly L T (2 * p + 1) u τ
              (oddJetIter p μ σ₀ r ⟨2 * p + 1 - j.val, by have := j.isLt; omega⟩) t x -
            (if j.val = 1 then μ * evalJetPoly L T (2 * p + 1) u τ
              (oddJetIter p μ σ₀ r j) t x else 0)) := by
  intro r; induction r with
  | zero =>
    refine fun _ ↦ ⟨fun j hlo hhi ↦ ?_, fun _ hj ↦ by omega⟩
    have hjp : j.val = p := by omega
    simp only [oddJetIter, hjp, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
    rw [ite_eq_right_iff.2 fun h : p = 2 * p ↦ by omega]
    exact ⟨JetPoly.minXOrder_single (d := 0) (α := 0) (β := p) 1 le_rfl,
      JetPoly.maxOrder_single (d := 0) (α := 0) (β := p) 1 (by omega), by
      simp [JetPoly.tauZeroPart_def, JetPoly.single_def]⟩
  | succ r ih =>
    intro hr1; have hr : r < p := by omega
    obtain ⟨ih_ord, ih_eq⟩ := ih hr.le
    let prev := oddJetIter p μ σ₀ r
    let jL : Fin (2 * p + 1) := ⟨p - r, by omega⟩
    let jR : Fin (2 * p + 1) := ⟨p + r, by omega⟩
    let q1Idx : Fin (2 * p + 1) := ⟨1, by omega⟩
    let qHi : JetPoly := (prev jR).dx.add (((prev jL).tauDt.scale (σ₀ * (-1 : ℝ) ^ (p - r))).add
      (if p - r = 1 then (prev q1Idx).scale (-σ₀ * μ) else []))
    let qLo : JetPoly :=
      ((prev jL).add (qHi.tauDt.scale (-σ₀ * (-1 : ℝ) ^ (p + r + 1)))).antiDx
    have hstep : oddJetIter p μ σ₀ (r + 1) = fun j ↦
        if j.val = p + r + 1 then qHi else if j.val = p - r - 1 then qLo else prev j := by
      simp [oddJetIter, oddJetStep, hr, prev, jL, jR, q1Idx, qHi, qLo]
    obtain ⟨hL_min, hL_max, hL_z⟩ := ih_ord jL le_rfl (by dsimp [jL]; omega)
    obtain ⟨hR_min, hR_max, hR_z⟩ := ih_ord jR (by dsimp [jR]; omega) le_rfl
    have hHi_min : JetPoly.MinXOrder (p - r) qHi := by
      refine (hR_min.dx.mono (by omega)).add ((hL_min.tauDt.scale _).add ?_)
      split_ifs with hp1 <;> [exact (show q1Idx = jL by ext; dsimp [q1Idx, jL]; omega) ▸
        hL_min.scale _; exact JetPoly.minXOrder_nil _]
    have hHi_max : JetPoly.MaxOrder (p + (r + 1)) qHi := by
      refine JetPoly.MaxOrder.add (by simpa [Nat.add_assoc] using hR_max.dx)
        (JetPoly.MaxOrder.add (by simpa [Nat.add_assoc] using hL_max.tauDt.scale _) ?_)
      split_ifs with hp1 <;> [exact (show q1Idx = jL by ext; dsimp [q1Idx, jL]; omega) ▸
        (hL_max.scale _).mono (by omega); exact JetPoly.maxOrder_nil _]
    have hHi_z : qHi.tauZeroPart = if p + r + 1 = 2 * p then
          (JetPoly.single 0 0 (2 * p) 1).add (JetPoly.single 0 0 1 (-σ₀ * μ))
        else JetPoly.single 0 0 (p + r + 1) 1 := by
      dsimp only [qHi]
      rw [tauZeroPart_add, tauZeroPart_dx, tauZeroPart_add, tauZeroPart_scale, tauZeroPart_tauDt,
        JetPoly.scale_nil _, hR_z,
        ite_eq_right_iff.2 fun h : jR.val = 2 * p ↦ by dsimp [jR] at h; omega,
        show (JetPoly.single 0 0 jR.val 1).dx = JetPoly.single 0 0 (p + r + 1) 1 by
          simp [JetPoly.single_def, jR]]
      by_cases hp1 : p - r = 1
      · rw [ite_eq_left_iff.2 fun h ↦ absurd hp1 h,
          ite_eq_left_iff.2 fun h ↦ absurd (by omega : p + r + 1 = 2 * p) h,
          show q1Idx = jL by ext; dsimp [q1Idx, jL]; omega, tauZeroPart_scale]
        change (JetPoly.single 0 0 (p + r + 1) 1).add
            (JetPoly.add [] (JetPoly.scale (-σ₀ * μ) (oddJetIter p μ σ₀ r jL).tauZeroPart)) =
          (JetPoly.single 0 0 (2 * p) 1).add (JetPoly.single 0 0 1 (-σ₀ * μ))
        rw [hL_z, ite_eq_right_iff.2 fun h : jL.val = 2 * p ↦ by dsimp [jL] at h; omega,
          show p + r + 1 = 2 * p by omega]
        simp [JetPoly.single_def, JetPoly.add_def, jL, hp1]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hp1,
          ite_eq_right_iff.2 fun h : p + r + 1 = 2 * p ↦ by omega]
        simp [JetPoly.tauZeroPart_def, JetPoly.add_def]
    have hLo_arg_min : JetPoly.MinXOrder (p - r)
        ((prev jL).add (qHi.tauDt.scale (-σ₀ * (-1 : ℝ) ^ (p + r + 1)))) :=
      hL_min.add (hHi_min.tauDt.scale _)
    have hLo_arg_min1 := hLo_arg_min.mono (show 1 ≤ p - r by omega)
    have hLo_min : JetPoly.MinXOrder (p - (r + 1)) qLo :=
      JetPoly.MinXOrder.antiDx ((show p - r = p - (r + 1) + 1 by omega) ▸ hLo_arg_min)
    have hLo_max : JetPoly.MaxOrder (p + (r + 1)) qLo := by
      dsimp only [qLo]; simpa [Nat.add_sub_cancel] using
        ((hL_max.mono (by omega)).add (hHi_max.tauDt.scale _)).antiDx_sub_one hLo_arg_min1
    have hLo_z : qLo.tauZeroPart = JetPoly.single 0 0 (p - (r + 1)) 1 := by
      dsimp only [qLo]
      rw [tauZeroPart_antiDx, tauZeroPart_add, tauZeroPart_scale, tauZeroPart_tauDt]
      change ((oddJetIter p μ σ₀ r jL).tauZeroPart.add (JetPoly.scale _ [])).antiDx = _
      rw [hL_z, ite_eq_right_iff.2 fun h : jL.val = 2 * p ↦ by dsimp [jL] at h; omega]
      simp [JetPoly.single_def, JetPoly.add_def, jL, show p - r - 1 = p - (r + 1) by omega]
    refine ⟨fun j hlo hhi ↦ ?_, fun j hj L T _ u τ t x ↦ ?_⟩
    · rw [hstep]; dsimp only
      by_cases h1 : j.val = p + r + 1
      · rw [ite_eq_left_iff.2 fun h ↦ absurd h1 h, h1]
        exact ⟨hHi_min.mono (by omega), hHi_max, hHi_z⟩
      · by_cases h2 : j.val = p - r - 1
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_left_iff.2 fun h ↦ absurd h2 h, h2,
            ite_eq_right_iff.2 fun h : p - r - 1 = 2 * p ↦ by omega]
          exact ⟨by simpa [show p - (r + 1) = p - r - 1 by omega] using hLo_min, hLo_max,
            by simpa [show p - (r + 1) = p - r - 1 by omega] using hLo_z⟩
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_right_iff.2 fun h ↦ absurd h h2]
          obtain ⟨hm1, hm2, hz⟩ := ih_ord j (by omega) (by omega)
          exact ⟨hm1.mono (by omega), hm2.mono (by omega), hz⟩
    · rw [hstep]
      have hunch (i : Fin (2 * p + 1)) (hi1 : p - r ≤ i.val) (hi2 : i.val ≤ p + r) :
          (if i.val = p + r + 1 then qHi else if i.val = p - r - 1 then qLo else prev i) =
            prev i := by simp [show i.val ≠ p + r + 1 by omega, show i.val ≠ p - r - 1 by omega]
      by_cases hj_lo : j.val = p - r
      · have hj_eq : j = jL := Fin.ext hj_lo; subst hj_eq
        rw [show (⟨2 * p - jL.val, by omega⟩ : Fin (2 * p + 1)) = jR by ext; dsimp [jR]; omega,
          show (⟨2 * p + 1 - jL.val, by omega⟩ : Fin (2 * p + 1)) = ⟨p + r + 1, by omega⟩ by
            ext; dsimp [jL]; omega]
        dsimp only
        rw [hunch jL le_rfl (by dsimp [jL]; omega), hunch jR (by dsimp [jR]; omega) le_rfl,
          ite_eq_left_iff.2 fun h ↦ absurd (rfl : p + r + 1 = p + r + 1) h]
        dsimp only [qHi]
        simp only [evalJetPoly_add, evalJetPoly_scale, evalJetPoly_tauDt, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hsign : (σ₀ * (-1 : ℝ) ^ (p - r)) * (σ₀ * (-1 : ℝ) ^ (p - r)) = 1 := by
          linear_combination ((-1 : ℝ) ^ (p - r)) ^ 2 * hσ + neg_one_pow_sq (p - r)
        by_cases hp1 : p - r = 1
        · have hq1 : q1Idx = jL := by ext; dsimp [q1Idx, jL]; omega
          rw [hq1, show jL.val = 1 by dsimp [jL]; exact hp1]
          simp only [hp1, ↓reduceIte, evalJetPoly_scale, Pi.smul_apply, smul_eq_mul] at hsign ⊢
          have hσ2 : σ₀ * (-σ₀ * μ) = -μ := by linear_combination -μ * hσ
          linear_combination
            -(τ * evalJetPoly L T (2 * p + 1) u τ (prev jL).dt t x) * hsign +
              evalJetPoly L T (2 * p + 1) u τ (prev jL) t x * hσ2
        · rw [show jL.val = p - r from rfl]
          simp only [hp1, ↓reduceIte, evalJetPoly_nil, Pi.zero_apply, add_zero, sub_zero]
          linear_combination -(τ * evalJetPoly L T (2 * p + 1) u τ (prev jL).dt t x) * hsign
      · by_cases hj_hi : j.val = p + r + 1
        · have h1_idx : (⟨2 * p - j.val, by have := j.isLt; omega⟩ : Fin (2 * p + 1)) =
              ⟨p - r - 1, by omega⟩ := by ext; dsimp; omega
          have h2_idx : (⟨2 * p + 1 - j.val, by have := j.isLt; omega⟩ : Fin (2 * p + 1)) = jL := by
            ext; dsimp [jL]; omega
          rw [h1_idx, h2_idx]
          dsimp only; rw [hj_hi]
          simp only [↓reduceIte, show p - r - 1 ≠ p + r + 1 by omega]
          rw [ite_eq_right_iff.2 fun h : p + r + 1 = 1 ↦ by omega, sub_zero,
            hunch jL le_rfl (by dsimp [jL]; omega)]
          dsimp only [qLo]; rw [JetPoly.dx_antiDx_eq hLo_arg_min1]
          simp only [evalJetPoly_add, evalJetPoly_scale, evalJetPoly_tauDt, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          have hsign : (σ₀ * (-1 : ℝ) ^ (p + r + 1)) * (-σ₀ * (-1 : ℝ) ^ (p + r + 1)) = -1 := by
            linear_combination -(((-1 : ℝ) ^ (p + r + 1)) ^ 2) * hσ - neg_one_pow_sq (p + r + 1)
          linear_combination (τ * evalJetPoly L T (2 * p + 1) u τ qHi.dt t x) * hsign
        · dsimp only
          rw [hunch j (by omega) (by omega),
            hunch ⟨2 * p - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega),
            hunch ⟨2 * p + 1 - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          exact ih_eq j (by omega) L T u τ t x

/-- Total derivative order of `oddApproxJet p μ σ₀ j` is at most `2p = m - 1` when `1 ≤ p`. -/
theorem maxOrder_oddApproxJet {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    (j : Fin (2 * p + 1)) : JetPoly.MaxOrder (2 * p) (oddApproxJet p μ σ₀ j) := by
  unfold oddApproxJet; simpa [show p + p = 2 * p by omega] using
    ((oddJetIter_spec hp μ hσ p le_rfl).1 j (by omega) (by omega)).2.1
/-- For `j < 2p`, the `τ^0` part of `oddApproxJet p μ σ₀ j` is `∂_x^j u`. -/
theorem tauZeroPart_oddApproxJet_lt {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    {j : Fin (2 * p + 1)} (hj : j.val < 2 * p) :
    (oddApproxJet p μ σ₀ j).tauZeroPart = JetPoly.single 0 0 j.val 1 := by
  unfold oddApproxJet; simpa [show j.val ≠ 2 * p by omega] using
    ((oddJetIter_spec hp μ hσ p le_rfl).1 j (by omega) (by omega)).2.2
/-- At `j = 2p = m - 1`, the `τ^0` part of `oddApproxJet` is `∂_x^{2p} u - σ₀ μ ∂_x u`. -/
theorem tauZeroPart_oddApproxJet_last {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1) :
    (oddApproxJet p μ σ₀ ⟨2 * p, by omega⟩).tauZeroPart =
      (JetPoly.single 0 0 (2 * p) 1).add (JetPoly.single 0 0 1 (-σ₀ * μ)) := by
  unfold oddApproxJet
  simpa using ((oddJetIter_spec hp μ hσ p le_rfl).1 ⟨2 * p, by omega⟩ (by dsimp; omega)
    (by dsimp; omega)).2.2
/-- Every `τ^0` monomial in `oddApproxJet` is purely spatial (`tOrd = 0`). -/
theorem tauZeroPureSpace_oddApproxJet {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    (j : Fin (2 * p + 1)) : JetPoly.TauZeroPureSpace (oddApproxJet p μ σ₀ j) := by
  rw [JetPoly.tauZeroPureSpace_iff]; intro mon hmon hd
  have hmem : mon ∈ (oddApproxJet p μ σ₀ j).tauZeroPart := by
    rw [JetPoly.tauZeroPart_def, List.mem_filter, beq_iff_eq]; exact ⟨hmon, hd⟩
  by_cases hj : j.val < 2 * p
  · rw [tauZeroPart_oddApproxJet_lt hp μ hσ hj, JetPoly.single_def, List.mem_singleton] at hmem
    subst hmem; rfl
  · rw [show j = ⟨2 * p, by omega⟩ by ext; dsimp; omega, tauZeroPart_oddApproxJet_last hp μ hσ,
      JetPoly.add_def, JetPoly.single_def, JetPoly.single_def, List.mem_append,
      List.mem_singleton, List.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> rfl
/-- `oddApproxJet` satisfies all auxiliary equations `j ∈ {1, ..., 2p}` identically. -/
theorem evalJetPoly_oddApproxJet_aux_eq {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    {j : Fin (2 * p + 1)} (hj : 1 ≤ j.val)
    (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T (2 * p + 1) u τ (oddApproxJet p μ σ₀ j).dt t x +
      σ₀ * (-1 : ℝ) ^ j.val * evalJetPoly L T (2 * p + 1) u τ
        (oddApproxJet p μ σ₀ ⟨2 * p - j.val, by omega⟩).dx t x =
    σ₀ * (-1 : ℝ) ^ j.val * evalJetPoly L T (2 * p + 1) u τ
        (oddApproxJet p μ σ₀ ⟨2 * p + 1 - j.val, by omega⟩) t x -
      (if j.val = 1 then μ * evalJetPoly L T (2 * p + 1) u τ
        (oddApproxJet p μ σ₀ j) t x else 0) :=
  (oddJetIter_spec hp μ hσ p le_rfl).2 j (by have := j.isLt; omega) L T u τ t x

/-! ### Section 4: Sharp repaired Dafermos relative-energy convergence theorems -/

/-- Well-prepared initial data for the odd-order spatial hyperbolic system, modifying the last
component by `-(σ₀ * μ) ∂_x u₀` to match the `τ = 0` jet limit of `q̄_{m-1}`. -/
def spatialOddWellPreparedInit {L : ℝ} [Fact (0 < L)] (m : ℕ) (μ σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (j : Fin m) : AddCircle L → ℝ :=
  if j.val < m - 1 then spaceWeakDeriv j.val u₀
  else spaceWeakDeriv (m - 1) u₀ - (σ₀ * μ) • spaceWeakDeriv 1 u₀
theorem spatialOddWellPreparedInit_def {L : ℝ} [Fact (0 < L)] (m : ℕ) (μ σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (j : Fin m) : spatialOddWellPreparedInit m μ σ₀ u₀ j =
      if j.val < m - 1 then spaceWeakDeriv j.val u₀
      else spaceWeakDeriv (m - 1) u₀ - (σ₀ * μ) • spaceWeakDeriv 1 u₀ := by rfl
@[simp] theorem spatialOddWellPreparedInit_apply {L : ℝ} [Fact (0 < L)] (m : ℕ) (μ σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (j : Fin m) : spatialOddWellPreparedInit m μ σ₀ u₀ j =
      if j.val < m - 1 then spaceWeakDeriv j.val u₀
      else spaceWeakDeriv (m - 1) u₀ - (σ₀ * μ) • spaceWeakDeriv 1 u₀ := by rfl
@[simp] theorem spatialOddWellPreparedInit_zero_mu {L : ℝ} [Fact (0 < L)] (m : ℕ) (σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) :
    spatialOddWellPreparedInit m 0 σ₀ u₀ = fun j : Fin m ↦ spaceWeakDeriv j.val u₀ := by
  ext j x; rw [spatialOddWellPreparedInit_apply]; split_ifs <;>
    [rfl; simp [show j.val = m - 1 by have := j.isLt; omega]]
/-- Full `m`-component symbolic jet tuple for odd `m`, dispatching `oddApproxJet` for `3 ≤ m`. -/
def oddFullJet (m : ℕ) (μ σ₀ : ℝ) : Fin m → JetPoly :=
  if hm3 : 3 ≤ m then fun j ↦ oddApproxJet (m / 2) μ σ₀ ⟨j.val, by omega⟩
  else fun j ↦ JetPoly.single 0 0 j.val 1
theorem oddFullJet_def (m : ℕ) (μ σ₀ : ℝ) : oddFullJet m μ σ₀ =
    if hm3 : 3 ≤ m then fun j ↦ oddApproxJet (m / 2) μ σ₀ ⟨j.val, by omega⟩
    else fun j ↦ JetPoly.single 0 0 j.val 1 := by rfl

theorem oddFullJet_props {m : ℕ} (hodd : Odd m) {μ σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    (hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m) :
    (∀ j : Fin m, JetPoly.MaxOrder (m - 1) (oddFullJet m μ σ₀ j)) ∧
    (∀ j : Fin m, JetPoly.TauZeroPureSpace (oddFullJet m μ σ₀ j)) ∧
    ((oddFullJet m μ σ₀ ⟨0, hodd.pos⟩).tauZeroPart = JetPoly.single 0 0 0 1) ∧
    (∀ j : Fin m, j.val < m - 1 →
      (oddFullJet m μ σ₀ j).tauZeroPart = JetPoly.single 0 0 j.val 1) ∧
    ((oddFullJet m μ σ₀ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩).tauZeroPart =
      if 3 ≤ m then (JetPoly.single 0 0 (m - 1) 1).add (JetPoly.single 0 0 1 (-σ₀ * μ))
      else JetPoly.single 0 0 0 1) ∧
    (∀ (j : Fin m) (hj : 1 ≤ j.val) (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ t : ℝ)
        (x : AddCircle L),
      τ * evalJetPoly L T m u τ (oddFullJet m μ σ₀ j).dt t x +
        σ₀ * (-1 : ℝ) ^ j.val * evalJetPoly L T m u τ
          (oddFullJet m μ σ₀ ⟨m - 1 - j.val, by have := j.isLt; omega⟩).dx t x =
      σ₀ * (-1 : ℝ) ^ j.val * evalJetPoly L T m u τ
          (oddFullJet m μ σ₀ ⟨m - j.val, by have := j.isLt; omega⟩) t x -
        (if j.val = 1 then μ * evalJetPoly L T m u τ (oddFullJet m μ σ₀ j) t x else 0)) := by
  rcases hcase with ⟨rfl, rfl⟩ | hm3
  · have h3 : ¬ (3 ≤ 1) := by decide
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, fun _ hj ↦ by omega, ?_,
      fun j hj ↦ by have := j.isLt; omega⟩
    · have hj_eq : j = ⟨0, by omega⟩ := by ext; omega
      rw [hj_eq]; simp only [oddFullJet, h3, ↓reduceDIte]
      exact JetPoly.maxOrder_single (d := 0) (α := 0) (β := 0) 1 le_rfl
    · simp only [oddFullJet, h3, ↓reduceDIte]; exact JetPoly.tauZeroPureSpace_single 1 fun _ ↦ rfl
    · simp only [oddFullJet, h3, ↓reduceDIte, JetPoly.tauZeroPart_def, JetPoly.single_def]; rfl
    · simp only [oddFullJet, h3, ↓reduceDIte, JetPoly.tauZeroPart_def, JetPoly.single_def]; rfl
  · obtain ⟨p, hp_eq⟩ := hodd
    have hm_eq : 2 * (m / 2) + 1 = m := by omega
    have heval (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) :
        evalJetPoly L T (2 * (m / 2) + 1) u τ P = evalJetPoly L T m u τ P := by rw [hm_eq]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, fun j hj ↦ ?_, ?_, fun j hj L T _ u τ t x ↦ ?_⟩
    · have hmax := maxOrder_oddApproxJet (p := m / 2) (by omega) μ hσ ⟨j.val, by omega⟩
      simpa [oddFullJet, hm3, show 2 * (m / 2) = m - 1 by omega] using hmax
    · simpa [oddFullJet, hm3] using tauZeroPureSpace_oddApproxJet (by omega) μ hσ ⟨j.val, by omega⟩
    · simpa [oddFullJet, hm3] using
        tauZeroPart_oddApproxJet_lt (by omega) μ hσ (j := ⟨0, by omega⟩) (by dsimp; omega)
    · simpa [oddFullJet, hm3] using
        tauZeroPart_oddApproxJet_lt (by omega) μ hσ (j := ⟨j.val, by omega⟩) (by dsimp; omega)
    · simp only [oddFullJet, hm3, ↓reduceDIte, ↓reduceIte]
      rw [show (⟨m - 1, by omega⟩ : Fin (2 * (m / 2) + 1)) = ⟨2 * (m / 2), by omega⟩ by
        ext; dsimp; omega, tauZeroPart_oddApproxJet_last (by omega) μ hσ]
      simp [show 2 * (m / 2) = m - 1 by omega]
    · simp only [oddFullJet, hm3, ↓reduceDIte]
      have haux := evalJetPoly_oddApproxJet_aux_eq (p := m / 2) (by omega) μ hσ
        (j := ⟨j.val, by omega⟩) hj L T u τ t x
      simp only [heval] at haux
      have hi1 : (⟨2 * (m / 2) - j.val, by omega⟩ : Fin (2 * (m / 2) + 1)) =
          ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by ext; dsimp; omega
      have hi2 : (⟨2 * (m / 2) + 1 - j.val, by omega⟩ : Fin (2 * (m / 2) + 1)) =
          ⟨m - j.val, by have := j.isLt; omega⟩ := by ext; dsimp; omega
      rwa [hi1, hi2] at haux

private theorem integrable_cutoff_mul_slab {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {g : ℝ × AddCircle L → ℝ}
    (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ θ z.1 * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    hθ.contDiff.continuous.continuousOn
  exact hg.bdd_mul (hθ.contDiff.continuous.comp continuous_fst).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)).mono
      fun z hz ↦ hM z.1 (Ioo_subset_Icc_self hz))

private theorem integrable_cutoff_top_mul_slab {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {v : ℝ → AddCircle L → ℝ}
    (hv : MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    {g : ℝ × AddCircle L → ℝ} (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * v z.1 z.2) * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have hne : eLpNormEssSup (Function.uncurry v) μP ≠ ⊤ := by
    have h := hv.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hv.aestronglyMeasurable] at h
  have hae : ∀ᵐ z : ℝ × AddCircle L ∂μP,
      ‖Function.uncurry v z‖ ≤ (eLpNormEssSup (Function.uncurry v) μP).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry v) (μ := μP)] with z hz
    rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono hne hz
  exact ((integrable_cutoff_mul_slab hθ hg).bdd_mul hv.aestronglyMeasurable hae).congr
    (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)

theorem spatialOdd_relEntropy_bound {L T : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {μ σ₀ : ℝ} (hμ : 0 ≤ μ)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u)
    {qInit : ℝ → Fin m → AddCircle L → ℝ} {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ ∈ Ioc (0 : ℝ) 1, IsSpatialOddEntropySolution L T m f μ σ₀ τ (qInit τ) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ ⟨0, hodd.pos⟩ z.1 z.2) -
          f (evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) -
          deriv f (evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) *
            (q τ ⟨0, hodd.pos⟩ z.1 z.2 -
              evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2)| ≤
        M_tay * (q τ ⟨0, hodd.pos⟩ z.1 z.2 -
          evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) -
          deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2 - u z.1 z.2|) :
    ∃ C_res ≥ 0, ∃ K ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial (spatialWeights m τ) (q τ)
        (fun j ↦ evalJetPoly L T m u τ (oddFullJet m μ σ₀ j)) t ≤
      (weightedRelEntropyInit (spatialWeights m τ) (qInit τ)
        (fun j ↦ evalJetInit L T m u u₀ τ (oddFullJet m μ σ₀ j)) + C_res * τ ^ 2) *
        Real.exp (K * T) := by
  have hL_pos : 0 < L := hL.out; have hm_pos : 0 < m := hodd.pos; have hm1 : 1 ≤ m := hm_pos
  have hσ2 : σ₀ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ₀| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have := isFiniteMeasure_prod_slab L T
  obtain ⟨htr, hpde_ae⟩ := isSpatialOddLimitSolution_iff L T m f μ σ₀ u₀ u |>.1 hlim
  let P : Fin m → JetPoly := oddFullJet m μ σ₀
  obtain ⟨hP_max, -, hP0_z, -, hPm_z, hP_aux⟩ := oddFullJet_props hodd hσ2 hcase
  let i0 : Fin m := ⟨0, hm_pos⟩; let im : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  have hP0dx_m : JetPoly.MaxOrder m (P i0).dx := by
    simpa [Nat.sub_add_cancel hm1] using (hP_max i0).dx
  obtain ⟨B_bx, hB_bx_nn, hB_bx⟩ := exists_uniform_bound_evalJetPoly hu hP0dx_m
  obtain ⟨B_r0, hB_r0_nn, hB_r0⟩ := exists_uniform_bound_evalJetPoly hu
    ((hP_max i0).tauRemPart.mono (Nat.sub_le m 1))
  obtain ⟨B_rt, hB_rt_nn, hB_rt⟩ := exists_uniform_bound_evalJetPoly hu
    (by simpa [Nat.sub_add_cancel hm1] using (hP_max i0).dt.tauRemPart)
  obtain ⟨B_rx, hB_rx_nn, hB_rx⟩ := exists_uniform_bound_evalJetPoly hu hP0dx_m.tauRemPart
  obtain ⟨B_rm, hB_rm_nn, hB_rm⟩ := exists_uniform_bound_evalJetPoly hu
    (by simpa [Nat.sub_add_cancel hm1] using (hP_max im).dx.tauRemPart)
  obtain ⟨B_u, hB_u_nn, hB_u⟩ := exists_uniform_bound_evalJetPoly hu
    (JetPoly.maxOrder_single (d := 0) (α := 0) (β := 0) 1 (Nat.zero_le m))
  obtain ⟨M_df, hM_df⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-B_u) B_u)
    (hf1.continuous_deriv le_rfl).continuousOn
  set B_df : ℝ := max M_df 0; have hB_df_nn : 0 ≤ B_df := le_max_right _ _
  set C_R : ℝ := B_rt + L_lip * B_r0 * B_bx + B_df * B_rx + B_rm
  have hC_R_nn : 0 ≤ C_R := by positivity
  set C_res : ℝ := T * ((L / 2) * C_R ^ 2); set K : ℝ := 2 * M_tay * B_bx + 1
  refine ⟨C_res, by positivity, K, by positivity, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1; let w := spatialWeights m τ
  have hw_nn : ∀ j, 0 ≤ w j := spatialWeights_nonneg hτ_pos.le
  let qBar : Fin m → ℝ → AddCircle L → ℝ := fun j ↦ evalJetPoly L T m u τ (P j)
  let qBart : Fin m → ℝ → AddCircle L → ℝ := fun j ↦ evalJetPoly L T m u τ (P j).dt
  let qBarx : Fin m → ℝ → AddCircle L → ℝ := fun j ↦ evalJetPoly L T m u τ (P j).dx
  let qBarInit : Fin m → AddCircle L → ℝ := fun j ↦ evalJetInit L T m u u₀ τ (P j)
  have hqBar_bst (j : Fin m) :
      IsBoundedSmoothApproxTestField L T (qBar j) (qBart j) (qBarx j) (qBarInit j) :=
    isBoundedSmoothApproxTestField_evalJetPoly hT hm1 hu hu₀ htr τ (hP_max j)
  have hqτ := (isSpatialOddEntropySolution_iff L T m f μ σ₀ τ (qInit τ) (q τ)).1 (hq τ hτ)
  let Res0 : ℝ → AddCircle L → ℝ := fun t x ↦
    qBart i0 t x + deriv f (qBar i0 t x) * qBarx i0 t x + σ₀ * qBarx im t x
  have hRes0_ae : ∀ᵐ z : ℝ × AddCircle L ∂μP, |Res0 z.1 z.2| ≤ C_R * τ := by
    filter_upwards [hpde_ae, (hB_bx τ hτ).1, (hB_r0 τ hτ).1, (hB_rt τ hτ).1, (hB_rx τ hτ).1,
      (hB_rm τ hτ).1, (hB_u τ hτ).1, hlip τ hτ]
      with ⟨t, x⟩ hpde hbx hr0 hrt hrx hrm hu_bd hlip_z
    dsimp only at hpde hbx hr0 hrt hrx hrm hu_bd hlip_z
    have hdf_u : |deriv f (u t x)| ≤ B_df := by
      have hu_x : |u t x| ≤ B_u := by simpa using hu_bd
      have hnorm : |deriv f (u t x)| ≤ M_df := by
        simpa only [Real.norm_eq_abs] using hM_df (u t x) (abs_le.1 hu_x)
      exact hnorm.trans (le_max_left _ _)
    have hd_q0 : qBar i0 t x - u t x = τ * evalJetPoly L T m u τ (P i0).tauRemPart t x := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P i0)) t) x
      rw [hP0_z] at hd; simp at hd; linarith
    have hd_q0t : qBart i0 t x = weakPartial L T ⊤ m 1 0 u t x +
        τ * evalJetPoly L T m u τ ((P i0).dt).tauRemPart t x := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P i0).dt) t) x
      rw [tauZeroPart_dt, hP0_z] at hd
      simpa [qBart, JetPoly.single_def] using hd
    have hd_q0x : qBarx i0 t x = weakPartial L T ⊤ m 0 1 u t x +
        τ * evalJetPoly L T m u τ ((P i0).dx).tauRemPart t x := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P i0).dx) t) x
      rw [tauZeroPart_dx, hP0_z] at hd
      simpa [qBarx, JetPoly.single_def] using hd
    have hd_qmx : σ₀ * qBarx im t x = σ₀ * weakPartial L T ⊤ m 0 m u t x -
        μ * weakPartial L T ⊤ m 0 2 u t x +
        τ * (σ₀ * evalJetPoly L T m u τ ((P im).dx).tauRemPart t x) := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P im).dx) t) x
      rw [tauZeroPart_dx, hPm_z] at hd; dsimp only [qBarx]
      rcases hcase with ⟨rfl, rfl⟩ | hm3
      · simp [show ¬ (3 ≤ 1) by decide, JetPoly.single_def] at hd ⊢
        linear_combination congrArg (σ₀ * ·) hd
      · have hσμ : σ₀ * (-σ₀ * μ) = -μ := by linear_combination -μ * hσ2
        simp [hm3, JetPoly.single_def, JetPoly.add_def, show m - 1 + 1 = m by omega] at hd
        linear_combination congrArg (σ₀ * ·) hd + weakPartial L T ⊤ m 0 2 u t x * hσμ
    have hRes_eq : Res0 t x = τ * evalJetPoly L T m u τ ((P i0).dt).tauRemPart t x +
        (deriv f (qBar i0 t x) - deriv f (u t x)) * qBarx i0 t x +
        τ * (deriv f (u t x) * evalJetPoly L T m u τ ((P i0).dx).tauRemPart t x) +
        τ * (σ₀ * evalJetPoly L T m u τ ((P im).dx).tauRemPart t x) := by
      dsimp only [Res0]; rw [show deriv f (qBar i0 t x) * qBarx i0 t x =
        (deriv f (qBar i0 t x) - deriv f (u t x)) * qBarx i0 t x +
          deriv f (u t x) * qBarx i0 t x by ring, hd_q0t, hd_q0x, hd_qmx]; linarith
    have hlip_tau : |deriv f (qBar i0 t x) - deriv f (u t x)| ≤ L_lip * B_r0 * τ :=
      hlip_z.trans <| by
        rw [hd_q0, abs_mul, abs_of_pos hτ_pos]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr0 hτ_pos.le) hL_lip]
    have h1 : |τ * evalJetPoly L T m u τ ((P i0).dt).tauRemPart t x| ≤ B_rt * τ := by
      rw [abs_mul, abs_of_pos hτ_pos, mul_comm]; exact mul_le_mul_of_nonneg_right hrt hτ_pos.le
    have h2 : |(deriv f (qBar i0 t x) - deriv f (u t x)) * qBarx i0 t x| ≤
        L_lip * B_r0 * B_bx * τ := by
      rw [abs_mul]
      exact (mul_le_mul hlip_tau hbx (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : |τ * (deriv f (u t x) * evalJetPoly L T m u τ ((P i0).dx).tauRemPart t x)| ≤
        B_df * B_rx * τ := by
      rw [abs_mul, abs_mul, abs_of_pos hτ_pos]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hdf_u hrx (abs_nonneg _) hB_df_nn)
        hτ_pos.le).trans_eq (by ring)
    have h4 : |τ * (σ₀ * evalJetPoly L T m u τ ((P im).dx).tauRemPart t x)| ≤ B_rm * τ := by
      rw [abs_mul, abs_mul, abs_of_pos hτ_pos, hσ_abs, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hrm hτ_pos.le
    have habs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
      linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    rw [hRes_eq]; dsimp only [C_R]
    linarith [habs4 (τ * evalJetPoly L T m u τ ((P i0).dt).tauRemPart t x)
      ((deriv f (qBar i0 t x) - deriv f (u t x)) * qBarx i0 t x)
      (τ * (deriv f (u t x) * evalJetPoly L T m u τ ((P i0).dx).tauRemPart t x))
      (τ * (σ₀ * evalJetPoly L T m u τ ((P im).dx).tauRemPart t x)), h1, h2, h3, h4]
  let g_const : ℝ := (L / 2) * (C_R * τ) ^ 2
  have hfq0_int : Integrable (fun z : ℝ × AddCircle L ↦ f (q τ i0 z.1 z.2)) μP := by
    have hi0_z : i0.val = 0 := rfl
    exact ((hqτ.integrable_flux i0).sub ((hqτ.memLinfL2 im).integrable_prod.const_mul σ₀)).congr
      (.of_forall fun z ↦ by dsimp only [im, Pi.sub_apply]; rw [spatialOddFlux_apply]; simp [hi0_z])
  have hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * ∫ x, spatialOddDissipation m μ (fun i ↦ q τ i t x)) -
      (∑ j : Fin m, w j * ∫ t in Ioo 0 T, ∫ x,
        ((θ t * qBart j t x) * q τ j t x +
          (θ t * qBarx j t x) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i t x) +
          (θ t * qBar j t x) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i t x))) +
      (∑ j : Fin m, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w (q τ) qBar t + g_const) := by
    intro θ hθ
    have icut {g : ℝ × AddCircle L → ℝ} (hg : Integrable g μP) := integrable_cutoff_mul_slab hθ hg
    have itop {v : ℝ → AddCircle L → ℝ} {g : ℝ × AddCircle L → ℝ}
        (hv : MemLp (Function.uncurry v) ⊤ μP) (hg : Integrable g μP) :=
      integrable_cutoff_top_mul_slab hθ hv hg
    have hi_D := icut hqτ.integrable_dissipation
    have hi_mid (j : Fin m) : Integrable (fun z : ℝ × AddCircle L ↦
        (θ z.1 * qBart j z.1 z.2) * q τ j z.1 z.2 +
          (θ z.1 * qBarx j z.1 z.2) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i z.1 z.2) +
          (θ z.1 * qBar j z.1 z.2) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i z.1 z.2)) μP :=
      ((itop (hqBar_bst j).memLp_top_timeDeriv (hqτ.memLinfL2 j).integrable_prod).add
        (itop (hqBar_bst j).memLp_top_spaceDeriv (hqτ.integrable_flux j))).add
        (itop (hqBar_bst j).memLp_top_val (hqτ.integrable_source j))
    have hi_bar (j : Fin m) : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2)) μP :=
      (itop (hqBar_bst j).memLp_top_val
        ((hqBar_bst j).toIsSmoothApproxTestField.memLp_timeDeriv.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
    have hi_mid_sum := integrable_finsetSum (Finset.univ : Finset (Fin m))
      fun j _ ↦ (hi_mid j).const_mul (w j)
    have hi_bar_sum := integrable_finsetSum (Finset.univ : Finset (Fin m))
      fun j _ ↦ (hi_bar j).const_mul (w j)
    have hi_sub : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * spatialOddDissipation m μ (fun i ↦ q τ i z.1 z.2) -
          ∑ j : Fin m, w j * (((θ z.1 * qBart j z.1 z.2) * q τ j z.1 z.2 +
            (θ z.1 * qBarx j z.1 z.2) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i z.1 z.2) +
            (θ z.1 * qBar j z.1 z.2) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i z.1 z.2))))
        μP := hi_D.sub hi_mid_sum
    rw [show (∫ t in Ioo 0 T, θ t * ∫ x, spatialOddDissipation m μ (fun i ↦ q τ i t x)) =
          ∫ z, θ z.1 * spatialOddDissipation m μ (fun i ↦ q τ i z.1 z.2) ∂μP by
          simp_rw [← integral_const_mul]; exact (integral_prod _ hi_D).symm,
        show (∑ j : Fin m, w j * ∫ t in Ioo 0 T, ∫ x,
          ((θ t * qBart j t x) * q τ j t x +
            (θ t * qBarx j t x) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i t x) +
            (θ t * qBar j t x) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i t x))) =
          ∫ z, (∑ j : Fin m, w j * (((θ z.1 * qBart j z.1 z.2) * q τ j z.1 z.2 +
            (θ z.1 * qBarx j z.1 z.2) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i z.1 z.2) +
            (θ z.1 * qBar j z.1 z.2) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i z.1 z.2)))) ∂μP by
          rw [integral_finsetSum (Finset.univ : Finset (Fin m))
            fun j _ ↦ (hi_mid j).const_mul (w j)]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_const_mul, (integral_prod _ (hi_mid j)).symm],
        show (∑ j : Fin m, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) =
          ∫ z, (∑ j : Fin m, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) ∂μP by
          rw [integral_finsetSum (Finset.univ : Finset (Fin m))
            fun j _ ↦ (hi_bar j).const_mul (w j)]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_const_mul]; congr 1
            simp_rw [← integral_const_mul]; exact (integral_prod _ (hi_bar j)).symm,
        ← integral_sub hi_D hi_mid_sum, ← integral_add hi_sub hi_bar_sum]
    let f_s1 := fun z : ℝ × AddCircle L ↦
      ((θ z.1 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2)) * q τ i0 z.1 z.2 -
        (θ z.1 * qBarx i0 z.1 z.2) * f (q τ i0 z.1 z.2)) -
      θ z.1 * (qBar i0 z.1 z.2 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2))
    let f_ibp := fun z : ℝ × AddCircle L ↦ -σ₀ * ∑ j : Fin m, (-1 : ℝ) ^ j.val *
      (θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2))
    let f_rem := fun z : ℝ × AddCircle L ↦ θ z.1 *
      (-Res0 z.1 z.2 * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) -
        if h : 1 < m then μ * (q τ ⟨1, h⟩ z.1 z.2 - qBar ⟨1, h⟩ z.1 z.2) ^ 2 else 0)
    have hdf_top :
        MemLp (Function.uncurry fun t x ↦ deriv f (qBar i0 t x) * qBarx i0 t x) ⊤ μP := by
      have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩
      obtain ⟨R0, _, hae0⟩ :=
        exists_uniform_bound_evalJetPoly hu ((hP_max i0).mono (Nat.sub_le m 1))
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R0) R0)
        (hf1.continuous_deriv le_rfl).continuousOn
      exact ((memLp_top_of_bound ((hf1.continuous_deriv le_rfl).comp_aestronglyMeasurable
          (hqBar_bst i0).memLp_top_val.aestronglyMeasurable) M0
          ((hae0 τ hτ).1.mono fun z hz ↦ hM0 _ (abs_le.1 hz))).mul
        (hqBar_bst i0).memLp_top_spaceDeriv).ae_eq (.of_forall fun _ ↦ rfl)
    have hi_s1a := itop hdf_top (hqτ.memLinfL2 i0).integrable_prod
    have hi_s1b := itop (hqBar_bst i0).memLp_top_spaceDeriv hfq0_int
    have hi_s1c : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar i0 z.1 z.2 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2))) μP :=
      (itop hdf_top ((hqBar_bst i0).toIsSmoothApproxTestField.memLp_val.integrable
        one_le_two)).congr (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
    have hi_s1 : Integrable f_s1 μP := (hi_s1a.sub hi_s1b).sub hi_s1c
    have hi_ibp_j (j : Fin m) : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2)) μP :=
      (itop (hqBar_bst j).memLp_top_val
        ((hqBar_bst ⟨m - 1 - j.val, by omega⟩).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable
          one_le_two)).congr (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
    have hi_ibp : Integrable f_ibp μP :=
      (integrable_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
        (hi_ibp_j j).const_mul ((-1 : ℝ) ^ j.val)).const_mul (-σ₀)
    have hpt_decomp : ∀ z : ℝ × AddCircle L,
        (θ z.1 * spatialOddDissipation m μ (fun i ↦ q τ i z.1 z.2) -
          ∑ j : Fin m, w j * (((θ z.1 * qBart j z.1 z.2) * q τ j z.1 z.2 +
            (θ z.1 * qBarx j z.1 z.2) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i z.1 z.2) +
            (θ z.1 * qBar j z.1 z.2) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i z.1 z.2)))) +
          (∑ j : Fin m, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) =
        f_s1 z + f_ibp z + f_rem z := fun ⟨t, x⟩ ↦ by
      have hterm (j : Fin m) :
          - (w j * (((θ t * qBart j t x) * q τ j t x +
              (θ t * qBarx j t x) * spatialOddFlux m f σ₀ τ j (fun i ↦ q τ i t x) +
              (θ t * qBar j t x) * spatialOddSource m μ σ₀ τ j (fun i ↦ q τ i t x)))) +
            w j * (θ t * (qBar j t x * qBart j t x)) =
          (if j = i0 then f_s1 (t, x) - θ t * Res0 t x * (q τ i0 t x - qBar i0 t x) else 0) +
          σ₀ * θ t * ((-1 : ℝ) ^ j.val * qBarx ⟨m - 1 - j.val, by omega⟩ t x * q τ j t x -
            (-1 : ℝ) ^ j.val * qBarx j t x * q τ ⟨m - 1 - j.val, by omega⟩ t x) -
          σ₀ * ((-1 : ℝ) ^ j.val * (θ t * (qBar j t x * qBarx ⟨m - 1 - j.val, by omega⟩ t x))) -
          σ₀ * θ t * (if h0 : j.val = 0 then (0 : ℝ) else (-1 : ℝ) ^ j.val *
            (qBar j t x * q τ ⟨m - j.val, by omega⟩ t x +
              q τ j t x * qBar ⟨m - j.val, by omega⟩ t x -
              qBar j t x * qBar ⟨m - j.val, by omega⟩ t x)) +
          θ t * (if j.val = 1 then μ * (2 * qBar j t x * q τ j t x - (qBar j t x) ^ 2) else 0) := by
        have hj0_iff : j.val = 0 ↔ j = i0 := ⟨fun h ↦ by ext; exact h, fun h ↦ by simp [h, i0]⟩
        by_cases hj0 : j.val = 0
        · have hj_eq : j = i0 := hj0_iff.1 hj0; subst hj_eq
          simp only [w, i0, im, spatialWeights_apply, spatialOddFlux_apply, spatialOddSource_apply,
            ↓reduceIte, ↓reduceDIte, Nat.zero_ne_one, pow_zero, Nat.sub_zero, f_s1, Res0]; ring
        · have hj_ne : j ≠ i0 := mt hj0_iff.2 hj0; have hτ_ne : τ ≠ 0 := hτ_pos.ne'
          have haux := hP_aux j (by omega) L T u τ t x
          simp only [w, spatialWeights_apply, spatialOddFlux_apply, spatialOddSource_apply,
            hj0, hj_ne, ↓reduceIte, ↓reduceDIte]
          have hF : τ * (τ⁻¹ * σ₀ * (-1 : ℝ) ^ j.val * q τ ⟨m - 1 - j.val, by omega⟩ t x) =
              σ₀ * (-1 : ℝ) ^ j.val * q τ ⟨m - 1 - j.val, by omega⟩ t x := by field_simp
          have hS : τ * (τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * q τ ⟨m - j.val, by omega⟩ t x -
              if j.val = 1 then μ * q τ j t x else 0)) =
              σ₀ * (-1 : ℝ) ^ j.val * q τ ⟨m - j.val, by omega⟩ t x -
              if j.val = 1 then μ * q τ j t x else 0 := by field_simp
          have hbt : τ * qBart j t x =
              -σ₀ * (-1 : ℝ) ^ j.val * qBarx ⟨m - 1 - j.val, by omega⟩ t x +
              σ₀ * (-1 : ℝ) ^ j.val * qBar ⟨m - j.val, by omega⟩ t x -
              if j.val = 1 then μ * qBar j t x else 0 := by dsimp [qBart, qBarx, qBar]; linarith
          rw [show ∀ a b c d : ℝ, -(τ * (θ t * a * b + θ t * c * d + θ t * qBar j t x *
              (τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * q τ ⟨m - j.val, by omega⟩ t x -
                if j.val = 1 then μ * q τ j t x else 0)))) + τ * (θ t * (qBar j t x * a)) =
              -θ t * ((τ * a) * b + c * (τ * d) + qBar j t x *
                (τ * (τ⁻¹ * (σ₀ * (-1 : ℝ) ^ j.val * q τ ⟨m - j.val, by omega⟩ t x -
                  if j.val = 1 then μ * q τ j t x else 0))) - qBar j t x * (τ * a))
              by intros; ring, hF, hS, hbt]
          by_cases hj1 : j.val = 1 <;> simp [hj1] <;> ring
      have hcross_dx : ∑ j : Fin m,
          ((-1 : ℝ) ^ j.val * qBarx ⟨m - 1 - j.val, by omega⟩ t x * q τ j t x -
            (-1 : ℝ) ^ j.val * qBarx j t x * q τ ⟨m - 1 - j.val, by omega⟩ t x) = 0 := by
        rw [Finset.sum_sub_distrib, sum_odd_rev_symm hodd (fun i ↦ qBarx i t x)
          (fun i ↦ q τ i t x), sub_self]
      have hcross_src := sum_odd_comp_skew hodd
        (fun i k ↦ qBar i t x * q τ k t x + q τ i t x * qBar k t x - qBar i t x * qBar k t x)
        (fun _ _ ↦ by ring)
      have hdiss_j : (∑ j : Fin m,
          if j.val = 1 then μ * (2 * qBar j t x * q τ j t x - (qBar j t x) ^ 2) else 0) =
          if h : 1 < m then μ * (2 * qBar ⟨1, h⟩ t x * q τ ⟨1, h⟩ t x - (qBar ⟨1, h⟩ t x) ^ 2)
          else 0 := by
        split_ifs with h1m
        · simp_rw [show ∀ j : Fin m, (j.val = 1) ↔ j = ⟨1, h1m⟩ from
            fun j ↦ ⟨fun h ↦ by ext; exact h, fun h ↦ by simp [h]⟩]; simp
        · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.val ≠ 1 by omega]
      rw [show ∀ a b c : ℝ, a - b + c = a + (-b + c) by intros; ring,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ hterm j]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcross_dx, hcross_src, hdiss_j,
        mul_zero, spatialOddDissipation_apply, f_ibp, f_rem]; split_ifs <;> ring
    have hi_s12 : Integrable (fun z ↦ f_s1 z + f_ibp z) μP := hi_s1.add hi_ibp
    have hi_rem : Integrable f_rem μP :=
      (((hi_sub.add hi_bar_sum).congr (.of_forall hpt_decomp)).sub hi_s12).congr
        (.of_forall fun _ ↦ by dsimp; ring)
    rw [integral_congr_ae (.of_forall hpt_decomp), integral_add hi_s12 hi_rem,
      integral_add hi_s1 hi_ibp]
    have hibp_zero : ∫ z, f_ibp z ∂μP = 0 := by
      dsimp only [f_ibp]
      rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin m))
        fun j _ ↦ (hi_ibp_j j).const_mul _]
      simp_rw [integral_const_mul]
      have hpair (j : Fin m) :
          (∫ z, θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP) +
          (∫ z, θ z.1 * (qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP) = 0 := by
        have hi2 : Integrable (fun z : ℝ × AddCircle L ↦
            θ z.1 * (qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2)) μP :=
          (hi_ibp_j ⟨m - 1 - j.val, by omega⟩).congr (.of_forall fun _ ↦ by
            dsimp; rw [show (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j by ext; dsimp; omega]
            ring)
        rw [← integral_add (hi_ibp_j j) hi2, show (fun z : ℝ × AddCircle L ↦
            θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) +
            θ z.1 * (qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2)) =
            fun z ↦ θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2 +
              qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2) by ext; ring,
          integral_prod _ ((hi_ibp_j j).add hi2 |>.congr (.of_forall fun _ ↦ by dsimp; ring))]
        simp_rw [integral_const_mul]
        exact (hqBar_bst j).toIsSmoothApproxTestField.time_cutoff_space_ibp hT
          (hqBar_bst ⟨m - 1 - j.val, by omega⟩).toIsSmoothApproxTestField hθ
      let S_ibp := ∑ j : Fin m, (-1 : ℝ) ^ j.val *
        ∫ z, θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP
      have hrev : S_ibp = ∑ j : Fin m, (-1 : ℝ) ^ j.val *
          ∫ z, θ z.1 * (qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP := by
        have h := sum_odd_rev_symm hodd (fun _ ↦ (1 : ℝ))
          (fun j ↦ ∫ z, θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP)
        simp only [mul_one] at h; dsimp only [S_ibp]; rw [h]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (integral_congr_ae (.of_forall fun _ ↦ ?_))
        dsimp; rw [show (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j by ext; dsimp; omega]
        ring
      have h2S : S_ibp + S_ibp = 0 := by
        conv_lhs => rhs; rw [hrev]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [← mul_add, hpair j, mul_zero]
      have hS0 : S_ibp = 0 := by linarith
      change -σ₀ * S_ibp = 0; rw [hS0, mul_zero]
    have hi_q0_sq : Integrable (fun z : ℝ × AddCircle L ↦
        (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2) μP :=
      ((hqτ.memLinfL2 i0).memLp_two_prod.sub
        (hqBar_bst i0).toIsSmoothApproxTestField.memLp_val).integrable_sq
    have hi_r1 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (M_tay * B_bx * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2)) μP :=
      icut (hi_q0_sq.const_mul (M_tay * B_bx))
    have hi_r2 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ((1 / 2 : ℝ) * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
      icut ((hi_q0_sq.const_mul (1 / 2 : ℝ)).add
        (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2)))
    have hs1_le : ∫ z, f_s1 z ∂μP ≤ ∫ z, θ z.1 *
        (M_tay * B_bx * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2) ∂μP := by
      have h := time_cutoff_relative_scalar_flux_le hT hM_tay hB_bx_nn hf1
        (hqτ.memLinfL2 i0).memLp_two_prod hfq0_int (hqBar_bst i0) (hB_bx τ hτ).1 (htaylor τ hτ) hθ
      have hi_s1ab : Integrable (fun z : ℝ × AddCircle L ↦
          θ z.1 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2) * q τ i0 z.1 z.2 -
            θ z.1 * qBarx i0 z.1 z.2 * f (q τ i0 z.1 z.2)) μP := hi_s1a.sub hi_s1b
      dsimp only [f_s1]
      rw [integral_sub hi_s1ab hi_s1c, integral_prod _ hi_s1ab, integral_prod _ hi_s1c,
        integral_prod _ hi_r1]
      simp_rw [integral_const_mul] at h ⊢; exact h
    have hrem_le : ∫ z, f_rem z ∂μP ≤ ∫ z, θ z.1 *
        ((1 / 2 : ℝ) * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (C_R * τ) ^ 2) ∂μP := by
      refine integral_mono_ae hi_rem hi_r2 (hRes0_ae.mono fun ⟨t, x⟩ hR ↦ ?_)
      dsimp only [f_rem]; refine mul_le_mul_of_nonneg_left ?_ (hθ.nonneg t)
      have hsq_diss : 0 ≤ (if h : 1 < m then μ * (q τ ⟨1, h⟩ t x - qBar ⟨1, h⟩ t x) ^ 2 else 0) :=
        by split_ifs with h <;> [exact mul_nonneg hμ (sq_nonneg _); exact le_rfl]
      nlinarith [abs_le.1 hR, mul_nonneg hC_R_nn hτ_pos.le,
        sq_nonneg (Res0 t x + (q τ i0 t x - qBar i0 t x))]
    rw [hibp_zero, add_zero]
    have hi_rel_part1 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ q τ i z.1 z.2)
          (fun i ↦ qBar i z.1 z.2))) μP :=
      icut (((integrable_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
        (((hqτ.memLinfL2 j).memLp_two_prod.sub
          (hqBar_bst j).toIsSmoothApproxTestField.memLp_val).integrable_sq).const_mul
          (w j / 2)).const_mul K).congr (.of_forall fun _ ↦ by
        simp [weightedRelEntropyDensity_apply, Function.uncurry]))
    have hi_rel_part2 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
      icut (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2))
    have hmono : (∫ z, θ z.1 * (M_tay * B_bx * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2) ∂μP) +
        (∫ z, θ z.1 * ((1 / 2 : ℝ) * (q τ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2 +
          (1 / 2 : ℝ) * (C_R * τ) ^ 2) ∂μP) ≤
        ∫ z, (θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ q τ i z.1 z.2)
          (fun i ↦ qBar i z.1 z.2)) + θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) ∂μP := by
      rw [← integral_add hi_r1 hi_r2]
      refine integral_mono (hi_r1.add hi_r2) (hi_rel_part1.add hi_rel_part2) fun ⟨t, x⟩ ↦ ?_
      have hw0 : (1 / 2 : ℝ) * (q τ i0 t x - qBar i0 t x) ^ 2 ≤
          weightedRelEntropyDensity w (fun i ↦ q τ i t x) (fun i ↦ qBar i t x) := by
        simpa [w, i0, weightedRelEntropyDensity_apply] using Finset.single_le_sum
          (f := fun i : Fin m ↦ (w i / 2) * (q τ i t x - qBar i t x) ^ 2)
          (fun i _ ↦ mul_nonneg (div_nonneg (hw_nn i) zero_le_two) (sq_nonneg _))
          (Finset.mem_univ i0)
      have hinner : M_tay * B_bx * (q τ i0 t x - qBar i0 t x) ^ 2 +
          ((1 / 2 : ℝ) * (q τ i0 t x - qBar i0 t x) ^ 2 + (1 / 2 : ℝ) * (C_R * τ) ^ 2) ≤
          K * weightedRelEntropyDensity w (fun i ↦ q τ i t x) (fun i ↦ qBar i t x) +
            (1 / 2 : ℝ) * (C_R * τ) ^ 2 := by dsimp only [K]; nlinarith [mul_nonneg hM_tay hB_bx_nn]
      simpa only [Pi.add_apply, mul_add] using mul_le_mul_of_nonneg_left hinner (hθ.nonneg t)
    refine ((add_le_add hs1_le hrem_le).trans hmono).trans_eq ?_
    rw [integral_add hi_rel_part1 hi_rel_part2, integral_prod _ hi_rel_part1,
      integral_prod _ hi_rel_part2, ← integral_add hi_rel_part1.integral_prod_left
        hi_rel_part2.integral_prod_left]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp_rw [integral_const_mul, weightedRelEntropySpatial_def]
      simp [g_const, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]; ring
  have hgron := weightedRelEntropy_gronwall_of_bounded hT (by positivity) w hw_nn hqτ hqBar_bst
    (integrable_const g_const) (fun _ _ ↦ by positivity) hflux_diss
  have hg_int : ∫ _ in Ioo 0 T, g_const = C_res * τ ^ 2 := by
    simp [g_const, C_res, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]; ring
  rwa [hg_int] at hgron
theorem weightedRelEntropyInit_oddFullJet_eq_sum {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) {μ σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1) (hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u)
    (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀) (htr : HasInitialL2Trace L u u₀)
    {qInit : Fin m → AddCircle L → ℝ} (hqInit : ∀ j : Fin m, MemLp (qInit j) 2 volume) (τ : ℝ) :
    weightedRelEntropyInit (spatialWeights m τ) qInit
        (fun j ↦ evalJetInit L T m u u₀ τ (oddFullJet m μ σ₀ j)) =
      ∑ j : Fin m, (spatialWeights m τ j / 2) *
        ∫ x : AddCircle L, (qInit j x - evalJetInit L T m u u₀ τ (oddFullJet m μ σ₀ j) x) ^ 2 := by
  obtain ⟨hP_max, -, -, -, -, -⟩ := oddFullJet_props hodd hσ hcase
  rw [weightedRelEntropyInit_def]; simp_rw [weightedRelEntropyDensity_apply]
  rw [integral_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ ?_]
  · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  · exact (((hqInit j).sub (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT hodd.pos
      hu hu₀ htr τ (hP_max j))).1).integrable_sq).const_mul _
theorem spatialOdd_threeTerm_le_of_relEntropy {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) {μ σ₀ : ℝ} (hσ : σ₀ = 1 ∨ σ₀ = -1)
    (hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m) (hT : 0 < T) {u : ℝ → AddCircle L → ℝ}
    {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq_linf : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ j : Fin m, MemLinfL2 T (q τ j))
    {E_bd : ℝ → ℝ} (hE_nn : ∀ τ ∈ Ioc (0 : ℝ) 1, 0 ≤ E_bd τ)
    (hgron : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial (spatialWeights m τ) (q τ)
        (fun j ↦ evalJetPoly L T m u τ (oddFullJet m μ σ₀ j)) t ≤ E_bd τ) :
    ∃ C ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      0 ≤ (linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) ∧
      (linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) ≤
        C * τ + (m + 1 : ℝ) * Real.sqrt (2 * E_bd τ) := by
  have hm_pos : 0 < m := hodd.pos
  have hσ2 : σ₀ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ₀| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let P : Fin m → JetPoly := oddFullJet m μ σ₀
  obtain ⟨hP_max, -, hP0_z, hPj_z, hPm_z, -⟩ := oddFullJet_props hodd hσ2 hcase
  choose Cj hCj_nn hCj_bd using fun j : Fin m ↦
    let ⟨Cj, hCj0, hCj⟩ := exists_tau_error_bound_evalJetPoly hT hm_pos hu hu₀ (hP_max j)
    (⟨Cj, hCj0, fun τ hτ ↦ (hCj τ hτ).1⟩ : ∃ Cj ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      linfL2Norm T (fun t x ↦ evalJetPoly L T m u τ (P j) t x -
        evalJetPoly L T m u τ (P j).tauZeroPart t x) ≤ Cj * τ)
  let i0 : Fin m := ⟨0, hm_pos⟩; let im : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  set C : ℝ := Cj i0 + (∑ j : Fin m, Cj j) + Cj im
  have hC_nn : 0 ≤ C := add_nonneg (add_nonneg (hCj_nn i0)
    (Finset.sum_nonneg fun j _ ↦ hCj_nn j)) (hCj_nn im)
  refine ⟨C, hC_nn, fun τ hτ ↦ ⟨add_nonneg (add_nonneg (linfL2Norm_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)))
    (mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)), ?_⟩⟩
  have hτ_pos : 0 < τ := hτ.1
  have hsqrt_le_one : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2
  have hqBar_linf : ∀ j : Fin m, MemLinfL2 T (fun t x ↦ evalJetPoly L T m u τ (P j) t x) :=
    fun j ↦ memLinfL2_evalJetPoly hu τ ((hP_max j).mono (Nat.sub_le m 1))
  have hcomp_le (j : Fin m) :
      linfL2Norm T (fun t x ↦ evalJetPoly L T m u τ (P j).tauZeroPart t x - q τ j t x) ≤
        Cj j * τ + Real.sqrt (2 * E_bd τ / spatialWeights m τ j) := by
    have htri := linfL2Norm_sub_triangle
      (memLinfL2_sub (memLinfL2_evalJetPoly hu τ
        ((hP_max j).tauZeroPart.mono (Nat.sub_le m 1))) (hqBar_linf j))
      (memLinfL2_sub (hqBar_linf j) (hq_linf τ hτ j))
    have h1 : linfL2Norm T (fun t x ↦
        evalJetPoly L T m u τ (P j).tauZeroPart t x - evalJetPoly L T m u τ (P j) t x) ≤
        Cj j * τ := by rw [linfL2Norm_sub_comm]; exact hCj_bd j τ hτ
    have h2 := linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le
      (spatialWeights_nonneg hτ_pos.le) (hE_nn τ hτ) (hq_linf τ hτ) hqBar_linf (hgron τ hτ)
      (j := j) (spatialWeights_pos hτ_pos j)
    rw [linfL2Norm_sub_comm] at h2; linarith [h2.2]
  have hterm0 : linfL2Norm T (fun t x ↦ u t x - q τ i0 t x) ≤
      Cj i0 * τ + Real.sqrt (2 * E_bd τ) := by
    have hc0 := hcomp_le i0
    rw [show (fun t x ↦ evalJetPoly L T m u τ (P i0).tauZeroPart t x - q τ i0 t x) =
      fun t x ↦ u t x - q τ i0 t x by ext t x; rw [hP0_z]; simp [JetPoly.single_def]] at hc0
    simpa [i0, spatialWeights_apply] using hc0
  have hsq_tau : Real.sqrt τ * Real.sqrt (2 * E_bd τ / τ) = Real.sqrt (2 * E_bd τ) := by
    rw [← Real.sqrt_mul hτ_pos.le, mul_div_cancel₀ _ hτ_pos.ne']
  have hterm_mid :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
        Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x)) ≤
      (∑ j : Fin m, Cj j) * τ + ((m - 1 : ℕ) : ℝ) * Real.sqrt (2 * E_bd τ) := by
    let F_mid := Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1)
    have hcard : (F_mid.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      refine Nat.cast_le.2 ((Finset.card_le_card (t := Finset.univ.erase im) fun j hj ↦
        Finset.mem_erase.2 ⟨fun h ↦ by
          have hval : j.val = m - 1 := congrArg Fin.val h
          have := (Finset.mem_filter.1 hj).2.2; omega, Finset.mem_univ _⟩).trans_eq (by simp))
    calc ∑ j ∈ F_mid,
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x)
        ≤ ∑ j ∈ F_mid, (Cj j * τ + Real.sqrt (2 * E_bd τ)) := Finset.sum_le_sum fun j hj ↦ by
          obtain ⟨-, hj1, hjm⟩ := Finset.mem_filter.1 hj
          have hcj := hcomp_le j
          rw [show (fun t x ↦ evalJetPoly L T m u τ (P j).tauZeroPart t x - q τ j t x) =
            fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x by
              ext t x; rw [hPj_z j hjm]; simp [JetPoly.single_def]] at hcj
          simp only [spatialWeights_apply, show j.val ≠ 0 by omega, ↓reduceIte] at hcj
          nlinarith [Real.sqrt_nonneg τ, mul_le_mul_of_nonneg_left hcj (Real.sqrt_nonneg τ),
            mul_le_of_le_one_left (mul_nonneg (hCj_nn j) hτ_pos.le) hsqrt_le_one]
      _ = (∑ j ∈ F_mid, Cj j) * τ + (F_mid.card : ℝ) * Real.sqrt (2 * E_bd τ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j : Fin m, Cj j) * τ + ((m - 1 : ℕ) : ℝ) * Real.sqrt (2 * E_bd τ) :=
          add_le_add (mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hCj_nn j) hτ_pos.le)
            (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _))
  have hterm_last : Real.sqrt τ * linfL2Norm T (fun t x ↦
      σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
        σ₀ * q τ im t x) ≤ Cj im * τ + Real.sqrt (2 * E_bd τ) := by
    rcases hcase with ⟨rfl, rfl⟩ | hm3
    · rw [show im = i0 by ext; rfl, show (fun t x ↦ σ₀ * weakPartial L T ⊤ 1 0 (1 - 1) u t x -
          0 * weakPartial L T ⊤ 1 0 1 u t x - σ₀ * q τ i0 t x) =
          fun t x ↦ σ₀ * (u t x - q τ i0 t x) by ext t x; simp; ring,
        linfL2Norm_const_mul, hσ_abs, one_mul]
      nlinarith [hterm0, Real.sqrt_nonneg τ, mul_le_of_le_one_left
        (add_nonneg (mul_nonneg (hCj_nn i0) hτ_pos.le) (Real.sqrt_nonneg (2 * E_bd τ)))
        hsqrt_le_one]
    · have hmeq : (fun t x ↦ σ₀ * evalJetPoly L T m u τ (P im).tauZeroPart t x) =
          fun t x ↦ σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x -
            μ * weakPartial L T ⊤ m 0 1 u t x := by
        ext t x; rw [hPm_z]
        simp only [hm3, ↓reduceIte, evalJetPoly_add, evalJetPoly_single, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, pow_zero, one_mul]
        have hσμ : σ₀ * (-σ₀ * μ) = -μ := by linear_combination -μ * hσ2
        linear_combination weakPartial L T ⊤ m 0 1 u t x * hσμ
      have hcim := hcomp_le im
      simp only [spatialWeights_apply, show im.val ≠ 0 by dsimp [im]; omega, ↓reduceIte] at hcim
      rw [show (fun t x ↦ σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x -
          μ * weakPartial L T ⊤ m 0 1 u t x - σ₀ * q τ im t x) =
          fun t x ↦ σ₀ * (evalJetPoly L T m u τ (P im).tauZeroPart t x - q τ im t x) by
          ext t x; rw [← congrFun (congrFun hmeq t) x]; ring,
        linfL2Norm_const_mul, hσ_abs, one_mul]
      nlinarith [Real.sqrt_nonneg τ, mul_le_mul_of_nonneg_left hcim (Real.sqrt_nonneg τ),
        mul_le_of_le_one_left (mul_nonneg (hCj_nn im) hτ_pos.le) hsqrt_le_one]
  have hm_cast : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) + 1 = (m + 1 : ℝ) := by
    have : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_of_le hm_pos
    linarith
  dsimp only [C]; nlinarith [Real.sqrt_nonneg (2 * E_bd τ)]
end Papers.arxiv_2508_04112
end
