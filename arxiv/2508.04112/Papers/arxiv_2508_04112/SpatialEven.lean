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

public import Papers.arxiv_2508_04112.SpatialOdd

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Even-Order Spatial PDEs and Dissipative Hyperbolic Relaxations

Formalizes the purely spatial even-leading-order PDE family `∂_t u + ∂_x f(u) + σ₀ ∂_x^m u = 0`
(`m = 2p ≥ 2`, `σ₀ = (-1)^{m/2}`), its `m`-component dissipative hyperbolic relaxation, classical
periodic quadratic energy dissipation `d/dt η(q) = -σ₀ (-1)^{m/2} ∫ q_{m/2}^2 dx ≤ 0`, the
two-step symbolic jet construction `evenApproxJet` for arbitrary even `m = 2p ≥ 2`, and `O(τ)`
Dafermos relative-energy convergence under standard Lean axioms.

## Main declarations
* `IsSpatialEvenLimitSolution`, `isSpatialEvenLimitSolution_of_classical`,
  `IsLinearBiharmonicLimitSolution`.
* `spatialEvenSign`, `spatialEvenFlux`, `spatialEvenSource`, `spatialEvenEntropyFlux`,
  `spatialEvenDissipation`, `spatialEvenDissipation_nonpos`, `IsSpatialEvenEntropySolution`,
  `hasDerivAt_spatialEvenEnergy_of_classical`, `isSpatialEvenEntropySolution_of_classical`.
* `evenJetBase`, `evenJetStep`, `evenApproxJet`, `maxOrder_evenApproxJet`,
  `tauZeroPart_evenApproxJet`, `tauZeroPureSpace_evenApproxJet`, `evalJetPoly_evenApproxJet_aux_eq`.
* `spatialEven_relEntropy_bound` (with `O(τ)` convergence theorems `spatialEven_isBigO_of_taylor`,
  `convergence_spatial_even`, `convergence_spatial_even_of_compact_range`, and smooth non-constant
  linear bi-harmonic `2π`-periodic witness in `SpatialEvenWitness.lean`).

## Source correspondence
* Section 3, Eq. (3.2), Eq. (3.3),
  dissipation identity line 595 (lines 541–599 of `arXiv:2508.04112v2`).
* Section 3.4: Eq. (3.65), Eq. (3.66),
  Eq. (3.67), Theorem 3.5,
  Eq. (3.76) (lines 1576–1808).
* Implementation notes: in line 1635, running the two-step loop up to `k = m/2 - 1` (`p - 1`)
  already determines all components `q̄_0, ..., q̄_{m-1}` (since step 2 at `k = p - 1` defines
  `q̄_0`, while `j = 0` is the residual equation); in lines 1699 and 1709–1710, the displayed
  algebraic steps print `(q_{m-j-1} - q_{m-j-1})` and `-σ₀ (-1)^{m/2} ∫ q_{m/2}^2 dx` in place of
  `(q_{m-j-1} - \bar{q}_{m-j-1})` and `-σ₀ (-1)^{m/2} ∫ (q_{m/2} - \bar{q}_{m/2})^2 dx`, while the
  resulting differential inequality (line 1712) and Theorem 3.5 hold verbatim.

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace Asymptotics
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Even-order spatial limit PDE and linear bi-harmonic specialization -/

/-- Weak periodic solution on `(0, T) × AddCircle L` of the even-order spatial PDE
`∂_t u + f'(u) ∂_x u + σ₀ ∂_x^m u = 0` with `L^2` initial trace `u₀`. -/
def IsSpatialEvenLimitSolution (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) : Prop :=
  HasInitialL2Trace L u u₀ ∧
  ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
    weakPartial L T ⊤ m 1 0 u z.1 z.2 + deriv f (u z.1 z.2) * weakPartial L T ⊤ m 0 1 u z.1 z.2 +
      σ₀ * weakPartial L T ⊤ m 0 m u z.1 z.2 = 0
theorem isSpatialEvenLimitSolution_def (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ)
    (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    IsSpatialEvenLimitSolution L T m f σ₀ u₀ u = (HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ m 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ m 0 1 u z.1 z.2 +
          σ₀ * weakPartial L T ⊤ m 0 m u z.1 z.2 = 0) := by rfl
@[simp] theorem isSpatialEvenLimitSolution_iff (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ)
    (σ₀ : ℝ) (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    IsSpatialEvenLimitSolution L T m f σ₀ u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T ⊤ m 1 0 u z.1 z.2 +
          deriv f (u z.1 z.2) * weakPartial L T ⊤ m 0 1 u z.1 z.2 +
          σ₀ * weakPartial L T ⊤ m 0 m u z.1 z.2 = 0 := by rfl

/-- Classical `C^k` (`max 1 m ≤ k`) periodic solutions satisfy `IsSpatialEvenLimitSolution`. -/
theorem isSpatialEvenLimitSolution_of_classical {L T : ℝ} [Fact (0 < L)] {m : ℕ} {k : WithTop ℕ∞}
    {f : ℝ → ℝ} {σ₀ : ℝ} {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hm : ((max 1 m : ℕ) : WithTop ℕ∞) ≤ k)
    (hu₀ : ∀ x : AddCircle L, u 0 x = u₀ x)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      iteratedPeriodicPartial 1 0 u t x + deriv f (u t x) * iteratedPeriodicPartial 0 1 u t x +
        σ₀ * iteratedPeriodicPartial 0 m u t x = 0) :
    IsSpatialEvenLimitSolution L T m f σ₀ u₀ u := by
  let M : ℕ := max 1 m
  have htr : HasInitialL2Trace L u u₀ := by
    rw [show u₀ = u 0 from funext fun x ↦ (hu₀ x).symm]; exact hasInitialL2Trace_of_contDiff hu
  have heq (α β : ℕ) (hαβ : α + β ≤ M) :
      Function.uncurry (weakPartial L T ⊤ m α β u) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
        Function.uncurry (iteratedPeriodicPartial α β u) := by
    rw [← weakPartial_eq_iteratedPeriodicPartial_of_contDiff (L := L) (T := T) (p := ⊤) hu hm hαβ]
    exact weakPartial_ae_eq_of_param L T ⊤ m ⊤ M α β u
  refine ⟨htr, ?_⟩
  filter_upwards [heq 1 0 (by omega), heq 0 1 (by omega), heq 0 m (by omega),
    Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)]
    with ⟨t, x⟩ h10 h01 h0m ht
  dsimp only [Function.uncurry] at h10 h01 h0m ⊢; rw [h10, h01, h0m]; exact hpde t ht x

/-- Periodic weak solution of the linear bi-harmonic equation `∂_t u + ∂_x^4 u = 0`. -/
def IsLinearBiharmonicLimitSolution (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop :=
  IsSpatialEvenLimitSolution L T 4 (fun _ ↦ 0) 1 u₀ u
theorem isLinearBiharmonicLimitSolution_def (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : IsLinearBiharmonicLimitSolution L T u₀ u =
      IsSpatialEvenLimitSolution L T 4 (fun _ ↦ 0) 1 u₀ u := by rfl
@[simp] theorem isLinearBiharmonicLimitSolution_iff (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : IsLinearBiharmonicLimitSolution L T u₀ u ↔
      IsSpatialEvenLimitSolution L T 4 (fun _ ↦ 0) 1 u₀ u := by rfl

/-! ### Section 2: Even-order hyperbolic relaxation system and quadratic energy dissipation -/

/-- Split-half sign factor `(-1)^j` for `j < ⌈m/2⌉` and `(-1)^{j+m-1}` for `j ≥ ⌈m/2⌉`. -/
def spatialEvenSign (m : ℕ) (j : Fin m) : ℝ :=
  if j.val < (m + 1) / 2 then (-1 : ℝ) ^ j.val else (-1 : ℝ) ^ (j.val + m - 1)
theorem spatialEvenSign_def (m : ℕ) (j : Fin m) : spatialEvenSign m j =
    if j.val < (m + 1) / 2 then (-1 : ℝ) ^ j.val else (-1 : ℝ) ^ (j.val + m - 1) := by rfl
@[simp] theorem spatialEvenSign_apply (m : ℕ) (j : Fin m) : spatialEvenSign m j =
    if j.val < (m + 1) / 2 then (-1 : ℝ) ^ j.val else (-1 : ℝ) ^ (j.val + m - 1) := by rfl

private lemma spatialEvenSign_even {m : ℕ} (heven : Even m) (j : Fin m) :
    spatialEvenSign m j = if j.val < m / 2 then (-1 : ℝ) ^ j.val else -((-1 : ℝ) ^ j.val) := by
  obtain ⟨p, rfl⟩ := heven
  have hceil : (p + p + 1) / 2 = p := by omega
  have hhalf : (p + p) / 2 = p := by omega
  rw [spatialEvenSign_apply, hceil, hhalf]
  split_ifs with hj
  · rfl
  · have hexp : j.val + (p + p) - 1 = j.val + 2 * p - 1 := by omega
    have hm1 : 1 ≤ p := by have := j.isLt; omega
    have hexp2 : j.val + 2 * p - 1 = j.val + 1 + 2 * (p - 1) := by omega
    rw [hexp, hexp2, pow_add, pow_add, pow_one, pow_mul]; norm_num

/-- Flux vector of the `m`-component even-order spatial hyperbolic relaxation system. -/
def spatialEvenFlux (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) : ℝ :=
  if j.val = 0 then f (q j) + σ₀ * q ⟨m - 1, Nat.sub_lt j.pos zero_lt_one⟩
  else τ⁻¹ * σ₀ * spatialEvenSign m j * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩
theorem spatialEvenFlux_def (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ) : spatialEvenFlux m f σ₀ τ = fun j q ↦
    if j.val = 0 then f (q j) + σ₀ * q ⟨m - 1, Nat.sub_lt j.pos zero_lt_one⟩
    else τ⁻¹ * σ₀ * spatialEvenSign m j * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl
@[simp] theorem spatialEvenFlux_apply (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) :
    spatialEvenFlux m f σ₀ τ j q = if j.val = 0 then
      f (q j) + σ₀ * q ⟨m - 1, Nat.sub_lt j.pos zero_lt_one⟩
    else τ⁻¹ * σ₀ * spatialEvenSign m j * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl

/-- Source vector of the `m`-component even-order spatial hyperbolic relaxation system. -/
def spatialEvenSource (m : ℕ) (σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) : ℝ :=
  if h0 : j.val = 0 then 0
  else τ⁻¹ * σ₀ * spatialEvenSign m j * q ⟨m - j.val, by have := j.isLt; omega⟩
theorem spatialEvenSource_def (m : ℕ) (σ₀ τ : ℝ) : spatialEvenSource m σ₀ τ = fun j q ↦
    if h0 : j.val = 0 then 0
    else τ⁻¹ * σ₀ * spatialEvenSign m j * q ⟨m - j.val, by have := j.isLt; omega⟩ := by rfl
@[simp] theorem spatialEvenSource_apply (m : ℕ) (σ₀ τ : ℝ) (j : Fin m) (q : Fin m → ℝ) :
    spatialEvenSource m σ₀ τ j q = if h0 : j.val = 0 then 0
      else τ⁻¹ * σ₀ * spatialEvenSign m j * q ⟨m - j.val, by have := j.isLt; omega⟩ := by rfl

/-- Entropy flux pairing `q_j` (`j < m/2`) with `q_{m - 1 - j}` for even `m`. -/
def spatialEvenEntropyFlux (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ) (q : Fin m → ℝ) : ℝ :=
  (if hm : 0 < m then scalarEntropyFlux f (q ⟨0, hm⟩) else 0) +
    (σ₀ / 2) * ∑ j : Fin m, spatialEvenSign m j * q j * q ⟨m - 1 - j.val, by have := j.isLt; omega⟩
theorem spatialEvenEntropyFlux_def (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ) (q : Fin m → ℝ) :
    spatialEvenEntropyFlux m f σ₀ q = (if hm : 0 < m then scalarEntropyFlux f (q ⟨0, hm⟩) else 0) +
      (σ₀ / 2) * ∑ j : Fin m, spatialEvenSign m j * q j *
        q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl
@[simp] theorem spatialEvenEntropyFlux_apply (m : ℕ) (f : ℝ → ℝ) (σ₀ : ℝ) (q : Fin m → ℝ) :
    spatialEvenEntropyFlux m f σ₀ q = (if hm : 0 < m then scalarEntropyFlux f (q ⟨0, hm⟩) else 0) +
      (σ₀ / 2) * ∑ j : Fin m, spatialEvenSign m j * q j *
        q ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by rfl

/-- Quadratic energy dissipation rate `-σ₀ (-1)^{m/2} q_{m/2}^2` of the even-order relaxation. -/
def spatialEvenDissipation (m : ℕ) (σ₀ : ℝ) (q : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then -σ₀ * (-1 : ℝ) ^ (m / 2) * (q ⟨m / 2, Nat.div_lt_self hm (by decide)⟩) ^ 2
  else 0
theorem spatialEvenDissipation_def (m : ℕ) (σ₀ : ℝ) (q : Fin m → ℝ) :
    spatialEvenDissipation m σ₀ q = if hm : 0 < m then
      -σ₀ * (-1 : ℝ) ^ (m / 2) * (q ⟨m / 2, Nat.div_lt_self hm (by decide)⟩) ^ 2 else 0 := by rfl
@[simp] theorem spatialEvenDissipation_apply (m : ℕ) (σ₀ : ℝ) (q : Fin m → ℝ) :
    spatialEvenDissipation m σ₀ q = if hm : 0 < m then
      -σ₀ * (-1 : ℝ) ^ (m / 2) * (q ⟨m / 2, Nat.div_lt_self hm (by decide)⟩) ^ 2 else 0 := by rfl

theorem spatialEvenDissipation_nonpos (m : ℕ) {σ₀ : ℝ} (hσ : σ₀ = (-1 : ℝ) ^ (m / 2))
    (q : Fin m → ℝ) : spatialEvenDissipation m σ₀ q ≤ 0 := by
  rw [spatialEvenDissipation_apply]; split_ifs with hm
  · subst hσ
    have hsq : ((-1 : ℝ) ^ (m / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    nlinarith [sq_nonneg (q ⟨m / 2, Nat.div_lt_self hm (by decide)⟩)]
  · rfl

/-- Periodic Dafermos entropy solution of the even-order spatial hyperbolic relaxation system. -/
def IsSpatialEvenEntropySolution (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ) (σ₀ τ : ℝ)
    (qInit : Fin m → AddCircle L → ℝ) (q : Fin m → ℝ → AddCircle L → ℝ) : Prop :=
  IsPeriodicEntropySolution L T (spatialEvenFlux m f σ₀ τ) (spatialEvenSource m σ₀ τ)
    (weightedQuadraticEntropy (spatialWeights m τ)) (spatialEvenEntropyFlux m f σ₀)
    (spatialEvenDissipation m σ₀) qInit q
theorem isSpatialEvenEntropySolution_def (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ)
    (σ₀ τ : ℝ) (qInit : Fin m → AddCircle L → ℝ) (q : Fin m → ℝ → AddCircle L → ℝ) :
    IsSpatialEvenEntropySolution L T m f σ₀ τ qInit q =
      IsPeriodicEntropySolution L T (spatialEvenFlux m f σ₀ τ) (spatialEvenSource m σ₀ τ)
        (weightedQuadraticEntropy (spatialWeights m τ)) (spatialEvenEntropyFlux m f σ₀)
        (spatialEvenDissipation m σ₀) qInit q := by rfl
@[simp] theorem isSpatialEvenEntropySolution_iff (L T : ℝ) [Fact (0 < L)] (m : ℕ) (f : ℝ → ℝ)
    (σ₀ τ : ℝ) (qInit : Fin m → AddCircle L → ℝ) (q : Fin m → ℝ → AddCircle L → ℝ) :
    IsSpatialEvenEntropySolution L T m f σ₀ τ qInit q ↔
      IsPeriodicEntropySolution L T (spatialEvenFlux m f σ₀ τ) (spatialEvenSource m σ₀ τ)
        (weightedQuadraticEntropy (spatialWeights m τ)) (spatialEvenEntropyFlux m f σ₀)
        (spatialEvenDissipation m σ₀) qInit q := by rfl

private lemma neg_one_pow_sq_even (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

private lemma spatialEvenSign_rev {m : ℕ} (heven : Even m) (j : Fin m) :
    spatialEvenSign m ⟨m - 1 - j.val, by have := j.isLt; omega⟩ = spatialEvenSign m j := by
  obtain ⟨p, rfl⟩ := heven
  have hhalf : (p + p) / 2 = p := by omega
  rw [spatialEvenSign_even ⟨p, rfl⟩, spatialEvenSign_even ⟨p, rfl⟩, hhalf]
  dsimp only
  have hmul : (-1 : ℝ) ^ (p + p - 1 - j.val) * (-1 : ℝ) ^ j.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel (by have := j.isLt; omega)]
    have hp1 : 1 ≤ p := by have := j.isLt; omega
    rw [show p + p - 1 = 2 * (p - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  have hanti : (-1 : ℝ) ^ (p + p - 1 - j.val) = -((-1 : ℝ) ^ j.val) := by
    nlinarith [sq_nonneg ((-1 : ℝ) ^ (p + p - 1 - j.val) + (-1 : ℝ) ^ j.val),
      neg_one_pow_sq_even j.val]
  by_cases hj : j.val < p
  · simp [hj, show ¬ (p + p - 1 - j.val < p) by omega, hanti]
  · simp [hj, show p + p - 1 - j.val < p by have := j.isLt; omega, hanti]

private lemma spatialEvenSign_comp {m : ℕ} (heven : Even m) {j : Fin m}
    (hj0 : j.val ≠ 0) (hjm : j.val ≠ m / 2) :
    spatialEvenSign m ⟨m - j.val, by have := j.isLt; omega⟩ = -spatialEvenSign m j := by
  obtain ⟨p, rfl⟩ := heven
  have hhalf : (p + p) / 2 = p := by omega
  rw [hhalf] at hjm
  rw [spatialEvenSign_even ⟨p, rfl⟩, spatialEvenSign_even ⟨p, rfl⟩, hhalf]
  dsimp only
  have hmul : (-1 : ℝ) ^ (p + p - j.val) * (-1 : ℝ) ^ j.val = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by have := j.isLt; omega),
      show p + p = 2 * p by omega, pow_mul]; norm_num
  have hsym : (-1 : ℝ) ^ (p + p - j.val) = (-1 : ℝ) ^ j.val := by
    nlinarith [sq_nonneg ((-1 : ℝ) ^ (p + p - j.val) - (-1 : ℝ) ^ j.val),
      neg_one_pow_sq_even j.val]
  by_cases hj : j.val < p
  · simp [hj, show ¬ (p + p - j.val < p) by omega, hsym]
  · simp [hj, show p + p - j.val < p by have := j.isLt; omega, hsym]

private lemma sum_even_rev_symm {m : ℕ} (heven : Even m) (a b : Fin m → ℝ) :
    ∑ j : Fin m, spatialEvenSign m j * a ⟨m - 1 - j.val, by have := j.isLt; omega⟩ * b j =
      ∑ j : Fin m, spatialEvenSign m j * a j * b ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := by
  refine Finset.sum_bij (fun j _ ↦ ⟨m - 1 - j.val, by have := j.isLt; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ j _ hij ↦ by ext; have := congrArg Fin.val hij; dsimp at this; omega)
    (fun j _ ↦ ⟨⟨m - 1 - j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, by
      ext; dsimp; omega⟩)
    (fun j _ ↦ ?_)
  dsimp only
  rw [spatialEvenSign_rev heven j,
    show (⟨m - 1 - (m - 1 - j.val), by have := j.isLt; omega⟩ : Fin m) = j by ext; dsimp; omega]

private lemma sum_even_comp_mid {m : ℕ} (heven : Even m) (g : Fin m → Fin m → ℝ)
    (hgsym : ∀ i j, g i j = g j i) :
    ∑ j : Fin m, (if h0 : j.val = 0 then (0 : ℝ)
      else spatialEvenSign m j * g j ⟨m - j.val, by have := j.isLt; omega⟩) =
      if hm : 0 < m then -((-1 : ℝ) ^ (m / 2)) *
        g ⟨m / 2, Nat.div_lt_self hm (by decide)⟩ ⟨m / 2, Nat.div_lt_self hm (by decide)⟩
      else 0 := by
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    let mid : Fin m := ⟨m / 2, Nat.div_lt_self hm (by decide)⟩
    have hmid_ne0 : mid.val ≠ 0 := by obtain ⟨p, rfl⟩ := heven; dsimp [mid]; omega
    have hmid_comp : (⟨m - mid.val, by have := mid.isLt; omega⟩ : Fin m) = mid := by
      obtain ⟨p, rfl⟩ := heven; ext; dsimp [mid]; omega
    have hmid_sign : spatialEvenSign m mid = -((-1 : ℝ) ^ (m / 2)) := by
      rw [spatialEvenSign_even heven mid]; simp [mid]
    let term : Fin m → ℝ := fun j ↦
      if h0 : j.val = 0 then 0 else if j = mid then 0
      else spatialEvenSign m j * g j ⟨m - j.val, by have := j.isLt; omega⟩
    have hsplit : (∑ j : Fin m, if h0 : j.val = 0 then (0 : ℝ)
        else spatialEvenSign m j * g j ⟨m - j.val, by have := j.isLt; omega⟩) =
        (∑ j : Fin m, term j) + (-((-1 : ℝ) ^ (m / 2)) * g mid mid) := by
      have hterm_add : ∀ j : Fin m, (if h0 : j.val = 0 then (0 : ℝ)
          else spatialEvenSign m j * g j ⟨m - j.val, by have := j.isLt; omega⟩) =
          term j + (if j = mid then -((-1 : ℝ) ^ (m / 2)) * g mid mid else 0) := fun j ↦ by
        by_cases h0 : j.val = 0
        · have hj_ne : j ≠ mid := fun h ↦ hmid_ne0 (h ▸ h0); simp [term, h0, hj_ne]
        · by_cases hjm : j = mid
          · subst hjm; simp only [term, hmid_ne0, hmid_comp, hmid_sign, ↓reduceDIte, ↓reduceIte]
            ring
          · simp [term, h0, hjm]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_add j, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ mid]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hskew : ∑ j : Fin m, term j = 0 := by
      let S := ∑ j : Fin m, term j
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
        by_cases hj0 : j.val = 0
        · simp [term, hj0]
        · by_cases hjm : j = mid
          · subst hjm; simp [term, hmid_ne0, hmid_comp]
          · have hne0 : m - j.val ≠ 0 := by have := j.isLt; omega
            have hjm_val : j.val ≠ m / 2 := fun h ↦ hjm (Fin.ext h)
            have hne_mid : (⟨m - j.val, by have := j.isLt; omega⟩ : Fin m) ≠ mid := by
              obtain ⟨p, rfl⟩ := heven; intro h
              have hv := congrArg Fin.val h; dsimp [mid] at hv hjm_val; omega
            simp only [term, hj0, hjm, hne0, hne_mid, ↓reduceDIte, ↓reduceIte]
            rw [show (⟨m - (m - j.val), by omega⟩ : Fin m) = j by ext; dsimp; omega,
              spatialEvenSign_comp heven hj0 hjm_val, hgsym]; ring
      linarith
    rw [hsplit, hskew, zero_add]
  · simp only [hm, ↓reduceDIte]; exact Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega

private lemma contDiff_spatialEvenEntropyFlux {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (σ₀ : ℝ) :
    ContDiff ℝ 1 (spatialEvenEntropyFlux m f σ₀) := by
  rw [funext (spatialEvenEntropyFlux_apply m f σ₀)]
  refine ContDiff.add ?_ (contDiff_const.mul (ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_pi.1 contDiff_id j)).mul
      (contDiff_pi.1 contDiff_id (⟨m - 1 - j.val, by have := j.isLt; omega⟩ : Fin m))))
  split_ifs with hm <;> [exact (contDiff_one_scalarEntropyFlux hf).comp
    (contDiff_pi.1 contDiff_id (⟨0, hm⟩ : Fin m)); exact contDiff_const]

private lemma continuous_spatialEvenDissipation (m : ℕ) (σ₀ : ℝ) :
    Continuous (spatialEvenDissipation m σ₀) := by
  rw [funext (spatialEvenDissipation_apply m σ₀)]; split_ifs with hm
  · exact continuous_const.mul
      ((continuous_apply (⟨m / 2, Nat.div_lt_self hm (by decide)⟩ : Fin m)).pow 2)
  · exact continuous_const

private lemma classical_even_entropy_identity {L : ℝ} {m : ℕ} (heven : Even m) (hm_pos : 0 < m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {σ₀ τ : ℝ} (hτ : τ ≠ 0) {q : Fin m → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin m, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) {t x : ℝ}
    (hbal : ∀ j : Fin m,
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ spatialEvenFlux m f σ₀ τ j (fun i ↦ q i t (y : AddCircle L))) x =
        spatialEvenSource m σ₀ τ j (fun i ↦ q i t (x : AddCircle L))) :
    deriv (fun s ↦ weightedQuadraticEntropy (spatialWeights m τ)
        (fun i ↦ q i s (x : AddCircle L))) t +
      deriv (fun y : ℝ ↦ spatialEvenEntropyFlux m f σ₀ (fun i ↦ q i t (y : AddCircle L))) x =
      spatialEvenDissipation m σ₀ (fun i ↦ q i t (x : AddCircle L)) := by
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
  have hd_psi : deriv (fun y : ℝ ↦ spatialEvenEntropyFlux m f σ₀
      (fun i ↦ q i t (y : AddCircle L))) x =
      qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩ +
        σ₀ * ∑ j : Fin m, spatialEvenSign m j * qv j * qx ⟨m - 1 - j.val, by omega⟩ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ if hm : 0 < m then
        scalarEntropyFlux f (q ⟨0, hm⟩ t (y : AddCircle L)) else 0)
        (qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩) x := by
      simp only [hm_pos, ↓reduceDIte]
      exact HasDerivAt.congr_deriv ((hasDerivAt_scalarEntropyFlux hf (qv ⟨0, hm_pos⟩)).comp x
        (hdx ⟨0, hm_pos⟩)) (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (σ₀ / 2) * ∑ j : Fin m, spatialEvenSign m j *
        q j t (y : AddCircle L) * q ⟨m - 1 - j.val, by omega⟩ t (y : AddCircle L))
        ((σ₀ / 2) * ∑ j : Fin m, spatialEvenSign m j *
          (qx j * qv ⟨m - 1 - j.val, by omega⟩ + qv j * qx ⟨m - 1 - j.val, by omega⟩)) x := by
      refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ?_).const_mul (σ₀ / 2)
      exact HasDerivAt.congr_deriv
        (show HasDerivAt (fun y : ℝ ↦ spatialEvenSign m j * q j t ↑y *
            q ⟨m - 1 - j.val, by omega⟩ t ↑y) _ x from
          ((hdx j).const_mul (spatialEvenSign m j)).mul (hdx ⟨m - 1 - j.val, by omega⟩))
        (by dsimp [qv, qx]; ring)
    have h12 : deriv (fun y : ℝ ↦ spatialEvenEntropyFlux m f σ₀
        (fun i ↦ q i t (y : AddCircle L))) x =
        qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩ +
          (σ₀ / 2) * ∑ j : Fin m, spatialEvenSign m j *
            (qx j * qv ⟨m - 1 - j.val, by omega⟩ + qv j * qx ⟨m - 1 - j.val, by omega⟩) := by
      simpa only [spatialEvenEntropyFlux_apply] using (HasDerivAt.fun_add h1 h2).deriv
    rw [h12]; congr 1; simp only [Finset.sum_add_distrib, mul_add]
    have hrew := sum_even_rev_symm heven qx qv; simp only [mul_assoc] at hrew
    have hrew' : ∑ j : Fin m, spatialEvenSign m j * (qx j * qv ⟨m - 1 - j.val, by omega⟩) =
        ∑ j : Fin m, spatialEvenSign m j * (qv j * qx ⟨m - 1 - j.val, by omega⟩) := by
      rw [← hrew]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [← mul_assoc]; simp only [mul_assoc] at hrew' ⊢; rw [hrew']; ring
  have hterm (j : Fin m) : spatialWeights m τ j * qv j * qt j =
      (if j = ⟨0, hm_pos⟩ then -(qv ⟨0, hm_pos⟩ * deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩)
        else 0) - σ₀ * (spatialEvenSign m j * qv j * qx ⟨m - 1 - j.val, by omega⟩) +
      σ₀ * (if h0 : j.val = 0 then (0 : ℝ)
        else spatialEvenSign m j * (qv j * qv ⟨m - j.val, by omega⟩)) := by
    have hb := hbal j
    have hj0_iff : j.val = 0 ↔ j = ⟨0, hm_pos⟩ := ⟨fun h0 ↦ by ext; exact h0, fun h0 ↦ by simp [h0]⟩
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hm_pos⟩ := hj0_iff.1 hj0; subst hj_eq
      have hdf : HasDerivAt (fun y : ℝ ↦ spatialEvenFlux m f σ₀ τ ⟨0, hm_pos⟩
          (fun i ↦ q i t (y : AddCircle L)))
          (deriv f (qv ⟨0, hm_pos⟩) * qx ⟨0, hm_pos⟩ + σ₀ * qx ⟨m - 1, by omega⟩) x := by
        simp only [spatialEvenFlux_apply, ↓reduceIte]
        exact ((hf.differentiable one_ne_zero (qv ⟨0, hm_pos⟩)).hasDerivAt.comp x
          (hdx ⟨0, hm_pos⟩)).add ((hdx ⟨m - 1, by omega⟩).const_mul σ₀)
      have hs0 : spatialEvenSign m ⟨0, hm_pos⟩ = 1 := by
        rw [spatialEvenSign_even heven]; simp [show 0 < m / 2 by obtain ⟨p, rfl⟩ := heven; omega]
      rw [hdf.deriv] at hb
      simp only [spatialEvenSource_apply, spatialWeights_apply, hs0, ↓reduceIte, ↓reduceDIte,
        Nat.sub_zero] at hb ⊢
      linear_combination qv ⟨0, hm_pos⟩ * hb
    · have hdf : HasDerivAt (fun y : ℝ ↦ spatialEvenFlux m f σ₀ τ j
          (fun i ↦ q i t (y : AddCircle L)))
          (τ⁻¹ * σ₀ * spatialEvenSign m j * qx ⟨m - 1 - j.val, by omega⟩) x := by
        simp only [spatialEvenFlux_apply, hj0, ↓reduceIte]
        exact (hdx ⟨m - 1 - j.val, by omega⟩).const_mul (τ⁻¹ * σ₀ * spatialEvenSign m j)
      rw [hdf.deriv] at hb
      simp only [spatialEvenSource_apply, spatialWeights_apply, hj0, mt hj0_iff.2 hj0,
        ↓reduceIte, ↓reduceDIte] at hb ⊢
      have hmul : τ * qt j + σ₀ * spatialEvenSign m j * qx ⟨m - 1 - j.val, by omega⟩ =
          σ₀ * spatialEvenSign m j * qv ⟨m - j.val, by omega⟩ := by
        have h := congrArg (τ * ·) hb; dsimp [qt] at h ⊢
        have h1 : τ * (τ⁻¹ * σ₀ * spatialEvenSign m j * qx ⟨m - 1 - j.val, by omega⟩) =
            σ₀ * spatialEvenSign m j * qx ⟨m - 1 - j.val, by omega⟩ := by field_simp
        have h2 : τ * (τ⁻¹ * σ₀ * spatialEvenSign m j * qv ⟨m - j.val, by omega⟩) =
            σ₀ * spatialEvenSign m j * qv ⟨m - j.val, by omega⟩ := by field_simp
        linarith
      linear_combination qv j * hmul
  rw [hd_eta, hd_psi, Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, spatialEvenDissipation_apply,
    sum_even_comp_mid heven (fun i j ↦ qv i * qv j) (fun _ _ ↦ mul_comm _ _), hm_pos, ↓reduceDIte]
  ring

/-- Classical periodic energy dissipation identity
`d/dt ∫ η(q) dx = -σ₀ (-1)^{m/2} ∫ q_{m/2}^2 dx` for even `m ≥ 2`. -/
theorem hasDerivAt_spatialEvenEnergy_of_classical {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {σ₀ τ : ℝ} (hτ : τ ≠ 0)
    {q : Fin m → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin m, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) (t₀ : ℝ)
    (hbal : ∀ (j : Fin m) (t x : ℝ),
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ spatialEvenFlux m f σ₀ τ j (fun i ↦ q i t (y : AddCircle L))) x =
        spatialEvenSource m σ₀ τ j (fun i ↦ q i t (x : AddCircle L))) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L,
        weightedQuadraticEntropy (spatialWeights m τ) (fun i ↦ q i t x))
      (∫ x : AddCircle L, spatialEvenDissipation m σ₀ (fun i ↦ q i t₀ x)) t₀ := by
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin m ↦ q i z.1 z.2) := contDiff_pi.2 hq_c1
  let F : ℝ → AddCircle L → ℝ := fun t x ↦
    weightedQuadraticEntropy (spatialWeights m τ) (fun i ↦ q i t x)
  have hd_int := hasDerivAt_integral_c1_lift (F := F)
    ((contDiff_weightedQuadraticEntropy (spatialWeights m τ)).comp hQ_c1) t₀
  let Ψ : AddCircle L → ℝ := fun x ↦ spatialEvenEntropyFlux m f σ₀ (fun i ↦ q i t₀ x)
  have hΨ_c1 : ContDiff ℝ 1 (spaceCover Ψ) := by
    rw [spaceCover_def]; exact ((contDiff_spatialEvenEntropyFlux hf σ₀).comp hQ_c1).comp
      (contDiff_const.prodMk contDiff_id)
  have hq_sp :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L)).isQuotientMap
  have hi_Ψx : Integrable (periodicSpaceDeriv Ψ) volume := by
    refine (hq_sp.continuous_iff.2 ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have heq : periodicSpaceDeriv Ψ ∘ QuotientAddGroup.mk = deriv (spaceCover Ψ) :=
      funext (periodicSpaceDeriv_coe Ψ)
    rw [heq]; exact hΨ_c1.continuous_deriv le_rfl
  have hi_D : Integrable (fun x : AddCircle L ↦ spatialEvenDissipation m σ₀ (fun i ↦ q i t₀ x))
      volume := by
    refine ((continuous_spatialEvenDissipation m σ₀).comp (continuous_pi fun i ↦ ?_))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hq_sp.continuous_iff.2
      ((hq_c1 i).continuous.comp (continuous_const.prodMk continuous_id))
  have hint_eq : ∫ x : AddCircle L, periodicTestTimeDeriv F t₀ x =
      ∫ x : AddCircle L, spatialEvenDissipation m σ₀ (fun i ↦ q i t₀ x) := by
    have hpt : (fun x : AddCircle L ↦ periodicTestTimeDeriv F t₀ x) =
        fun x : AddCircle L ↦
          spatialEvenDissipation m σ₀ (fun i ↦ q i t₀ x) - periodicSpaceDeriv Ψ x := by
      ext x; induction x using QuotientAddGroup.induction_on with
      | H y =>
        rw [periodicTestTimeDeriv_apply, periodicSpaceDeriv_coe, spaceCover_def]
        dsimp [F, Ψ]
        linarith [classical_even_entropy_identity heven (by omega) hf hτ hq_c1
          (fun j ↦ hbal j t₀ y)]
    rw [hpt, integral_sub hi_D hi_Ψx, integral_periodicSpaceDeriv_eq_zero hΨ_c1, sub_zero]
  rwa [hint_eq] at hd_int

/-- Every `C^1` periodic classical solution of the even-order hyperbolic system (`2 ≤ m`, `τ ≠ 0`)
is an `IsSpatialEvenEntropySolution`. -/
theorem isSpatialEvenEntropySolution_of_classical {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {σ₀ τ : ℝ}
    (hT : 0 < T) (hτ : τ ≠ 0) {qInit : Fin m → AddCircle L → ℝ} {q : Fin m → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin m, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hq_init : ∀ (j : Fin m) (x : AddCircle L), q j 0 x = qInit j x)
    (hbal : ∀ (j : Fin m), ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ spatialEvenFlux m f σ₀ τ j (fun i ↦ q i t (y : AddCircle L))) x =
        spatialEvenSource m σ₀ τ j (fun i ↦ q i t (x : AddCircle L))) :
    IsSpatialEvenEntropySolution L T m f σ₀ τ qInit q := by
  refine isPeriodicEntropySolution_of_classical hT hq_c1 ?_ ?_
    (contDiff_weightedQuadraticEntropy (spatialWeights m τ))
    (contDiff_spatialEvenEntropyFlux hf σ₀) (continuous_spatialEvenDissipation m σ₀) hq_init hbal
    fun t ht x ↦
      (classical_even_entropy_identity heven (by omega) hf hτ hq_c1 (fun j ↦ hbal j t ht x)).le
  · intro j; rw [funext (spatialEvenFlux_apply m f σ₀ τ j)]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      exact (hf.comp (contDiff_pi.1 contDiff_id j)).add
        (contDiff_const.mul (contDiff_pi.1 contDiff_id _))
    · simp only [hj0, ↓reduceIte]; exact contDiff_const.mul (contDiff_pi.1 contDiff_id _)
  · intro j; rw [funext (spatialEvenSource_apply m σ₀ τ j)]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte]; exact continuous_const
    · simp only [hj0, ↓reduceDIte]; exact continuous_const.mul (continuous_apply _)

/-! ### Section 3: Iterative symbolic jet construction for even `m = 2p ≥ 2` -/

private lemma tauZeroPart_add_even (P Q : JetPoly) :
    (P.add Q).tauZeroPart = (P.tauZeroPart).add Q.tauZeroPart := by
  simp [JetPoly.tauZeroPart_def, JetPoly.add_def, List.filter_append]
private lemma tauZeroPart_map_even {g : JetMonom → JetMonom}
    (hg : ∀ mon, (g mon).tauPow = mon.tauPow) (P : JetPoly) :
    JetPoly.tauZeroPart (P.map g) = P.tauZeroPart.map g := by
  simp_rw [JetPoly.tauZeroPart_def]
  induction P with
  | nil => rfl
  | cons mon Q ih => simp only [List.map_cons, List.filter_cons, hg mon]; split_ifs <;> simp [ih]
private lemma tauZeroPart_scale_even (c : ℝ) (P : JetPoly) :
    (P.scale c).tauZeroPart = (P.tauZeroPart).scale c :=
  by simpa [JetPoly.scale_def] using
    tauZeroPart_map_even (g := fun mon ↦ { mon with coeff := c * mon.coeff }) (fun _ ↦ rfl) P
private lemma tauZeroPart_dx_even (P : JetPoly) : (P.dx).tauZeroPart = (P.tauZeroPart).dx :=
  by simpa [JetPoly.dx_def] using
    tauZeroPart_map_even (g := fun mon ↦ { mon with xOrd := mon.xOrd + 1 }) (fun _ ↦ rfl) P
private lemma tauZeroPart_dt_even (P : JetPoly) : (P.dt).tauZeroPart = (P.tauZeroPart).dt :=
  by simpa [JetPoly.dt_def] using
    tauZeroPart_map_even (g := fun mon ↦ { mon with tOrd := mon.tOrd + 1 }) (fun _ ↦ rfl) P
private lemma tauZeroPart_antiDx_even (P : JetPoly) :
    (P.antiDx).tauZeroPart = (P.tauZeroPart).antiDx :=
  by simpa [JetPoly.antiDx_def] using
    tauZeroPart_map_even (g := fun mon ↦ { mon with xOrd := mon.xOrd - 1 }) (fun _ ↦ rfl) P
private lemma tauZeroPart_tauDt_even (P : JetPoly) : (P.tauDt).tauZeroPart = [] := by
  induction P with
  | nil => rw [JetPoly.tauDt_nil, JetPoly.tauZeroPart_def]; rfl
  | cons mon Q ih =>
    rw [JetPoly.tauDt_cons, JetPoly.tauZeroPart_def, List.filter_cons]
    simpa [← JetPoly.tauZeroPart_def] using ih

/-- Base tuple `(q̄_{p-1}, q̄_p)` for even `m = 2p`: sets `q̄_p = ∂_x^p u` and uses equation `j = p`
to set `q̄_{p-1} = antiDx (q̄_p + σ₀ (-1)^p τ ∂_t q̄_p)`. -/
def evenJetBase (p : ℕ) (σ₀ : ℝ) : Fin (2 * p) → JetPoly :=
  if _hp : 1 ≤ p then
    let qp := JetPoly.single 0 0 p 1
    let qpm1 := (qp.add (qp.tauDt.scale (σ₀ * (-1 : ℝ) ^ p))).antiDx
    fun j ↦ if j.val = p then qp else if j.val = p - 1 then qpm1 else []
  else fun _ ↦ []
theorem evenJetBase_def (p : ℕ) (σ₀ : ℝ) : evenJetBase p σ₀ = if _hp : 1 ≤ p then
    let qp := JetPoly.single 0 0 p 1
    let qpm1 := (qp.add (qp.tauDt.scale (σ₀ * (-1 : ℝ) ^ p))).antiDx
    fun j ↦ if j.val = p then qp else if j.val = p - 1 then qpm1 else []
  else fun _ ↦ [] := by rfl

/-- Single two-step update for even `m = 2p` at step `r` (`k = r + 1 ∈ {1, ..., p - 1}`): uses
equation `j = p - k` to define `q̄_{p + k}` and equation `j = p + k` to define `q̄_{p - k - 1}`. -/
def evenJetStep (p r : ℕ) (σ₀ : ℝ) (prev : Fin (2 * p) → JetPoly) : Fin (2 * p) → JetPoly :=
  if hr : r + 1 < p then
    let k := r + 1; let jL : Fin (2 * p) := ⟨p - k, by omega⟩
    let jRprev : Fin (2 * p) := ⟨p + r, by omega⟩
    let qHi : JetPoly := (prev jRprev).dx.add ((prev jL).tauDt.scale (σ₀ * (-1 : ℝ) ^ (p - k)))
    let qLo : JetPoly := ((prev jL).add (qHi.tauDt.scale (σ₀ * (-1 : ℝ) ^ (p + k)))).antiDx
    fun j ↦ if j.val = p + k then qHi else if j.val = p - k - 1 then qLo else prev j
  else prev
theorem evenJetStep_def (p r : ℕ) (σ₀ : ℝ) (prev : Fin (2 * p) → JetPoly) :
    evenJetStep p r σ₀ prev = if hr : r + 1 < p then
      let k := r + 1; let jL : Fin (2 * p) := ⟨p - k, by omega⟩
      let jRprev : Fin (2 * p) := ⟨p + r, by omega⟩
      let qHi : JetPoly := (prev jRprev).dx.add ((prev jL).tauDt.scale (σ₀ * (-1 : ℝ) ^ (p - k)))
      let qLo : JetPoly := ((prev jL).add (qHi.tauDt.scale (σ₀ * (-1 : ℝ) ^ (p + k)))).antiDx
      fun j ↦ if j.val = p + k then qHi else if j.val = p - k - 1 then qLo else prev j
    else prev := by rfl

private def evenJetIter (p : ℕ) (σ₀ : ℝ) : ℕ → Fin (2 * p) → JetPoly
  | 0 => evenJetBase p σ₀
  | r + 1 => evenJetStep p r σ₀ (evenJetIter p σ₀ r)
private lemma evenJetIter_eq_rec (p : ℕ) (σ₀ : ℝ) (n : ℕ) :
    evenJetIter p σ₀ n = Nat.rec (motive := fun _ ↦ Fin (2 * p) → JetPoly)
      (evenJetBase p σ₀) (fun r prev ↦ evenJetStep p r σ₀ prev) n := by
  induction n <;> simp [evenJetIter, *]

/-- Symbolic jet tuple `q̄` of the even-order hyperbolic system for `m = 2p`. -/
def evenApproxJet (p : ℕ) (σ₀ : ℝ) : Fin (2 * p) → JetPoly := evenJetIter p σ₀ (p - 1)
theorem evenApproxJet_def (p : ℕ) (σ₀ : ℝ) :
    evenApproxJet p σ₀ = Nat.rec (motive := fun _ ↦ Fin (2 * p) → JetPoly)
      (evenJetBase p σ₀) (fun r prev ↦ evenJetStep p r σ₀ prev) (p - 1) :=
  evenJetIter_eq_rec p σ₀ (p - 1)

private theorem evenJetIter_spec {p : ℕ} (hp : 1 ≤ p) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1) :
    ∀ r : ℕ, (hr_le : r ≤ p - 1) →
      (∀ j : Fin (2 * p), p - 1 - r ≤ j.val → j.val ≤ p + r →
        JetPoly.MinXOrder (p - 1 - r) (evenJetIter p σ₀ r j) ∧
        JetPoly.MaxOrder (p + r) (evenJetIter p σ₀ r j) ∧
        (evenJetIter p σ₀ r j).tauZeroPart = JetPoly.single 0 0 j.val 1) ∧
      (∀ (j : Fin (2 * p)) (hj : p - r ≤ j.val ∧ j.val ≤ p + r),
        ∀ (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ t : ℝ) (x : AddCircle L),
          τ * evalJetPoly L T (2 * p) u τ (evenJetIter p σ₀ r j).dt t x +
            σ₀ * spatialEvenSign (2 * p) j * evalJetPoly L T (2 * p) u τ
              (evenJetIter p σ₀ r ⟨2 * p - 1 - j.val, by have := j.isLt; omega⟩).dx t x =
          σ₀ * spatialEvenSign (2 * p) j * evalJetPoly L T (2 * p) u τ
              (evenJetIter p σ₀ r ⟨2 * p - j.val, by have := j.isLt; omega⟩) t x) := by
  have heven2p : Even (2 * p) := ⟨p, by omega⟩
  intro r; induction r with
  | zero =>
    intro _
    let qp := JetPoly.single 0 0 p 1
    let qpm1_arg := qp.add (qp.tauDt.scale (σ₀ * (-1 : ℝ) ^ p))
    let qpm1 := qpm1_arg.antiDx
    have hqp_min : JetPoly.MinXOrder p qp := JetPoly.minXOrder_single 1 le_rfl
    have hqp_max : JetPoly.MaxOrder p qp := JetPoly.maxOrder_single 1 (by omega)
    have harg_min : JetPoly.MinXOrder p qpm1_arg := hqp_min.add (hqp_min.tauDt.scale _)
    have harg_min1 : JetPoly.MinXOrder 1 qpm1_arg := harg_min.mono hp
    have hqpm1_min : JetPoly.MinXOrder (p - 1) qpm1 :=
      JetPoly.MinXOrder.antiDx ((show p = (p - 1) + 1 by omega) ▸ harg_min)
    have hqpm1_max : JetPoly.MaxOrder p qpm1 := by
      have harg_max : JetPoly.MaxOrder (p + 1) qpm1_arg :=
        (hqp_max.mono (Nat.le_succ p)).add (hqp_max.tauDt.scale _)
      exact (Nat.add_sub_cancel p 1) ▸ harg_max.antiDx_sub_one harg_min1
    have hqpm1_z : qpm1.tauZeroPart = JetPoly.single 0 0 (p - 1) 1 := by
      dsimp only [qpm1, qpm1_arg]
      rw [tauZeroPart_antiDx_even, tauZeroPart_add_even, tauZeroPart_scale_even,
        tauZeroPart_tauDt_even]
      simp [qp, JetPoly.single_def, JetPoly.add_def, JetPoly.tauZeroPart_def]
    refine ⟨fun j hlo hhi ↦ ?_, fun j hj L T _ u τ t x ↦ ?_⟩
    · simp only [evenJetIter, evenJetBase, hp, ↓reduceDIte, Nat.sub_zero, Nat.add_zero]
      by_cases hjp : j.val = p
      · simp only [hjp, ↓reduceIte]
        exact ⟨hqp_min.mono (by omega), hqp_max,
          by simp [JetPoly.tauZeroPart_def, JetPoly.single_def]⟩
      · have hjpm1 : j.val = p - 1 := by omega
        have hne : p - 1 ≠ p := by omega
        simp only [hjpm1, hne, ↓reduceIte]
        exact ⟨hqpm1_min, hqpm1_max, hqpm1_z⟩
    · have hjp : j.val = p := by omega
      have hidx1 : (⟨2 * p - 1 - j.val, by have := j.isLt; omega⟩ : Fin (2 * p)) =
          ⟨p - 1, by omega⟩ := by ext; dsimp; omega
      have hidx2 : (⟨2 * p - j.val, by have := j.isLt; omega⟩ : Fin (2 * p)) =
          ⟨p, by omega⟩ := by ext; dsimp; omega
      rw [hidx1, hidx2, spatialEvenSign_even heven2p]
      simp only [hjp, show ¬ (p < 2 * p / 2) by omega, ↓reduceIte,
        evenJetIter, evenJetBase, hp, ↓reduceDIte, show p - 1 ≠ p by omega]
      change τ * evalJetPoly L T (2 * p) u τ qp.dt t x +
          σ₀ * -((-1 : ℝ) ^ p) * evalJetPoly L T (2 * p) u τ qpm1.dx t x =
        σ₀ * -((-1 : ℝ) ^ p) * evalJetPoly L T (2 * p) u τ qp t x
      dsimp only [qpm1]; rw [JetPoly.dx_antiDx_eq harg_min1]
      dsimp only [qpm1_arg]
      simp only [evalJetPoly_add, evalJetPoly_scale, evalJetPoly_tauDt, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hsign : (σ₀ * -((-1 : ℝ) ^ p)) * (σ₀ * (-1 : ℝ) ^ p) = -1 := by
        linear_combination -(((-1 : ℝ) ^ p) ^ 2 * hσ + neg_one_pow_sq_even p)
      linear_combination (τ * evalJetPoly L T (2 * p) u τ qp.dt t x) * hsign
  | succ r ih =>
    intro hr1; have hr : r + 1 < p := by omega
    obtain ⟨ih_ord, ih_eq⟩ := ih (by omega)
    let k := r + 1; let prev := evenJetIter p σ₀ r
    let jL : Fin (2 * p) := ⟨p - k, by omega⟩
    let jRprev : Fin (2 * p) := ⟨p + r, by omega⟩
    let qHi : JetPoly := (prev jRprev).dx.add ((prev jL).tauDt.scale (σ₀ * (-1 : ℝ) ^ (p - k)))
    let qLo_arg : JetPoly := (prev jL).add (qHi.tauDt.scale (σ₀ * (-1 : ℝ) ^ (p + k)))
    let qLo : JetPoly := qLo_arg.antiDx
    have hstep : evenJetIter p σ₀ (r + 1) = fun j ↦
        if j.val = p + k then qHi else if j.val = p - k - 1 then qLo else prev j := by
      simp [evenJetIter, evenJetStep, hr, k, prev, jL, jRprev, qHi, qLo, qLo_arg]
    obtain ⟨hL_min, hL_max, hL_z⟩ := ih_ord jL (by dsimp [jL, k]; omega) (by dsimp [jL, k]; omega)
    obtain ⟨hR_min, hR_max, hR_z⟩ := ih_ord jRprev (by dsimp [jRprev]; omega) le_rfl
    have hHi_min : JetPoly.MinXOrder (p - k) qHi :=
      (hR_min.dx.mono (by omega)).add ((hL_min.mono (by omega)).tauDt.scale _)
    have hHi_max : JetPoly.MaxOrder (p + (r + 1)) qHi :=
      (show p + r + 1 = p + (r + 1) by omega) ▸ (hR_max.dx.add (hL_max.tauDt.scale _))
    have hHi_z : qHi.tauZeroPart = JetPoly.single 0 0 (p + k) 1 := by
      dsimp only [qHi]
      rw [tauZeroPart_add_even, tauZeroPart_dx_even, tauZeroPart_scale_even,
        tauZeroPart_tauDt_even, hR_z]
      simp [JetPoly.single_def, JetPoly.add_def, jRprev, k, show p + r + 1 = p + (r + 1) by omega]
    have hLo_arg_min : JetPoly.MinXOrder (p - k) qLo_arg :=
      (hL_min.mono (by omega)).add (hHi_min.tauDt.scale _)
    have hLo_arg_min1 : JetPoly.MinXOrder 1 qLo_arg := hLo_arg_min.mono (by omega)
    have hLo_min : JetPoly.MinXOrder (p - 1 - (r + 1)) qLo :=
      JetPoly.MinXOrder.antiDx ((show p - k = (p - 1 - (r + 1)) + 1 by omega) ▸ hLo_arg_min)
    have hLo_max : JetPoly.MaxOrder (p + (r + 1)) qLo := by
      have harg_max : JetPoly.MaxOrder (p + (r + 1) + 1) qLo_arg :=
        (hL_max.mono (by omega)).add (hHi_max.tauDt.scale _)
      exact (Nat.add_sub_cancel (p + (r + 1)) 1) ▸ harg_max.antiDx_sub_one hLo_arg_min1
    have hLo_z : qLo.tauZeroPart = JetPoly.single 0 0 (p - 1 - (r + 1)) 1 := by
      dsimp only [qLo, qLo_arg]
      rw [tauZeroPart_antiDx_even, tauZeroPart_add_even, tauZeroPart_scale_even,
        tauZeroPart_tauDt_even, hL_z]
      simp [JetPoly.single_def, JetPoly.add_def, jL, k,
        show p - (r + 1) - 1 = p - 1 - (r + 1) by omega]
    refine ⟨fun j hlo hhi ↦ ?_, fun j hj L T _ u τ t x ↦ ?_⟩
    · rw [hstep]; dsimp only
      by_cases h1 : j.val = p + k
      · rw [ite_eq_left_iff.2 fun h ↦ absurd h1 h, h1]
        exact ⟨hHi_min.mono (by omega), hHi_max, hHi_z⟩
      · by_cases h2 : j.val = p - k - 1
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_left_iff.2 fun h ↦ absurd h2 h, h2]
          exact ⟨by simpa [show p - 1 - (r + 1) = p - k - 1 by omega] using hLo_min, hLo_max,
            by simpa [show p - 1 - (r + 1) = p - k - 1 by omega] using hLo_z⟩
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_right_iff.2 fun h ↦ absurd h h2]
          obtain ⟨hm1, hm2, hz⟩ := ih_ord j (by omega) (by omega)
          exact ⟨hm1.mono (by omega), hm2.mono (by omega), hz⟩
    · rw [hstep]
      have hunch (i : Fin (2 * p)) (hi1 : p - 1 - r ≤ i.val) (hi2 : i.val ≤ p + r) :
          (if i.val = p + k then qHi else if i.val = p - k - 1 then qLo else prev i) = prev i := by
        simp [show i.val ≠ p + k by omega, show i.val ≠ p - k - 1 by omega]
      by_cases hj_lo : j.val = p - k
      · have hj_eq : j = jL := Fin.ext hj_lo; subst hj_eq
        rw [show (⟨2 * p - 1 - jL.val, by omega⟩ : Fin (2 * p)) = jRprev by
            ext; dsimp [jL, jRprev, k]; omega,
          show (⟨2 * p - jL.val, by omega⟩ : Fin (2 * p)) = ⟨p + k, by omega⟩ by
            ext; dsimp [jL, k]; omega,
          spatialEvenSign_even heven2p jL]
        simp only [show jL.val < 2 * p / 2 by dsimp [jL, k]; omega, ↓reduceIte]
        rw [hunch jL (by dsimp [jL, k]; omega) (by dsimp [jL, k]; omega),
          hunch jRprev (by dsimp [jRprev]; omega) le_rfl]
        dsimp only [qHi, jL]
        simp only [evalJetPoly_add, evalJetPoly_scale, evalJetPoly_tauDt, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hsign : (σ₀ * (-1 : ℝ) ^ (p - k)) * (σ₀ * (-1 : ℝ) ^ (p - k)) = 1 := by
          linear_combination ((-1 : ℝ) ^ (p - k)) ^ 2 * hσ + neg_one_pow_sq_even (p - k)
        linear_combination -(τ * evalJetPoly L T (2 * p) u τ (prev ⟨p - k, by omega⟩).dt t x) *
          hsign
      · by_cases hj_hi : j.val = p + k
        · have h1_idx : (⟨2 * p - 1 - j.val, by have := j.isLt; omega⟩ : Fin (2 * p)) =
              ⟨p - k - 1, by omega⟩ := by ext; dsimp [k]; omega
          have h2_idx : (⟨2 * p - j.val, by have := j.isLt; omega⟩ : Fin (2 * p)) = jL := by
            ext; dsimp [jL, k]; omega
          rw [h1_idx, h2_idx, spatialEvenSign_even heven2p j]
          simp only [hj_hi, show ¬ (p + k < 2 * p / 2) by omega, ↓reduceIte,
            show p - k - 1 ≠ p + k by omega]
          rw [hunch jL (by dsimp [jL, k]; omega) (by dsimp [jL, k]; omega)]
          dsimp only [qLo]; rw [JetPoly.dx_antiDx_eq hLo_arg_min1]
          dsimp only [qLo_arg]
          simp only [evalJetPoly_add, evalJetPoly_scale, evalJetPoly_tauDt, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          have hsign : (σ₀ * -((-1 : ℝ) ^ (p + k))) * (σ₀ * (-1 : ℝ) ^ (p + k)) = -1 := by
            linear_combination -(((-1 : ℝ) ^ (p + k)) ^ 2 * hσ + neg_one_pow_sq_even (p + k))
          linear_combination (τ * evalJetPoly L T (2 * p) u τ qHi.dt t x) * hsign
        · dsimp only
          rw [hunch j (by omega) (by omega),
            hunch ⟨2 * p - 1 - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega),
            hunch ⟨2 * p - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          exact ih_eq j (by omega) L T u τ t x

/-- Total derivative order of `evenApproxJet p σ₀ j` (`1 ≤ p`) is at most `2p - 1`. -/
theorem maxOrder_evenApproxJet {p : ℕ} (hp : 1 ≤ p) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    (j : Fin (2 * p)) : JetPoly.MaxOrder (2 * p - 1) (evenApproxJet p σ₀ j) := by
  simpa [evenApproxJet, show p + (p - 1) = 2 * p - 1 by omega] using
    ((evenJetIter_spec hp hσ (p - 1) le_rfl).1 j (by omega) (by have := j.isLt; omega)).2.1

/-- Every component of `evenApproxJet p σ₀` has `τ^0` part equal to `∂_x^j u`. -/
theorem tauZeroPart_evenApproxJet {p : ℕ} (hp : 1 ≤ p) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    (j : Fin (2 * p)) : (evenApproxJet p σ₀ j).tauZeroPart = JetPoly.single 0 0 j.val 1 :=
  ((evenJetIter_spec hp hσ (p - 1) le_rfl).1 j (by omega) (by have := j.isLt; omega)).2.2

/-- Every `τ^0` monomial of `evenApproxJet p σ₀ j` is purely spatial (`tOrd = 0`). -/
theorem tauZeroPureSpace_evenApproxJet {p : ℕ} (hp : 1 ≤ p) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    (j : Fin (2 * p)) : JetPoly.TauZeroPureSpace (evenApproxJet p σ₀ j) := by
  rw [JetPoly.tauZeroPureSpace_iff]; intro mon hmon htau
  have hmem : mon ∈ (evenApproxJet p σ₀ j).tauZeroPart := by
    rw [JetPoly.tauZeroPart_def, List.mem_filter, beq_iff_eq]; exact ⟨hmon, htau⟩
  rw [tauZeroPart_evenApproxJet hp hσ j, JetPoly.single_def, List.mem_singleton] at hmem
  subst hmem; rfl

/-- `evenApproxJet p σ₀` satisfies all auxiliary equations `j ∈ {1, ..., 2p - 1}` identically. -/
theorem evalJetPoly_evenApproxJet_aux_eq {p : ℕ} (hp : 1 ≤ p) {σ₀ : ℝ} (hσ : σ₀ ^ 2 = 1)
    {j : Fin (2 * p)} (hj : 1 ≤ j.val)
    (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ t : ℝ) (x : AddCircle L) :
    τ * evalJetPoly L T (2 * p) u τ (evenApproxJet p σ₀ j).dt t x +
      σ₀ * spatialEvenSign (2 * p) j * evalJetPoly L T (2 * p) u τ
        (evenApproxJet p σ₀ ⟨2 * p - 1 - j.val, by have := j.isLt; omega⟩).dx t x =
    σ₀ * spatialEvenSign (2 * p) j * evalJetPoly L T (2 * p) u τ
        (evenApproxJet p σ₀ ⟨2 * p - j.val, by have := j.isLt; omega⟩) t x :=
  (evenJetIter_spec hp hσ (p - 1) le_rfl).2 j (by have := j.isLt; omega) L T u τ t x

/-! ### Section 4: Dafermos relative-energy convergence theorems -/

private theorem integrable_cutoff_mul_slab_even {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {g : ℝ × AddCircle L → ℝ}
    (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ θ z.1 * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    hθ.contDiff.continuous.continuousOn
  exact hg.bdd_mul (hθ.contDiff.continuous.comp continuous_fst).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)).mono
      fun z hz ↦ hM z.1 (Ioo_subset_Icc_self hz))

private theorem integrable_cutoff_top_mul_slab_even {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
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
  exact ((integrable_cutoff_mul_slab_even hθ hg).bdd_mul hv.aestronglyMeasurable hae).congr
    (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)

private theorem spatialEven_flux_diss_le {L T : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm_pos : 0 < m) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {σ₀ τ : ℝ}
    (hσ : σ₀ = (-1 : ℝ) ^ (m / 2)) (hT : 0 < T) (hτ_pos : 0 < τ)
    {u : ℝ → AddCircle L → ℝ}
    {qInit : Fin m → AddCircle L → ℝ} {qτ : Fin m → ℝ → AddCircle L → ℝ}
    (hqτ : IsPeriodicEntropySolution L T (spatialEvenFlux m f σ₀ τ) (spatialEvenSource m σ₀ τ)
      (weightedQuadraticEntropy (spatialWeights m τ)) (spatialEvenEntropyFlux m f σ₀)
      (spatialEvenDissipation m σ₀) qInit qτ)
    {P : Fin m → JetPoly}
    (hP_aux : ∀ (j : Fin m) (hj : 1 ≤ j.val) (t : ℝ) (x : AddCircle L),
      τ * evalJetPoly L T m u τ (P j).dt t x +
        σ₀ * spatialEvenSign m j * evalJetPoly L T m u τ
          (P ⟨m - 1 - j.val, by have := j.isLt; omega⟩).dx t x =
      σ₀ * spatialEvenSign m j * evalJetPoly L T m u τ
          (P ⟨m - j.val, by have := j.isLt; omega⟩) t x)
    {qBarInit : Fin m → AddCircle L → ℝ}
    (hqBar_bst : ∀ j : Fin m, IsBoundedSmoothApproxTestField L T
      (evalJetPoly L T m u τ (P j)) (evalJetPoly L T m u τ (P j).dt)
      (evalJetPoly L T m u τ (P j).dx) (qBarInit j))
    {M_tay B_bx C_R : ℝ} (hM_tay : 0 ≤ M_tay) (hB_bx_nn : 0 ≤ B_bx)
    (hbx_ae : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
      |evalJetPoly L T m u τ (P ⟨0, hm_pos⟩).dx z.1 z.2| ≤ B_bx)
    (htay_ae : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
      |f (qτ ⟨0, hm_pos⟩ z.1 z.2) - f (evalJetPoly L T m u τ (P ⟨0, hm_pos⟩) z.1 z.2) -
        deriv f (evalJetPoly L T m u τ (P ⟨0, hm_pos⟩) z.1 z.2) *
          (qτ ⟨0, hm_pos⟩ z.1 z.2 - evalJetPoly L T m u τ (P ⟨0, hm_pos⟩) z.1 z.2)| ≤
      M_tay * (qτ ⟨0, hm_pos⟩ z.1 z.2 - evalJetPoly L T m u τ (P ⟨0, hm_pos⟩) z.1 z.2) ^ 2)
    (hRes0_ae : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
      |evalJetPoly L T m u τ (P ⟨0, hm_pos⟩).dt z.1 z.2 +
        deriv f (evalJetPoly L T m u τ (P ⟨0, hm_pos⟩) z.1 z.2) *
          evalJetPoly L T m u τ (P ⟨0, hm_pos⟩).dx z.1 z.2 +
        σ₀ * evalJetPoly L T m u τ
          (P ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩).dx z.1 z.2| ≤ C_R * τ)
    (θ : ℝ → ℝ) (hθ : IsNonnegTimeCutoff T θ) :
    (∫ t in Ioo 0 T, θ t * ∫ x, spatialEvenDissipation m σ₀ (fun i ↦ qτ i t x)) -
    (∑ j : Fin m, spatialWeights m τ j * ∫ t in Ioo 0 T, ∫ x,
      ((θ t * evalJetPoly L T m u τ (P j).dt t x) * qτ j t x +
        (θ t * evalJetPoly L T m u τ (P j).dx t x) *
          spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i t x) +
        (θ t * evalJetPoly L T m u τ (P j) t x) *
          spatialEvenSource m σ₀ τ j (fun i ↦ qτ i t x))) +
    (∑ j : Fin m, spatialWeights m τ j * ∫ t in Ioo 0 T, θ t * ∫ x,
      evalJetPoly L T m u τ (P j) t x * evalJetPoly L T m u τ (P j).dt t x) ≤
    ∫ t in Ioo 0 T, θ t * ((2 * M_tay * B_bx + 1) * weightedRelEntropySpatial
      (spatialWeights m τ) qτ (fun j ↦ evalJetPoly L T m u τ (P j)) t +
      (L / 2) * (C_R * τ) ^ 2) := by
  have hL_pos : 0 < L := hL.out
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have := isFiniteMeasure_prod_slab L T
  let w := spatialWeights m τ
  have hw_nn : ∀ j, 0 ≤ w j := spatialWeights_nonneg hτ_pos.le
  let i0 : Fin m := ⟨0, hm_pos⟩; let im : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  let qBar : Fin m → ℝ → AddCircle L → ℝ := fun j ↦ evalJetPoly L T m u τ (P j)
  let qBart : Fin m → ℝ → AddCircle L → ℝ := fun j ↦ evalJetPoly L T m u τ (P j).dt
  let qBarx : Fin m → ℝ → AddCircle L → ℝ := fun j ↦ evalJetPoly L T m u τ (P j).dx
  let Res0 : ℝ → AddCircle L → ℝ := fun t x ↦
    qBart i0 t x + deriv f (qBar i0 t x) * qBarx i0 t x + σ₀ * qBarx im t x
  let K : ℝ := 2 * M_tay * B_bx + 1
  let g_const : ℝ := (L / 2) * (C_R * τ) ^ 2
  have hfq0_int : Integrable (fun z : ℝ × AddCircle L ↦ f (qτ i0 z.1 z.2)) μP := by
    have hi0_z : i0.val = 0 := rfl
    exact ((hqτ.integrable_flux i0).sub ((hqτ.memLinfL2 im).integrable_prod.const_mul σ₀)).congr
      (.of_forall fun z ↦ by
        dsimp only [im, Pi.sub_apply]; rw [spatialEvenFlux_apply]; simp [hi0_z])
  have icut {g : ℝ × AddCircle L → ℝ} (hg : Integrable g μP) :=
    integrable_cutoff_mul_slab_even hθ hg
  have itop {v : ℝ → AddCircle L → ℝ} {g : ℝ × AddCircle L → ℝ}
      (hv : MemLp (Function.uncurry v) ⊤ μP) (hg : Integrable g μP) :=
    integrable_cutoff_top_mul_slab_even hθ hv hg
  have hi_D := icut hqτ.integrable_dissipation
  have hi_mid (j : Fin m) : Integrable (fun z : ℝ × AddCircle L ↦
      (θ z.1 * qBart j z.1 z.2) * qτ j z.1 z.2 +
        (θ z.1 * qBarx j z.1 z.2) * spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i z.1 z.2) +
        (θ z.1 * qBar j z.1 z.2) * spatialEvenSource m σ₀ τ j (fun i ↦ qτ i z.1 z.2)) μP :=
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
      θ z.1 * spatialEvenDissipation m σ₀ (fun i ↦ qτ i z.1 z.2) -
        ∑ j : Fin m, w j * (((θ z.1 * qBart j z.1 z.2) * qτ j z.1 z.2 +
          (θ z.1 * qBarx j z.1 z.2) * spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i z.1 z.2) +
          (θ z.1 * qBar j z.1 z.2) * spatialEvenSource m σ₀ τ j (fun i ↦ qτ i z.1 z.2))))
      μP := hi_D.sub hi_mid_sum
  rw [show (∫ t in Ioo 0 T, θ t * ∫ x, spatialEvenDissipation m σ₀ (fun i ↦ qτ i t x)) =
        ∫ z, θ z.1 * spatialEvenDissipation m σ₀ (fun i ↦ qτ i z.1 z.2) ∂μP by
        simp_rw [← integral_const_mul]; exact (integral_prod _ hi_D).symm,
      show (∑ j : Fin m, w j * ∫ t in Ioo 0 T, ∫ x,
        ((θ t * qBart j t x) * qτ j t x +
          (θ t * qBarx j t x) * spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i t x) +
          (θ t * qBar j t x) * spatialEvenSource m σ₀ τ j (fun i ↦ qτ i t x))) =
        ∫ z, (∑ j : Fin m, w j * (((θ z.1 * qBart j z.1 z.2) * qτ j z.1 z.2 +
          (θ z.1 * qBarx j z.1 z.2) * spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i z.1 z.2) +
          (θ z.1 * qBar j z.1 z.2) * spatialEvenSource m σ₀ τ j (fun i ↦ qτ i z.1 z.2)))) ∂μP by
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
  let mid : Fin m := ⟨m / 2, Nat.div_lt_self hm_pos (by decide)⟩
  let f_s1 := fun z : ℝ × AddCircle L ↦
    ((θ z.1 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2)) * qτ i0 z.1 z.2 -
      (θ z.1 * qBarx i0 z.1 z.2) * f (qτ i0 z.1 z.2)) -
    θ z.1 * (qBar i0 z.1 z.2 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2))
  let f_ibp := fun z : ℝ × AddCircle L ↦ -σ₀ * ∑ j : Fin m, spatialEvenSign m j *
    (θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2))
  let f_rem := fun z : ℝ × AddCircle L ↦ θ z.1 *
    (-Res0 z.1 z.2 * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) -
      σ₀ * (-1 : ℝ) ^ (m / 2) * (qτ mid z.1 z.2 - qBar mid z.1 z.2) ^ 2)
  have hdf_top :
      MemLp (Function.uncurry fun t x ↦ deriv f (qBar i0 t x) * qBarx i0 t x) ⊤ μP := by
    have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩
    let Mv : ℝ := (eLpNormEssSup (Function.uncurry (qBar i0)) μP).toReal
    have hMv : ∀ᵐ z : ℝ × AddCircle L ∂μP, |qBar i0 z.1 z.2| ≤ Mv :=
      (ae_le_eLpNormEssSup (f := Function.uncurry (qBar i0)) (μ := μP)).mono fun z hz ↦ by
        have hne : eLpNormEssSup (Function.uncurry (qBar i0)) μP ≠ ⊤ := by
          have h := (hqBar_bst i0).memLp_top_val.eLpNorm_ne_top
          rwa [eLpNorm_exponent_top (hqBar_bst i0).memLp_top_val.aestronglyMeasurable] at h
        rw [← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
        exact ENNReal.toReal_mono hne hz
    set R_q := max Mv 0
    obtain ⟨M_q, hM_q⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R_q) R_q)
      (hf1.continuous_deriv le_rfl).continuousOn
    exact ((memLp_top_of_bound ((hf1.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (hqBar_bst i0).memLp_top_val.aestronglyMeasurable) M_q
        (hMv.mono fun z hz ↦ hM_q _ (abs_le.1 (hz.trans (le_max_left _ _))))).mul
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
      (hi_ibp_j j).const_mul (spatialEvenSign m j)).const_mul (-σ₀)
  have hpt_decomp : ∀ z : ℝ × AddCircle L,
      (θ z.1 * spatialEvenDissipation m σ₀ (fun i ↦ qτ i z.1 z.2) -
        ∑ j : Fin m, w j * (((θ z.1 * qBart j z.1 z.2) * qτ j z.1 z.2 +
          (θ z.1 * qBarx j z.1 z.2) * spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i z.1 z.2) +
          (θ z.1 * qBar j z.1 z.2) * spatialEvenSource m σ₀ τ j (fun i ↦ qτ i z.1 z.2)))) +
        (∑ j : Fin m, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) =
      f_s1 z + f_ibp z + f_rem z := fun ⟨t, x⟩ ↦ by
    have hs0 : spatialEvenSign m i0 = 1 := by
      rw [spatialEvenSign_even heven i0]
      simp [i0, show 0 < m / 2 by obtain ⟨p, rfl⟩ := heven; omega]
    have hterm (j : Fin m) :
        - (w j * (((θ t * qBart j t x) * qτ j t x +
            (θ t * qBarx j t x) * spatialEvenFlux m f σ₀ τ j (fun i ↦ qτ i t x) +
            (θ t * qBar j t x) * spatialEvenSource m σ₀ τ j (fun i ↦ qτ i t x)))) +
          w j * (θ t * (qBar j t x * qBart j t x)) =
        (if j = i0 then f_s1 (t, x) - θ t * Res0 t x * (qτ i0 t x - qBar i0 t x) else 0) +
        σ₀ * θ t * (spatialEvenSign m j * qBarx ⟨m - 1 - j.val, by omega⟩ t x * qτ j t x -
          spatialEvenSign m j * qBarx j t x * qτ ⟨m - 1 - j.val, by omega⟩ t x) -
        σ₀ * (spatialEvenSign m j * (θ t * (qBar j t x *
          qBarx ⟨m - 1 - j.val, by omega⟩ t x))) -
        σ₀ * θ t * (if h0 : j.val = 0 then (0 : ℝ) else spatialEvenSign m j *
          (qBar j t x * qτ ⟨m - j.val, by omega⟩ t x +
            qτ j t x * qBar ⟨m - j.val, by omega⟩ t x -
            qBar j t x * qBar ⟨m - j.val, by omega⟩ t x)) := by
      have hj0_iff : j.val = 0 ↔ j = i0 := ⟨fun h ↦ by ext; exact h, fun h ↦ by simp [h, i0]⟩
      by_cases hj0 : j.val = 0
      · have hj_eq : j = i0 := hj0_iff.1 hj0; subst hj_eq
        simp only [w, i0, im, hs0, spatialWeights_apply, spatialEvenFlux_apply,
          spatialEvenSource_apply, ↓reduceIte, ↓reduceDIte, Nat.sub_zero, f_s1, Res0]; ring
      · have hj_ne : j ≠ i0 := mt hj0_iff.2 hj0; have hτ_ne : τ ≠ 0 := hτ_pos.ne'
        have haux := hP_aux j (by omega) t x
        simp only [w, spatialWeights_apply, spatialEvenFlux_apply, spatialEvenSource_apply,
          hj0, hj_ne, ↓reduceIte, ↓reduceDIte]
        have hF : τ * (τ⁻¹ * σ₀ * spatialEvenSign m j * qτ ⟨m - 1 - j.val, by omega⟩ t x) =
            σ₀ * spatialEvenSign m j * qτ ⟨m - 1 - j.val, by omega⟩ t x := by field_simp
        have hS : τ * (τ⁻¹ * σ₀ * spatialEvenSign m j * qτ ⟨m - j.val, by omega⟩ t x) =
            σ₀ * spatialEvenSign m j * qτ ⟨m - j.val, by omega⟩ t x := by field_simp
        have hbt : τ * qBart j t x =
            -σ₀ * spatialEvenSign m j * qBarx ⟨m - 1 - j.val, by omega⟩ t x +
            σ₀ * spatialEvenSign m j * qBar ⟨m - j.val, by omega⟩ t x := by
          dsimp [qBart, qBarx, qBar]; linarith
        rw [show ∀ a b c d e : ℝ, -(τ * (θ t * a * b + θ t * c * d + θ t * qBar j t x * e)) +
            τ * (θ t * (qBar j t x * a)) =
            -θ t * ((τ * a) * b + c * (τ * d) + qBar j t x * (τ * e) - qBar j t x * (τ * a))
            by intros; ring, hF, hS, hbt]; ring
    have hcross_dx : ∑ j : Fin m,
        (spatialEvenSign m j * qBarx ⟨m - 1 - j.val, by omega⟩ t x * qτ j t x -
          spatialEvenSign m j * qBarx j t x * qτ ⟨m - 1 - j.val, by omega⟩ t x) = 0 := by
      rw [Finset.sum_sub_distrib, sum_even_rev_symm heven (fun i ↦ qBarx i t x)
        (fun i ↦ qτ i t x), sub_self]
    have hcross_src := sum_even_comp_mid heven
      (fun i k ↦ qBar i t x * qτ k t x + qτ i t x * qBar k t x - qBar i t x * qBar k t x)
      (fun _ _ ↦ by ring)
    simp only [hm_pos, ↓reduceDIte] at hcross_src
    rw [show ∀ a b c : ℝ, a - b + c = a + (-b + c) by intros; ring,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcross_dx, hcross_src,
      mul_zero, spatialEvenDissipation_apply, hm_pos, ↓reduceDIte, mid, f_ibp, f_rem]; ring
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
          dsimp
          rw [show (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j by ext; dsimp; omega]; ring)
      rw [← integral_add (hi_ibp_j j) hi2, show (fun z : ℝ × AddCircle L ↦
          θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) +
          θ z.1 * (qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2)) =
          fun z ↦ θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2 +
            qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2) by ext; ring,
        integral_prod _ ((hi_ibp_j j).add hi2 |>.congr (.of_forall fun _ ↦ by dsimp; ring))]
      simp_rw [integral_const_mul]
      exact (hqBar_bst j).toIsSmoothApproxTestField.time_cutoff_space_ibp hT
        (hqBar_bst ⟨m - 1 - j.val, by omega⟩).toIsSmoothApproxTestField hθ
    let S_ibp := ∑ j : Fin m, spatialEvenSign m j *
      ∫ z, θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP
    have hrev : S_ibp = ∑ j : Fin m, spatialEvenSign m j *
        ∫ z, θ z.1 * (qBarx j z.1 z.2 * qBar ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP := by
      have h := sum_even_rev_symm heven (fun _ ↦ (1 : ℝ))
        (fun j ↦ ∫ z, θ z.1 * (qBar j z.1 z.2 * qBarx ⟨m - 1 - j.val, by omega⟩ z.1 z.2) ∂μP)
      simp only [mul_one] at h; dsimp only [S_ibp]; rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (integral_congr_ae (.of_forall fun _ ↦ ?_))
      dsimp
      rw [show (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j by ext; dsimp; omega]
      ring
    have h2S : S_ibp + S_ibp = 0 := by
      conv_lhs => rhs; rw [hrev]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← mul_add, hpair j, mul_zero]
    have hS0 : S_ibp = 0 := by linarith
    change -σ₀ * S_ibp = 0; rw [hS0, mul_zero]
  have hi_q0_sq : Integrable (fun z : ℝ × AddCircle L ↦
      (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2) μP :=
    ((hqτ.memLinfL2 i0).memLp_two_prod.sub
      (hqBar_bst i0).toIsSmoothApproxTestField.memLp_val).integrable_sq
  have hi_r1 : Integrable (fun z : ℝ × AddCircle L ↦
      θ z.1 * (M_tay * B_bx * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2)) μP :=
    icut (hi_q0_sq.const_mul (M_tay * B_bx))
  have hi_r2 : Integrable (fun z : ℝ × AddCircle L ↦
      θ z.1 * ((1 / 2 : ℝ) * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2 +
        (1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
    icut ((hi_q0_sq.const_mul (1 / 2 : ℝ)).add
      (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2)))
  have hs1_le : ∫ z, f_s1 z ∂μP ≤ ∫ z, θ z.1 *
      (M_tay * B_bx * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2) ∂μP := by
    have h := time_cutoff_relative_scalar_flux_le hT hM_tay hB_bx_nn hf1
      (hqτ.memLinfL2 i0).memLp_two_prod hfq0_int (hqBar_bst i0) hbx_ae htay_ae hθ
    have hi_s1ab : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (deriv f (qBar i0 z.1 z.2) * qBarx i0 z.1 z.2) * qτ i0 z.1 z.2 -
          θ z.1 * qBarx i0 z.1 z.2 * f (qτ i0 z.1 z.2)) μP := hi_s1a.sub hi_s1b
    dsimp only [f_s1]
    rw [integral_sub hi_s1ab hi_s1c, integral_prod _ hi_s1ab, integral_prod _ hi_s1c,
      integral_prod _ hi_r1]
    simp_rw [integral_const_mul] at h ⊢; exact h
  have hrem_le : ∫ z, f_rem z ∂μP ≤ ∫ z, θ z.1 *
      ((1 / 2 : ℝ) * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2 +
        (1 / 2 : ℝ) * (C_R * τ) ^ 2) ∂μP := by
    refine integral_mono_ae hi_rem hi_r2 (hRes0_ae.mono fun ⟨t, x⟩ hR ↦ ?_)
    dsimp only [f_rem]; refine mul_le_mul_of_nonneg_left ?_ (hθ.nonneg t)
    have hdiss_nn : 0 ≤ σ₀ * (-1 : ℝ) ^ (m / 2) * (qτ mid t x - qBar mid t x) ^ 2 := by
      rw [hσ, ← sq, neg_one_pow_sq_even, one_mul]; exact sq_nonneg _
    nlinarith [abs_le.1 hR, sq_nonneg (Res0 t x), sq_nonneg (C_R * τ),
      sq_nonneg (Res0 t x + (qτ i0 t x - qBar i0 t x))]
  rw [hibp_zero, add_zero]
  have hi_rel_part1 : Integrable (fun z : ℝ × AddCircle L ↦
      θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ qτ i z.1 z.2)
        (fun i ↦ qBar i z.1 z.2))) μP :=
    icut (((integrable_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
      (((hqτ.memLinfL2 j).memLp_two_prod.sub
        (hqBar_bst j).toIsSmoothApproxTestField.memLp_val).integrable_sq).const_mul
        (w j / 2)).const_mul K).congr (.of_forall fun _ ↦ by
      simp [weightedRelEntropyDensity_apply, Function.uncurry, qBar]))
  have hi_rel_part2 : Integrable (fun z : ℝ × AddCircle L ↦
      θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
    icut (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2))
  have hmono : (∫ z, θ z.1 * (M_tay * B_bx * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2) ∂μP) +
      (∫ z, θ z.1 * ((1 / 2 : ℝ) * (qτ i0 z.1 z.2 - qBar i0 z.1 z.2) ^ 2 +
        (1 / 2 : ℝ) * (C_R * τ) ^ 2) ∂μP) ≤
      ∫ z, (θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ qτ i z.1 z.2)
        (fun i ↦ qBar i z.1 z.2)) + θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) ∂μP := by
    rw [← integral_add hi_r1 hi_r2]
    refine integral_mono (Integrable.fun_add hi_r1 hi_r2)
      (Integrable.fun_add hi_rel_part1 hi_rel_part2) fun ⟨t, x⟩ ↦ ?_
    have hw0 : (1 / 2 : ℝ) * (qτ i0 t x - qBar i0 t x) ^ 2 ≤
        weightedRelEntropyDensity w (fun i ↦ qτ i t x) (fun i ↦ qBar i t x) := by
      simpa [w, i0, weightedRelEntropyDensity_apply] using Finset.single_le_sum
        (f := fun i : Fin m ↦ (w i / 2) * (qτ i t x - qBar i t x) ^ 2)
        (fun i _ ↦ mul_nonneg (div_nonneg (hw_nn i) zero_le_two) (sq_nonneg _))
        (Finset.mem_univ i0)
    have hinner : M_tay * B_bx * (qτ i0 t x - qBar i0 t x) ^ 2 +
        ((1 / 2 : ℝ) * (qτ i0 t x - qBar i0 t x) ^ 2 + (1 / 2 : ℝ) * (C_R * τ) ^ 2) ≤
        K * weightedRelEntropyDensity w (fun i ↦ qτ i t x) (fun i ↦ qBar i t x) +
          (1 / 2 : ℝ) * (C_R * τ) ^ 2 := by
      dsimp only [K]; nlinarith [mul_nonneg hM_tay hB_bx_nn]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hinner (hθ.nonneg t)
  refine ((add_le_add hs1_le hrem_le).trans hmono).trans_eq ?_
  rw [integral_add hi_rel_part1 hi_rel_part2, integral_prod _ hi_rel_part1,
    integral_prod _ hi_rel_part2, ← integral_add hi_rel_part1.integral_prod_left
      hi_rel_part2.integral_prod_left]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    dsimp only [K, w, qBar]
    simp_rw [integral_const_mul, weightedRelEntropySpatial_def]
    simp [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]; ring

/-- Weighted Dafermos relative-entropy Gronwall bound between an entropy solution `q τ` of the
even-order spatial hyperbolic system and the symbolic jet test field `evenApproxJet`. -/
theorem spatialEven_relEntropy_bound {L T : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {σ₀ : ℝ}
    (hσ : σ₀ = (-1 : ℝ) ^ (m / 2)) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialEvenLimitSolution L T m f σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsSpatialEvenEntropySolution L T m f σ₀ τ
      (fun j : Fin m ↦ spaceWeakDeriv j.val u₀) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ ⟨0, by omega⟩ z.1 z.2) -
          f (evalJetPoly L T m u τ
            (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) -
          deriv f (evalJetPoly L T m u τ
            (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) *
            (q τ ⟨0, by omega⟩ z.1 z.2 - evalJetPoly L T m u τ
              (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2)| ≤
        M_tay * (q τ ⟨0, by omega⟩ z.1 z.2 - evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) -
          deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2 - u z.1 z.2|) :
    ∃ C_res ≥ 0, ∃ K ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial (spatialWeights m τ) (q τ)
        (fun j ↦ evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩)) t ≤
      (weightedRelEntropyInit (spatialWeights m τ) (fun j : Fin m ↦ spaceWeakDeriv j.val u₀)
        (fun j ↦ evalJetInit L T m u u₀ τ
          (evenApproxJet (m / 2) σ₀ ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩)) +
        C_res * τ ^ 2) * Real.exp (K * T) := by
  have hL_pos : 0 < L := hL.out
  have hm_pos : 0 < m := by omega
  have hm1 : 1 ≤ m := hm_pos
  have hp1 : 1 ≤ m / 2 := by omega
  have hm_eq : 2 * (m / 2) = m := by obtain ⟨p, rfl⟩ := heven; omega
  have hσ2 : σ₀ ^ 2 = 1 := by rw [hσ]; exact neg_one_pow_sq_even (m / 2)
  have hσ_abs : |σ₀| = 1 := sq_eq_one_iff.1 (by rw [sq_abs, hσ2]) |>.resolve_right (by
    intro h; linarith [abs_nonneg σ₀])
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  obtain ⟨htr, hpde_ae⟩ := (isSpatialEvenLimitSolution_iff L T m f σ₀ u₀ u).1 hlim
  let P : Fin m → JetPoly := fun j ↦
    evenApproxJet (m / 2) σ₀ ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩
  have hP_max (j : Fin m) : JetPoly.MaxOrder (m - 1) (P j) := by
    simpa [P, show 2 * (m / 2) - 1 = m - 1 by omega] using
      maxOrder_evenApproxJet hp1 hσ2 ⟨j.val, by omega⟩
  have hP_z (j : Fin m) : (P j).tauZeroPart = JetPoly.single 0 0 j.val 1 :=
    tauZeroPart_evenApproxJet hp1 hσ2 ⟨j.val, by omega⟩
  have hP_aux (j : Fin m) (hj : 1 ≤ j.val) (τ t : ℝ) (x : AddCircle L) :
      τ * evalJetPoly L T m u τ (P j).dt t x +
        σ₀ * spatialEvenSign m j * evalJetPoly L T m u τ
          (P ⟨m - 1 - j.val, by omega⟩).dx t x =
      σ₀ * spatialEvenSign m j * evalJetPoly L T m u τ (P ⟨m - j.val, by omega⟩) t x := by
    have hraw := evalJetPoly_evenApproxJet_aux_eq hp1 hσ2 (j := ⟨j.val, by omega⟩) hj L T u τ t x
    have hev (Q : JetPoly) : evalJetPoly L T (2 * (m / 2)) u τ Q = evalJetPoly L T m u τ Q := by
      rw [hm_eq]
    have hsg : spatialEvenSign (2 * (m / 2)) ⟨j.val, by omega⟩ = spatialEvenSign m j := by
      simp only [spatialEvenSign_apply, hm_eq]
    have h1_idx : (⟨2 * (m / 2) - 1 - j.val, by omega⟩ : Fin (2 * (m / 2))) =
        ⟨m - 1 - j.val, by omega⟩ := by ext; dsimp; omega
    have h2_idx : (⟨2 * (m / 2) - j.val, by omega⟩ : Fin (2 * (m / 2))) =
        ⟨m - j.val, by omega⟩ := by ext; dsimp; omega
    simp only [hev, hsg, h1_idx, h2_idx] at hraw
    exact hraw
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
  have hqτ := (isSpatialEvenEntropySolution_iff L T m f σ₀ τ _ (q τ)).1 (hq τ hτ_pos)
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
      rw [hP_z i0] at hd; simp [i0] at hd; linarith
    have hd_q0t : qBart i0 t x = weakPartial L T ⊤ m 1 0 u t x +
        τ * evalJetPoly L T m u τ ((P i0).dt).tauRemPart t x := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P i0).dt) t) x
      rw [tauZeroPart_dt_even, hP_z i0] at hd; simpa [qBart, i0, JetPoly.single_def] using hd
    have hd_q0x : qBarx i0 t x = weakPartial L T ⊤ m 0 1 u t x +
        τ * evalJetPoly L T m u τ ((P i0).dx).tauRemPart t x := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P i0).dx) t) x
      rw [tauZeroPart_dx_even, hP_z i0] at hd; simpa [qBarx, i0, JetPoly.single_def] using hd
    have hd_qmx : σ₀ * qBarx im t x = σ₀ * weakPartial L T ⊤ m 0 m u t x +
        τ * (σ₀ * evalJetPoly L T m u τ ((P im).dx).tauRemPart t x) := by
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ (P im).dx) t) x
      rw [tauZeroPart_dx_even, hP_z im] at hd; dsimp only [qBarx, im] at hd ⊢
      simp [JetPoly.single_def, show m - 1 + 1 = m by omega] at hd
      linear_combination congrArg (σ₀ * ·) hd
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
  have hgron := weightedRelEntropy_gronwall_of_bounded hT (by positivity) w hw_nn hqτ hqBar_bst
    (integrable_const g_const) (fun _ _ ↦ by positivity) fun θ hθ ↦
      spatialEven_flux_diss_le heven hm_pos hf1 hσ hT hτ_pos hqτ
        (fun j hj t x ↦ hP_aux j hj τ t x) hqBar_bst hM_tay hB_bx_nn
        (hB_bx τ hτ).1 (htaylor τ hτ) hRes0_ae θ hθ
  have hg_int : ∫ _ in Ioo 0 T, g_const = C_res * τ ^ 2 := by
    simp [g_const, C_res, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]; ring
  rwa [hg_int] at hgron

end Papers.arxiv_2508_04112
end
