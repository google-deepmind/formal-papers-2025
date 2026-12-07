module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Periodic Solenoidal Function Spaces, Leray Projection, and Vorticity on `[0, 2π]²`

This module constructs the periodic zero-mean solenoidal Hilbert spaces, spectral partial
derivatives, Leray projection, Gelfand embeddings, and 2D scalar vorticity operator on the
2D periodic domain `Ω = [0, 2π]²` (`UnitAddTorus (Fin 2)` with `nsBoxMeasure`) from Section 3.2
and Appendix D of Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of
Implicit Models: Rich Equilibria and Test-Time Scaling"* (`arXiv:2510.03638v4`):

## Main declarations

* `nsPeriod`, `nsBoxMeasure`, `periodicPartialDeriv`: scaled box measure on `[0, 2π]²` and
  continuous linear partial derivative operators `∂_i : H^{m+1}_{per}(Ω) →L[ℝ] H^m_{per}(Ω)`
  satisfying Parseval gradient and Laplacian identities.
* `L2Vec2D`, `IsPeriodicSolenoidalL2`, `nsSpaceH`, `lerayProj`: the closed Hilbert subspace `ℍ`
  of zero-mean divergence-free `L²(Ω)²` vector fields and the orthogonal Leray projection
  `𝒫 : L²(Ω)² →L[ℝ] ℍ`.
* `NsSpaceV`, `nsSpaceVToH`, `nsSpaceHToDualV`: the complete Hilbert space `𝕍` of zero-mean
  divergence-free `H¹_{per}(Ω)²` vector fields equipped with the exact homogeneous Dirichlet inner
  product `⟨u, v⟩_𝕍 = ∑_{i, j} ⟨∂_i u_j, ∂_i v_j⟩_{L²(Ω)}`, together with Poincaré and dual norm
  bounds `‖v‖_ℍ ≤ ‖v‖_𝕍` and `‖f‖_{𝕍'} ≤ ‖f‖_ℍ`.
* `vorticity2D`, `norm_vorticity2D_eq`, `velocity_eq_of_vorticity2D`: 2D scalar curl
  `ω = ∂₀ u₁ - ∂₁ u₀ : 𝕍 →L[ℝ] L²(Ω)`, exact solenoidal isometry `‖∇ × u‖_{L²} = ‖u‖_𝕍`, and
  streamfunction Poisson recovery `u = (∂₁, -∂₀) (-Δ)⁻¹ ω`.
* `nsFreqTrunc` and `tendsto_nsFreqTrunc`: solenoidal finite-frequency trigonometric truncation
  converging in `𝕍`.

## Source correspondence

* Section 3.2 (lines 433–460): `nsBoxMeasure`, `vorticity2D`, `velocity_eq_of_vorticity2D`,
  `lerayProj`.
* Appendix D (lines 1676–1697, 1709, 1725): `nsSpaceH`, `NsSpaceV`, `inner_nsSpaceV_def`,
  `norm_sq_nsSpaceV_eq`, `nsSpaceVToH`, `norm_nsSpaceVToH_le`, `nsSpaceHToDualV`,
  `norm_nsSpaceHToDualV_le`, `norm_lerayProj_le`, `norm_vorticity2D_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2510_03638

/-! ### 1. Periodic Box `[0, 2π]²` and Spectral Partial Derivatives -/

/-- Side length `L = 2π` of the 2D periodic domain `Ω = [0, 2π]²`. -/
abbrev nsPeriod : ℝ := 2 * Real.pi

theorem nsPeriod_def : nsPeriod = 2 * Real.pi := rfl

theorem nsPeriod_pos : 0 < nsPeriod := Real.two_pi_pos

local instance instFactNsPeriodPos : Fact (0 < nsPeriod) := ⟨nsPeriod_pos⟩

/-- Scaled Lebesgue box measure on `UnitAddTorus (Fin 2)` with total mass `(2π)²`. -/
abbrev nsBoxMeasure : Measure (UnitAddTorus (Fin 2)) :=
  periodicBoxMeasure 2 nsPeriod

theorem nsBoxMeasure_def : nsBoxMeasure = periodicBoxMeasure 2 nsPeriod := rfl

theorem nsBoxMeasure_univ : nsBoxMeasure Set.univ = ENNReal.ofReal (nsPeriod ^ 2) :=
  periodicBoxMeasure_univ 2 nsPeriod

@[simp]
theorem nsBoxMeasure_real_univ : nsBoxMeasure.real Set.univ = nsPeriod ^ 2 :=
  periodicBoxMeasure_real_univ 2 nsPeriod_pos.le

/-- On `[0, 2π]²`, the squared periodic wavevector weight `|2π k / (2π)|²` simplifies to
`k₀² + k₁²`. -/
@[simp]
theorem periodicFreqSq_nsPeriod (k : Fin 2 → ℤ) :
    periodicFreqSq nsPeriod k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  rw [periodicFreqSq_def, Fin.sum_univ_two]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have h0 : 2 * Real.pi * (k 0 : ℝ) / (2 * Real.pi) = (k 0 : ℝ) := by field_simp [hpi]
  have h1 : 2 * Real.pi * (k 1 : ℝ) / (2 * Real.pi) = (k 1 : ℝ) := by field_simp [hpi]
  rw [h0, h1]

/-- Pointwise Fourier-mode energy bound for first-order periodic partial derivatives on
`[0, 2π]²`. -/
theorem partialDeriv_term_le (m : ℕ) (i : Fin 2)
    (u : PeriodicSobolev 2 nsPeriod (m + 1)) (k : Fin 2 → ℤ) :
    (1 + periodicFreqSq nsPeriod k) ^ m *
        ((-(k i : ℝ) * torusSinCoeff u.val k) ^ 2 + ((k i : ℝ) * torusCosCoeff u.val k) ^ 2) ≤
      (1 + periodicFreqSq nsPeriod k) ^ (m + 1) *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
  have hki : (k i : ℝ) ^ 2 ≤ 1 + periodicFreqSq nsPeriod k := by
    rw [periodicFreqSq_nsPeriod]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  have hw : 0 ≤ (1 + periodicFreqSq nsPeriod k) ^ m :=
    (one_add_periodicFreqSq_pow_pos nsPeriod m k).le
  have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
  calc
    (1 + periodicFreqSq nsPeriod k) ^ m *
        ((-(k i : ℝ) * torusSinCoeff u.val k) ^ 2 + ((k i : ℝ) * torusCosCoeff u.val k) ^ 2)
        = (1 + periodicFreqSq nsPeriod k) ^ m * (k i : ℝ) ^ 2 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
    _ ≤ (1 + periodicFreqSq nsPeriod k) ^ m * (1 + periodicFreqSq nsPeriod k) *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hki hw) hcs
    _ = (1 + periodicFreqSq nsPeriod k) ^ (m + 1) *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      rw [pow_succ]
      ring

/-- Real periodic partial derivative `∂_i : H^{m+1}_{per}([0, 2π]²) →L[ℝ] H^m_{per}([0, 2π]²)`,
mapping cosine/sine Fourier coefficients `(c_k, s_k)` to `(-k_i s_k, k_i c_k)`. -/
def periodicPartialDeriv (m : ℕ) (i : Fin 2) :
    PeriodicSobolev 2 nsPeriod (m + 1) →L[ℝ] PeriodicSobolev 2 nsPeriod m :=
  have hsum (u : PeriodicSobolev 2 nsPeriod (m + 1)) :
      Summable fun k : Fin 2 → ℤ ↦
        (1 + periodicFreqSq nsPeriod k) ^ m *
          ((-(k i : ℝ) * torusSinCoeff u.val k) ^ 2 +
            ((k i : ℝ) * torusCosCoeff u.val k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos nsPeriod m k).le (by positivity))
      (partialDeriv_term_le m i u) ((memPeriodicSobolev_iff nsPeriod (m + 1) u.val).1 u.mem)
  let f : PeriodicSobolev 2 nsPeriod (m + 1) → PeriodicSobolev 2 nsPeriod m := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ -(k i : ℝ) * torusSinCoeff u.val k)
      (fun k ↦ (k i : ℝ) * torusCosCoeff u.val k)
      (fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg, torusSinCoeff_neg]; ring)
      (fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg, torusCosCoeff_neg]; ring)
      (hsum u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic nsPeriod_pos, torusSinCoeff_add_periodic nsPeriod_pos]
          ring
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_add_periodic nsPeriod_pos, torusCosCoeff_add_periodic nsPeriod_pos]
          ring
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_smul_periodic nsPeriod_pos, torusSinCoeff_smul_periodic nsPeriod_pos]
          ring
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_smul_periodic nsPeriod_pos, torusCosCoeff_smul_periodic nsPeriod_pos]
          ring }
    1 fun u ↦ by
      rw [one_mul]
      change ‖f u‖ ≤ ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (f u))
          (PeriodicSobolev.hasSum_norm_sq u)
        simp only [f, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        have hLd : 0 ≤ nsPeriod ^ 2 := sq_nonneg nsPeriod
        have hle := mul_le_mul_of_nonneg_left (partialDeriv_term_le m i u k) hLd
        linarith
      nlinarith [norm_nonneg (f u), norm_nonneg u]

@[simp]
theorem torusCosCoeff_periodicPartialDeriv (m : ℕ) (i : Fin 2)
    (u : PeriodicSobolev 2 nsPeriod (m + 1)) (k : Fin 2 → ℤ) :
    torusCosCoeff (periodicPartialDeriv m i u).val k = -(k i : ℝ) * torusSinCoeff u.val k := by
  unfold periodicPartialDeriv
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

@[simp]
theorem torusSinCoeff_periodicPartialDeriv (m : ℕ) (i : Fin 2)
    (u : PeriodicSobolev 2 nsPeriod (m + 1)) (k : Fin 2 → ℤ) :
    torusSinCoeff (periodicPartialDeriv m i u).val k = (k i : ℝ) * torusCosCoeff u.val k := by
  unfold periodicPartialDeriv
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Every periodic partial derivative has zero spatial mean on `[0, 2π]²`. -/
theorem isPeriodicZeroMean_periodicPartialDeriv (m : ℕ) (i : Fin 2)
    (u : PeriodicSobolev 2 nsPeriod (m + 1)) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (periodicPartialDeriv m i u)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicPartialDeriv]
  simp

/-- Parseval identity connecting `periodicPartialDeriv` to `periodicGradInner` on `[0, 2π]²`. -/
theorem sum_inner_toL2_periodicPartialDeriv (u v : PeriodicSobolev 2 nsPeriod 1) :
    ∑ i : Fin 2, ⟪PeriodicSobolev.toL2 (periodicPartialDeriv 0 i u),
        PeriodicSobolev.toL2 (periodicPartialDeriv 0 i v)⟫_ℝ =
      periodicGradInner 2 nsPeriod u v := by
  rw [Fin.sum_univ_two]
  simp only [PeriodicSobolev.toL2_apply]
  have h0 := hasSum_inner_periodicBoxMeasure nsPeriod_pos
    (periodicPartialDeriv 0 0 u).val (periodicPartialDeriv 0 0 v).val
  have h1 := hasSum_inner_periodicBoxMeasure nsPeriod_pos
    (periodicPartialDeriv 0 1 u).val (periodicPartialDeriv 0 1 v).val
  have hg := hasSum_periodicGradInner (d := 2) (L := nsPeriod) u v
  refine (h0.add h1 |>.congr_fun fun k ↦ ?_).unique hg
  simp only [torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
    periodicFreqSq_nsPeriod]
  ring

/-- Squared-norm identity `∑ i, ‖∂_i u‖²_{L²} = periodicGradEnergy 2 nsPeriod u`. -/
theorem sum_norm_sq_toL2_periodicPartialDeriv (u : PeriodicSobolev 2 nsPeriod 1) :
    ∑ i : Fin 2, ‖PeriodicSobolev.toL2 (periodicPartialDeriv 0 i u)‖ ^ 2 =
      periodicGradEnergy 2 nsPeriod u := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner_toL2_periodicPartialDeriv]
  exact ((hasSum_periodicGradInner u u).congr_fun fun _ ↦ by ring).unique
    (hasSum_periodicGradEnergy u)

/-- Sum of second partial derivatives recovers `periodicLaplacianL`: `∂₀² u + ∂₁² u = Δ u`. -/
theorem sum_periodicPartialDeriv_comp_eq_periodicLaplacianL (m : ℕ)
    (u : PeriodicSobolev 2 nsPeriod (m + 2)) :
    ∑ i : Fin 2, periodicPartialDeriv m i (periodicPartialDeriv (m + 1) i u) =
      periodicLaplacianL 2 nsPeriod m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [Fin.sum_univ_two, PeriodicSobolev.val_add, torusCosCoeff_add_periodic nsPeriod_pos,
      torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
      torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
      torusCosCoeff_periodicLaplacianL, periodicFreqSq_nsPeriod]
    ring
  · rw [Fin.sum_univ_two, PeriodicSobolev.val_add, torusSinCoeff_add_periodic nsPeriod_pos,
      torusSinCoeff_periodicPartialDeriv, torusCosCoeff_periodicPartialDeriv,
      torusSinCoeff_periodicPartialDeriv, torusCosCoeff_periodicPartialDeriv,
      torusSinCoeff_periodicLaplacianL, periodicFreqSq_nsPeriod]
    ring

/-! ### 2. Vector `L²` Space, Solenoidal Subspace `ℍ`, and Orthogonal Leray Projection -/

/-- Two-component `L²([0, 2π]²; ℝ²)` Hilbert space equipped with `⟪u, v⟫ = ∑_j ⟪u_j, v_j⟫_{L²}`. -/
abbrev L2Vec2D : Type := WithLp 2 (Fin 2 → Lp ℝ 2 nsBoxMeasure)

/-- Spectral zero-mean and distributional divergence-free predicate characterizing `ℍ ⊆ L²(Ω)²`. -/
def IsPeriodicSolenoidalL2 (u : L2Vec2D) : Prop :=
  (∀ j : Fin 2, IsPeriodicZeroMean (u.ofLp j)) ∧
  ∀ k : Fin 2 → ℤ,
    (k 0 : ℝ) * torusCosCoeff (u.ofLp 0) k + (k 1 : ℝ) * torusCosCoeff (u.ofLp 1) k = 0 ∧
    (k 0 : ℝ) * torusSinCoeff (u.ofLp 0) k + (k 1 : ℝ) * torusSinCoeff (u.ofLp 1) k = 0

@[simp]
theorem isPeriodicSolenoidalL2_iff (u : L2Vec2D) :
    IsPeriodicSolenoidalL2 u ↔
      (∀ j : Fin 2, IsPeriodicZeroMean (u.ofLp j)) ∧
      ∀ k : Fin 2 → ℤ,
        (k 0 : ℝ) * torusCosCoeff (u.ofLp 0) k + (k 1 : ℝ) * torusCosCoeff (u.ofLp 1) k = 0 ∧
        (k 0 : ℝ) * torusSinCoeff (u.ofLp 0) k + (k 1 : ℝ) * torusSinCoeff (u.ofLp 1) k = 0 :=
  Iff.rfl

/-- Space `ℍ` of admissible zero-mean divergence-free `L²([0, 2π]²)` vector fields. -/
def nsSpaceH : Submodule ℝ L2Vec2D where
  carrier := {u | IsPeriodicSolenoidalL2 u}
  zero_mem' := by
    refine ⟨fun _ ↦ isPeriodicZeroMean_zero nsPeriod_pos, fun k ↦ ?_⟩
    simp only [PiLp.zero_apply, torusCosCoeff_zero_periodic nsPeriod_pos,
      torusSinCoeff_zero_periodic nsPeriod_pos, mul_zero, add_zero, and_self]
  add_mem' {u v} hu hv := by
    refine ⟨fun j ↦ (hu.1 j).add nsPeriod_pos (hv.1 j), fun k ↦ ⟨?_, ?_⟩⟩
    · simp only [PiLp.add_apply, torusCosCoeff_add_periodic nsPeriod_pos]
      linarith [(hu.2 k).1, (hv.2 k).1]
    · simp only [PiLp.add_apply, torusSinCoeff_add_periodic nsPeriod_pos]
      linarith [(hu.2 k).2, (hv.2 k).2]
  smul_mem' c {u} hu := by
    refine ⟨fun j ↦ (hu.1 j).smul nsPeriod_pos c, fun k ↦ ⟨?_, ?_⟩⟩
    · simp only [PiLp.smul_apply, torusCosCoeff_smul_periodic nsPeriod_pos]
      have h := congrArg (c * ·) (hu.2 k).1
      linarith
    · simp only [PiLp.smul_apply, torusSinCoeff_smul_periodic nsPeriod_pos]
      have h := congrArg (c * ·) (hu.2 k).2
      linarith

@[simp]
theorem mem_nsSpaceH_iff (u : L2Vec2D) : u ∈ nsSpaceH ↔ IsPeriodicSolenoidalL2 u := Iff.rfl

private def l2CosFunctional (j : Fin 2) (k : Fin 2 → ℤ) : L2Vec2D →L[ℝ] ℝ :=
  (PeriodicSobolev.cosCoeffCLM (d := 2) (L := nsPeriod) (m := 0) k).comp
    (LinearMap.mkContinuous
      ({ toFun := fun u : L2Vec2D ↦ ⟨u.ofLp j, memPeriodicSobolev_zero_order nsPeriod_pos _⟩
         map_add' := fun _ _ ↦ PeriodicSobolev.ext (by simp)
         map_smul' := fun _ _ ↦ PeriodicSobolev.ext (by simp) } :
        L2Vec2D →ₗ[ℝ] PeriodicSobolev 2 nsPeriod 0)
      1 fun u ↦ by
        rw [one_mul, PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply]
        exact PiLp.norm_apply_le u j)

private def l2SinFunctional (j : Fin 2) (k : Fin 2 → ℤ) : L2Vec2D →L[ℝ] ℝ :=
  (PeriodicSobolev.sinCoeffCLM (d := 2) (L := nsPeriod) (m := 0) k).comp
    (LinearMap.mkContinuous
      ({ toFun := fun u : L2Vec2D ↦ ⟨u.ofLp j, memPeriodicSobolev_zero_order nsPeriod_pos _⟩
         map_add' := fun _ _ ↦ PeriodicSobolev.ext (by simp)
         map_smul' := fun _ _ ↦ PeriodicSobolev.ext (by simp) } :
        L2Vec2D →ₗ[ℝ] PeriodicSobolev 2 nsPeriod 0)
      1 fun u ↦ by
        rw [one_mul, PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply]
        exact PiLp.norm_apply_le u j)

/-- `nsSpaceH` is a closed linear subspace of `L2Vec2D`. -/
theorem isClosed_nsSpaceH : IsClosed (nsSpaceH : Set L2Vec2D) := by
  have heq : (nsSpaceH : Set L2Vec2D) =
      (⋂ j : Fin 2, l2CosFunctional j 0 ⁻¹' {0}) ∩
      (⋂ k : Fin 2 → ℤ,
        ((k 0 : ℝ) • l2CosFunctional 0 k + (k 1 : ℝ) • l2CosFunctional 1 k) ⁻¹' {0} ∩
        ((k 0 : ℝ) • l2SinFunctional 0 k + (k 1 : ℝ) • l2SinFunctional 1 k) ⁻¹' {0}) := by
    ext u
    simp only [SetLike.mem_coe, mem_nsSpaceH_iff, isPeriodicSolenoidalL2_iff,
      isPeriodicZeroMean_iff]
    simp [l2CosFunctional, l2SinFunctional, Set.mem_iInter]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_singleton.preimage
      (l2CosFunctional j 0).continuous)
    (isClosed_iInter fun k ↦ IsClosed.inter
      (isClosed_singleton.preimage ((k 0 : ℝ) • l2CosFunctional 0 k +
        (k 1 : ℝ) • l2CosFunctional 1 k).continuous)
      (isClosed_singleton.preimage ((k 0 : ℝ) • l2SinFunctional 0 k +
        (k 1 : ℝ) • l2SinFunctional 1 k).continuous))

instance instCompleteSpaceNsSpaceH : CompleteSpace nsSpaceH :=
  isClosed_nsSpaceH.completeSpace_coe

/-- Orthogonal Leray projection `𝒫 : L²([0, 2π]²)² →L[ℝ] ℍ` onto zero-mean divergence-free
vector fields. -/
def lerayProj : L2Vec2D →L[ℝ] nsSpaceH :=
  nsSpaceH.orthogonalProjectionOnto

theorem lerayProj_def : lerayProj = nsSpaceH.orthogonalProjectionOnto := rfl

@[simp]
theorem coe_lerayProj_apply (w : L2Vec2D) :
    (lerayProj w : L2Vec2D) = nsSpaceH.starProjection w := rfl

/-- `lerayProj` fixes elements of `nsSpaceH`. -/
@[simp]
theorem lerayProj_coe_eq_self (v : nsSpaceH) : lerayProj (v : L2Vec2D) = v :=
  nsSpaceH.orthogonalProjectionOnto_mem_subspace_eq_self v

/-- Orthogonality identity `⟪𝒫 w, v⟫_ℍ = ⟪w, v⟫_{L²}` for every `v ∈ ℍ`. -/
theorem inner_lerayProj_eq (w : L2Vec2D) (v : nsSpaceH) :
    ⟪lerayProj w, v⟫_ℝ = ⟪w, (v : L2Vec2D)⟫_ℝ := by
  change ⟪(lerayProj w : L2Vec2D), (v : L2Vec2D)⟫_ℝ = ⟪w, (v : L2Vec2D)⟫_ℝ
  have horth : ⟪w - nsSpaceH.starProjection w, (v : L2Vec2D)⟫_ℝ = 0 :=
    nsSpaceH.starProjection_inner_eq_zero w v.1 v.2
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- Contractivity `‖𝒫 w‖_ℍ ≤ ‖w‖_{L²}` of the orthogonal Leray projection. -/
theorem norm_lerayProj_le (w : L2Vec2D) : ‖lerayProj w‖ ≤ ‖w‖ := by
  have hpyth : ‖lerayProj w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have horth : ⟪nsSpaceH.starProjection w, w - nsSpaceH.starProjection w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact nsSpaceH.starProjection_inner_eq_zero w _ (nsSpaceH.starProjection_apply_mem w)
    have hsplit : w = nsSpaceH.starProjection w + (w - nsSpaceH.starProjection w) :=
      (add_sub_cancel _ _).symm
    have hsq : ‖w‖ ^ 2 =
        ‖nsSpaceH.starProjection w‖ ^ 2 + ‖w - nsSpaceH.starProjection w‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    change ‖nsSpaceH.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2
    nlinarith [sq_nonneg ‖w - nsSpaceH.starProjection w‖]
  nlinarith [norm_nonneg (lerayProj w), norm_nonneg w]

/-! ### 3. Solenoidal `H¹` Hilbert Space `𝕍` and Gelfand Embeddings -/

/-- Spectral characterization of `∂₀ u₀ + ∂₁ u₁ = 0` for `u₀, u₁ ∈ H¹_{per}([0, 2π]²)`. -/
theorem periodicPartialDeriv_div_eq_zero_iff
    (u₀ u₁ : PeriodicSobolev 2 nsPeriod 1) :
    periodicPartialDeriv 0 0 u₀ + periodicPartialDeriv 0 1 u₁ = 0 ↔
      ∀ k : Fin 2 → ℤ,
        (k 0 : ℝ) * torusCosCoeff u₀.val k + (k 1 : ℝ) * torusCosCoeff u₁.val k = 0 ∧
        (k 0 : ℝ) * torusSinCoeff u₀.val k + (k 1 : ℝ) * torusSinCoeff u₁.val k = 0 := by
  constructor
  · intro hdiv k
    have hcos := congrArg (fun w : PeriodicSobolev 2 nsPeriod 0 ↦ torusCosCoeff w.val k) hdiv
    have hsin := congrArg (fun w : PeriodicSobolev 2 nsPeriod 0 ↦ torusSinCoeff w.val k) hdiv
    simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_zero,
      torusCosCoeff_add_periodic nsPeriod_pos, torusSinCoeff_add_periodic nsPeriod_pos,
      torusCosCoeff_zero_periodic nsPeriod_pos, torusSinCoeff_zero_periodic nsPeriod_pos,
      torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv] at hcos hsin
    exact ⟨by linarith, by linarith⟩
  · intro hspec
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_zero,
        torusCosCoeff_add_periodic nsPeriod_pos, torusCosCoeff_zero_periodic nsPeriod_pos,
        torusCosCoeff_periodicPartialDeriv]
      linarith [(hspec k).2]
    · simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_zero,
        torusSinCoeff_add_periodic nsPeriod_pos, torusSinCoeff_zero_periodic nsPeriod_pos,
        torusSinCoeff_periodicPartialDeriv]
      linarith [(hspec k).1]

/-- Space `𝕍` of zero-mean divergence-free `H¹_{per}([0, 2π]²; ℝ²)` velocity fields, equipped
with the homogeneous Dirichlet inner product `⟨u, v⟩_𝕍 = ∑_{i, j} ⟨∂_i u_j, ∂_i v_j⟩_{L²}`. -/
@[ext]
structure NsSpaceV where
  /-- Scalar velocity components `(u₀, u₁)` in `H¹_{per}([0, 2π]²)`. -/
  comp : Fin 2 → PeriodicSobolev 2 nsPeriod 1
  /-- Zero spatial mean of each velocity component. -/
  zeroMean : ∀ j : Fin 2, IsPeriodicZeroMean (PeriodicSobolev.toL2 (comp j))
  /-- Incompressibility `∂₀ u₀ + ∂₁ u₁ = 0` in `L²([0, 2π]²)`. -/
  divFree : periodicPartialDeriv 0 0 (comp 0) + periodicPartialDeriv 0 1 (comp 1) = 0

theorem NsSpaceV.comp_injective :
    Function.Injective (NsSpaceV.comp : NsSpaceV → Fin 2 → PeriodicSobolev 2 nsPeriod 1) :=
  fun _ _ h ↦ NsSpaceV.ext h

instance instZeroNsSpaceV : Zero NsSpaceV :=
  ⟨⟨0, fun _ ↦ by simpa using isPeriodicZeroMean_zero nsPeriod_pos, by simp⟩⟩

instance instAddNsSpaceV : Add NsSpaceV :=
  ⟨fun u v ↦ ⟨u.comp + v.comp,
    fun j ↦ by
      simp only [Pi.add_apply, map_add]
      exact (u.zeroMean j).add nsPeriod_pos (v.zeroMean j),
    by
      simp only [Pi.add_apply, map_add]
      rw [add_add_add_comm, u.divFree, v.divFree, add_zero]⟩⟩

instance instNegNsSpaceV : Neg NsSpaceV :=
  ⟨fun u ↦ ⟨-u.comp,
    fun j ↦ by
      simp only [Pi.neg_apply, map_neg]
      exact (u.zeroMean j).neg nsPeriod_pos,
    by simp only [Pi.neg_apply, map_neg, ← neg_add, u.divFree, neg_zero]⟩⟩

instance instSubNsSpaceV : Sub NsSpaceV :=
  ⟨fun u v ↦ ⟨u.comp - v.comp,
    fun j ↦ by
      simp only [Pi.sub_apply, map_sub]
      exact (u.zeroMean j).sub nsPeriod_pos (v.zeroMean j),
    by
      simp only [Pi.sub_apply, map_sub]
      rw [sub_add_sub_comm, u.divFree, v.divFree, sub_zero]⟩⟩

instance instSMulRealNsSpaceV : SMul ℝ NsSpaceV :=
  ⟨fun c u ↦ ⟨c • u.comp,
    fun j ↦ by
      simp only [Pi.smul_apply, map_smul]
      exact (u.zeroMean j).smul nsPeriod_pos c,
    by simp only [Pi.smul_apply, map_smul, ← smul_add, u.divFree, smul_zero]⟩⟩

instance instSMulNatNsSpaceV : SMul ℕ NsSpaceV := ⟨fun n u ↦ (n : ℝ) • u⟩
instance instSMulIntNsSpaceV : SMul ℤ NsSpaceV := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem NsSpaceV.comp_zero : (0 : NsSpaceV).comp = 0 := rfl
@[simp] theorem NsSpaceV.comp_add (u v : NsSpaceV) : (u + v).comp = u.comp + v.comp := rfl
@[simp] theorem NsSpaceV.comp_neg (u : NsSpaceV) : (-u).comp = -u.comp := rfl
@[simp] theorem NsSpaceV.comp_sub (u v : NsSpaceV) : (u - v).comp = u.comp - v.comp := rfl
@[simp] theorem NsSpaceV.comp_smul (c : ℝ) (u : NsSpaceV) : (c • u).comp = c • u.comp := rfl

instance instAddCommGroupNsSpaceV : AddCommGroup NsSpaceV :=
  NsSpaceV.comp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ funext fun j ↦ Nat.cast_smul_eq_nsmul ℝ n (u.comp j))
    (fun u n ↦ funext fun j ↦ Int.cast_smul_eq_zsmul ℝ n (u.comp j))

instance instModuleRealNsSpaceV : Module ℝ NsSpaceV :=
  NsSpaceV.comp_injective.module ℝ ⟨⟨NsSpaceV.comp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Two-by-two `L²([0, 2π]²)` tensor space receiving the full velocity gradient `∇ u`. -/
abbrev GradTensor2D : Type := WithLp 2 (Fin 2 → L2Vec2D)

/-- Linear gradient embedding `u ↦ (∂_i u_j)_{i, j}` from `𝕍` into `L²([0, 2π]²; ℝ^{2×2})`. -/
def nsGradLinearMap : NsSpaceV →ₗ[ℝ] GradTensor2D where
  toFun u := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
    PeriodicSobolev.toL2 (periodicPartialDeriv 0 i (u.comp j))
  map_add' u v := by
    ext i j
    simp
  map_smul' c u := by
    ext i j
    simp

/-- `nsGradLinearMap` is injective on zero-mean fields by the periodic Poincaré inequality. -/
theorem nsGradLinearMap_injective : Function.Injective nsGradLinearMap := by
  intro u v huv
  rw [← sub_eq_zero]
  have hdiff : nsGradLinearMap (u - v) = 0 := by rw [map_sub, huv, sub_self]
  ext j : 2
  change (u - v).comp j = 0
  have hgrad0 : periodicGradEnergy 2 nsPeriod ((u - v).comp j) = 0 := by
    rw [← sum_norm_sq_toL2_periodicPartialDeriv]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij : PeriodicSobolev.toL2 (periodicPartialDeriv 0 i ((u - v).comp j)) = 0 := by
      have := congrArg (fun T : GradTensor2D ↦ (T.ofLp i).ofLp j) hdiff
      simpa [nsGradLinearMap] using this
    rw [hij, norm_zero, zero_pow two_ne_zero]
  have hpoinc := periodicPoincare_le ((u - v).zeroMean j)
  rw [div_self Real.two_pi_pos.ne', one_pow, one_mul, hgrad0] at hpoinc
  have hL2_zero : PeriodicSobolev.toL2 ((u - v).comp j) = 0 := by
    have hnorm0 : ‖PeriodicSobolev.toL2 ((u - v).comp j)‖ = 0 := by
      nlinarith [norm_nonneg (PeriodicSobolev.toL2 ((u - v).comp j))]
    exact norm_eq_zero.mp hnorm0
  exact PeriodicSobolev.toL2_injective (by simpa using hL2_zero)

instance instNormedAddCommGroupNsSpaceV : NormedAddCommGroup NsSpaceV :=
  fast_instance% NormedAddCommGroup.induced _ _ nsGradLinearMap nsGradLinearMap_injective

instance instNormedSpaceNsSpaceV : NormedSpace ℝ NsSpaceV :=
  fast_instance% NormedSpace.induced ℝ _ _ nsGradLinearMap

instance instInnerProductSpaceNsSpaceV : InnerProductSpace ℝ NsSpaceV :=
  fast_instance% InnerProductSpace.induced nsGradLinearMap

/-- Exact Dirichlet inner product formula on `𝕍`:
`⟪u, v⟫_𝕍 = ∑_{i=1}^2 ∑_{j=1}^2 ⟪∂_i u_j, ∂_i v_j⟫_{L²([0, 2π]²)}`. -/
theorem inner_nsSpaceV_def (u v : NsSpaceV) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 2, ∑ j : Fin 2,
      ⟪PeriodicSobolev.toL2 (periodicPartialDeriv 0 i (u.comp j)),
        PeriodicSobolev.toL2 (periodicPartialDeriv 0 i (v.comp j))⟫_ℝ := by
  change ⟪nsGradLinearMap u, nsGradLinearMap v⟫_ℝ = _
  simp [nsGradLinearMap, PiLp.inner_apply]

/-- Squared Dirichlet norm formula on `𝕍`:
`‖u‖²_𝕍 = ∑_j periodicGradEnergy 2 nsPeriod (u.comp j)`. -/
theorem norm_sq_nsSpaceV_eq (u : NsSpaceV) :
    ‖u‖ ^ 2 = ∑ j : Fin 2, periodicGradEnergy 2 nsPeriod (u.comp j) := by
  rw [← real_inner_self_eq_norm_sq, inner_nsSpaceV_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [real_inner_self_eq_norm_sq] using sum_norm_sq_toL2_periodicPartialDeriv (u.comp j)

/-- Each partial derivative `∂_i u_j` has `L²` norm bounded by `‖u‖_𝕍`. -/
theorem norm_toL2_periodicPartialDeriv_le (u : NsSpaceV) (i j : Fin 2) :
    ‖PeriodicSobolev.toL2 (periodicPartialDeriv 0 i (u.comp j))‖ ≤ ‖u‖ := by
  have h1 : ‖(nsGradLinearMap u).ofLp i‖ ≤ ‖nsGradLinearMap u‖ :=
    PiLp.norm_apply_le (nsGradLinearMap u) i
  have h2 : ‖((nsGradLinearMap u).ofLp i).ofLp j‖ ≤ ‖(nsGradLinearMap u).ofLp i‖ :=
    PiLp.norm_apply_le ((nsGradLinearMap u).ofLp i) j
  exact h2.trans h1

/-- Poincaré-Sobolev norm equivalence on `𝕍`: `‖u.comp j‖_{H¹} ≤ √2 * ‖u‖_𝕍`. -/
theorem norm_comp_le_sqrt_two_mul_norm (u : NsSpaceV) (j : Fin 2) :
    ‖u.comp j‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hpoinc := periodicPoincare_le (u.zeroMean j)
  rw [div_self Real.two_pi_pos.ne', one_pow, one_mul] at hpoinc
  have hge : periodicGradEnergy 2 nsPeriod (u.comp j) ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_nsSpaceV_eq]
    exact Finset.single_le_sum (fun r _ ↦ periodicGradEnergy_nonneg (u.comp r)) (Finset.mem_univ j)
  have hsq : ‖u.comp j‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [norm_sq_one_eq_L2_add_periodicGradEnergy, mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  have hrhs : 0 ≤ Real.sqrt 2 * ‖u‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)
  nlinarith [norm_nonneg (u.comp j)]

private abbrev H1Vec2D : Type := WithLp 2 (Fin 2 → PeriodicSobolev 2 nsPeriod 1)

private def nsH1Submodule : Submodule ℝ H1Vec2D where
  carrier := {w | (∀ j : Fin 2, IsPeriodicZeroMean (PeriodicSobolev.toL2 (w.ofLp j))) ∧
    periodicPartialDeriv 0 0 (w.ofLp 0) + periodicPartialDeriv 0 1 (w.ofLp 1) = 0}
  zero_mem' := ⟨fun _ ↦ by simpa using isPeriodicZeroMean_zero nsPeriod_pos, by simp⟩
  add_mem' {u v} hu hv :=
    ⟨fun j ↦ by
      simp only [PiLp.add_apply, map_add]
      exact (hu.1 j).add nsPeriod_pos (hv.1 j),
    by
      simp only [PiLp.add_apply, map_add]
      rw [add_add_add_comm, hu.2, hv.2, add_zero]⟩
  smul_mem' c {u} hu :=
    ⟨fun j ↦ by
      simp only [PiLp.smul_apply, map_smul]
      exact (hu.1 j).smul nsPeriod_pos c,
    by simp only [PiLp.smul_apply, map_smul, ← smul_add, hu.2, smul_zero]⟩

private theorem isClosed_nsH1Submodule : IsClosed (nsH1Submodule : Set H1Vec2D) := by
  let proj (j : Fin 2) : H1Vec2D →L[ℝ] PeriodicSobolev 2 nsPeriod 1 :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ w.ofLp j
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      1 fun w ↦ by rw [one_mul]; exact PiLp.norm_apply_le w j
  let divCLM : H1Vec2D →L[ℝ] PeriodicSobolev 2 nsPeriod 0 :=
    (periodicPartialDeriv 0 0).comp (proj 0) + (periodicPartialDeriv 0 1).comp (proj 1)
  have heq : (nsH1Submodule : Set H1Vec2D) =
      (⋂ j : Fin 2, ((PeriodicSobolev.cosCoeffCLM 0).comp (proj j)) ⁻¹' {0}) ∩
      (divCLM ⁻¹' {0}) := by
    ext w
    have hproj (j : Fin 2) : proj j w = w.ofLp j := rfl
    simp only [SetLike.mem_coe, nsH1Submodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    simp [divCLM, hproj, Set.mem_iInter]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun j ↦ isClosed_singleton.preimage
      ((PeriodicSobolev.cosCoeffCLM 0).comp (proj j)).continuous)
    (isClosed_singleton.preimage divCLM.continuous)

/-- `NsSpaceV` is a complete real Hilbert space under the homogeneous Dirichlet inner product. -/
instance instCompleteSpaceNsSpaceV : CompleteSpace NsSpaceV := by
  have : CompleteSpace nsH1Submodule := isClosed_nsH1Submodule.completeSpace_coe
  let fwd : NsSpaceV →L[ℝ] nsH1Submodule :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨WithLp.toLp 2 u.comp,
          fun j ↦ by simpa only [WithLp.ofLp_toLp] using u.zeroMean j,
          by simpa only [WithLp.ofLp_toLp] using u.divFree⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext j; simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by ext j; simp) }
      2 fun u ↦ by
        let w : nsH1Submodule := ⟨WithLp.toLp 2 u.comp,
          fun j ↦ by simpa only [WithLp.ofLp_toLp] using u.zeroMean j,
          by simpa only [WithLp.ofLp_toLp] using u.divFree⟩
        change ‖w‖ ≤ 2 * ‖u‖
        have hsq : ‖w‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
          change ‖(WithLp.toLp 2 u.comp : H1Vec2D)‖ ^ 2 ≤ (2 * ‖u‖) ^ 2
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          have h0 := norm_comp_le_sqrt_two_mul_norm u 0
          have h1 := norm_comp_le_sqrt_two_mul_norm u 1
          have h0_sq : ‖u.comp 0‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) h0 2
            rwa [mul_pow, Real.sq_sqrt zero_le_two] at this
          have h1_sq : ‖u.comp 1‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) h1 2
            rwa [mul_pow, Real.sq_sqrt zero_le_two] at this
          nlinarith
        nlinarith [norm_nonneg w, norm_nonneg u]
  let inv : nsH1Submodule →L[ℝ] NsSpaceV :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ ⟨w.1.ofLp, w.2.1, w.2.2⟩
        map_add' := fun _ _ ↦ NsSpaceV.ext (by ext j; simp)
        map_smul' := fun _ _ ↦ NsSpaceV.ext (by ext j; simp) }
      1 fun w ↦ by
        rw [one_mul]
        let u : NsSpaceV := ⟨w.1.ofLp, w.2.1, w.2.2⟩
        change ‖u‖ ≤ ‖w‖
        have hsq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [norm_sq_nsSpaceV_eq]
          change ∑ j : Fin 2, periodicGradEnergy 2 nsPeriod (w.1.ofLp j) ≤ ‖w.1‖ ^ 2
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_sq_one_eq_L2_add_periodicGradEnergy]
          linarith [sq_nonneg ‖PeriodicSobolev.toL2 (w.1.ofLp j)‖]
        nlinarith [norm_nonneg u, norm_nonneg w]
  let cle : NsSpaceV ≃L[ℝ] nsH1Submodule :=
    ContinuousLinearEquiv.equivOfInverse fwd inv
      (fun u ↦ NsSpaceV.ext (by ext j; simp [fwd, inv]))
      (fun w ↦ Subtype.ext (by ext j; simp [fwd, inv]))
  let ue : UniformEquiv NsSpaceV nsH1Submodule :=
    ⟨cle.toEquiv, (cle : NsSpaceV →L[ℝ] nsH1Submodule).uniformContinuous,
      (cle.symm : nsH1Submodule →L[ℝ] NsSpaceV).uniformContinuous⟩
  exact (completeSpace_congr ue.isUniformEmbedding).mpr inferInstance

/-- Continuous linear embedding `𝕍 →L[ℝ] ℍ`, contracting the norm (`‖v‖_ℍ ≤ ‖v‖_𝕍`, Poincaré
constant `c₁ = 1` on `[0, 2π]²`). -/
def nsSpaceVToH : NsSpaceV →L[ℝ] nsSpaceH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨WithLp.toLp 2 (fun j ↦ PeriodicSobolev.toL2 (u.comp j)),
        ⟨fun j ↦ by simpa only [WithLp.ofLp_toLp] using u.zeroMean j,
          fun k ↦ by
            simpa only [WithLp.ofLp_toLp, PeriodicSobolev.toL2_apply] using
              (periodicPartialDeriv_div_eq_zero_iff (u.comp 0) (u.comp 1)).mp u.divFree k⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext j; simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext j; simp) }
    1 fun u ↦ by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 (fun j ↦ PeriodicSobolev.toL2 (u.comp j)) : L2Vec2D)‖ ^ 2 ≤
          ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, norm_sq_nsSpaceV_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpoinc := periodicPoincare_le (u.zeroMean j)
        rwa [div_self Real.two_pi_pos.ne', one_pow, one_mul] at hpoinc
      change ‖(WithLp.toLp 2 (fun j ↦ PeriodicSobolev.toL2 (u.comp j)) : L2Vec2D)‖ ≤ ‖u‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j ↦ PeriodicSobolev.toL2 (u.comp j)) : L2Vec2D),
        norm_nonneg u]

@[simp]
theorem nsSpaceVToH_comp (u : NsSpaceV) (j : Fin 2) :
    ((nsSpaceVToH u : L2Vec2D).ofLp j) = PeriodicSobolev.toL2 (u.comp j) := by
  simp [nsSpaceVToH]

/-- Periodic Poincaré inequality `‖v‖_ℍ ≤ ‖v‖_𝕍` on `[0, 2π]²`. -/
theorem norm_nsSpaceVToH_le (v : NsSpaceV) : ‖nsSpaceVToH v‖ ≤ ‖v‖ := by
  have h1 : ‖nsSpaceVToH‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (nsSpaceVToH.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) h1)

/-- `nsSpaceVToH` is injective. -/
theorem nsSpaceVToH_injective : Function.Injective nsSpaceVToH := by
  intro u v huv
  ext j : 2
  have hj := congrArg (fun w : nsSpaceH ↦ (w : L2Vec2D).ofLp j) huv
  simp only [nsSpaceVToH_comp] at hj
  exact PeriodicSobolev.toL2_injective hj

/-- Continuous linear Riesz-dual inclusion `ℍ →L[ℝ] 𝕍'` (`f ↦ (v ↦ ⟪f, v⟫_ℍ)`), satisfying
`‖f‖_{𝕍'} ≤ ‖f‖_ℍ` (`c₂ = 1` on `[0, 2π]²`). -/
def nsSpaceHToDualV : nsSpaceH →L[ℝ] StrongDual ℝ NsSpaceV :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (innerSL ℝ f).comp nsSpaceVToH
      map_add' := fun f g ↦ by ext v; simp
      map_smul' := fun c f ↦ by ext v; simp }
    1 fun f ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
      calc
        ‖((innerSL ℝ f).comp nsSpaceVToH) v‖
            = |⟪f, nsSpaceVToH v⟫_ℝ| := rfl
        _ ≤ ‖f‖ * ‖nsSpaceVToH v‖ := abs_real_inner_le_norm f (nsSpaceVToH v)
        _ ≤ ‖f‖ * ‖v‖ := mul_le_mul_of_nonneg_left (norm_nsSpaceVToH_le v) (norm_nonneg f)

@[simp]
theorem nsSpaceHToDualV_apply (f : nsSpaceH) (v : NsSpaceV) :
    nsSpaceHToDualV f v = ⟪f, nsSpaceVToH v⟫_ℝ := rfl

/-- Dual norm inequality `‖f‖_{𝕍'} ≤ ‖f‖_ℍ` on `[0, 2π]²`. -/
theorem norm_nsSpaceHToDualV_le (f : nsSpaceH) : ‖nsSpaceHToDualV f‖ ≤ ‖f‖ := by
  have h1 : ‖nsSpaceHToDualV‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (nsSpaceHToDualV.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) h1)

/-! ### 4. 2D Scalar Vorticity `∇ ×` and Streamfunction Poisson Recovery -/

/-- Two-dimensional scalar curl / vorticity operator `ω = ∂₀ u₁ - ∂₁ u₀ : 𝕍 →L[ℝ] L²([0, 2π]²)`. -/
def vorticity2D : NsSpaceV →L[ℝ] Lp ℝ 2 nsBoxMeasure :=
  LinearMap.mkContinuous
    { toFun := fun u : NsSpaceV ↦
        PeriodicSobolev.toL2 (periodicPartialDeriv 0 0 (u.comp 1) -
          periodicPartialDeriv 0 1 (u.comp 0))
      map_add' := fun u v ↦ by
        simp only [NsSpaceV.comp_add, Pi.add_apply, map_add, map_sub]
        abel
      map_smul' := fun c u ↦ by
        simp only [NsSpaceV.comp_smul, Pi.smul_apply, map_smul, map_sub, RingHom.id_apply,
          smul_sub] }
    2 fun u ↦ by
      calc
        ‖PeriodicSobolev.toL2 (periodicPartialDeriv 0 0 (u.comp 1) -
            periodicPartialDeriv 0 1 (u.comp 0))‖
            ≤ ‖PeriodicSobolev.toL2 (periodicPartialDeriv 0 0 (u.comp 1))‖ +
              ‖PeriodicSobolev.toL2 (periodicPartialDeriv 0 1 (u.comp 0))‖ := by
          rw [map_sub]
          exact norm_sub_le _ _
        _ ≤ ‖u‖ + ‖u‖ :=
          add_le_add (norm_toL2_periodicPartialDeriv_le u 0 1)
            (norm_toL2_periodicPartialDeriv_le u 1 0)
        _ = 2 * ‖u‖ := by ring

@[simp]
theorem vorticity2D_apply (u : NsSpaceV) :
    vorticity2D u = PeriodicSobolev.toL2 (periodicPartialDeriv 0 0 (u.comp 1) -
      periodicPartialDeriv 0 1 (u.comp 0)) := rfl

/-- Exact solenoidal vorticity–gradient isometry `‖∇ × u‖_{L²} = ‖u‖_𝕍` on `[0, 2π]²`:
because `∂₀ u₀ + ∂₁ u₁ = 0`, `(k₀ û₁ - k₁ û₀)² = (k₀² + k₁²)(|û₀|² + |û₁|²)` mode by mode. -/
theorem norm_vorticity2D_eq (u : NsSpaceV) : ‖vorticity2D u‖ = ‖u‖ := by
  have hspec := (periodicPartialDeriv_div_eq_zero_iff (u.comp 0) (u.comp 1)).mp u.divFree
  have hsq : ‖vorticity2D u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_nsSpaceV_eq, Fin.sum_univ_two]
    have hω := hasSum_norm_sq_periodicBoxMeasure nsPeriod_pos (vorticity2D u)
    have hg0 := hasSum_periodicGradEnergy (u.comp 0)
    have hg1 := hasSum_periodicGradEnergy (u.comp 1)
    refine hω.unique ((hg0.add hg1).congr_fun fun k ↦ ?_)
    obtain ⟨hc, hs⟩ := hspec k
    rw [vorticity2D_apply, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_sub,
      torusCosCoeff_sub_periodic nsPeriod_pos, torusSinCoeff_sub_periodic nsPeriod_pos,
      torusCosCoeff_periodicPartialDeriv, torusCosCoeff_periodicPartialDeriv,
      torusSinCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
      periodicFreqSq_nsPeriod]
    have hc_sq : ((k 0 : ℝ) * torusCosCoeff (u.comp 0).val k +
        (k 1 : ℝ) * torusCosCoeff (u.comp 1).val k) ^ 2 = 0 := by rw [hc]; ring
    have hs_sq : ((k 0 : ℝ) * torusSinCoeff (u.comp 0).val k +
        (k 1 : ℝ) * torusSinCoeff (u.comp 1).val k) ^ 2 = 0 := by rw [hs]; ring
    linear_combination -nsPeriod ^ 2 * hc_sq - nsPeriod ^ 2 * hs_sq
  nlinarith [norm_nonneg (vorticity2D u), norm_nonneg u]

/-- Biot–Savart / Poisson streamfunction recovery on `[0, 2π]²`: solving `-Δ ψ = ω` via
`periodicInvNegLaplacian` uniquely recovers the zero-mean velocity components
`u₀ = ∂₁ ψ` and `u₁ = -∂₀ ψ` from vorticity `ω = vorticity2D u`. -/
theorem velocity_eq_of_vorticity2D (u : NsSpaceV) :
    let ψ : PeriodicSobolev 2 nsPeriod 2 :=
      periodicInvNegLaplacian 2 nsPeriod 0 ⟨vorticity2D u,
        memPeriodicSobolev_zero_order nsPeriod_pos (vorticity2D u)⟩
    u.comp 0 = periodicPartialDeriv 1 1 ψ ∧ u.comp 1 = -periodicPartialDeriv 1 0 ψ := by
  intro ψ
  have hspec := (periodicPartialDeriv_div_eq_zero_iff (u.comp 0) (u.comp 1)).mp u.divFree
  have hcos_ψ (k : Fin 2 → ℤ) :
      torusCosCoeff ψ.val k =
        (if k = 0 then 0 else ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹) *
          (-(k 0 : ℝ) * torusSinCoeff (u.comp 1).val k +
            (k 1 : ℝ) * torusSinCoeff (u.comp 0).val k) := by
    simp only [ψ, torusCosCoeff_periodicInvNegLaplacian, periodicFreqSq_nsPeriod,
      vorticity2D_apply, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_sub,
      torusCosCoeff_sub_periodic nsPeriod_pos, torusCosCoeff_periodicPartialDeriv]
    ring
  have hsin_ψ (k : Fin 2 → ℤ) :
      torusSinCoeff ψ.val k =
        (if k = 0 then 0 else ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹) *
          ((k 0 : ℝ) * torusCosCoeff (u.comp 1).val k -
            (k 1 : ℝ) * torusCosCoeff (u.comp 0).val k) := by
    simp only [ψ, torusSinCoeff_periodicInvNegLaplacian, periodicFreqSq_nsPeriod,
      vorticity2D_apply, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_sub,
      torusSinCoeff_sub_periodic nsPeriod_pos, torusSinCoeff_periodicPartialDeriv]
  have hknz {k : Fin 2 → ℤ} (hk : k ≠ 0) : (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 ≠ 0 := by
    have hp := periodicFreqSq_pos_of_ne_zero nsPeriod_pos.ne' hk
    rw [periodicFreqSq_nsPeriod] at hp
    exact hp.ne'
  constructor
  · apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_periodicPartialDeriv, hsin_ψ]
      by_cases hk : k = 0
      · subst hk
        simpa [PeriodicSobolev.toL2_apply] using (isPeriodicZeroMean_iff _).mp (u.zeroMean 0)
      · simp only [hk, ↓reduceIte]
        obtain ⟨hc, _⟩ := hspec k
        have hinv := mul_inv_cancel₀ (hknz hk)
        apply mul_left_cancel₀ (hknz hk)
        linear_combination (k 0 : ℝ) * hc +
          (k 1 : ℝ) * ((k 0 : ℝ) * torusCosCoeff (u.comp 1).val k -
            (k 1 : ℝ) * torusCosCoeff (u.comp 0).val k) * hinv
    · rw [torusSinCoeff_periodicPartialDeriv, hcos_ψ]
      by_cases hk : k = 0
      · subst hk; simp [torusSinCoeff_zero]
      · simp only [hk, ↓reduceIte]
        obtain ⟨_, hs⟩ := hspec k
        have hinv := mul_inv_cancel₀ (hknz hk)
        apply mul_left_cancel₀ (hknz hk)
        linear_combination (k 0 : ℝ) * hs -
          (k 1 : ℝ) * (-(k 0 : ℝ) * torusSinCoeff (u.comp 1).val k +
            (k 1 : ℝ) * torusSinCoeff (u.comp 0).val k) * hinv
  · apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic nsPeriod_pos,
        torusCosCoeff_periodicPartialDeriv, hsin_ψ]
      by_cases hk : k = 0
      · subst hk
        simpa [PeriodicSobolev.toL2_apply] using (isPeriodicZeroMean_iff _).mp (u.zeroMean 1)
      · simp only [hk, ↓reduceIte]
        obtain ⟨hc, _⟩ := hspec k
        have hinv := mul_inv_cancel₀ (hknz hk)
        apply mul_left_cancel₀ (hknz hk)
        linear_combination (k 1 : ℝ) * hc -
          (k 0 : ℝ) * ((k 0 : ℝ) * torusCosCoeff (u.comp 1).val k -
            (k 1 : ℝ) * torusCosCoeff (u.comp 0).val k) * hinv
    · rw [PeriodicSobolev.val_neg, torusSinCoeff_neg_periodic nsPeriod_pos,
        torusSinCoeff_periodicPartialDeriv, hcos_ψ]
      by_cases hk : k = 0
      · subst hk; simp [torusSinCoeff_zero]
      · simp only [hk, ↓reduceIte]
        obtain ⟨_, hs⟩ := hspec k
        have hinv := mul_inv_cancel₀ (hknz hk)
        apply mul_left_cancel₀ (hknz hk)
        linear_combination (k 1 : ℝ) * hs +
          (k 0 : ℝ) * (-(k 0 : ℝ) * torusSinCoeff (u.comp 1).val k +
            (k 1 : ℝ) * torusSinCoeff (u.comp 0).val k) * hinv

/-! ### 5. Solenoidal Finite-Frequency Approximation in `𝕍` -/

/-- Symmetric finite-frequency truncation on `NsSpaceV`, preserving zero mean and exact
incompressibility mode-by-mode. -/
def nsFreqTrunc (S : Finset (Fin 2 → ℤ)) (u : NsSpaceV) : NsSpaceV where
  comp j := PeriodicSobolev.freqTrunc S (u.comp j)
  zeroMean j := by
    rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, PeriodicSobolev.torusCosCoeff_freqTrunc]
    have h0 := (isPeriodicZeroMean_iff _).mp (u.zeroMean j)
    rw [PeriodicSobolev.toL2_apply] at h0
    simp [h0]
  divFree := by
    rw [periodicPartialDeriv_div_eq_zero_iff]
    have hspec := (periodicPartialDeriv_div_eq_zero_iff (u.comp 0) (u.comp 1)).mp u.divFree
    intro k
    rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusCosCoeff_freqTrunc,
      PeriodicSobolev.torusSinCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp only [hk, ↓reduceIte]
      exact hspec k
    · simp [hk]

@[simp]
theorem nsFreqTrunc_comp (S : Finset (Fin 2 → ℤ)) (u : NsSpaceV) (j : Fin 2) :
    (nsFreqTrunc S u).comp j = PeriodicSobolev.freqTrunc S (u.comp j) := rfl

/-- Finite-frequency solenoidal truncations `nsFreqTrunc S u` converge to `u` in the Dirichlet
norm of `NsSpaceV`. -/
theorem tendsto_nsFreqTrunc (u : NsSpaceV) :
    Tendsto (fun S : Finset (Fin 2 → ℤ) ↦ nsFreqTrunc S u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp (PeriodicSobolev.tendsto_freqTrunc (u.comp 0))
    (ε / 2) hε2
  obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.mp (PeriodicSobolev.tendsto_freqTrunc (u.comp 1))
    (ε / 2) hε2
  refine ⟨S₀ ∪ S₁, fun S hS ↦ ?_⟩
  rw [dist_eq_norm]
  have hd0 : ‖PeriodicSobolev.freqTrunc S (u.comp 0) - u.comp 0‖ < ε / 2 := by
    simpa [dist_eq_norm] using hS₀ S (Finset.subset_union_left.trans hS)
  have hd1 : ‖PeriodicSobolev.freqTrunc S (u.comp 1) - u.comp 1‖ < ε / 2 := by
    simpa [dist_eq_norm] using hS₁ S (Finset.subset_union_right.trans hS)
  have hsq : ‖nsFreqTrunc S u - u‖ ^ 2 ≤
      ‖PeriodicSobolev.freqTrunc S (u.comp 0) - u.comp 0‖ ^ 2 +
        ‖PeriodicSobolev.freqTrunc S (u.comp 1) - u.comp 1‖ ^ 2 := by
    rw [norm_sq_nsSpaceV_eq, Fin.sum_univ_two]
    refine add_le_add ?_ ?_
    · change periodicGradEnergy 2 nsPeriod (PeriodicSobolev.freqTrunc S (u.comp 0) - u.comp 0) ≤ _
      rw [norm_sq_one_eq_L2_add_periodicGradEnergy]
      linarith [sq_nonneg ‖PeriodicSobolev.toL2
        (PeriodicSobolev.freqTrunc S (u.comp 0) - u.comp 0)‖]
    · change periodicGradEnergy 2 nsPeriod (PeriodicSobolev.freqTrunc S (u.comp 1) - u.comp 1) ≤ _
      rw [norm_sq_one_eq_L2_add_periodicGradEnergy]
      linarith [sq_nonneg ‖PeriodicSobolev.toL2
        (PeriodicSobolev.freqTrunc S (u.comp 1) - u.comp 1)‖]
  have hlt_sq : ‖nsFreqTrunc S u - u‖ ^ 2 < ε ^ 2 := by
    nlinarith [norm_nonneg (PeriodicSobolev.freqTrunc S (u.comp 0) - u.comp 0),
      norm_nonneg (PeriodicSobolev.freqTrunc S (u.comp 1) - u.comp 1)]
  exact (abs_lt_of_sq_lt_sq' hlt_sq hε.le).2

end Papers.arxiv_2510_03638
