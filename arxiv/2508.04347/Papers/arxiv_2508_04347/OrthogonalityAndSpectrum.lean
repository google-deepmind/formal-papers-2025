module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kołaczek, Vladimir Müller, "Real
   linear operators and numerical ranges", arXiv:2508.04347 (v1),
   https://arxiv.org/abs/2508.04347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2508_04347.Basic

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Birkhoff--James Orthogonality and Spectral Theory for Real Linear Operators

This module formalizes Sections 3 and 4 of Damian Kołaczek and Vladimir Müller, *Real linear
operators and numerical ranges* (`arXiv:2508.04347v1`), establishing the norm-monotonicity of
`α T + β A`, Birkhoff--James orthogonality `T ⊥_B A` and `A ⊥_B T` in `X →L[ℝ] Y`, the spectrum
`σ(Φ)` and its subdivisions `σ_p(Φ)`, `σ_{ap}(Φ)`, `σ_{sur}(Φ)`, the empty-spectrum example
`(z₁, z₂) ↦ (conj z₂, -conj z₁)` on `ℂ²`, spectral duality `σ(Φ^*) = σ(Φ)`, compactness of
`σ(Φ)`, boundary inclusion `∂σ(Φ) ⊆ σ_{ap}(Φ) ∩ σ_{sur}(Φ)`, and circular symmetry of the
spectra of antilinear operators.

## Main declarations

* `Papers.«arxiv-2508.04347».norm_smul_linear_add_smul_antilinear_le` (**Proposition 3.1**):
  `‖α • T + β • A‖ ≤ ‖α' • T + β' • A‖` whenever `‖α‖ ≤ ‖α'‖` and `‖β‖ ≤ ‖β'‖`.
* `Papers.«arxiv-2508.04347».isBirkhoffOrthogonal_linear_antilinear`,
  `Papers.«arxiv-2508.04347».isBirkhoffOrthogonal_antilinear_linear` (**Corollary 3.2**):
  `T ⊥_B A` and `A ⊥_B T` in `X →L[ℝ] Y`.
* `Papers.«arxiv-2508.04347».realSpectrum`, `Papers.«arxiv-2508.04347».realPointSpectrum`,
  `Papers.«arxiv-2508.04347».realApproxPointSpectrum`,
  `Papers.«arxiv-2508.04347».realSurjectiveSpectrum` (**Definitions 4.1 and 4.2**).
* `Papers.«arxiv-2508.04347».realSpectrum_rotationExample_eq_empty`: the real-linear operator
  `(z₁, z₂) ↦ (conj z₂, -conj z₁)` on `ℂ × ℂ` has empty spectrum.
* `Papers.«arxiv-2508.04347».realSpectrum_subset_closedBall`,
  `Papers.«arxiv-2508.04347».realApproxPointSpectrum_realDual`,
  `Papers.«arxiv-2508.04347».realSurjectiveSpectrum_realDual`,
  `Papers.«arxiv-2508.04347».realSpectrum_realDual`,
  `Papers.«arxiv-2508.04347».isCompact_realSpectrum`,
  `Papers.«arxiv-2508.04347».frontier_realSpectrum_subset` (**Theorem 4.3**).
* `Papers.«arxiv-2508.04347».exp_mul_mem_realPointSpectrum`,
  `Papers.«arxiv-2508.04347».exp_mul_mem_realApproxPointSpectrum`,
  `Papers.«arxiv-2508.04347».exp_mul_mem_realSurjectiveSpectrum`,
  `Papers.«arxiv-2508.04347».exp_mul_mem_realSpectrum` (**Theorem 4.4**).

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Sections 3 and 4):
  - Proposition 3.1: `norm_smul_linear_add_smul_antilinear_le`.
  - Corollary 3.2: `isBirkhoffOrthogonal_linear_antilinear`,
    `isBirkhoffOrthogonal_antilinear_linear`.
  - Definition 4.1: `realSpectrum`, `realResolventSet`, `realResolventEquiv`.
  - Empty-spectrum example: `realRotationExample`, `realSpectrum_rotationExample_eq_empty`.
  - Definition 4.2: `realPointSpectrum`, `realApproxPointSpectrum`, `realSurjectiveSpectrum`.
  - Theorem 4.3 (`main.tex:351-371`): `realPointSpectrum_subset_realApproxPointSpectrum`,
    `realSpectrum_eq_point_union_surjective`, `realSpectrum_eq_approx_union_surjective`,
    `realSpectrum_subset_closedBall`, `realApproxPointSpectrum_realDual`,
    `realSurjectiveSpectrum_realDual`, `realSpectrum_realDual`, `isCompact_realApproxPointSpectrum`,
    `isCompact_realSurjectiveSpectrum`, `isCompact_realSpectrum`, `frontier_realSpectrum_subset`.
  - Theorem 4.4 (`main.tex:425-433`): `exp_mul_mem_realPointSpectrum`,
    `exp_mul_mem_realApproxPointSpectrum`, `exp_mul_mem_realSurjectiveSpectrum`,
    `exp_mul_mem_realSpectrum`.
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate

/-! ### Section 3: Birkhoff--James orthogonality of linear and antilinear operators -/

section BirkhoffOrthogonality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma exists_unit_phase_alignment (w₁ w₂ : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u * w₁ + conj u * w₂‖ = ‖w₁‖ + ‖w₂‖ := by
  let α : ℂ := if w₁ = 0 then 1 else w₁ / (‖w₁‖ : ℂ)
  let β : ℂ := if w₂ = 0 then 1 else w₂ / (‖w₂‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with h
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hβ_norm : ‖β‖ = 1 := by
    dsimp only [β]
    split_ifs with h
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hw₁ : w₁ = (‖w₁‖ : ℂ) * α := by
    dsimp only [α]
    split_ifs with h
    · simp [h]
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  have hw₂ : w₂ = (‖w₂‖ : ℂ) * β := by
    dsimp only [β]
    split_ifs with h
    · simp [h]
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  let ζ : ℂ := β * conj α
  have hζ_norm : ‖ζ‖ = 1 := by
    simp [ζ, hβ_norm, hα_norm]
  have hζ_normSq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have hsq : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hζ_norm]
      norm_num
    simpa [Complex.normSq_apply, sq] using hsq
  have hre_le : |ζ.re| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ζ.im]
  let a : ℝ := Real.sqrt ((1 + ζ.re) / 2)
  let b : ℝ := if 0 ≤ ζ.im then Real.sqrt ((1 - ζ.re) / 2) else -Real.sqrt ((1 - ζ.re) / 2)
  have ha_sq : a ^ 2 = (1 + ζ.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_le).1])
  have hb_sq : b ^ 2 = (1 - ζ.re) / 2 := by
    dsimp only [b]
    split_ifs
    · exact Real.sq_sqrt (by linarith [(abs_le.mp hre_le).2])
    · rw [neg_sq]
      exact Real.sq_sqrt (by linarith [(abs_le.mp hre_le).2])
  have hab_sq : (2 * a * b) ^ 2 = ζ.im ^ 2 := by
    calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((1 + ζ.re) / 2) * ((1 - ζ.re) / 2) := by rw [ha_sq, hb_sq]
      _ = 1 - ζ.re ^ 2 := by ring
      _ = ζ.im ^ 2 := by linarith
  have hab : 2 * a * b = ζ.im := by
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    by_cases him : 0 ≤ ζ.im
    · have hb_nn : 0 ≤ b := by
        dsimp only [b]
        split_ifs
        exact Real.sqrt_nonneg _
      have hprod_nn : 0 ≤ 2 * a * b := by positivity
      nlinarith
    · push Not at him
      have hb_np : b ≤ 0 := by
        dsimp only [b]
        split_ifs
        · linarith
        · exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      have hprod_np : 2 * a * b ≤ 0 := by nlinarith
      nlinarith
  let u : ℂ := ⟨a, b⟩
  have hu_sq : u * u = ζ := by
    apply Complex.ext
    · simp only [u, Complex.mul_re]
      linarith [ha_sq, hb_sq]
    · simp only [u, Complex.mul_im]
      linarith [hab]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      calc ‖u‖ ^ 2 = ‖u * u‖ := by rw [sq, norm_mul]
        _ = ‖ζ‖ := by rw [hu_sq]
        _ = 1 := hζ_norm
    nlinarith [norm_nonneg u]
  have hu_conj : u * conj u = 1 := by
    rw [Complex.mul_conj', hu_norm]
    norm_num
  have hα_conj : conj α * α = 1 := by
    rw [mul_comm, Complex.mul_conj', hα_norm]
    norm_num
  have halign : u * α = conj u * β := by
    calc u * α = (u * conj u) * (u * α) := by rw [hu_conj, one_mul]
      _ = conj u * ((u * u) * α) := by ring
      _ = conj u * (β * (conj α * α)) := by rw [hu_sq]; dsimp only [ζ]; ring
      _ = conj u * β := by rw [hα_conj, mul_one]
  refine ⟨u, hu_norm, ?_⟩
  have hsum : u * w₁ + conj u * w₂ = ((‖w₁‖ + ‖w₂‖ : ℝ) : ℂ) * (conj u * β) := by
    calc u * w₁ + conj u * w₂
        = (‖w₁‖ : ℂ) * (u * α) + (‖w₂‖ : ℂ) * (conj u * β) := by
          conv_lhs => rw [hw₁, hw₂]
          ring
      _ = ((‖w₁‖ + ‖w₂‖ : ℝ) : ℂ) * (conj u * β) := by
          rw [halign]
          push_cast
          ring
  rw [hsum, norm_mul, norm_mul, RCLike.norm_conj, hu_norm, hβ_norm, mul_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Proposition 3.1**: For any continuous complex-linear operator `T : X →L[ℂ] Y`, continuous
antilinear operator `A : X →L⋆[ℂ] Y`, and complex scalars `α, β, α', β'` with `‖α‖ ≤ ‖α'‖` and
`‖β‖ ≤ ‖β'‖`, we have `‖α • T + β • A‖ ≤ ‖α' • T + β' • A‖` in `X →L[ℝ] Y`. -/
theorem norm_smul_linear_add_smul_antilinear_le (T : X →L[ℂ] Y) (A : X →L⋆[ℂ] Y)
    {α β α' β' : ℂ} (hα : ‖α‖ ≤ ‖α'‖) (hβ : ‖β‖ ≤ ‖β'‖) :
    ‖α • T.restrictScalars ℝ + β • antilinearToReal A‖ ≤
      ‖α' • T.restrictScalars ℝ + β' • antilinearToReal A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  set Φ := α • T.restrictScalars ℝ + β • antilinearToReal A
  set Φ' := α' • T.restrictScalars ℝ + β' • antilinearToReal A
  by_cases hΦx : Φ x = 0
  · rw [hΦx, norm_zero]
    positivity
  · obtain ⟨y', hy_norm, hy_apply⟩ := exists_dual_vector ℂ (Φ x) (norm_ne_zero_iff.mpr hΦx)
    have hstep1 : ‖Φ x‖ ≤ ‖α‖ * ‖y' (T x)‖ + ‖β‖ * ‖y' (A x)‖ := by
      have hy_val : y' (Φ x) = α * y' (T x) + β * y' (A x) := by
        simp [Φ, map_add, map_smul, smul_eq_mul]
      calc ‖Φ x‖ = ‖(‖Φ x‖ : ℂ)‖ := by simp
        _ = ‖y' (Φ x)‖ := (congrArg norm hy_apply).symm
        _ = ‖α * y' (T x) + β * y' (A x)‖ := by rw [hy_val]
        _ ≤ ‖α * y' (T x)‖ + ‖β * y' (A x)‖ := norm_add_le _ _
        _ = ‖α‖ * ‖y' (T x)‖ + ‖β‖ * ‖y' (A x)‖ := by rw [norm_mul, norm_mul]
    have hstep2 : ‖α‖ * ‖y' (T x)‖ + ‖β‖ * ‖y' (A x)‖ ≤
        ‖α'‖ * ‖y' (T x)‖ + ‖β'‖ * ‖y' (A x)‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_right hα (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
    let w₁ : ℂ := α' * y' (T x)
    let w₂ : ℂ := β' * y' (A x)
    obtain ⟨u, hu_norm, hphase⟩ := exists_unit_phase_alignment w₁ w₂
    have hy_rot : y' (Φ' (u • x)) = u * w₁ + conj u * w₂ := by
      simp only [Φ', add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
        antilinearToReal_apply, map_add, map_smul, map_smulₛₗ, smul_eq_mul, w₁, w₂]
      ring
    calc ‖Φ x‖ ≤ ‖α'‖ * ‖y' (T x)‖ + ‖β'‖ * ‖y' (A x)‖ := hstep1.trans hstep2
      _ = ‖w₁‖ + ‖w₂‖ := by simp [w₁, w₂]
      _ = ‖u * w₁ + conj u * w₂‖ := hphase.symm
      _ = ‖y' (Φ' (u • x))‖ := by rw [hy_rot]
      _ ≤ ‖y'‖ * ‖Φ' (u • x)‖ := y'.le_opNorm _
      _ = ‖Φ' (u • x)‖ := by rw [hy_norm, one_mul]
      _ ≤ ‖Φ'‖ * ‖u • x‖ := Φ'.le_opNorm _
      _ = ‖Φ'‖ * ‖x‖ := by rw [norm_smul, hu_norm, one_mul]

/-- **Corollary 3.2 (i)**: Every continuous complex-linear operator `T` is Birkhoff--James
orthogonal to every continuous antilinear operator `A` in `X →L[ℝ] Y`. -/
theorem isBirkhoffOrthogonal_linear_antilinear (T : X →L[ℂ] Y) (A : X →L⋆[ℂ] Y) :
    NormedSpace.IsBirkhoffOrthogonal ℂ (T.restrictScalars ℝ) (antilinearToReal A) := by
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  have h := norm_smul_linear_add_smul_antilinear_le T A (α := 1) (β := 0) (α' := 1) (β' := c)
    le_rfl (by simp)
  simpa using h

/-- **Corollary 3.2 (ii)**: Every continuous antilinear operator `A` is Birkhoff--James
orthogonal to every continuous complex-linear operator `T` in `X →L[ℝ] Y`. -/
theorem isBirkhoffOrthogonal_antilinear_linear (A : X →L⋆[ℂ] Y) (T : X →L[ℂ] Y) :
    NormedSpace.IsBirkhoffOrthogonal ℂ (antilinearToReal A) (T.restrictScalars ℝ) := by
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  have h := norm_smul_linear_add_smul_antilinear_le T A (α := 0) (β := 1) (α' := c) (β' := 1)
    (by simp) le_rfl
  simpa [add_comm] using h

end BirkhoffOrthogonality

/-! ### Section 4: Spectral theory for real linear operators -/

section SpectralDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Definition 4.1**: The spectrum `σ(Φ)` of a continuous real-linear operator `Φ : X →L[ℝ] X`,
defined as `{λ ∈ ℂ | Φ - λ I is not bijective}`. -/
@[expose] def realSpectrum (Φ : X →L[ℝ] X) : Set ℂ :=
  {z : ℂ | ¬ Function.Bijective (Φ - z • ContinuousLinearMap.id ℝ X)}

/-- The resolvent set `ℂ \ σ(Φ)` of a continuous real-linear operator `Φ : X →L[ℝ] X`. -/
@[expose] def realResolventSet (Φ : X →L[ℝ] X) : Set ℂ :=
  (realSpectrum Φ)ᶜ

/-- For `z ∉ σ(Φ)` on a complex Banach space `X`, the continuous real-linear inverse
`(Φ - z I)⁻¹ : X ≃L[ℝ] X` guaranteed by the Banach open mapping theorem. -/
noncomputable def realResolventEquiv [CompleteSpace X] (Φ : X →L[ℝ] X) {z : ℂ}
    (hz : z ∉ realSpectrum Φ) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective (Φ - z • ContinuousLinearMap.id ℝ X)
    (LinearMap.ker_eq_bot.mpr (not_not.mp hz).1)
    (LinearMap.range_eq_top.mpr (not_not.mp hz).2)

@[simp]
theorem realResolventEquiv_apply [CompleteSpace X] (Φ : X →L[ℝ] X) {z : ℂ}
    (hz : z ∉ realSpectrum Φ) (x : X) :
    realResolventEquiv Φ hz x = (Φ - z • ContinuousLinearMap.id ℝ X) x := by rfl

/-- **Definition 4.2 (i)**: The point spectrum `σ_p(Φ)` of `Φ : X →L[ℝ] X`. -/
@[expose] def realPointSpectrum (Φ : X →L[ℝ] X) : Set ℂ :=
  {z : ℂ | ¬ Function.Injective (Φ - z • ContinuousLinearMap.id ℝ X)}

/-- **Definition 4.2 (ii)**: The approximate point spectrum `σ_{ap}(Φ)` of `Φ : X →L[ℝ] X`,
consisting of all `λ ∈ ℂ` such that `Φ - λ I` is not bounded below. -/
@[expose] def realApproxPointSpectrum (Φ : X →L[ℝ] X) : Set ℂ :=
  {z : ℂ | ¬ ∃ c > (0 : ℝ), ∀ x : X, c * ‖x‖ ≤ ‖(Φ - z • ContinuousLinearMap.id ℝ X) x‖}

/-- **Definition 4.2 (iii)**: The surjective spectrum `σ_{sur}(Φ)` of `Φ : X →L[ℝ] X`. -/
@[expose] def realSurjectiveSpectrum (Φ : X →L[ℝ] X) : Set ℂ :=
  {z : ℂ | ¬ Function.Surjective (Φ - z • ContinuousLinearMap.id ℝ X)}

@[simp]
theorem mem_realPointSpectrum_iff (Φ : X →L[ℝ] X) (z : ℂ) :
    z ∈ realPointSpectrum Φ ↔ ¬ Function.Injective (Φ - z • ContinuousLinearMap.id ℝ X) := by
  exact Iff.rfl

@[simp]
theorem mem_realApproxPointSpectrum_iff (Φ : X →L[ℝ] X) (z : ℂ) :
    z ∈ realApproxPointSpectrum Φ ↔
      ¬ ∃ c > (0 : ℝ), ∀ x : X, c * ‖x‖ ≤ ‖(Φ - z • ContinuousLinearMap.id ℝ X) x‖ := by
  exact Iff.rfl

end SpectralDefs

/-! ### Empty-spectrum example on `ℂ²` -/

section EmptySpectrumExample

/-- The real-linear operator `(z₁, z₂) ↦ (conj z₂, -conj z₁)` on `ℂ × ℂ` (Section 4). -/
noncomputable def realRotationExample : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) where
  toFun p := (conj p.2, -conj p.1)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' r p := by
    ext <;> simp [Complex.real_smul, Complex.conj_ofReal]
  cont := by fun_prop

@[simp]
theorem realRotationExample_apply (p : ℂ × ℂ) :
    realRotationExample p = (conj p.2, -conj p.1) := by rfl

/-- **Section 4 example**: The spectrum of `realRotationExample` on `ℂ × ℂ` is empty. -/
theorem realSpectrum_rotationExample_eq_empty :
    realSpectrum realRotationExample = ∅ := by
  ext z
  simp only [realSpectrum, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
  let d : ℂ := 1 + (Complex.normSq z : ℂ)
  have hd : d ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [d] at hre
    linarith [Complex.normSq_nonneg z]
  have hd_eq : 1 + conj z * z = d := by
    rw [Complex.conj_mul']
    dsimp only [d]
    rw [Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  let g : ℂ × ℂ → ℂ × ℂ := fun q ↦
    (d⁻¹ * (-conj z * q.1 - conj q.2), d⁻¹ * (conj q.1 - conj z * q.2))
  refine Function.bijective_iff_has_inverse.mpr ⟨g, fun p ↦ ?_, fun q ↦ ?_⟩
  · ext
    · simp only [g, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        realRotationExample_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      have h1 : d⁻¹ * (-conj z * (conj p.2 - z * p.1) - conj (-conj p.1 - z * p.2)) =
          d⁻¹ * ((1 + conj z * z) * p.1) := by
        simp only [map_sub, map_neg, map_mul, starRingEnd_self_apply]
        ring
      rw [h1, hd_eq, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    · simp only [g, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        realRotationExample_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      have h2 : d⁻¹ * (conj (conj p.2 - z * p.1) - conj z * (-conj p.1 - z * p.2)) =
          d⁻¹ * ((1 + conj z * z) * p.2) := by
        simp only [map_sub, map_mul, starRingEnd_self_apply]
        ring
      rw [h2, hd_eq, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · ext
    · simp only [g, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        realRotationExample_apply, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      have hd_conj : conj d = d := by
        simp [d, Complex.conj_ofReal]
      have h1 : conj (d⁻¹ * (conj q.1 - conj z * q.2)) -
          z * (d⁻¹ * (-conj z * q.1 - conj q.2)) =
          d⁻¹ * ((1 + conj z * z) * q.1) := by
        simp only [map_mul, map_inv₀, map_sub, hd_conj, starRingEnd_self_apply]
        ring
      rw [h1, hd_eq, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    · simp only [g, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        realRotationExample_apply, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      have hd_conj : conj d = d := by
        simp [d, Complex.conj_ofReal]
      have h2 : -conj (d⁻¹ * (-conj z * q.1 - conj q.2)) -
          z * (d⁻¹ * (conj q.1 - conj z * q.2)) =
          d⁻¹ * ((1 + conj z * z) * q.2) := by
        simp only [map_mul, map_inv₀, map_sub, map_neg, hd_conj, starRingEnd_self_apply]
        ring
      rw [h2, hd_eq, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end EmptySpectrumExample

/-! ### Theorem 4.3: Fundamental spectral properties -/

section SpectralProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Theorem 4.3 (i, part 1)**: `σ_p(Φ) ⊆ σ_{ap}(Φ)`. -/
theorem realPointSpectrum_subset_realApproxPointSpectrum (Φ : X →L[ℝ] X) :
    realPointSpectrum Φ ⊆ realApproxPointSpectrum Φ := by
  intro z hzp ⟨c, hc_pos, hc_bound⟩
  apply hzp
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hle := hc_bound x
  rw [hx, norm_zero] at hle
  have hnorm0 : ‖x‖ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hle hc_pos) (norm_nonneg x)
  exact norm_eq_zero.mp hnorm0

/-- **Theorem 4.3 (i, part 2)**: `σ_{ap}(Φ) ⊆ σ(Φ)`. -/
theorem realApproxPointSpectrum_subset_realSpectrum [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realApproxPointSpectrum Φ ⊆ realSpectrum Φ := by
  intro z hzap hbij
  apply hzap
  let Ψ := Φ - z • ContinuousLinearMap.id ℝ X
  have hclosed : IsClosed (LinearMap.range (Ψ : X →ₗ[ℝ] X) : Set X) := by
    rw [LinearMap.range_eq_top.mpr hbij.2, Submodule.top_coe]
    exact isClosed_univ
  obtain ⟨K, hK⟩ := Ψ.antilipschitz_of_injective_of_isClosed_range hbij.1 hclosed
  refine ⟨((K : ℝ) + 1)⁻¹, by positivity, fun x ↦ ?_⟩
  have hbound : ‖x‖ ≤ (K : ℝ) * ‖Ψ x‖ := Ψ.bound_of_antilipschitz hK x
  have hle : ‖x‖ ≤ ((K : ℝ) + 1) * ‖Ψ x‖ := by
    nlinarith [norm_nonneg (Ψ x)]
  calc ((K : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((K : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * ‖Ψ x‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ‖Ψ x‖ := inv_mul_cancel_left₀ (by positivity) _

/-- **Theorem 4.3 (i, part 3)**: `σ_{sur}(Φ) ⊆ σ(Φ)`. -/
theorem realSurjectiveSpectrum_subset_realSpectrum (Φ : X →L[ℝ] X) :
    realSurjectiveSpectrum Φ ⊆ realSpectrum Φ :=
  fun _ hsur hbij ↦ hsur hbij.2

/-- **Theorem 4.3 (i, part 4)**: `σ(Φ) = σ_p(Φ) ∪ σ_{sur}(Φ)`. -/
theorem realSpectrum_eq_point_union_surjective (Φ : X →L[ℝ] X) :
    realSpectrum Φ = realPointSpectrum Φ ∪ realSurjectiveSpectrum Φ := by
  ext z
  simp only [realSpectrum, realPointSpectrum, realSurjectiveSpectrum, mem_ofPred_eq, mem_union,
    Function.Bijective, not_and_or]

/-- **Theorem 4.3 (i, part 5)**: `σ(Φ) = σ_{ap}(Φ) ∪ σ_{sur}(Φ)`. -/
theorem realSpectrum_eq_approx_union_surjective [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realSpectrum Φ = realApproxPointSpectrum Φ ∪ realSurjectiveSpectrum Φ := by
  refine subset_antisymm ?_
    (union_subset (realApproxPointSpectrum_subset_realSpectrum Φ)
      (realSurjectiveSpectrum_subset_realSpectrum Φ))
  rw [realSpectrum_eq_point_union_surjective]
  exact union_subset_union_left _ (realPointSpectrum_subset_realApproxPointSpectrum Φ)

/-- **Theorem 4.3 (ii)**: On a complex Banach space `X`, `σ(Φ) ⊆ {z ∈ ℂ | ‖z‖ ≤ ‖Φ‖}`. -/
theorem realSpectrum_subset_closedBall [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realSpectrum Φ ⊆ Metric.closedBall 0 ‖Φ‖ := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    linarith [norm_nonneg Φ]
  let invZ : X →L[ℝ] X := z⁻¹ • ContinuousLinearMap.id ℝ X
  let negZ : X →L[ℝ] X := (-z) • ContinuousLinearMap.id ℝ X
  let negInvZ : X →L[ℝ] X := (-z⁻¹) • ContinuousLinearMap.id ℝ X
  let S : X →L[ℝ] X := Φ.comp invZ
  have hS_norm : ‖S‖ < 1 := by
    have h1 : ‖S‖ ≤ ‖Φ‖ * ‖invZ‖ := ContinuousLinearMap.opNorm_comp_le Φ invZ
    have hinvZ : ‖invZ‖ ≤ ‖z⁻¹‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      change ‖z⁻¹ • x‖ ≤ ‖z⁻¹‖ * ‖x‖
      rw [norm_smul]
    have h2 : ‖S‖ ≤ ‖Φ‖ / ‖z‖ := by
      calc ‖S‖ ≤ ‖Φ‖ * ‖invZ‖ := h1
        _ ≤ ‖Φ‖ * ‖z⁻¹‖ := mul_le_mul_of_nonneg_left hinvZ (norm_nonneg Φ)
        _ = ‖Φ‖ / ‖z‖ := by rw [norm_inv, div_eq_mul_inv]
    have hdiv : ‖Φ‖ / ‖z‖ < 1 := (div_lt_one (norm_pos_iff.mpr hz0)).mpr hlt
    linarith
  let U : (X →L[ℝ] X)ˣ := Units.oneSub S hS_norm
  have hfac : Φ - z • ContinuousLinearMap.id ℝ X = (U : X →L[ℝ] X).comp negZ := by
    ext x
    have hU : (U : X →L[ℝ] X) = 1 - S := rfl
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      hU, one_apply_eq_self, S, invZ, negZ]
    change Φ x - z • x = (-z) • x - Φ (z⁻¹ • ((-z) • x))
    rw [smul_smul, mul_neg, inv_mul_cancel₀ hz0, neg_one_smul, map_neg, sub_neg_eq_add, add_comm,
      sub_eq_add_neg, neg_smul]
  have h_left : ∀ x : X,
      (negInvZ.comp (↑U⁻¹ : X →L[ℝ] X)) ((Φ - z • ContinuousLinearMap.id ℝ X) x) = x := by
    intro x
    rw [hfac]
    have hUinv : ((↑U⁻¹ : X →L[ℝ] X).comp (U : X →L[ℝ] X)) (negZ x) = negZ x :=
      DFunLike.congr_fun U.inv_mul (negZ x)
    calc (negInvZ.comp (↑U⁻¹ : X →L[ℝ] X)) (((U : X →L[ℝ] X).comp negZ) x)
        = negInvZ (((↑U⁻¹ : X →L[ℝ] X).comp (U : X →L[ℝ] X)) (negZ x)) := rfl
      _ = negInvZ (negZ x) := by rw [hUinv]
      _ = (-z⁻¹) • ((-z) • x) := rfl
      _ = x := by rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hz0, one_smul]
  have h_right : ∀ x : X,
      (Φ - z • ContinuousLinearMap.id ℝ X) ((negInvZ.comp (↑U⁻¹ : X →L[ℝ] X)) x) = x := by
    intro x
    rw [hfac]
    have hneg : negZ (negInvZ ((↑U⁻¹ : X →L[ℝ] X) x)) = (↑U⁻¹ : X →L[ℝ] X) x := by
      change (-z) • ((-z⁻¹) • (↑U⁻¹ : X →L[ℝ] X) x) = (↑U⁻¹ : X →L[ℝ] X) x
      rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hz0, one_smul]
    calc ((U : X →L[ℝ] X).comp negZ) ((negInvZ.comp (↑U⁻¹ : X →L[ℝ] X)) x)
        = (U : X →L[ℝ] X) (negZ (negInvZ ((↑U⁻¹ : X →L[ℝ] X) x))) := rfl
      _ = (U : X →L[ℝ] X) ((↑U⁻¹ : X →L[ℝ] X) x) := by rw [hneg]
      _ = ((U : X →L[ℝ] X).comp (↑U⁻¹ : X →L[ℝ] X)) x := rfl
      _ = x := DFunLike.congr_fun U.mul_inv x
  exact hz (Function.bijective_iff_has_inverse.mpr
    ⟨negInvZ.comp (↑U⁻¹ : X →L[ℝ] X), h_left, h_right⟩)

private lemma realDual_sub_smul_id (Φ : X →L[ℝ] X) (z : ℂ) :
    realDual (Φ - z • ContinuousLinearMap.id ℝ X) =
      realDual Φ - z • ContinuousLinearMap.id ℝ (StrongDual ℂ X) := by
  ext x' x
  simp only [realDual_sub, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  suffices h : realDual (z • ContinuousLinearMap.id ℝ X) x' x = z • x' x by
    rw [h]
  let T : X →L[ℂ] X := z • ContinuousLinearMap.id ℂ X
  have hT : z • ContinuousLinearMap.id ℝ X = T.restrictScalars ℝ := by
    ext v; simp [T]
  rw [hT, realDual_linear]
  simp [T]

private lemma boundedBelow_iff_injective_and_isClosed_range [CompleteSpace X] (Ψ : X →L[ℝ] X) :
    (∃ c > (0 : ℝ), ∀ x : X, c * ‖x‖ ≤ ‖Ψ x‖) ↔
      Function.Injective Ψ ∧ IsClosed (LinearMap.range (Ψ : X →ₗ[ℝ] X) : Set X) := by
  constructor
  · rintro ⟨c, hc_pos, hc_bound⟩
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hle := hc_bound x
      rw [hx, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc_pos) (norm_nonneg x))
    · rw [← isSeqClosed_iff_isClosed]
      intro u y hu hy
      choose x hx using hu
      have hx' : ∀ n : ℕ, Ψ (x n) = u n := hx
      have h_cauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc_pos hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have h1 : c * ‖x m - x n‖ ≤ ‖u m - u n‖ := by
          calc c * ‖x m - x n‖ ≤ ‖Ψ (x m - x n)‖ := hc_bound (x m - x n)
            _ = ‖u m - u n‖ := by rw [map_sub, hx' m, hx' n]
        have h2 : ‖u m - u n‖ < c * ε := by
          simpa [dist_eq_norm] using hN m hm n hn
        exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hc_pos.le
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete h_cauchy
      have hcomp : (⇑Ψ ∘ x) = u := funext hx'
      have hy_eq : Ψ x₀ = y :=
        tendsto_nhds_unique (Ψ.continuous.continuousAt.tendsto.comp hx₀) (hcomp ▸ hy)
      exact ⟨x₀, hy_eq⟩
  · rintro ⟨hinj, hclosed⟩
    obtain ⟨K, hK⟩ := Ψ.antilipschitz_of_injective_of_isClosed_range hinj hclosed
    refine ⟨((K : ℝ) + 1)⁻¹, by positivity, fun x ↦ ?_⟩
    have hbound : ‖x‖ ≤ (K : ℝ) * ‖Ψ x‖ := Ψ.bound_of_antilipschitz hK x
    have hle : ‖x‖ ≤ ((K : ℝ) + 1) * ‖Ψ x‖ := by
      nlinarith [norm_nonneg (Ψ x)]
    calc ((K : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((K : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * ‖Ψ x‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖Ψ x‖ := inv_mul_cancel_left₀ (by positivity) _

private lemma surjective_iff_precomp_injective_and_isClosed_range [CompleteSpace X]
    (Ψ : X →L[ℝ] X) :
    Function.Surjective Ψ ↔
      Function.Injective
        (ContinuousLinearMap.precomp ℝ Ψ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X) ∧
      IsClosed (LinearMap.range ((ContinuousLinearMap.precomp ℝ Ψ :
        StrongDual ℝ X →L[ℝ] StrongDual ℝ X) : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X) :
        Set (StrongDual ℝ X)) := by
  let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ Ψ
  constructor
  · intro hsurj
    refine ⟨?_, ?_⟩
    · intro f g hfg
      ext y
      obtain ⟨x, rfl⟩ := hsurj y
      exact DFunLike.congr_fun hfg x
    · rw [ContinuousLinearMap.isClosed_range_precomp_iff Ψ]
      have htop : LinearMap.range (Ψ : X →ₗ[ℝ] X) = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj
      rw [htop, Submodule.top_coe]
      exact isClosed_univ
  · rintro ⟨hinj, hclosed⟩
    have hclosed_Ψ : IsClosed (LinearMap.range (Ψ : X →ₗ[ℝ] X) : Set X) :=
      (ContinuousLinearMap.isClosed_range_precomp_iff Ψ).mp hclosed
    have hker : (Ψ.range).orthogonalBilin (topDualPairing ℝ X).flip = ⊥ := by
      rw [← ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range Ψ, LinearMap.ker_eq_bot]
      exact hinj
    suffices htop : LinearMap.range (Ψ : X →ₗ[ℝ] X) = ⊤ from LinearMap.range_eq_top.mp htop
    rw [eq_top_iff]
    intro x _
    by_contra hx_not
    obtain ⟨f, u, hfk, hfx⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ)
        (LinearMap.range (Ψ : X →ₗ[ℝ] X)).convex hclosed_Ψ hx_not
    have h0u : (0 : ℝ) < u := by simpa using hfk 0 (Submodule.zero_mem _)
    have hf0 : ∀ y : X, f (Ψ y) = 0 := by
      intro y
      by_contra hne
      have hlt := hfk (((u + 1) / f (Ψ y)) • Ψ y)
        (Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨y, rfl⟩))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      simp only [RCLike.re_to_real] at hlt
      linarith
    have hf : f ∈ (Ψ.range).orthogonalBilin (topDualPairing ℝ X).flip := by
      rw [Submodule.mem_orthogonalBilin]
      rintro _ ⟨y, rfl⟩
      exact hf0 y
    rw [hker, Submodule.mem_bot] at hf
    simp [hf] at hfx
    linarith

private lemma surjective_iff_realDual_boundedBelow [CompleteSpace X] (Ψ : X →L[ℝ] X) :
    Function.Surjective Ψ ↔
      ∃ c > (0 : ℝ), ∀ x' : StrongDual ℂ X, c * ‖x'‖ ≤ ‖realDual Ψ x'‖ := by
  let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ Ψ
  have hinj_eq : Function.Injective (realDual Ψ) ↔ Function.Injective P := by
    have h1 : Function.Injective (realFunctionalEquiv X ∘ realDual Ψ) ↔
        Function.Injective (realDual Ψ) :=
      (realFunctionalEquiv X).injective.of_comp_iff (realDual Ψ)
    have h2 : Function.Injective (P ∘ realFunctionalEquiv X) ↔ Function.Injective P := by
      constructor
      · intro h a b hab
        obtain ⟨a', rfl⟩ := (realFunctionalEquiv X).surjective a
        obtain ⟨b', rfl⟩ := (realFunctionalEquiv X).surjective b
        exact congrArg (realFunctionalEquiv X) (h hab)
      · intro h a b hab
        exact (realFunctionalEquiv X).injective (h hab)
    have hcomp : (realFunctionalEquiv X : StrongDual ℂ X → StrongDual ℝ X) ∘ realDual Ψ =
        P ∘ realFunctionalEquiv X := by
      ext y' x
      exact DFunLike.congr_fun
        (DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Ψ) y') x
    rw [← h1, hcomp, h2]
  have hclosed_eq :
      IsClosed (LinearMap.range (realDual Ψ : StrongDual ℂ X →ₗ[ℝ] StrongDual ℂ X) :
        Set (StrongDual ℂ X)) ↔
      IsClosed (LinearMap.range (P : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X) :
        Set (StrongDual ℝ X)) := by
    let e := (realFunctionalEquiv X).toHomeomorph
    have himg : e '' (LinearMap.range (realDual Ψ : StrongDual ℂ X →ₗ[ℝ] StrongDual ℂ X) :
        Set (StrongDual ℂ X)) =
        (LinearMap.range (P : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X) :
          Set (StrongDual ℝ X)) := by
      ext xr'
      simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        e, LinearIsometryEquiv.coe_toHomeomorph]
      constructor
      · rintro ⟨y', ⟨w', rfl⟩, rfl⟩
        refine ⟨realFunctionalEquiv X w', ?_⟩
        have h := DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Ψ) w'
        simpa [P] using h.symm
      · rintro ⟨wr', rfl⟩
        refine ⟨realDual Ψ ((realFunctionalEquiv X).symm wr'),
          ⟨(realFunctionalEquiv X).symm wr', rfl⟩, ?_⟩
        have h := DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Ψ)
          ((realFunctionalEquiv X).symm wr')
        simpa [P] using h
    rw [← e.isClosed_image, himg]
  rw [surjective_iff_precomp_injective_and_isClosed_range Ψ, ← hinj_eq, ← hclosed_eq,
    boundedBelow_iff_injective_and_isClosed_range (realDual Ψ)]

/-- **Theorem 4.3 (iv, part 1)**: `σ_{ap}(Φ) = σ_{sur}(Φ^*)`. -/
theorem realApproxPointSpectrum_realDual [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realApproxPointSpectrum (realDual Φ) = realSurjectiveSpectrum Φ := by
  ext z
  simp only [realApproxPointSpectrum, realSurjectiveSpectrum, mem_ofPred_eq,
    ← realDual_sub_smul_id, not_iff_not]
  exact (surjective_iff_realDual_boundedBelow (Φ - z • ContinuousLinearMap.id ℝ X)).symm

/-- **Theorem 4.3 (iv, part 2)**: `σ_{sur}(Φ) = σ_{ap}(Φ^*)`. -/
theorem realSurjectiveSpectrum_realDual [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realSurjectiveSpectrum (realDual Φ) = realApproxPointSpectrum Φ := by
  ext z
  simp only [realSurjectiveSpectrum, realApproxPointSpectrum, mem_ofPred_eq,
    ← realDual_sub_smul_id, not_iff_not]
  let Ψ := Φ - z • ContinuousLinearMap.id ℝ X
  let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ Ψ
  have hsurj_P : Function.Surjective (realDual Ψ) ↔ Function.Surjective P := by
    have hcomp : (realFunctionalEquiv X : StrongDual ℂ X → StrongDual ℝ X) ∘ realDual Ψ =
        P ∘ realFunctionalEquiv X := by
      ext y' x
      exact DFunLike.congr_fun
        (DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Ψ) y') x
    constructor
    · intro h yr'
      obtain ⟨y', hy'⟩ := h ((realFunctionalEquiv X).symm yr')
      refine ⟨realFunctionalEquiv X y', ?_⟩
      have h1 := congrFun hcomp y'
      simp only [Function.comp_apply, hy', LinearIsometryEquiv.apply_symm_apply] at h1
      exact h1.symm
    · intro h y'
      obtain ⟨xr', hxr'⟩ := h (realFunctionalEquiv X y')
      refine ⟨(realFunctionalEquiv X).symm xr', ?_⟩
      apply (realFunctionalEquiv X).injective
      have h1 := congrFun hcomp ((realFunctionalEquiv X).symm xr')
      simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h1
      exact h1.trans hxr'
  have hP_iff : Function.Surjective P ↔
      ∃ c > (0 : ℝ), ∀ x : X, c * ‖x‖ ≤ ‖Ψ x‖ := by
    constructor
    · intro hP_surj
      have hrd_surj : Function.Surjective (realDual Ψ) := hsurj_P.mpr hP_surj
      obtain ⟨c, hc_pos, hc_bound⟩ :=
        (surjective_iff_realDual_boundedBelow (realDual Ψ)).mp hrd_surj
      refine ⟨c, hc_pos, fun x ↦ ?_⟩
      let J := NormedSpace.inclusionInDoubleDual ℂ X
      have hJ_norm : ∀ v : X, ‖J v‖ = ‖v‖ := by
        intro v
        refine le_antisymm (NormedSpace.double_dual_bound ℂ X v) ?_
        by_cases hv : v = 0
        · simp [hv]
        · obtain ⟨x', hx'_norm, hx'_apply⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
          calc ‖v‖ = ‖(‖v‖ : ℂ)‖ := by simp
            _ = ‖x' v‖ := (congrArg norm hx'_apply).symm
            _ = ‖J v x'‖ := rfl
            _ ≤ ‖J v‖ * ‖x'‖ := (J v).le_opNorm x'
            _ = ‖J v‖ := by rw [hx'_norm, mul_one]
      have hJΨx : realDual (realDual Ψ) (J x) = J (Ψ x) := by
        ext x'
        apply Complex.ext
        · have h1 := re_realDual_apply (realDual Ψ) (J x) x'
          have h2 := re_realDual_apply Ψ x' x
          simp [J, NormedSpace.dual_def]
        · have h1 := re_realDual_apply (realDual Ψ) (J x) (Complex.I • x')
          have h2 := re_realDual_apply Ψ (Complex.I • x') x
          have hlin : J x (realDual Ψ (Complex.I • x')) = realDual Ψ (Complex.I • x') x := rfl
          have hlin2 : realDual (realDual Ψ) (J x) (Complex.I • x') =
              Complex.I * realDual (realDual Ψ) (J x) x' := map_smul _ Complex.I x'
          rw [hlin2, hlin] at h1
          have h3 : ((Complex.I • x') (Ψ x)).re = (Complex.I * x' (Ψ x)).re := rfl
          have h4 := h1.trans (h2.trans h3)
          simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
            neg_inj] at h4
          exact h4
      have h1 := hc_bound (J x)
      rw [hJ_norm x, hJΨx, hJ_norm (Ψ x)] at h1
      exact h1
    · rintro ⟨c, hc_pos, hc_bound⟩
      have hinj : Function.Injective Ψ :=
        ((boundedBelow_iff_injective_and_isClosed_range Ψ).mp ⟨c, hc_pos, hc_bound⟩).1
      let R : Submodule ℝ X := LinearMap.range (Ψ : X →ₗ[ℝ] X)
      let e : X ≃ₗ[ℝ] R := LinearEquiv.ofInjective (Ψ : X →ₗ[ℝ] X) hinj
      intro xr'
      let g_lin : R →ₗ[ℝ] ℝ := (xr' : X →ₗ[ℝ] ℝ).comp e.symm.toLinearMap
      have hg_bound : ∀ y : R, ‖g_lin y‖ ≤ (‖xr'‖ / c) * ‖y‖ := by
        intro y
        have hy : Ψ (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
        have h1 : ‖g_lin y‖ ≤ ‖xr'‖ * ‖e.symm y‖ := xr'.le_opNorm (e.symm y)
        have h2 : ‖e.symm y‖ ≤ ‖y‖ / c := by
          rw [le_div_iff₀ hc_pos, mul_comm]
          change c * ‖e.symm y‖ ≤ ‖y.1‖
          rw [← hy]
          exact hc_bound (e.symm y)
        calc ‖g_lin y‖ ≤ ‖xr'‖ * ‖e.symm y‖ := h1
          _ ≤ ‖xr'‖ * (‖y‖ / c) := mul_le_mul_of_nonneg_left h2 (norm_nonneg xr')
          _ = (‖xr'‖ / c) * ‖y‖ := by ring
      let g : StrongDual ℝ R := g_lin.mkContinuous (‖xr'‖ / c) hg_bound
      obtain ⟨yr', hyr', _⟩ := exists_extension_norm_eq R g
      refine ⟨yr', ?_⟩
      ext x
      have hex : e x = ⟨Ψ x, ⟨x, rfl⟩⟩ := rfl
      have hsymm : e.symm ⟨Ψ x, ⟨x, rfl⟩⟩ = x := by
        rw [← hex]
        exact e.symm_apply_apply x
      calc P yr' x = yr' (Ψ x) := rfl
        _ = g ⟨Ψ x, ⟨x, rfl⟩⟩ := hyr' ⟨Ψ x, ⟨x, rfl⟩⟩
        _ = xr' (e.symm ⟨Ψ x, ⟨x, rfl⟩⟩) := rfl
        _ = xr' x := by rw [hsymm]
  exact hsurj_P.trans hP_iff

/-- **Theorem 4.3 (iv, part 3)**: `σ(Φ^*) = σ(Φ)`. -/
theorem realSpectrum_realDual [CompleteSpace X] (Φ : X →L[ℝ] X) :
    realSpectrum (realDual Φ) = realSpectrum Φ := by
  rw [realSpectrum_eq_approx_union_surjective, realSpectrum_eq_approx_union_surjective,
    realApproxPointSpectrum_realDual, realSurjectiveSpectrum_realDual, union_comm]

/-- **Theorem 4.3 (iii, part 1)**: `σ_{ap}(Φ)` is closed in `ℂ`. -/
theorem isClosed_realApproxPointSpectrum (Φ : X →L[ℝ] X) :
    IsClosed (realApproxPointSpectrum Φ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [realApproxPointSpectrum, mem_compl_iff, mem_ofPred_eq, not_not] at hz
  obtain ⟨c, hc_pos, hc_bound⟩ := hz
  refine ⟨c / 2, half_pos hc_pos, fun w hw ↦ ?_⟩
  simp only [realApproxPointSpectrum, mem_compl_iff, mem_ofPred_eq, not_not]
  refine ⟨c / 2, half_pos hc_pos, fun x ↦ ?_⟩
  have hdiff : (Φ - z • ContinuousLinearMap.id ℝ X) x =
      (Φ - w • ContinuousLinearMap.id ℝ X) x + (w - z) • x := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
    abel
  have htri : ‖(Φ - z • ContinuousLinearMap.id ℝ X) x‖ ≤
      ‖(Φ - w • ContinuousLinearMap.id ℝ X) x‖ + ‖w - z‖ * ‖x‖ := by
    rw [hdiff]
    calc ‖(Φ - w • ContinuousLinearMap.id ℝ X) x + (w - z) • x‖
        ≤ ‖(Φ - w • ContinuousLinearMap.id ℝ X) x‖ + ‖(w - z) • x‖ := norm_add_le _ _
      _ = ‖(Φ - w • ContinuousLinearMap.id ℝ X) x‖ + ‖w - z‖ * ‖x‖ := by rw [norm_smul]
  have hwz : ‖w - z‖ < c / 2 := by simpa [dist_eq_norm] using hw
  have hmul : ‖w - z‖ * ‖x‖ ≤ (c / 2) * ‖x‖ :=
    mul_le_mul_of_nonneg_right hwz.le (norm_nonneg x)
  linarith [hc_bound x]

/-- **Theorem 4.3 (iii, part 2)**: On a complex Banach space `X`, `σ_{sur}(Φ)` is closed in `ℂ`. -/
theorem isClosed_realSurjectiveSpectrum [CompleteSpace X] (Φ : X →L[ℝ] X) :
    IsClosed (realSurjectiveSpectrum Φ) := by
  rw [← realApproxPointSpectrum_realDual]
  exact isClosed_realApproxPointSpectrum (realDual Φ)

/-- **Theorem 4.3 (iii, part 3)**: On a complex Banach space `X`, `σ(Φ)` is closed in `ℂ`. -/
theorem isClosed_realSpectrum [CompleteSpace X] (Φ : X →L[ℝ] X) :
    IsClosed (realSpectrum Φ) := by
  rw [realSpectrum_eq_approx_union_surjective]
  exact (isClosed_realApproxPointSpectrum Φ).union (isClosed_realSurjectiveSpectrum Φ)

/-- **Theorem 4.3 (iii, part 4)**: `σ_{ap}(Φ)` is compact in `ℂ`. -/
theorem isCompact_realApproxPointSpectrum [CompleteSpace X] (Φ : X →L[ℝ] X) :
    IsCompact (realApproxPointSpectrum Φ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_realApproxPointSpectrum Φ)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := ‖Φ‖)).subset
      ((realApproxPointSpectrum_subset_realSpectrum Φ).trans
        (realSpectrum_subset_closedBall Φ)))

/-- **Theorem 4.3 (iii, part 5)**: `σ_{sur}(Φ)` is compact in `ℂ`. -/
theorem isCompact_realSurjectiveSpectrum [CompleteSpace X] (Φ : X →L[ℝ] X) :
    IsCompact (realSurjectiveSpectrum Φ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_realSurjectiveSpectrum Φ)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := ‖Φ‖)).subset
      ((realSurjectiveSpectrum_subset_realSpectrum Φ).trans
        (realSpectrum_subset_closedBall Φ)))

/-- **Theorem 4.3 (iii, part 6)**: `σ(Φ)` is compact in `ℂ`. -/
theorem isCompact_realSpectrum [CompleteSpace X] (Φ : X →L[ℝ] X) :
    IsCompact (realSpectrum Φ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_realSpectrum Φ)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := ‖Φ‖)).subset
      (realSpectrum_subset_closedBall Φ))

private lemma frontier_realSpectrum_subset_approx [CompleteSpace X] (Φ : X →L[ℝ] X) :
    frontier (realSpectrum Φ) ⊆ realApproxPointSpectrum Φ := by
  intro z hz
  rw [frontier_eq_closure_inter_closure, (isClosed_realSpectrum Φ).closure_eq] at hz
  have hz_spec : z ∈ realSpectrum Φ := hz.1
  have hz_compl : z ∈ closure (realSpectrum Φ)ᶜ := hz.2
  rw [mem_closure_iff_seq_limit] at hz_compl
  obtain ⟨u, hu_mem, hu_lim⟩ := hz_compl
  let R : ℕ → X ≃L[ℝ] X := fun n ↦ (realResolventEquiv Φ (hu_mem n)).symm
  have hunbounded : ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, ‖(R n : X →L[ℝ] X)‖ ≤ M := by
    rintro ⟨M, hM_pos, hM_bound⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim (1 / (2 * M)) (by positivity)
    let n := N
    have hdist : ‖u n - z‖ < 1 / (2 * M) := by simpa [dist_eq_norm] using hN n le_rfl
    let E : X →L[ℝ] X := ((u n - z) • ContinuousLinearMap.id ℝ X).comp (R n : X →L[ℝ] X)
    have hE_norm : ‖E‖ < 1 := by
      have h1 : ‖E‖ ≤ ‖(u n - z) • ContinuousLinearMap.id ℝ X‖ * ‖(R n : X →L[ℝ] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖(u n - z) • ContinuousLinearMap.id ℝ X‖ ≤ ‖u n - z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        change ‖(u n - z) • x‖ ≤ ‖u n - z‖ * ‖x‖
        rw [norm_smul]
      calc ‖E‖ ≤ ‖(u n - z) • ContinuousLinearMap.id ℝ X‖ * ‖(R n : X →L[ℝ] X)‖ := h1
        _ ≤ ‖u n - z‖ * M :=
            mul_le_mul h2 (hM_bound n) (norm_nonneg _) (norm_nonneg _)
        _ < (1 / (2 * M)) * M := mul_lt_mul_of_pos_right hdist hM_pos
        _ = 1 / 2 := by field_simp [hM_pos.ne']
        _ < 1 := by norm_num
    let U : (X →L[ℝ] X)ˣ := Units.oneSub (-E) (by simpa using hE_norm)
    have hU_eq : (U : X →L[ℝ] X) = 1 + E := by
      have h : (U : X →L[ℝ] X) = 1 - (-E) := rfl
      rw [h, sub_neg_eq_add]
    have hfac : (Φ - z • ContinuousLinearMap.id ℝ X).comp (R n : X →L[ℝ] X) =
        (U : X →L[ℝ] X) := by
      ext x
      rw [hU_eq]
      have hRinv : (Φ - u n • ContinuousLinearMap.id ℝ X) ((R n : X →L[ℝ] X) x) = x := by
        change (realResolventEquiv Φ (hu_mem n)) ((realResolventEquiv Φ (hu_mem n)).symm x) = x
        exact (realResolventEquiv Φ (hu_mem n)).apply_symm_apply x
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, add_apply, one_apply_eq_self, E] at hRinv ⊢
      calc Φ ((R n : X →L[ℝ] X) x) - z • ((R n : X →L[ℝ] X) x)
          = (Φ ((R n : X →L[ℝ] X) x) - u n • ((R n : X →L[ℝ] X) x)) +
              (u n - z) • ((R n : X →L[ℝ] X) x) := by
            rw [sub_smul]
            abel_nf
        _ = x + (u n - z) • ((R n : X →L[ℝ] X) x) := by rw [hRinv]
    have hbij_U : Function.Bijective (U : X →L[ℝ] X) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨(↑U⁻¹ : X →L[ℝ] X), DFunLike.congr_fun U.inv_mul, DFunLike.congr_fun U.mul_inv⟩
    have hbij_comp : Function.Bijective
        ((Φ - z • ContinuousLinearMap.id ℝ X).comp (R n : X →L[ℝ] X)) := by
      rw [hfac]
      exact hbij_U
    have hbij_z : Function.Bijective (Φ - z • ContinuousLinearMap.id ℝ X) := by
      have h1 := Function.Bijective.of_comp_iff (Φ - z • ContinuousLinearMap.id ℝ X) (R n).bijective
      exact h1.mp hbij_comp
    exact hz_spec hbij_z
  by_contra hnot_ap
  simp only [realApproxPointSpectrum, mem_ofPred_eq, not_not] at hnot_ap
  obtain ⟨c, hc_pos, hc_bound⟩ := hnot_ap
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu_lim (c / 2) (half_pos hc_pos)
  have h_tail : ∀ n ≥ N₀, ‖(R n : X →L[ℝ] X)‖ ≤ 2 / c := by
    intro n hn
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    set y := (R n : X →L[ℝ] X) x
    have hRinv : (Φ - u n • ContinuousLinearMap.id ℝ X) y = x := by
      change (realResolventEquiv Φ (hu_mem n)) ((realResolventEquiv Φ (hu_mem n)).symm x) = x
      exact (realResolventEquiv Φ (hu_mem n)).apply_symm_apply x
    have hdiff : (Φ - z • ContinuousLinearMap.id ℝ X) y = x + (u n - z) • y := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul] at hRinv ⊢
      rw [← hRinv]
      abel_nf
    have hle1 : c * ‖y‖ ≤ ‖x‖ + ‖u n - z‖ * ‖y‖ := by
      calc c * ‖y‖ ≤ ‖(Φ - z • ContinuousLinearMap.id ℝ X) y‖ := hc_bound y
        _ = ‖x + (u n - z) • y‖ := by rw [hdiff]
        _ ≤ ‖x‖ + ‖(u n - z) • y‖ := norm_add_le _ _
        _ = ‖x‖ + ‖u n - z‖ * ‖y‖ := by rw [norm_smul]
    have hdist : ‖u n - z‖ ≤ c / 2 := le_of_lt (by simpa [dist_eq_norm] using hN₀ n hn)
    have hle2 : ‖u n - z‖ * ‖y‖ ≤ (c / 2) * ‖y‖ :=
      mul_le_mul_of_nonneg_right hdist (norm_nonneg y)
    have hhalf : (c / 2) * ‖y‖ ≤ ‖x‖ := by linarith
    calc ‖y‖ = (2 / c) * ((c / 2) * ‖y‖) := by field_simp [hc_pos.ne']
      _ ≤ (2 / c) * ‖x‖ := mul_le_mul_of_nonneg_left hhalf (by positivity)
  let M : ℝ := max (2 / c)
    ((∑ k ∈ Finset.range N₀, ‖(R k : X →L[ℝ] X)‖) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine hunbounded ⟨M, hM_pos, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (h_tail n hn).trans (le_max_left _ _)
  · push Not at hn
    have hle : ‖(R n : X →L[ℝ] X)‖ ≤ ∑ k ∈ Finset.range N₀, ‖(R k : X →L[ℝ] X)‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (R k : X →L[ℝ] X)) (Finset.mem_range.mpr hn)
    linarith [le_max_right (2 / c)
      ((∑ k ∈ Finset.range N₀, ‖(R k : X →L[ℝ] X)‖) + 1)]

/-- **Theorem 4.3 (v)**: On a complex Banach space `X`, `∂σ(Φ) ⊆ σ_{ap}(Φ) ∩ σ_{sur}(Φ)`. -/
theorem frontier_realSpectrum_subset [CompleteSpace X] (Φ : X →L[ℝ] X) :
    frontier (realSpectrum Φ) ⊆ realApproxPointSpectrum Φ ∩ realSurjectiveSpectrum Φ := by
  refine subset_inter (frontier_realSpectrum_subset_approx Φ) ?_
  rw [← realSpectrum_realDual Φ, ← realApproxPointSpectrum_realDual Φ]
  exact frontier_realSpectrum_subset_approx (realDual Φ)

end SpectralProperties

/-! ### Theorem 4.4: Circular symmetry of the spectrum of an antilinear operator -/

section AntilinearSpectrumSymmetry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma antilinear_sub_exp_mul_conj (A : X →L⋆[ℂ] X) (z : ℂ) (θ : ℝ) (x : X) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let v : ℂ := Complex.exp (((-(θ / 2)) : ℝ) * Complex.I)
    (antilinearToReal A - (u * z) • ContinuousLinearMap.id ℝ X) (v • x) =
      conj v • (antilinearToReal A - z • ContinuousLinearMap.id ℝ X) x := by
  intro u v
  have hv_conj : conj v = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [v]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have huv : u * v = conj v := by
    rw [hv_conj]
    dsimp only [u, v]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, antilinearToReal_apply,
    map_smulₛₗ, smul_sub]
  congr 1
  calc (u * z) • (v • x) = ((u * v) * z) • x := by
        rw [smul_smul]
        congr 1
        ring
    _ = (conj v * z) • x := by rw [huv]
    _ = conj v • (z • x) := by rw [smul_smul]

/-- **Theorem 4.4 (i)**: For a continuous antilinear operator `A : X →L⋆[ℂ] X`, the point spectrum
`σ_p(A)` is circularly symmetric: if `λ ∈ σ_p(A)`, then `e^{iθ} λ ∈ σ_p(A)` for all `θ ∈ ℝ`. -/
theorem exp_mul_mem_realPointSpectrum (A : X →L⋆[ℂ] X) {z : ℂ}
    (hz : z ∈ realPointSpectrum (antilinearToReal A)) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ realPointSpectrum (antilinearToReal A) := by
  simp only [realPointSpectrum, mem_ofPred_eq, injective_iff_map_eq_zero, not_forall] at hz ⊢
  obtain ⟨x, hx_eq, hx_ne⟩ := hz
  let v : ℂ := Complex.exp (((-(θ / 2)) : ℝ) * Complex.I)
  have hv_ne : v ≠ 0 := Complex.exp_ne_zero _
  refine ⟨v • x, ?_, smul_ne_zero hv_ne hx_ne⟩
  rw [antilinear_sub_exp_mul_conj, hx_eq, smul_zero]

/-- **Theorem 4.4 (ii)**: The approximate point spectrum `σ_{ap}(A)` of an antilinear operator is
circularly symmetric. -/
theorem exp_mul_mem_realApproxPointSpectrum (A : X →L⋆[ℂ] X) {z : ℂ}
    (hz : z ∈ realApproxPointSpectrum (antilinearToReal A)) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ realApproxPointSpectrum (antilinearToReal A) := by
  intro ⟨c, hc_pos, hc_bound⟩
  apply hz
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  let v : ℂ := Complex.exp (((-(θ / 2)) : ℝ) * Complex.I)
  have hv_norm : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(θ / 2))
  have h1 := hc_bound (v • x)
  rw [antilinear_sub_exp_mul_conj] at h1
  change c * ‖v • x‖ ≤ ‖conj v • (antilinearToReal A - z • ContinuousLinearMap.id ℝ X) x‖ at h1
  rw [norm_smul, norm_smul] at h1
  simp only [RCLike.norm_conj, hv_norm, one_mul] at h1
  exact h1

/-- **Theorem 4.4 (iii)**: The surjective spectrum `σ_{sur}(A)` of an antilinear operator is
circularly symmetric. -/
theorem exp_mul_mem_realSurjectiveSpectrum (A : X →L⋆[ℂ] X) {z : ℂ}
    (hz : z ∈ realSurjectiveSpectrum (antilinearToReal A)) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ realSurjectiveSpectrum (antilinearToReal A) := by
  intro hsurj
  apply hz
  intro y
  let v : ℂ := Complex.exp (((-(θ / 2)) : ℝ) * Complex.I)
  have hv_ne : v ≠ 0 := Complex.exp_ne_zero _
  have hcv_ne : conj v ≠ 0 := star_ne_zero.mpr hv_ne
  obtain ⟨w, hw⟩ := hsurj (conj v • y)
  refine ⟨v⁻¹ • w, ?_⟩
  have h1 := antilinear_sub_exp_mul_conj A z θ (v⁻¹ • w)
  dsimp only at h1
  rw [smul_inv_smul₀ hv_ne, hw] at h1
  exact smul_right_injective X hcv_ne h1.symm

/-- **Theorem 4.4 (iv)**: The spectrum `σ(A)` of an antilinear operator is circularly
symmetric. -/
theorem exp_mul_mem_realSpectrum (A : X →L⋆[ℂ] X) {z : ℂ}
    (hz : z ∈ realSpectrum (antilinearToReal A)) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * z ∈ realSpectrum (antilinearToReal A) := by
  rw [realSpectrum_eq_point_union_surjective] at hz ⊢
  rcases hz with hzp | hzsur
  · exact Or.inl (exp_mul_mem_realPointSpectrum A hzp θ)
  · exact Or.inr (exp_mul_mem_realSurjectiveSpectrum A hzsur θ)

end AntilinearSpectrumSymmetry

end Papers.arxiv_2508_04347


