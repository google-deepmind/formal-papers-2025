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

public import Papers.arxiv_2508_04347.BanachNumericalRange
public import PaperLib.Analysis.InnerProductSpace.NumericalRange

import PaperLib.Analysis.NormedSpace.KadetsRenorming
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hilbert-Space Adjoints, Disk Inclusion, and Convexity of the Numerical Range

This module formalizes the first half of Section 6 of Damian Kołaczek and Vladimir Müller, *Real
linear operators and numerical ranges* (`arXiv:2508.04347v1`), establishing the Hilbert-space
adjoint and spectral conjugation relations, the equivalence between the Hilbert-space and
Banach-space numerical ranges, the Hilbert-space disk inclusion theorem, and the main convexity
theorem (`W(Φ)` is convex whenever `dim_ℂ H ≥ 2`).

## Main declarations

* `Papers.«arxiv-2508.04347».hilbertAntilinearAdjoint`,
  `Papers.«arxiv-2508.04347».hilbertRealAdjoint`: the Hilbert-space adjoint `Φ^* = T^* + A^*` of a
  continuous real-linear operator `Φ = T + A` on a complex Hilbert space `H`.
* `Papers.«arxiv-2508.04347».realSpectrum_hilbertRealAdjoint`,
  `Papers.«arxiv-2508.04347».realApproxPointSpectrum_hilbertRealAdjoint`,
  `Papers.«arxiv-2508.04347».realSurjectiveSpectrum_hilbertRealAdjoint`: spectral conjugation laws
  `σ(Φ^*) = star '' σ(Φ)`, `σ_{ap}(Φ^*) = star '' σ_{sur}(Φ)`, and
  `σ_{sur}(Φ^*) = star '' σ_{ap}(Φ)`.
* `Papers.«arxiv-2508.04347».hilbertNumericalRange`,
  `Papers.«arxiv-2508.04347».hilbertNumericalRadius` (**Definition 6.1**): the Hilbert-space
  numerical range `W(Φ) = {⟪x, Φ x⟫_ℂ | ‖x‖ = 1}` and numerical radius `w(Φ)`.
* `Papers.«arxiv-2508.04347».hilbertNumericalRange_eq_banachNumericalRange`: coincidence of the
  Hilbert-space and Banach-space numerical ranges on a complex Hilbert space.
* `Papers.«arxiv-2508.04347».closedBall_subset_hilbertNumericalRange_add` (**Theorem 6.2**):
  disk inclusion `{z ∈ ℂ | ‖z - ⟪x, T x⟫_ℂ‖ ≤ ‖⟪x, A x⟫_ℂ‖} ⊆ W(T + A)` for `2 ≤ Module.rank ℂ H`.
* `Papers.«arxiv-2508.04347».hilbertNumericalRange_add_eq_iUnion_closedBall`,
  `Papers.«arxiv-2508.04347».hilbertNumericalRange_add_smul_subset`,
  `Papers.«arxiv-2508.04347».hilbertNumericalRange_subset_hilbertNumericalRange_add`
  (**Corollary 6.3**): disk-union characterization and monotonicity `W(T + α • A) ⊆ W(T + β • A)`.
* `Papers.«arxiv-2508.04347».convex_hilbertNumericalRange` (**Theorem 6.4**): convexity of `W(Φ)`
  for any continuous real-linear operator `Φ : H →L[ℝ] H` when `2 ≤ Module.rank ℂ H`.

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Section 6):
  - Hilbert-space adjoint & spectral conjugation (lines 894–908 & 1361–1366):
    `hilbertAntilinearAdjoint`, `hilbertRealAdjoint`, `realSpectrum_hilbertRealAdjoint`,
    `realApproxPointSpectrum_hilbertRealAdjoint`, `realSurjectiveSpectrum_hilbertRealAdjoint`.
  - Definition 6.1: `hilbertNumericalRange`, `hilbertNumericalRadius`.
  - Theorem 6.2 (`main.tex:926-931`): `closedBall_subset_hilbertNumericalRange_add`.
  - Corollary 6.3 (`main.tex:971-983`): `hilbertNumericalRange_add_eq_iUnion_closedBall`,
    `hilbertNumericalRange_add_smul_subset`,
    `hilbertNumericalRange_subset_hilbertNumericalRange_add`.
  - Theorem 6.4 (`main.tex:1009-1012`): `convex_hilbertNumericalRange`.
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Interval Real

/-! ### Hilbert-space adjoints and spectral conjugation -/

section HilbertAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space antilinear adjoint `A^* : H →L⋆[ℂ] H` of a continuous antilinear operator
`A : H →L⋆[ℂ] H`, characterized by `⟪x, A^* y⟫_ℂ = ⟪y, A x⟫_ℂ` for all `x, y : H`. -/
noncomputable def hilbertAntilinearAdjoint (A : H →L⋆[ℂ] H) : H →L⋆[ℂ] H :=
  let raw (y : H) : H := (InnerProductSpace.toDual ℂ H).symm
    { toLinearMap :=
        { toFun := fun x ↦ inner ℂ (A x) y
          map_add' := fun x₁ x₂ ↦ by rw [map_add, inner_add_left]
          map_smul' := fun c x ↦ by
            simp only [map_smulₛₗ, inner_smul_left, starRingEnd_self_apply,
              RingHom.id_apply, smul_eq_mul] }
      cont := A.continuous.inner continuous_const }
  have hraw_inner (x y : H) : inner ℂ x (raw y) = inner ℂ y (A x) := by
    have h1 : inner ℂ (raw y) x = inner ℂ (A x) y := by
      dsimp only [raw]
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    rw [← inner_conj_symm, h1, inner_conj_symm]
  have hraw_norm (y : H) : ‖raw y‖ ≤ ‖A‖ * ‖y‖ := by
    by_cases hy : raw y = 0
    · rw [hy, norm_zero]
      positivity
    · have hpos : 0 < ‖raw y‖ := norm_pos_iff.mpr hy
      have hsq : ‖raw y‖ ^ 2 ≤ ‖A‖ * ‖y‖ * ‖raw y‖ := by
        have hre : (inner ℂ (raw y) (raw y)).re = ‖raw y‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        calc ‖raw y‖ ^ 2
            = (inner ℂ (raw y) (raw y)).re := hre.symm
          _ = (inner ℂ y (A (raw y))).re := by rw [hraw_inner]
          _ ≤ ‖inner ℂ y (A (raw y))‖ := Complex.re_le_norm _
          _ ≤ ‖y‖ * ‖A (raw y)‖ := norm_inner_le_norm _ _
          _ ≤ ‖y‖ * (‖A‖ * ‖raw y‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ * ‖y‖ * ‖raw y‖ := by ring
      nlinarith
  LinearMap.mkContinuous
    { toFun := raw
      map_add' := fun y₁ y₂ ↦ by
        refine ext_inner_left ℂ fun x ↦ ?_
        rw [inner_add_right, hraw_inner, hraw_inner, hraw_inner, inner_add_left]
      map_smul' := fun c y ↦ by
        refine ext_inner_left ℂ fun x ↦ ?_
        rw [inner_smul_right, hraw_inner, hraw_inner, inner_smul_left] }
    ‖A‖ hraw_norm

@[simp]
lemma inner_hilbertAntilinearAdjoint_right (A : H →L⋆[ℂ] H) (x y : H) :
    inner ℂ x (hilbertAntilinearAdjoint A y) = inner ℂ y (A x) := by
  have h1 : inner ℂ (hilbertAntilinearAdjoint A y) x = inner ℂ (A x) y := by
    change inner ℂ ((InnerProductSpace.toDual ℂ H).symm
      { toLinearMap := { toFun := fun z ↦ inner ℂ (A z) y, map_add' := _, map_smul' := _ },
        cont := _ }) x = inner ℂ (A x) y
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← inner_conj_symm, h1, inner_conj_symm]

@[simp]
lemma inner_hilbertAntilinearAdjoint_left (A : H →L⋆[ℂ] H) (x y : H) :
    inner ℂ (hilbertAntilinearAdjoint A x) y = inner ℂ (A y) x := by
  rw [← inner_conj_symm, inner_hilbertAntilinearAdjoint_right, inner_conj_symm]

@[simp]
lemma hilbertAntilinearAdjoint_zero :
    hilbertAntilinearAdjoint (0 : H →L⋆[ℂ] H) = 0 := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  simp

@[simp]
lemma hilbertAntilinearAdjoint_hilbertAntilinearAdjoint (A : H →L⋆[ℂ] H) :
    hilbertAntilinearAdjoint (hilbertAntilinearAdjoint A) = A := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [inner_hilbertAntilinearAdjoint_right, inner_hilbertAntilinearAdjoint_right]

/-- The Hilbert-space adjoint `Φ^* = T^* + A^* : H →L[ℝ] H` of a continuous real-linear operator
`Φ = T + A` on a complex Hilbert space `H`. -/
noncomputable def hilbertRealAdjoint (Φ : H →L[ℝ] H) : H →L[ℝ] H :=
  (ContinuousLinearMap.adjoint Φ.complexLinearPart).restrictScalars ℝ +
    antilinearToReal (hilbertAntilinearAdjoint Φ.complexAntilinearPart)

lemma hilbertRealAdjoint_linear_add_antilinear (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H) :
    hilbertRealAdjoint (T.restrictScalars ℝ + antilinearToReal A) =
      (ContinuousLinearMap.adjoint T).restrictScalars ℝ +
        antilinearToReal (hilbertAntilinearAdjoint A) := by
  let Φ := T.restrictScalars ℝ + antilinearToReal A
  have huniq := (existsUnique_linear_add_antilinear Φ).unique
    (y₁ := (Φ.complexLinearPart, Φ.complexAntilinearPart))
    (y₂ := (T, A))
    (eq_complexLinearPart_add_complexAntilinearPart Φ) rfl
  have hT : Φ.complexLinearPart = T := (Prod.ext_iff.mp huniq).1
  have hA : Φ.complexAntilinearPart = A := (Prod.ext_iff.mp huniq).2
  change (ContinuousLinearMap.adjoint Φ.complexLinearPart).restrictScalars ℝ +
      antilinearToReal (hilbertAntilinearAdjoint Φ.complexAntilinearPart) =
    (ContinuousLinearMap.adjoint T).restrictScalars ℝ +
      antilinearToReal (hilbertAntilinearAdjoint A)
  rw [hT, hA]

@[simp]
lemma hilbertRealAdjoint_restrictScalars (T : H →L[ℂ] H) :
    hilbertRealAdjoint (T.restrictScalars ℝ) =
      (ContinuousLinearMap.adjoint T).restrictScalars ℝ := by
  have h := hilbertRealAdjoint_linear_add_antilinear T (0 : H →L⋆[ℂ] H)
  have h0 : antilinearToReal (0 : H →L⋆[ℂ] H) = 0 := by ext x; rfl
  simpa [h0] using h

@[simp]
lemma hilbertRealAdjoint_antilinearToReal (A : H →L⋆[ℂ] H) :
    hilbertRealAdjoint (antilinearToReal A) =
      antilinearToReal (hilbertAntilinearAdjoint A) := by
  have h := hilbertRealAdjoint_linear_add_antilinear (0 : H →L[ℂ] H) A
  simpa using h

@[simp]
lemma hilbertRealAdjoint_hilbertRealAdjoint (Φ : H →L[ℝ] H) :
    hilbertRealAdjoint (hilbertRealAdjoint Φ) = Φ := by
  have hdecomp := eq_complexLinearPart_add_complexAntilinearPart Φ
  conv_lhs => rw [hdecomp]
  rw [hilbertRealAdjoint_linear_add_antilinear, hilbertRealAdjoint_linear_add_antilinear,
    ContinuousLinearMap.adjoint_adjoint, hilbertAntilinearAdjoint_hilbertAntilinearAdjoint,
    ← hdecomp]

lemma hilbertRealAdjoint_add (Φ Ψ : H →L[ℝ] H) :
    hilbertRealAdjoint (Φ + Ψ) = hilbertRealAdjoint Φ + hilbertRealAdjoint Ψ := by
  have hΦ := eq_complexLinearPart_add_complexAntilinearPart Φ
  have hΨ := eq_complexLinearPart_add_complexAntilinearPart Ψ
  have hsum : Φ + Ψ =
      (Φ.complexLinearPart + Ψ.complexLinearPart).restrictScalars ℝ +
        antilinearToReal (Φ.complexAntilinearPart + Ψ.complexAntilinearPart) := by
    conv_lhs => rw [hΦ, hΨ]
    ext x
    change (Φ.complexLinearPart x + Φ.complexAntilinearPart x) +
        (Ψ.complexLinearPart x + Ψ.complexAntilinearPart x) =
      (Φ.complexLinearPart x + Ψ.complexLinearPart x) +
        (Φ.complexAntilinearPart x + Ψ.complexAntilinearPart x)
    abel
  rw [hsum, hilbertRealAdjoint_linear_add_antilinear, map_add]
  have hA_add : hilbertAntilinearAdjoint (Φ.complexAntilinearPart + Ψ.complexAntilinearPart) =
      hilbertAntilinearAdjoint Φ.complexAntilinearPart +
        hilbertAntilinearAdjoint Ψ.complexAntilinearPart := by
    ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    simp [inner_add_right]
  rw [hA_add]
  dsimp only [hilbertRealAdjoint]
  ext x
  change (ContinuousLinearMap.adjoint Φ.complexLinearPart x +
      ContinuousLinearMap.adjoint Ψ.complexLinearPart x) +
    (hilbertAntilinearAdjoint Φ.complexAntilinearPart x +
      hilbertAntilinearAdjoint Ψ.complexAntilinearPart x) =
    (ContinuousLinearMap.adjoint Φ.complexLinearPart x +
      hilbertAntilinearAdjoint Φ.complexAntilinearPart x) +
    (ContinuousLinearMap.adjoint Ψ.complexLinearPart x +
      hilbertAntilinearAdjoint Ψ.complexAntilinearPart x)
  abel

lemma hilbertRealAdjoint_sub (Φ Ψ : H →L[ℝ] H) :
    hilbertRealAdjoint (Φ - Ψ) = hilbertRealAdjoint Φ - hilbertRealAdjoint Ψ := by
  have h := hilbertRealAdjoint_add (Φ - Ψ) Ψ
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma hilbertRealAdjoint_smul_id (lam : ℂ) :
    hilbertRealAdjoint (lam • ContinuousLinearMap.id ℝ H) =
      (star lam) • ContinuousLinearMap.id ℝ H := by
  have heq : lam • ContinuousLinearMap.id ℝ H =
      (lam • ContinuousLinearMap.id ℂ H).restrictScalars ℝ := by
    ext x; rfl
  rw [heq, hilbertRealAdjoint_restrictScalars, map_smulₛₗ, ContinuousLinearMap.adjoint_id]
  ext x
  simp

end HilbertAdjoint

section HilbertAdjointSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma toDual_hilbertRealAdjoint (Φ : H →L[ℝ] H) (y : H) :
    InnerProductSpace.toDual ℂ H (hilbertRealAdjoint Φ y) =
      realDual Φ (InnerProductSpace.toDual ℂ H y) := by
  ext x
  rw [realDual_apply]
  change inner ℂ (ContinuousLinearMap.adjoint Φ.complexLinearPart y +
      hilbertAntilinearAdjoint Φ.complexAntilinearPart y) x =
    inner ℂ y (Φ.complexLinearPart x) + conj (inner ℂ y (Φ.complexAntilinearPart x))
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_hilbertAntilinearAdjoint_left]
  congr 1
  exact (inner_conj_symm _ _).symm

private lemma toDual_sub_smul_id (Φ : H →L[ℝ] H) (lam : ℂ) (y : H) :
    InnerProductSpace.toDual ℂ H ((hilbertRealAdjoint Φ - lam • ContinuousLinearMap.id ℝ H) y) =
      (realDual Φ - (star lam) • ContinuousLinearMap.id ℝ (StrongDual ℂ H))
        (InnerProductSpace.toDual ℂ H y) := by
  ext x
  change inner ℂ (hilbertRealAdjoint Φ y - lam • y) x =
    realDual Φ (InnerProductSpace.toDual ℂ H y) x - (star lam) * inner ℂ y x
  rw [inner_sub_left, inner_smul_left, Complex.star_def]
  congr 1
  exact DFunLike.congr_fun (toDual_hilbertRealAdjoint Φ y) x

/-- `‖Φ^*‖ = ‖Φ‖` for any continuous real-linear operator `Φ : H →L[ℝ] H`. -/
@[simp]
lemma norm_hilbertRealAdjoint (Φ : H →L[ℝ] H) : ‖hilbertRealAdjoint Φ‖ = ‖Φ‖ := by
  have h1 : ‖hilbertRealAdjoint Φ‖ = ‖realDual Φ‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      rw [← (InnerProductSpace.toDual ℂ H).norm_map, toDual_hilbertRealAdjoint]
      calc ‖realDual Φ (InnerProductSpace.toDual ℂ H y)‖
          ≤ ‖realDual Φ‖ * ‖InnerProductSpace.toDual ℂ H y‖ := (realDual Φ).le_opNorm _
        _ = ‖realDual Φ‖ * ‖y‖ := by rw [(InnerProductSpace.toDual ℂ H).norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f
      rw [← toDual_hilbertRealAdjoint, (InnerProductSpace.toDual ℂ H).norm_map,
        (InnerProductSpace.toDual ℂ H).norm_map]
      exact (hilbertRealAdjoint Φ).le_opNorm y
  rw [h1, norm_realDual]

private lemma mem_realApproxPointSpectrum_iff_not_injective_or_not_isClosed_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Φ : X →L[ℝ] X) (z : ℂ) :
    z ∈ realApproxPointSpectrum Φ ↔
      ¬ Function.Injective (Φ - z • ContinuousLinearMap.id ℝ X) ∨
      ¬ IsClosed (Set.range (Φ - z • ContinuousLinearMap.id ℝ X)) := by
  let Ψ := Φ - z • ContinuousLinearMap.id ℝ X
  change (¬ ∃ c > (0 : ℝ), ∀ x : X, c * ‖x‖ ≤ ‖Ψ x‖) ↔
    ¬ Function.Injective Ψ ∨ ¬ IsClosed (Set.range Ψ)
  rw [← not_and_or]
  refine not_congr ⟨?_, ?_⟩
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
      have h_cauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc_pos hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have h1 : c * ‖x m - x n‖ ≤ ‖u m - u n‖ := by
          calc c * ‖x m - x n‖ ≤ ‖Ψ (x m - x n)‖ := hc_bound (x m - x n)
            _ = ‖u m - u n‖ := by rw [map_sub, hx m, hx n]
        have h2 : ‖u m - u n‖ < c * ε := by
          simpa [dist_eq_norm] using hN m hm n hn
        exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hc_pos.le
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete h_cauchy
      have hy' : Tendsto (⇑Ψ ∘ x) atTop (𝓝 y) := by
        convert hy using 1
        ext n
        exact hx n
      exact ⟨x₀, tendsto_nhds_unique (Ψ.continuous.continuousAt.tendsto.comp hx₀) hy'⟩
  · rintro ⟨hinj, hclosed⟩
    have hclosed_lm : IsClosed (LinearMap.range (Ψ : X →ₗ[ℝ] X) : Set X) := hclosed
    obtain ⟨K, hK⟩ := Ψ.antilipschitz_of_injective_of_isClosed_range hinj hclosed_lm
    refine ⟨((K : ℝ) + 1)⁻¹, by positivity, fun x ↦ ?_⟩
    have hbound : ‖x‖ ≤ (K : ℝ) * ‖Ψ x‖ := Ψ.bound_of_antilipschitz hK x
    have hle : ‖x‖ ≤ ((K : ℝ) + 1) * ‖Ψ x‖ := by
      nlinarith [norm_nonneg (Ψ x)]
    calc ((K : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((K : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * ‖Ψ x‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖Ψ x‖ := inv_mul_cancel_left₀ (by positivity) _

/-- Spectral conjugation on complex Hilbert spaces: `σ_{ap}(Φ^*) = {z̄ : z ∈ σ_{sur}(Φ)}`. -/
theorem realApproxPointSpectrum_hilbertRealAdjoint (Φ : H →L[ℝ] H) :
    realApproxPointSpectrum (hilbertRealAdjoint Φ) = star '' realSurjectiveSpectrum Φ := by
  ext lam
  simp only [Set.mem_image, star_eq_iff_star_eq]
  constructor
  · intro hlam
    refine ⟨star lam, ?_, rfl⟩
    rw [← realApproxPointSpectrum_realDual]
    rw [mem_realApproxPointSpectrum_iff_not_injective_or_not_isClosed_range] at hlam ⊢
    have hcomm : (InnerProductSpace.toDual ℂ H : H → StrongDual ℂ H) ∘
        (hilbertRealAdjoint Φ - lam • ContinuousLinearMap.id ℝ H) =
        (realDual Φ - (star lam) • ContinuousLinearMap.id ℝ (StrongDual ℂ H)) ∘
          (InnerProductSpace.toDual ℂ H : H → StrongDual ℂ H) :=
      funext (toDual_sub_smul_id Φ lam)
    rcases hlam with hnot_inj | hnot_closed
    · left
      intro hinj
      apply hnot_inj
      have hcomp_inj : Function.Injective ((InnerProductSpace.toDual ℂ H : H → StrongDual ℂ H) ∘
          (hilbertRealAdjoint Φ - lam • ContinuousLinearMap.id ℝ H)) := by
        rw [hcomm]
        exact hinj.comp (InnerProductSpace.toDual ℂ H).injective
      exact Function.Injective.of_comp hcomp_inj
    · right
      intro hclosed
      apply hnot_closed
      have hpre := hclosed.preimage (InnerProductSpace.toDual ℂ H).continuous
      have hset : (InnerProductSpace.toDual ℂ H : H → StrongDual ℂ H) ⁻¹'
          Set.range (realDual Φ - (star lam) • ContinuousLinearMap.id ℝ (StrongDual ℂ H)) =
          Set.range (hilbertRealAdjoint Φ - lam • ContinuousLinearMap.id ℝ H) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_range]
        constructor
        · rintro ⟨g, hg⟩
          obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective g
          refine ⟨u, (InnerProductSpace.toDual ℂ H).injective ?_⟩
          have h := congrFun hcomm u
          simpa using h.trans hg
        · rintro ⟨u, rfl⟩
          refine ⟨InnerProductSpace.toDual ℂ H u, ?_⟩
          exact (congrFun hcomm u).symm
      rwa [hset] at hpre
  · rintro ⟨μ, hμ, hμ_eq⟩
    have hlam_eq : lam = star μ := (star_eq_iff_star_eq.mp hμ_eq).symm
    rw [hlam_eq]
    rw [← realApproxPointSpectrum_realDual] at hμ
    rw [mem_realApproxPointSpectrum_iff_not_injective_or_not_isClosed_range] at hμ ⊢
    have hcomm : (InnerProductSpace.toDual ℂ H : H → StrongDual ℂ H) ∘
        (hilbertRealAdjoint Φ - star μ • ContinuousLinearMap.id ℝ H) =
        (realDual Φ - μ • ContinuousLinearMap.id ℝ (StrongDual ℂ H)) ∘
          (InnerProductSpace.toDual ℂ H : H → StrongDual ℂ H) := by
      funext y
      have h := toDual_sub_smul_id Φ (star μ) y
      rwa [star_star] at h
    rcases hμ with hnot_inj | hnot_closed
    · left
      intro hinj
      apply hnot_inj
      intro f₁ f₂ hf
      obtain ⟨y₁, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f₁
      obtain ⟨y₂, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f₂
      have h1 := (congrFun hcomm y₁).trans (hf.trans (congrFun hcomm y₂).symm)
      exact congrArg (InnerProductSpace.toDual ℂ H)
        (hinj ((InnerProductSpace.toDual ℂ H).injective h1))
    · right
      intro hclosed
      apply hnot_closed
      have hset : Set.range (realDual Φ - μ • ContinuousLinearMap.id ℝ (StrongDual ℂ H)) =
          (InnerProductSpace.toDual ℂ H).symm ⁻¹'
            Set.range (hilbertRealAdjoint Φ - star μ • ContinuousLinearMap.id ℝ H) := by
        ext f
        obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f
        simp only [Set.mem_range, Set.mem_preimage, LinearIsometryEquiv.symm_apply_apply]
        constructor
        · rintro ⟨g, hg⟩
          obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective g
          refine ⟨u, (InnerProductSpace.toDual ℂ H).injective ?_⟩
          exact (congrFun hcomm u).trans hg
        · rintro ⟨u, rfl⟩
          exact ⟨InnerProductSpace.toDual ℂ H u, (congrFun hcomm u).symm⟩
      rw [hset]
      exact hclosed.preimage (InnerProductSpace.toDual ℂ H).symm.continuous

/-- Spectral conjugation on complex Hilbert spaces: `σ_{sur}(Φ^*) = {z̄ : z ∈ σ_{ap}(Φ)}`. -/
theorem realSurjectiveSpectrum_hilbertRealAdjoint (Φ : H →L[ℝ] H) :
    realSurjectiveSpectrum (hilbertRealAdjoint Φ) = star '' realApproxPointSpectrum Φ := by
  have h := realApproxPointSpectrum_hilbertRealAdjoint (hilbertRealAdjoint Φ)
  rw [hilbertRealAdjoint_hilbertRealAdjoint] at h
  ext lam
  simp only [Set.mem_image, star_eq_iff_star_eq]
  constructor
  · intro hlam
    refine ⟨star lam, ?_, rfl⟩
    rw [h]
    exact ⟨lam, hlam, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    rw [h] at hμ
    obtain ⟨z, hz, hz_eq⟩ := hμ
    rwa [← star_inj.mp hz_eq]

/-- Spectral conjugation on complex Hilbert spaces: `σ(Φ^*) = {z̄ : z ∈ σ(Φ)}`. -/
theorem realSpectrum_hilbertRealAdjoint (Φ : H →L[ℝ] H) :
    realSpectrum (hilbertRealAdjoint Φ) = star '' realSpectrum Φ := by
  rw [realSpectrum_eq_approx_union_surjective, realSpectrum_eq_approx_union_surjective,
    realApproxPointSpectrum_hilbertRealAdjoint, realSurjectiveSpectrum_hilbertRealAdjoint,
    Set.image_union, Set.union_comm]

end HilbertAdjointSpectrum

/-! ### Definition 6.1, Theorem 6.2, and Corollary 6.3 -/

section HilbertRangeAndDisk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Definition 6.1** (part 1): the numerical range `W(Φ) = {⟪x, Φ x⟫_ℂ : x ∈ H, ‖x‖ = 1}` of a
real-linear operator `Φ : H →L[ℝ] H` on a complex Hilbert space `H`. -/
@[expose] def hilbertNumericalRange (Φ : H →L[ℝ] H) : Set ℂ :=
  {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ inner ℂ x (Φ x) = z}

/-- **Definition 6.1** (part 2): the numerical radius `w(Φ) = sup {|λ| : λ ∈ W(Φ)}` of a
real-linear operator `Φ : H →L[ℝ] H` on a complex Hilbert space `H`. -/
noncomputable def hilbertNumericalRadius (Φ : H →L[ℝ] H) : ℝ :=
  sSup (norm '' hilbertNumericalRange Φ)

theorem hilbertNumericalRadius_def (Φ : H →L[ℝ] H) :
    hilbertNumericalRadius Φ = sSup (norm '' hilbertNumericalRange Φ) := by rfl

lemma mem_hilbertNumericalRange_iff {Φ : H →L[ℝ] H} {z : ℂ} :
    z ∈ hilbertNumericalRange Φ ↔ ∃ x : H, ‖x‖ = 1 ∧ inner ℂ x (Φ x) = z := by exact Iff.rfl

lemma inner_apply_self_mem_hilbertNumericalRange (Φ : H →L[ℝ] H) {x : H} (hx : ‖x‖ = 1) :
    inner ℂ x (Φ x) ∈ hilbertNumericalRange Φ := by exact ⟨x, hx, rfl⟩

lemma hilbertNumericalRange_restrictScalars_eq (T : H →L[ℂ] H) :
    hilbertNumericalRange (T.restrictScalars ℝ) = T.numericalRange := by
  ext z
  simp [hilbertNumericalRange, ContinuousLinearMap.mem_numericalRange_iff]

lemma hilbertNumericalRadius_restrictScalars_eq (T : H →L[ℂ] H) :
    hilbertNumericalRadius (T.restrictScalars ℝ) = T.numericalRadius := by
  rw [hilbertNumericalRadius, ContinuousLinearMap.numericalRadius_def,
    hilbertNumericalRange_restrictScalars_eq]

/-- On a complete complex Hilbert space, `hilbertNumericalRange Φ = banachNumericalRange Φ`. -/
theorem hilbertNumericalRange_eq_banachNumericalRange [CompleteSpace H] (Φ : H →L[ℝ] H) :
    hilbertNumericalRange Φ = banachNumericalRange Φ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let xstar : StrongDual ℂ H := InnerProductSpace.toDual ℂ H x
    have hxstar_norm : ‖xstar‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hx]
    have hxstar_x : xstar x = 1 := by
      change inner ℂ x x = 1
      rw [inner_self_eq_norm_sq_to_K, hx]
      norm_num
    exact ⟨x, xstar, ⟨hx, hxstar_norm, hxstar_x⟩, rfl⟩
  · rintro ⟨x, xstar, ⟨hx, hxstar_norm, hxstar_x⟩, rfl⟩
    let y : H := (InnerProductSpace.toDual ℂ H).symm xstar
    have hy_norm : ‖y‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hxstar_norm]
    have hyx : inner ℂ y x = 1 := by
      dsimp only [y]
      rw [InnerProductSpace.toDual_symm_apply]
      exact hxstar_x
    have hxy_eq : y = x := by
      have hdiff_sq : ‖y - x‖ ^ 2 = 0 := by
        have h1 : (inner ℂ (y - x) (y - x)).re = ‖y - x‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        rw [← h1, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hy_norm, hx, hyx]
        have hxy_inner : inner ℂ x y = 1 := by
          rw [← inner_conj_symm, hyx, map_one]
        rw [hxy_inner]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    refine ⟨x, hx, ?_⟩
    have hxstar_eq : xstar = InnerProductSpace.toDual ℂ H x := by
      rw [← hxy_eq]
      exact ((InnerProductSpace.toDual ℂ H).apply_symm_apply xstar).symm
    rw [hxstar_eq]
    rfl

/-- **Theorem 6.2** (`main.tex:926-931`): if `H` is a complex Hilbert space of dimension at
least `2`, `T : H →L[ℂ] H`, `A : H →L⋆[ℂ] H`, and `x ∈ H` satisfies `‖x‖ = 1`, then
`{z ∈ ℂ | ‖z - ⟪x, T x⟫_ℂ‖ ≤ ‖⟪x, A x⟫_ℂ‖} ⊆ W(T + A)`. -/
theorem closedBall_subset_hilbertNumericalRange_add [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H)
    {x : H} (hx : ‖x‖ = 1) :
    Metric.closedBall (inner ℂ x (T x)) ‖inner ℂ x (A x)‖ ⊆
      hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  rw [hilbertNumericalRange_eq_banachNumericalRange]
  let xstar : StrongDual ℂ H := InnerProductSpace.toDual ℂ H x
  have hpair : (x, xstar) ∈ spatialPairSet H := by
    refine ⟨hx, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, hx]
    · change inner ℂ x x = 1
      rw [inner_self_eq_norm_sq_to_K, hx]
      norm_num
  exact closedBall_subset_banachNumericalRange_add hdim T A hpair

/-- **Corollary 6.3 (i)** (`main.tex:971-983`): if `2 ≤ Module.rank ℂ H`, then
`W(T + A) = ⋃_{‖x‖ = 1} {z ∈ ℂ | ‖z - ⟪x, T x⟫_ℂ‖ ≤ ‖⟪x, A x⟫_ℂ‖}`. -/
theorem hilbertNumericalRange_add_eq_iUnion_closedBall [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H) :
    hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal A) =
      ⋃ x ∈ Metric.sphere (0 : H) 1, Metric.closedBall (inner ℂ x (T x)) ‖inner ℂ x (A x)‖ := by
  ext z
  simp only [Set.mem_iUnion, Metric.mem_sphere, dist_zero_right, exists_prop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [inner_add_right]
  · rintro ⟨x, hx, hz⟩
    exact closedBall_subset_hilbertNumericalRange_add hdim T A hx hz

/-- **Corollary 6.3 (ii, part 1)**: if `2 ≤ Module.rank ℂ H` and `‖α‖ ≤ ‖β‖`, then
`W(T + α • A) ⊆ W(T + β • A)`. -/
theorem hilbertNumericalRange_add_smul_subset [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H)
    {α β : ℂ} (hαβ : ‖α‖ ≤ ‖β‖) :
    hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal (α • A)) ⊆
      hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal (β • A)) := by
  rw [hilbertNumericalRange_eq_banachNumericalRange, hilbertNumericalRange_eq_banachNumericalRange]
  exact banachNumericalRange_add_smul_subset hdim T A hαβ

/-- **Corollary 6.3 (ii, part 2)**: if `2 ≤ Module.rank ℂ H`, then `W(T) ⊆ W(T + A)`. -/
theorem hilbertNumericalRange_subset_hilbertNumericalRange_add [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H) :
    hilbertNumericalRange (T.restrictScalars ℝ) ⊆
      hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  rw [hilbertNumericalRange_eq_banachNumericalRange, hilbertNumericalRange_eq_banachNumericalRange]
  exact banachNumericalRange_subset_banachNumericalRange_add hdim T A

end HilbertRangeAndDisk

/-! ### Theorem 6.4 (Convexity of `W(Φ)` for `dim H ≥ 2`) and Remark 6.5 -/

section HilbertConvexity

private lemma inner_starProjection_compress {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection]
    (v : H) (u : H₀) :
    inner ℂ (u : H) (H₀.starProjection v) = inner ℂ (u : H) v := by
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr u.2]

private lemma not_convex_of_two_dim_counterexample {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [FiniteDimensional ℂ H₀] (hH₀_rk : 2 ≤ Module.rank ℂ H₀)
    (T₀ : H₀ →L[ℂ] H₀) (A₀ : H₀ →L⋆[ℂ] H₀) {z₁' z₂' : ℂ}
    (hz₁_W₀ : z₁' ∈ hilbertNumericalRange (T₀.restrictScalars ℝ + antilinearToReal A₀))
    (hz₂_W₀ : z₂' ∈ hilbertNumericalRange (T₀.restrictScalars ℝ + antilinearToReal A₀))
    (hz_eq : z₁' ≠ z₂') {a b : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) (hab : a + b = 1)
    (hlam_not_W₀ :
      a • z₁' + b • z₂' ∉ hilbertNumericalRange (T₀.restrictScalars ℝ + antilinearToReal A₀)) :
    False := by
  have : CompleteSpace H₀ := FiniteDimensional.completeSpace ℂ H₀
  let Φ₀ : H₀ →L[ℝ] H₀ := T₀.restrictScalars ℝ + antilinearToReal A₀
  let lam : ℂ := a • z₁' + b • z₂'
  have hdiff_pos : 0 < ‖z₂' - z₁'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz_eq))
  let dir : ℂ := (z₂' - z₁') / (‖z₂' - z₁'‖ : ℂ)
  have hdir_norm : ‖dir‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdiff_pos.le,
      div_self hdiff_pos.ne']
  have hdir_mul : star dir * (z₂' - z₁') = (‖z₂' - z₁'‖ : ℂ) := by
    dsimp only [dir]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul', sq, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr hdiff_pos.ne')]
  let T₁ : H₀ →L[ℂ] H₀ := (star dir) • (T₀ - lam • ContinuousLinearMap.id ℂ H₀)
  let A₁ : H₀ →L⋆[ℂ] H₀ := (star dir) • A₀
  let Φ₁ : H₀ →L[ℝ] H₀ := T₁.restrictScalars ℝ + antilinearToReal A₁
  have hΦ₁_inner : ∀ u : H₀, ‖u‖ = 1 → inner ℂ u (Φ₁ u) = star dir * (inner ℂ u (Φ₀ u) - lam) := by
    intro u hu
    dsimp only [Φ₁, T₁, A₁, Φ₀]
    simp only [add_apply, antilinearToReal_apply, smul_apply, inner_add_right, inner_smul_right]
    change inner ℂ u (star dir • (T₀ u - lam • u)) + star dir * inner ℂ u (A₀ u) =
      star dir * (inner ℂ u (T₀ u) + inner ℂ u (A₀ u) - lam)
    rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      hu, RCLike.ofReal_one, one_pow, mul_one]
    ring
  have h0_not_W₁ : (0 : ℂ) ∉ hilbertNumericalRange Φ₁ := by
    rintro ⟨u, hu, hu0⟩
    rw [hΦ₁_inner u hu, mul_eq_zero, star_eq_zero, sub_eq_zero] at hu0
    rcases hu0 with hdir0 | hlam_eq
    · rw [hdir0, norm_zero] at hdir_norm
      exact zero_ne_one hdir_norm
    · exact hlam_not_W₀ ⟨u, hu, hlam_eq⟩
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  let w₁_real : ℝ := -b * ‖z₂' - z₁'‖
  have hw₁_neg : w₁_real < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb_pos) hdiff_pos
  have hw₁_W₁ : (w₁_real : ℂ) ∈ hilbertNumericalRange Φ₁ := by
    obtain ⟨u, hu, hu_eq⟩ := hz₁_W₀
    refine ⟨u, hu, ?_⟩
    rw [hΦ₁_inner u hu, hu_eq]
    have hsub : z₁' - lam = (-b : ℂ) * (z₂' - z₁') := by
      calc z₁' - lam = ((a : ℂ) + (b : ℂ)) * z₁' - ((a : ℂ) * z₁' + (b : ℂ) * z₂') := by
            rw [hab_c, one_mul]
            dsimp only [lam]
            simp only [Complex.real_smul]
        _ = (-b : ℂ) * (z₂' - z₁') := by ring
    rw [hsub, ← mul_assoc, mul_comm (star dir), mul_assoc, hdir_mul]
    dsimp only [w₁_real]
    push_cast
    ring
  let w₂_real : ℝ := a * ‖z₂' - z₁'‖
  have hw₂_pos : 0 < w₂_real := mul_pos ha_pos hdiff_pos
  have hw₂_W₁ : (w₂_real : ℂ) ∈ hilbertNumericalRange Φ₁ := by
    obtain ⟨u, hu, hu_eq⟩ := hz₂_W₀
    refine ⟨u, hu, ?_⟩
    rw [hΦ₁_inner u hu, hu_eq]
    have hsub : z₂' - lam = (a : ℂ) * (z₂' - z₁') := by
      calc z₂' - lam = ((a : ℂ) + (b : ℂ)) * z₂' - ((a : ℂ) * z₁' + (b : ℂ) * z₂') := by
            rw [hab_c, one_mul]
            dsimp only [lam]
            simp only [Complex.real_smul]
        _ = (a : ℂ) * (z₂' - z₁') := by ring
    rw [hsub, ← mul_assoc, mul_comm (star dir), mul_assoc, hdir_mul]
    dsimp only [w₂_real]
    push_cast
    ring
  have hW₁_compact : IsCompact (hilbertNumericalRange Φ₁) := by
    have heq : hilbertNumericalRange Φ₁ =
        (fun u : H₀ ↦ inner ℂ u (Φ₁ u)) '' Metric.sphere (0 : H₀) 1 := by
      ext z; simp [hilbertNumericalRange]
    rw [heq]
    have : ProperSpace H₀ := FiniteDimensional.proper ℂ H₀
    exact (isCompact_sphere (0 : H₀) 1).image
      (continuous_id.inner Φ₁.continuous)
  obtain ⟨R, hR⟩ := hW₁_compact.isBounded.subset_closedBall 0
  let S_left : Set ℝ := {t : ℝ | t ≤ 0 ∧ (t : ℂ) ∈ hilbertNumericalRange Φ₁}
  let S_right : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : ℂ) ∈ hilbertNumericalRange Φ₁}
  have hS_left_comp : IsCompact S_left := by
    have hclosed : IsClosed S_left := by
      have heq : S_left = Set.Iic (0 : ℝ) ∩
          (((↑) : ℝ → ℂ) ⁻¹' hilbertNumericalRange Φ₁) := by
        ext t; simp [S_left]
      rw [heq]
      exact IsClosed.inter isClosed_Iic (hW₁_compact.isClosed.preimage Complex.continuous_ofReal)
    refine (isCompact_Icc (a := -R) (b := 0)).of_isClosed_subset hclosed fun t ht ↦ ?_
    have hball := hR ht.2
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonpos ht.1]
      at hball
    exact ⟨by linarith, ht.1⟩
  have hS_right_comp : IsCompact S_right := by
    have hclosed : IsClosed S_right := by
      have heq : S_right = Set.Ici (0 : ℝ) ∩
          (((↑) : ℝ → ℂ) ⁻¹' hilbertNumericalRange Φ₁) := by
        ext t; simp [S_right]
      rw [heq]
      exact IsClosed.inter isClosed_Ici (hW₁_compact.isClosed.preimage Complex.continuous_ofReal)
    refine (isCompact_Icc (a := 0) (b := R)).of_isClosed_subset hclosed fun t ht ↦ ?_
    have hball := hR ht.2
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
      at hball
    exact ⟨ht.1, hball⟩
  have hS_left_ne : S_left.Nonempty := ⟨w₁_real, hw₁_neg.le, hw₁_W₁⟩
  have hS_right_ne : S_right.Nonempty := ⟨w₂_real, hw₂_pos.le, hw₂_W₁⟩
  let w : ℝ := sSup S_left
  let w' : ℝ := sInf S_right
  have hw_mem : w ∈ S_left := hS_left_comp.sSup_mem hS_left_ne
  have hw'_mem : w' ∈ S_right := hS_right_comp.sInf_mem hS_right_ne
  have hw_neg : w < 0 := lt_of_le_of_ne hw_mem.1 fun h ↦ by
    have h0 := hw_mem.2
    rw [h, Complex.ofReal_zero] at h0
    exact h0_not_W₁ h0
  have hw'_pos : 0 < w' := lt_of_le_of_ne hw'_mem.1 fun h ↦ by
    have h0 := hw'_mem.2
    rw [← h, Complex.ofReal_zero] at h0
    exact h0_not_W₁ h0
  have hIoo_disj : ∀ t ∈ Set.Ioo w w', (t : ℂ) ∉ hilbertNumericalRange Φ₁ := by
    intro t ht htW
    rcases le_or_gt t 0 with ht0 | ht0
    · have hle : t ≤ w := le_csSup hS_left_comp.bddAbove ⟨ht0, htW⟩
      linarith [ht.1]
    · have hge : w' ≤ t := csInf_le hS_right_comp.bddBelow ⟨ht0.le, htW⟩
      linarith [ht.2]
  obtain ⟨v, hv_norm, hv_eq⟩ := hw_mem.2
  obtain ⟨v', hv'_norm, hv'_eq⟩ := hw'_mem.2
  let h : ℂ := inner ℂ v (T₁ v)
  let h' : ℂ := inner ℂ v' (T₁ v')
  have hAv : inner ℂ v (A₁ v) = (w : ℂ) - h := by
    have h1 : inner ℂ v (Φ₁ v) = h + inner ℂ v (A₁ v) := by
      dsimp only [Φ₁, h]
      simp [inner_add_right, antilinearToReal_apply]
    rw [hv_eq] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hAv' : inner ℂ v' (A₁ v') = (w' : ℂ) - h' := by
    have h1 : inner ℂ v' (Φ₁ v') = h' + inner ℂ v' (A₁ v') := by
      dsimp only [Φ₁, h']
      simp [inner_add_right, antilinearToReal_apply]
    rw [hv'_eq] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hh_re_le : h.re ≤ w := by
    by_contra hgt
    push Not at hgt
    let eps : ℝ := min ((w' - w) / 2) ((h.re - w) / 2)
    have heps_pos : 0 < eps := lt_min (by linarith) (by linarith)
    have heps_lt_w' : w + eps < w' := by
      have : eps ≤ (w' - w) / 2 := min_le_left _ _
      linarith
    have heps_lt_h : w + eps < h.re := by
      have : eps ≤ (h.re - w) / 2 := min_le_right _ _
      linarith
    have hdisk : ((w + eps : ℝ) : ℂ) ∈ Metric.closedBall h ‖inner ℂ v (A₁ v)‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, hAv]
      have hsq : ‖((w + eps : ℝ) : ℂ) - h‖ ^ 2 ≤ ‖(w : ℂ) - h‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
        nlinarith
      nlinarith [norm_nonneg (((w + eps : ℝ) : ℂ) - h), norm_nonneg ((w : ℂ) - h)]
    have hmemW₁ : ((w + eps : ℝ) : ℂ) ∈ hilbertNumericalRange Φ₁ :=
      closedBall_subset_hilbertNumericalRange_add hH₀_rk T₁ A₁ hv_norm hdisk
    exact hIoo_disj (w + eps) ⟨by linarith, heps_lt_w'⟩ hmemW₁
  have hh'_re_ge : w' ≤ h'.re := by
    by_contra hlt
    push Not at hlt
    let eps : ℝ := min ((w' - w) / 2) ((w' - h'.re) / 2)
    have heps_pos : 0 < eps := lt_min (by linarith) (by linarith)
    have heps_gt_w : w < w' - eps := by
      have : eps ≤ (w' - w) / 2 := min_le_left _ _
      linarith
    have heps_gt_h' : h'.re < w' - eps := by
      have : eps ≤ (w' - h'.re) / 2 := min_le_right _ _
      linarith
    have hdisk : ((w' - eps : ℝ) : ℂ) ∈ Metric.closedBall h' ‖inner ℂ v' (A₁ v')‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, hAv']
      have hsq : ‖((w' - eps : ℝ) : ℂ) - h'‖ ^ 2 ≤ ‖(w' : ℂ) - h'‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
        nlinarith
      nlinarith [norm_nonneg (((w' - eps : ℝ) : ℂ) - h'), norm_nonneg ((w' : ℂ) - h')]
    have hmemW₁ : ((w' - eps : ℝ) : ℂ) ∈ hilbertNumericalRange Φ₁ :=
      closedBall_subset_hilbertNumericalRange_add hH₀_rk T₁ A₁ hv'_norm hdisk
    exact hIoo_disj (w' - eps) ⟨heps_gt_w, by linarith⟩ hmemW₁
  have hv_v'_li : ∀ (s t : ℝ), (s : ℂ) • v + (t : ℂ) • v' = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Complex.ofReal_zero, zero_smul, add_zero, smul_eq_zero, Complex.ofReal_eq_zero]
        at hst
      exact ⟨hst.resolve_right (norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)), rfl⟩
    · exfalso
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hv'_eq_v : v' = ((-(s / t) : ℝ) : ℂ) • v := by
        have h1 : (t : ℂ) • v' = (-(s : ℂ)) • v := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hst
        calc v' = ((t : ℂ)⁻¹ * (t : ℂ)) • v' := by rw [inv_mul_cancel₀ ht_c, one_smul]
          _ = (t : ℂ)⁻¹ • ((t : ℂ) • v') := (smul_smul _ _ _).symm
          _ = (t : ℂ)⁻¹ • ((-(s : ℂ)) • v) := by rw [h1]
          _ = ((-(s / t) : ℝ) : ℂ) • v := by
              rw [smul_smul]
              congr 1
              push_cast
              ring
      have hα_norm : ‖((-(s / t) : ℝ) : ℂ)‖ = 1 := by
        have h1 : ‖v'‖ = ‖((-(s / t) : ℝ) : ℂ) • v‖ := congrArg norm hv'_eq_v
        rw [hv'_norm, norm_smul, hv_norm, mul_one] at h1
        exact h1.symm
      have hh'_eq_h : h' = h := by
        dsimp only [h', h]
        rw [hv'_eq_v, map_smul, inner_smul_left, inner_smul_right]
        have hcc : (starRingEnd ℂ) ((-(s / t) : ℝ) : ℂ) * ((-(s / t) : ℝ) : ℂ) = 1 := by
          rw [Complex.conj_mul', hα_norm]
          norm_num
        calc (starRingEnd ℂ) ((-(s / t) : ℝ) : ℂ) *
              (((-(s / t) : ℝ) : ℂ) * inner ℂ v (T₁ v))
            = ((starRingEnd ℂ) ((-(s / t) : ℝ) : ℂ) * ((-(s / t) : ℝ) : ℂ)) *
                inner ℂ v (T₁ v) := by ring
          _ = inner ℂ v (T₁ v) := by rw [hcc, one_mul]
      have hre_eq : h'.re = h.re := congrArg Complex.re hh'_eq_h
      linarith
  let c : ℂ := inner ℂ v (Φ₁ v') + inner ℂ v' (Φ₁ v)
  let f : ℝ → H₀ := fun t ↦ if t ≤ 1 then v + (t : ℂ) • v' else ((2 - t : ℝ) : ℂ) • v + v'
  let g : ℝ → H₀ := fun t ↦ if t ≤ 1 then v - (t : ℂ) • v' else ((2 - t : ℝ) : ℂ) • v - v'
  have hf_cont : Continuous f := by
    refine Continuous.if_le
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const))
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        continuous_const).add continuous_const)
      continuous_id continuous_const fun t ht ↦ ?_
    subst ht; norm_num
  have hg_cont : Continuous g := by
    refine Continuous.if_le
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const))
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        continuous_const).sub continuous_const)
      continuous_id continuous_const fun t ht ↦ ?_
    subst ht; norm_num
  have hf_ne : ∀ t : ℝ, f t ≠ 0 := by
    intro t h0
    dsimp only [f] at h0
    split_ifs at h0 with ht
    · have h1 : (1 : ℝ) = 0 := (hv_v'_li 1 t (by simpa using h0)).1
      exact one_ne_zero h1
    · have h1 : (1 : ℝ) = 0 := (hv_v'_li (2 - t) 1 (by simpa using h0)).2
      exact one_ne_zero h1
  have hg_ne : ∀ t : ℝ, g t ≠ 0 := by
    intro t h0
    dsimp only [g] at h0
    split_ifs at h0 with ht
    · have h1 : (1 : ℝ) = 0 := (hv_v'_li 1 (-t) (by
        have h2 : ((1 : ℝ) : ℂ) • v + ((-t : ℝ) : ℂ) • v' = v - (t : ℂ) • v' := by
          simp [sub_eq_add_neg]
        rwa [h2])).1
      exact one_ne_zero h1
    · have h1 : (-1 : ℝ) = 0 := (hv_v'_li (2 - t) (-1) (by
        have h2 : ((2 - t : ℝ) : ℂ) • v + ((-1 : ℝ) : ℂ) • v' =
            ((2 - t : ℝ) : ℂ) • v - v' := by
          simp [sub_eq_add_neg]
        rwa [h2])).2
      norm_num at h1
  have hΦ₁_real_smul : ∀ (r : ℝ) (u : H₀), Φ₁ ((r : ℂ) • u) = (r : ℂ) • Φ₁ u := by
    intro r u
    rw [Complex.coe_smul, map_smul, ← Complex.coe_smul]
  have hf_inner : ∀ t : ℝ, inner ℂ (f t) (Φ₁ (f t)) =
      if t ≤ 1 then (w : ℂ) + (t : ℂ) ^ 2 * (w' : ℂ) + (t : ℂ) * c
      else ((2 - t : ℝ) : ℂ) ^ 2 * (w : ℂ) + (w' : ℂ) + ((2 - t : ℝ) : ℂ) * c := by
    intro t
    dsimp only [f]
    split_ifs with ht
    · rw [map_add, hΦ₁_real_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hv_eq, hv'_eq]
      dsimp only [c]
      ring
    · rw [map_add, hΦ₁_real_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hv_eq, hv'_eq]
      dsimp only [c]
      ring
  have hg_inner : ∀ t : ℝ, inner ℂ (g t) (Φ₁ (g t)) =
      if t ≤ 1 then (w : ℂ) + (t : ℂ) ^ 2 * (w' : ℂ) - (t : ℂ) * c
      else ((2 - t : ℝ) : ℂ) ^ 2 * (w : ℂ) + (w' : ℂ) - ((2 - t : ℝ) : ℂ) * c := by
    intro t
    dsimp only [g]
    split_ifs with ht
    · rw [map_sub, hΦ₁_real_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hv_eq, hv'_eq]
      dsimp only [c]
      ring
    · rw [map_sub, hΦ₁_real_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hv_eq, hv'_eq]
      dsimp only [c]
      ring
  have hf_im : ∀ t : ℝ, (inner ℂ (f t) (Φ₁ (f t))).im =
      if t ≤ 1 then t * c.im else (2 - t) * c.im := by
    intro t
    rw [hf_inner]
    split_ifs <;> simp [sq]
  have hg_im : ∀ t : ℝ, (inner ℂ (g t) (Φ₁ (g t))).im =
      if t ≤ 1 then -(t * c.im) else -((2 - t) * c.im) := by
    intro t
    rw [hg_inner]
    split_ifs <;> simp [sq]
  have hf0 : f 0 = v := by simp [f]
  have hf2 : f 2 = v' := by simp [f, show ¬ ((2 : ℝ) ≤ 1) by norm_num]
  have hg0 : g 0 = v := by simp [g]
  have hg2 : g 2 = -v' := by simp [g, show ¬ ((2 : ℝ) ≤ 1) by norm_num]
  have hextract_T₁_im_sign : ∀ (y : H₀), y ≠ 0 → (inner ℂ y (T₁ y)).re = 0 →
      (0 < (inner ℂ y (Φ₁ y)).im → 0 < (inner ℂ y (T₁ y)).im) ∧
      ((inner ℂ y (Φ₁ y)).im < 0 → (inner ℂ y (T₁ y)).im < 0) := by
    intro y hy_ne hTre
    let u : H₀ := (‖y‖⁻¹ : ℝ) • y
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hu_T : inner ℂ u (T₁ u) = ((‖y‖⁻¹ ^ 2 : ℝ) : ℂ) * inner ℂ y (T₁ y) := by
      dsimp only [u]
      rw [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
    have hu_A : inner ℂ u (A₁ u) = ((‖y‖⁻¹ ^ 2 : ℝ) : ℂ) * inner ℂ y (A₁ y) := by
      dsimp only [u]
      rw [← Complex.coe_smul, map_smulₛₗ, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      push_cast; ring
    have hu_Φ_scale : inner ℂ u (Φ₁ u) = ((‖y‖⁻¹ ^ 2 : ℝ) : ℂ) * inner ℂ y (Φ₁ y) := by
      dsimp only [u]
      rw [Φ₁.map_smul, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      push_cast; ring
    have hu_Φ : inner ℂ u (Φ₁ u) = inner ℂ u (T₁ u) + inner ℂ u (A₁ u) := by
      dsimp only [Φ₁]; simp [inner_add_right, antilinearToReal_apply]
    have hu_Tre : (inner ℂ u (T₁ u)).re = 0 := by
      rw [hu_T, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hTre, mul_zero, zero_mul,
        sub_zero]
    have hgt_disk : ‖inner ℂ u (A₁ u)‖ < ‖inner ℂ u (T₁ u)‖ := by
      rw [← norm_neg (inner ℂ u (T₁ u)), ← zero_sub]
      by_contra hle
      push Not at hle
      exact h0_not_W₁ (closedBall_subset_hilbertNumericalRange_add hH₀_rk T₁ A₁ hu_norm
        (by rwa [Metric.mem_closedBall, dist_eq_norm]))
    have hsq : ‖inner ℂ u (A₁ u)‖ ^ 2 < ‖inner ℂ u (T₁ u)‖ ^ 2 := by
      nlinarith [norm_nonneg (inner ℂ u (A₁ u)), norm_nonneg (inner ℂ u (T₁ u))]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      hu_Tre] at hsq
    simp only [zero_mul, zero_add] at hsq
    have hu_im_split : (inner ℂ u (Φ₁ u)).im = (inner ℂ u (T₁ u)).im + (inner ℂ u (A₁ u)).im := by
      rw [hu_Φ, Complex.add_im]
    have hc_pos : 0 < ‖y‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hy_pos)
    refine ⟨fun hΦim ↦ ?_, fun hΦim ↦ ?_⟩
    · have hu_Φim : 0 < (inner ℂ u (Φ₁ u)).im := by
        rw [hu_Φ_scale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hc_pos hΦim
      have hTim_pos : 0 < (inner ℂ u (T₁ u)).im := by
        nlinarith [sq_nonneg (inner ℂ u (A₁ u)).re]
      rw [hu_T, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        at hTim_pos
      exact (mul_pos_iff_of_pos_left hc_pos).mp hTim_pos
    · have hu_Φim : (inner ℂ u (Φ₁ u)).im < 0 := by
        rw [hu_Φ_scale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_neg_of_pos_of_neg hc_pos hΦim
      have hTim_neg : (inner ℂ u (T₁ u)).im < 0 := by
        nlinarith [sq_nonneg (inner ℂ u (A₁ u)).re]
      rw [hu_T, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        at hTim_neg
      exact ((mul_neg_iff.mp hTim_neg).resolve_right (fun h ↦ by linarith [h.1])).2
  have hextract_T₁_im_pos :=
    fun t (_ : t ∈ Set.Ioo (0 : ℝ) 2) hTre hΦim ↦ (hextract_T₁_im_sign (f t) (hf_ne t) hTre).1 hΦim
  have hextract_T₁_im_neg :=
    fun t (_ : t ∈ Set.Ioo (0 : ℝ) 2) hTre hΦim ↦ (hextract_T₁_im_sign (f t) (hf_ne t) hTre).2 hΦim
  have hextract_g_im_pos :=
    fun t (_ : t ∈ Set.Ioo (0 : ℝ) 2) hTre hΦim ↦ (hextract_T₁_im_sign (g t) (hg_ne t) hTre).1 hΦim
  have hextract_g_im_neg :=
    fun t (_ : t ∈ Set.Ioo (0 : ℝ) 2) hTre hΦim ↦ (hextract_T₁_im_sign (g t) (hg_ne t) hTre).2 hΦim
  have h_exists_T_root_f : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 2, (inner ℂ (f t₁) (T₁ (f t₁))).re = 0 := by
    have hcont : Continuous fun t : ℝ ↦ (inner ℂ (f t) (T₁ (f t))).re :=
      Complex.continuous_re.comp (hf_cont.inner (T₁.continuous.comp hf_cont))
    have h0_lt : (inner ℂ (f 0) (T₁ (f 0))).re < 0 := by
      rw [hf0]; exact lt_of_le_of_lt hh_re_le hw_neg
    have h2_gt : 0 < (inner ℂ (f 2) (T₁ (f 2))).re := by
      rw [hf2]; exact lt_of_lt_of_le hw'_pos hh'_re_ge
    obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
      hcont.continuousOn ⟨h0_lt.le, h2_gt.le⟩
    refine ⟨t₁, ⟨lt_of_le_of_ne ht₁_Icc.1 ?_, lt_of_le_of_ne ht₁_Icc.2 ?_⟩, ht₁_eq⟩
    · intro h; dsimp only at ht₁_eq; subst h; linarith
    · intro h; dsimp only at ht₁_eq; subst h; linarith
  have h_exists_T_root_g : ∃ t₂ ∈ Set.Ioo (0 : ℝ) 2, (inner ℂ (g t₂) (T₁ (g t₂))).re = 0 := by
    have hcont : Continuous fun t : ℝ ↦ (inner ℂ (g t) (T₁ (g t))).re :=
      Complex.continuous_re.comp (hg_cont.inner (T₁.continuous.comp hg_cont))
    have h0_lt : (inner ℂ (g 0) (T₁ (g 0))).re < 0 := by
      rw [hg0]; exact lt_of_le_of_lt hh_re_le hw_neg
    have h2_gt : 0 < (inner ℂ (g 2) (T₁ (g 2))).re := by
      rw [hg2, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      exact lt_of_lt_of_le hw'_pos hh'_re_ge
    obtain ⟨t₂, ht₂_Icc, ht₂_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
      hcont.continuousOn ⟨h0_lt.le, h2_gt.le⟩
    refine ⟨t₂, ⟨lt_of_le_of_ne ht₂_Icc.1 ?_, lt_of_le_of_ne ht₂_Icc.2 ?_⟩, ht₂_eq⟩
    · intro h; dsimp only at ht₂_eq; subst h; linarith
    · intro h; dsimp only at ht₂_eq; subst h; linarith
  have h_contradiction_from_imag_axis :
      ∀ {v₁ v₂ : H₀}, v₁ ≠ 0 → v₂ ≠ 0 →
        (inner ℂ v₁ (T₁ v₁)).re = 0 → 0 < (inner ℂ v₁ (T₁ v₁)).im →
        (inner ℂ v₂ (T₁ v₂)).re = 0 → (inner ℂ v₂ (T₁ v₂)).im < 0 → False := by
    intro v₁ v₂ hv₁_ne hv₂_ne h1re h1im h2re h2im
    let u₁ : H₀ := (‖v₁‖⁻¹ : ℝ) • v₁
    let u₂ : H₀ := (‖v₂‖⁻¹ : ℝ) • v₂
    have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
    have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₁_pos.le), inv_mul_cancel₀ hv₁_pos.ne']
    have hu₂_norm : ‖u₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₂_pos.le), inv_mul_cancel₀ hv₂_pos.ne']
    let a₁ : ℂ := inner ℂ u₁ (T₁ u₁)
    let b₁ : ℂ := inner ℂ u₂ (T₁ u₂)
    have ha₁_mem : a₁ ∈ hilbertNumericalRange (T₁.restrictScalars ℝ) := ⟨u₁, hu₁_norm, rfl⟩
    have hb₁_mem : b₁ ∈ hilbertNumericalRange (T₁.restrictScalars ℝ) := ⟨u₂, hu₂_norm, rfl⟩
    have hu₁_T : a₁ = ((‖v₁‖⁻¹ ^ 2 : ℝ) : ℂ) * inner ℂ v₁ (T₁ v₁) := by
      dsimp only [a₁, u₁]
      rw [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
    have hu₂_T : b₁ = ((‖v₂‖⁻¹ ^ 2 : ℝ) : ℂ) * inner ℂ v₂ (T₁ v₂) := by
      dsimp only [b₁, u₂]
      rw [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
    have ha₁_re : a₁.re = 0 := by
      rw [hu₁_T, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1re, mul_zero, zero_mul,
        sub_zero]
    have hb₁_re : b₁.re = 0 := by
      rw [hu₂_T, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h2re, mul_zero, zero_mul,
        sub_zero]
    have ha₁_im : 0 < a₁.im := by
      rw [hu₁_T, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (sq_pos_of_pos (inv_pos.mpr hv₁_pos)) h1im
    have hb₁_im : b₁.im < 0 := by
      rw [hu₂_T, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr hv₂_pos)) h2im
    have hconv_T₁ : Convex ℝ (hilbertNumericalRange (T₁.restrictScalars ℝ)) := by
      rw [hilbertNumericalRange_restrictScalars_eq]
      exact T₁.convex_numericalRange
    let s₁ : ℝ := (-b₁.im) / (a₁.im - b₁.im)
    let s₂ : ℝ := a₁.im / (a₁.im - b₁.im)
    have hdenom : 0 < a₁.im - b₁.im := by linarith
    have hs₁_nonneg : 0 ≤ s₁ := div_nonneg (by linarith) hdenom.le
    have hs₂_nonneg : 0 ≤ s₂ := div_nonneg ha₁_im.le hdenom.le
    have hs_sum : s₁ + s₂ = 1 := by
      dsimp only [s₁, s₂]
      rw [← add_div, neg_add_eq_sub, div_self hdenom.ne']
    have h0_comb : s₁ • a₁ + s₂ • b₁ = 0 := by
      apply Complex.ext
      · simp [Complex.real_smul, ha₁_re, hb₁_re]
      · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
        dsimp only [s₁, s₂]
        field_simp [hdenom.ne']
        ring
    have h0_W₁ : (0 : ℂ) ∈ hilbertNumericalRange Φ₁ := by
      apply hilbertNumericalRange_subset_hilbertNumericalRange_add hH₀_rk T₁ A₁
      rw [← h0_comb]
      exact hconv_T₁ ha₁_mem hb₁_mem hs₁_nonneg hs₂_nonneg hs_sum
    exact h0_not_W₁ h0_W₁
  rcases lt_trichotomy c.im 0 with hcim_neg | hcim_zero | hcim_pos
  · obtain ⟨t₁, ht₁, h1re⟩ := h_exists_T_root_f
    obtain ⟨t₂, ht₂, h2re⟩ := h_exists_T_root_g
    have hf1_im : (inner ℂ (f t₁) (Φ₁ (f t₁))).im < 0 := by
      rw [hf_im]
      split_ifs with hle
      · exact mul_neg_of_pos_of_neg ht₁.1 hcim_neg
      · exact mul_neg_of_pos_of_neg (by linarith [ht₁.2]) hcim_neg
    have hg2_im : 0 < (inner ℂ (g t₂) (Φ₁ (g t₂))).im := by
      rw [hg_im]
      split_ifs with hle
      · exact neg_pos.mpr (mul_neg_of_pos_of_neg ht₂.1 hcim_neg)
      · exact neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith [ht₂.2]) hcim_neg)
    have h1im : (inner ℂ (f t₁) (T₁ (f t₁))).im < 0 :=
      hextract_T₁_im_neg t₁ ht₁ h1re hf1_im
    have h2im : 0 < (inner ℂ (g t₂) (T₁ (g t₂))).im :=
      hextract_g_im_pos t₂ ht₂ h2re hg2_im
    exact h_contradiction_from_imag_axis (hg_ne t₂) (hf_ne t₁) h2re h2im h1re h1im
  · have hcont : Continuous fun t : ℝ ↦ (inner ℂ (f t) (Φ₁ (f t))).re :=
      Complex.continuous_re.comp (hf_cont.inner (Φ₁.continuous.comp hf_cont))
    have h0_lt : (inner ℂ (f 0) (Φ₁ (f 0))).re < 0 := by
      rw [hf0, hv_eq, Complex.ofReal_re]; exact hw_neg
    have h2_gt : 0 < (inner ℂ (f 2) (Φ₁ (f 2))).re := by
      rw [hf2, hv'_eq, Complex.ofReal_re]; exact hw'_pos
    obtain ⟨t₀, _, ht₀_re⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
      hcont.continuousOn ⟨h0_lt.le, h2_gt.le⟩
    have ht₀_im : (inner ℂ (f t₀) (Φ₁ (f t₀))).im = 0 := by
      rw [hf_im, hcim_zero]
      split_ifs <;> ring
    have ht₀_zero : inner ℂ (f t₀) (Φ₁ (f t₀)) = 0 :=
      Complex.ext ht₀_re ht₀_im
    let u₀ : H₀ := (‖f t₀‖⁻¹ : ℝ) • f t₀
    have hft₀_pos : 0 < ‖f t₀‖ := norm_pos_iff.mpr (hf_ne t₀)
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hft₀_pos.le), inv_mul_cancel₀ hft₀_pos.ne']
    have hu₀_zero : inner ℂ u₀ (Φ₁ u₀) = 0 := by
      dsimp only [u₀]
      rw [Φ₁.map_smul, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ht₀_zero, mul_zero, mul_zero]
    exact h0_not_W₁ ⟨u₀, hu₀_norm, hu₀_zero⟩
  · obtain ⟨t₁, ht₁, h1re⟩ := h_exists_T_root_f
    obtain ⟨t₂, ht₂, h2re⟩ := h_exists_T_root_g
    have hf1_im : 0 < (inner ℂ (f t₁) (Φ₁ (f t₁))).im := by
      rw [hf_im]
      split_ifs with hle
      · exact mul_pos ht₁.1 hcim_pos
      · exact mul_pos (by linarith [ht₁.2]) hcim_pos
    have hg2_im : (inner ℂ (g t₂) (Φ₁ (g t₂))).im < 0 := by
      rw [hg_im]
      split_ifs with hle
      · exact neg_lt_zero.mpr (mul_pos ht₂.1 hcim_pos)
      · exact neg_lt_zero.mpr (mul_pos (by linarith [ht₂.2]) hcim_pos)
    have h1im : 0 < (inner ℂ (f t₁) (T₁ (f t₁))).im :=
      hextract_T₁_im_pos t₁ ht₁ h1re hf1_im
    have h2im : (inner ℂ (g t₂) (T₁ (g t₂))).im < 0 :=
      hextract_g_im_neg t₂ ht₂ h2re hg2_im
    exact h_contradiction_from_imag_axis (hf_ne t₁) (hg_ne t₂) h1re h1im h2re h2im

/-- **Theorem 6.4** (`arXiv:2508.04347v1`, Section 6): If `H` is a complex Hilbert space with
`dim_ℂ H ≥ 2`, then the numerical range `W(Φ)` is convex for every continuous real-linear
operator `Φ : H →L[ℝ] H`. -/
theorem convex_hilbertNumericalRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hdim : 2 ≤ Module.rank ℂ H) (Φ : H →L[ℝ] H) :
    Convex ℝ (hilbertNumericalRange Φ) := by
  by_contra hnot_conv
  rw [convex_iff_forall_pos] at hnot_conv
  push Not at hnot_conv
  obtain ⟨z₁, hz₁, z₂, hz₂, a, b, ha_pos, hb_pos, hab, hlam_not⟩ := hnot_conv
  have hz_eq : z₁ ≠ z₂ := by
    rintro rfl
    rw [← add_smul, hab, one_smul] at hlam_not
    exact hlam_not hz₁
  obtain ⟨x₁, hx₁_norm, hx₁_val⟩ := hz₁
  obtain ⟨x₂, hx₂_norm, hx₂_val⟩ := hz₂
  let S₁ : Submodule ℂ H := Submodule.span ℂ ({x₁, x₂} : Set H)
  have hx₁_S₁ : x₁ ∈ S₁ := Submodule.subset_span (by simp)
  have hx₂_S₁ : x₂ ∈ S₁ := Submodule.subset_span (by simp)
  have hS₁_fd : FiniteDimensional ℂ S₁ := FiniteDimensional.span_of_finite ℂ (by simp)
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₁_norm
    norm_num at hx₁_norm
  have hS₁_pos : 0 < Module.finrank ℂ S₁ :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x₁, hx₁_S₁⟩, Subtype.coe_ne_coe.mp hx₁_ne⟩
  have hexists_H₀ :
      ∃ H₀ : Submodule ℂ H, FiniteDimensional ℂ H₀ ∧ x₁ ∈ H₀ ∧ x₂ ∈ H₀ ∧ 2 ≤ Module.rank ℂ H₀ := by
    by_cases hS₁_rk : 2 ≤ Module.rank ℂ S₁
    · exact ⟨S₁, hS₁_fd, hx₁_S₁, hx₂_S₁, hS₁_rk⟩
    · have hS₁_ne_top : S₁ ≠ ⊤ := by
        intro htop
        rw [htop, rank_top] at hS₁_rk
        exact hS₁_rk hdim
      have hex_y : ∃ y : H, y ∉ S₁ := by
        by_contra h_all
        push Not at h_all
        apply hS₁_ne_top
        ext x
        simp [h_all x]
      obtain ⟨y, hy_not⟩ := hex_y
      let H₀ : Submodule ℂ H := S₁ ⊔ Submodule.span ℂ ({y} : Set H)
      have hH₀_fd : FiniteDimensional ℂ H₀ :=
        Submodule.finiteDimensional_sup S₁ (Submodule.span ℂ ({y} : Set H))
      have hS₁_lt : S₁ < H₀ := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        apply hy_not
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      have hfin_lt : Module.finrank ℂ S₁ < Module.finrank ℂ H₀ :=
        Submodule.finrank_lt_finrank_of_lt hS₁_lt
      have hH₀_rk : 2 ≤ Module.rank ℂ H₀ := by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast (by omega : 2 ≤ Module.finrank ℂ H₀)
      exact ⟨H₀, hH₀_fd, Submodule.mem_sup_left hx₁_S₁, Submodule.mem_sup_left hx₂_S₁, hH₀_rk⟩
  obtain ⟨H₀, hH₀_fd, hx₁_H₀, hx₂_H₀, hH₀_rk⟩ := hexists_H₀
  have : FiniteDimensional ℂ H₀ := hH₀_fd
  obtain ⟨⟨T, A⟩, hΦ_eq, _⟩ := existsUnique_linear_add_antilinear Φ
  let P : H →L[ℂ] H₀ := H₀.orthogonalProjectionOnto
  let T₀ : H₀ →L[ℂ] H₀ := P.comp (T.comp H₀.subtypeL)
  let A₀ : H₀ →L⋆[ℂ] H₀ :=
    { toLinearMap :=
        { toFun := fun u ↦ P (A u)
          map_add' := fun u v ↦ by simp [map_add]
          map_smul' := fun c u ↦ by simp [map_smulₛₗ] }
      cont := P.continuous.comp (A.continuous.comp H₀.subtypeL.continuous) }
  have h_inner_compress (u : H₀) :
      inner ℂ u ((T₀.restrictScalars ℝ + antilinearToReal A₀) u) = inner ℂ (u : H) (Φ u) := by
    change inner ℂ u (P (T u) + P (A u)) = inner ℂ (u : H) (Φ u)
    rw [inner_add_right, Submodule.coe_inner, Submodule.coe_inner]
    change inner ℂ (u : H) (H₀.starProjection (T u)) +
      inner ℂ (u : H) (H₀.starProjection (A u)) = inner ℂ (u : H) (Φ u)
    rw [inner_starProjection_compress H₀ (T u) u, inner_starProjection_compress H₀ (A u) u,
      ← inner_add_right, hΦ_eq]
    rfl
  let u₁ : H₀ := ⟨x₁, hx₁_H₀⟩
  let u₂ : H₀ := ⟨x₂, hx₂_H₀⟩
  have hz₁_W₀ : z₁ ∈ hilbertNumericalRange (T₀.restrictScalars ℝ + antilinearToReal A₀) :=
    ⟨u₁, hx₁_norm, (h_inner_compress u₁).trans hx₁_val⟩
  have hz₂_W₀ : z₂ ∈ hilbertNumericalRange (T₀.restrictScalars ℝ + antilinearToReal A₀) :=
    ⟨u₂, hx₂_norm, (h_inner_compress u₂).trans hx₂_val⟩
  have hlam_not_W₀ :
      a • z₁ + b • z₂ ∉ hilbertNumericalRange (T₀.restrictScalars ℝ + antilinearToReal A₀) := by
    rintro ⟨u, hu_norm, hu_val⟩
    apply hlam_not
    refine ⟨(u : H), hu_norm, ?_⟩
    rw [← h_inner_compress u, hu_val]
  exact not_convex_of_two_dim_counterexample hH₀_rk T₀ A₀ hz₁_W₀ hz₂_W₀ hz_eq ha_pos hb_pos hab
    hlam_not_W₀

end HilbertConvexity

end Papers.arxiv_2508_04347
