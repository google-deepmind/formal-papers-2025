module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13499.CompactSoftMin
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section III.B Counterexamples and 2D Joint Witness for Compact Soft-Min CBFs

Counterexamples and non-vacuity witness for Section III.B (`Compact Sets`, Lemma 1 and
Theorem 3) of Anil Alan and Bart De Schutter, "Uniform Feasibility For Smoothed Backup Control
Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Boundary and tube counterexamples**:
   - `counterexample_strictSafety_not_strictLieBoundary`: strict safety plus MFCQ does not imply
     strictly positive active Lie derivatives on the boundary (`ECC2025.tex`, lines 398–402, 488).
   - `counterexample_interior_zero_level_compact`: interior zeros of $\hat{h}$ can remain inside
     $T_\varepsilon$ for all $\varepsilon > 0$ (`ECC2025.tex`, lines 472–474).
   - `counterexample_strictLieBoundary_not_cbf_compact`: even when `StrictLieBoundary` holds on
     $\partial \hat{\mathcal{S}}$ alongside `SatisfiesMFCQ` and `IsStrictlySafe`, an interior
     zero of $\hat{h}$ refutes `StrictLieBoundaryOnZeroSet`, the active $\varepsilon$-tube
     positivity condition in Lemma 1 (`ECC2025.tex`, lines 495, 527), and `IsCBF` for
     `softMin h θ` for all $\theta \ge 8$ (refuting Theorem 3 without zero-level positivity).
   - `counterexample_inactive_gap_not_bounded_below`: on the compact 2D disk-cap safe set with
     corners at $(-1/2, \pm\sqrt{3}/2)$, all Lemma 1 hypotheses (including `SatisfiesMFCQ`,
     `IsStrictlySafe`, and `StrictLieBoundaryOnZeroSet`) hold yet the inactive gap
     $\min_{j \in \mathcal{P}(x)} \delta_j(x)$ has infimum $0$ on $T_\varepsilon$, refuting
     Lemma 1 Eq. (25) (`ECC2025.tex`, lines 496–497, 538–551).
2. **Explicit 2D instantiation**:
   `witness_compactSoftMin_fin2` verifies all hypotheses of `isCBF_softMin_compact_openLoop`
   and the resulting soft-min CBF threshold on a concrete two-constraint compact safe set in
   $\mathbb{R}^2$ with bounded scalar control input `Uset = Icc (-1 : ℝ) 1`.

## Main declarations

* `Papers.arxiv_2511_13499.counterexample_strictSafety_not_strictLieBoundary`
* `Papers.arxiv_2511_13499.counterexample_interior_zero_level_compact`
* `Papers.arxiv_2511_13499.counterexample_strictLieBoundary_not_cbf_compact`
* `Papers.arxiv_2511_13499.counterexample_inactive_gap_not_bounded_below`
* `Papers.arxiv_2511_13499.witness_compactSoftMin_fin2`

## Source correspondence

* Source file: `ECC2025.tex`, Section III.B (lines 457–633).

## Formalization Notes

1. Strict safety (Definition 3, lines 381–388) plus MFCQ yields $L_F h_i(x) \ge 0$ rather than
   $L_F h_i(x) > 0$ on $\partial \hat{\mathcal{S}}$
   (`counterexample_strictSafety_not_strictLieBoundary`).
2. `T_ε = {x | 0 ≤ ĥ(x) ≤ ε}` shrinks to `{x | ĥ(x) = 0}` rather than `∂ Ŝ`
   (`counterexample_interior_zero_level_compact`). Even if `StrictLieBoundary` holds on
   $\partial \hat{\mathcal{S}}$, an interior zero with $L_F h_i(x) = 0$ causes `softMin h θ` to
   have a zero-level point with negative Lie derivative for all $\theta \ge 8$
   (`counterexample_strictLieBoundary_not_cbf_compact`), demonstrating that
   `StrictLieBoundaryOnZeroSet` is necessary in `isCBF_softMin_compact`.
3. At boundary corners where multiple constraints vanish simultaneously (such as the compact 2D
   disk-cap corners at $(-1/2, \pm\sqrt{3}/2)$ where all standing and repaired Lemma 1 hypotheses
   hold), $\Lambda = \{(x, j) \mid x \in \partial \hat{\mathcal{S}}, j \in \mathcal{P}(x)\}$ is
   not compact and $\inf_{x \in T_\varepsilon} \min_{j \in \mathcal{P}(x)} \delta_j(x) = 0$
   (`counterexample_inactive_gap_not_bounded_below`, refuting Eq. (25), `ECC2025.tex`,
   lines 496–497, 538–551).
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace intervalIntegral MeasureTheory Metric Set Topology
open scoped Interval

/-! ## 1. Section III.B Boundary and Tube Counterexamples -/

section Counterexamples

private lemma isCompact_of_isClosed_normSq_le_one {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed S) (hbound : ∀ x ∈ S, ∑ i : Fin n, x i ^ 2 ≤ 1) : IsCompact S := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset hclosed
    fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hbound x hx
  nlinarith [norm_nonneg x]

private lemma hasFDerivAt_coord_sq {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i ^ 2)
      ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  refine (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
  ext w; simp

private lemma inner_grad_one_sub_normSq (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2)) x, v⟫_ℝ =
      -(2 * x 0 * v 0 + 2 * x 1 * v 1) := by
  rw [inner_gradient_left]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2))
      (-((2 * x 0) • p0 + (2 * x 1) • p1)) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub
      ((hasFDerivAt_coord_sq 0 x).add (hasFDerivAt_coord_sq 1 x))).congr_fderiv ?_
    ext w; simp [p0, p1]
  rw [hd.fderiv]; simp [p0, p1]

private noncomputable def ceHalfDiskH : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)]

private noncomputable def ceHalfDiskF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1 ^ 2 - 2 * x 0, 1 - 2 * x 1]

private lemma contDiff_one_sub_normSq :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub ((hp0.pow 2).add (hp1.pow 2))

private lemma ceHalfDiskH_contDiff (i : Fin 2) : ContDiff ℝ 1 (ceHalfDiskH i) := by
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_one_sub_normSq

private lemma ceHalfDiskF_contDiff : ContDiff ℝ 1 ceHalfDiskF := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : ceHalfDiskF = fun x ↦
      (x 1 ^ 2 - 2 * x 0) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 - 2 * x 1) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext x i; fin_cases i <;> simp [ceHalfDiskF]
  rw [heq]
  exact (((hp1.pow 2).sub (contDiff_const.mul hp0)).smul contDiff_const).add
    ((contDiff_const.sub (contDiff_const.mul hp1)).smul contDiff_const)

private lemma ceHalfDisk_mem_safeSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ safeSet (pointwiseMin ceHalfDiskH) ↔ 0 ≤ x 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [mem_safeSet_iff, le_pointwiseMin_iff]
  refine ⟨fun h ↦ ⟨h 0, by have h1 : 0 ≤ 1 - (x 0 ^ 2 + x 1 ^ 2) := h 1; linarith⟩,
    fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> [exact h0; exact by dsimp [ceHalfDiskH]; linarith]⟩

private lemma ceHalfDisk_interior_eq :
    interior (safeSet (pointwiseMin ceHalfDiskH)) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 ^ 2 + x 1 ^ 2 < 1} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hxS := (ceHalfDisk_mem_safeSet_iff x).mp (interior_subset hx)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_interior.mp hx
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have hx0_pos : 0 < x 0 := by
      by_contra hle
      have hx0_eq : x 0 = 0 := le_antisymm (not_lt.mp hle) hxS.1
      let d : EuclideanSpace ℝ (Fin 2) := -(r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have hy_dist : dist (d + x) x < r := by
        rw [dist_add_self_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonpos (neg_nonpos.mpr (half_pos hr_pos).le), neg_neg]
        exact half_lt_self hr_pos
      have hyS := (ceHalfDisk_mem_safeSet_iff (d + x)).mp (hU_sub (hr_ball hy_dist))
      have hy0 : (d + x) 0 = -(r / 2) := by
        change -(r / 2) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 + x 0 = -(r / 2)
        simp [hx0_eq]
      linarith [hyS.1]
    have hrad_lt : x 0 ^ 2 + x 1 ^ 2 < 1 := by
      by_contra hge
      have hrad_eq : x 0 ^ 2 + x 1 ^ 2 = 1 := le_antisymm hxS.2 (not_lt.mp hge)
      have hx_norm : ‖x‖ = 1 := by
        have hsq : ‖x‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simpa [Real.norm_eq_abs, sq_abs] using hrad_eq
        nlinarith [norm_nonneg x]
      have hy_dist : dist ((r / 2) • x + x) x < r := by
        rw [dist_add_self_left, norm_smul, hx_norm, mul_one,
          Real.norm_of_nonneg (half_pos hr_pos).le]
        exact half_lt_self hr_pos
      have hyS := (ceHalfDisk_mem_safeSet_iff ((r / 2) • x + x)).mp (hU_sub (hr_ball hy_dist))
      have hy_sq : ((r / 2) • x + x) 0 ^ 2 + ((r / 2) • x + x) 1 ^ 2 = (1 + r / 2) ^ 2 := by
        have hy0 : ((r / 2) • x + x) 0 = (1 + r / 2) * x 0 := by change r / 2 * x 0 + x 0 = _; ring
        have hy1 : ((r / 2) • x + x) 1 = (1 + r / 2) * x 1 := by change r / 2 * x 1 + x 1 = _; ring
        rw [hy0, hy1]; linear_combination (1 + r / 2) ^ 2 * hrad_eq
      have hc_gt : 1 < (1 + r / 2) ^ 2 := by nlinarith
      linarith [hyS.2]
    exact ⟨hx0_pos, hrad_lt⟩
  · have hp0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hp1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 0 ^ 2 + y 1 ^ 2 < 1} :=
      (isOpen_lt continuous_const hp0).inter
        (isOpen_lt ((hp0.pow 2).add (hp1.pow 2)) continuous_const)
    have hsub : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 0 ^ 2 + y 1 ^ 2 < 1} ⊆
        safeSet (pointwiseMin ceHalfDiskH) :=
      fun y hy ↦ (ceHalfDisk_mem_safeSet_iff y).mpr ⟨hy.1.le, hy.2.le⟩
    exact interior_maximal hsub hopen hx

private lemma ceHalfDisk_inner_grad0 (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (ceHalfDiskH 0) x, v⟫_ℝ = v 0 := by
  rw [inner_gradient_left]
  have hd : HasFDerivAt (ceHalfDiskH 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [hd.fderiv]; rfl

/-- **Section III.B counterexample 1 (`ECC2025.tex`, lines 398–402, 488)**:
on the compact half-disk $\{x \in \mathbb{R}^2 \mid x_0 \ge 0,\; x_0^2 + x_1^2 \le 1\}$, the smooth
vector field $F(x) = (x_1^2 - 2 x_0,\, 1 - 2 x_1)$ is strictly safe (`IsStrictlySafe`) and
satisfies MFCQ (`SatisfiesMFCQ`), yet $L_F h_0(0, 0) = 0$, so `StrictLieBoundary` fails. -/
theorem counterexample_strictSafety_not_strictLieBoundary :
    ∃ (N : ℕ) (_ : NeZero N) (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 F ∧
      (∀ i, ContDiff ℝ 1 (h i)) ∧
      IsCompact (safeSet (pointwiseMin h)) ∧
      SatisfiesMFCQ h ∧
      IsStrictlySafe F (safeSet (pointwiseMin h)) ∧
      ¬ StrictLieBoundary h F := by
  refine ⟨2, inferInstance, ceHalfDiskH, ceHalfDiskF, ceHalfDiskF_contDiff,
    ceHalfDiskH_contDiff, ?_, ?_, ?_, ?_⟩
  · refine isCompact_of_isClosed_normSq_le_one
      (isClosed_pointwiseSafeSet fun i ↦ (ceHalfDiskH_contDiff i).continuous) fun x hx ↦ ?_
    rw [Fin.sum_univ_two]
    exact ((ceHalfDisk_mem_safeSet_iff x).mp hx).2
  · intro x hx
    have hclosed : IsClosed (safeSet (pointwiseMin ceHalfDiskH)) :=
      isClosed_pointwiseSafeSet fun i ↦ (ceHalfDiskH_contDiff i).continuous
    have hxS := (ceHalfDisk_mem_safeSet_iff x).mp (hclosed.frontier_subset hx)
    have hx_not_int : x ∉ interior (safeSet (pointwiseMin ceHalfDiskH)) := hx.2
    rw [ceHalfDisk_interior_eq] at hx_not_int
    have hbdry : x 0 = 0 ∨ x 0 ^ 2 + x 1 ^ 2 = 1 := by
      by_cases h0 : x 0 = 0
      · exact Or.inl h0
      · right; by_contra h1
        exact hx_not_int ⟨lt_of_le_of_ne hxS.1 (Ne.symm h0), lt_of_le_of_ne hxS.2 h1⟩
    by_cases hx0_small : x 0 ≤ 1 / 4
    · refine ⟨WithLp.toLp 2 ![1, -2 * x 1], fun i hi ↦ ?_⟩
      fin_cases i
      · change 0 < ⟪gradient (ceHalfDiskH 0) x, WithLp.toLp 2 ![1, -2 * x 1]⟫_ℝ
        rw [ceHalfDisk_inner_grad0]; norm_num
      · change 0 < ⟪gradient (ceHalfDiskH 1) x, WithLp.toLp 2 ![1, -2 * x 1]⟫_ℝ
        rw [show ceHalfDiskH 1 = fun y ↦ 1 - (y 0 ^ 2 + y 1 ^ 2) from rfl,
          inner_grad_one_sub_normSq]
        change 0 < -(2 * x 0 * 1 + 2 * x 1 * (-2 * x 1))
        have hmin_le : ceHalfDiskH 1 x ≤ ceHalfDiskH 0 x := by
          rw [(mem_activeSet_iff ceHalfDiskH x 1).mp hi]
          exact pointwiseMin_le ceHalfDiskH x 0
        have h1_ge : 0 ≤ ceHalfDiskH 1 x :=
          (le_pointwiseMin_iff _ _ _).mp (mem_safeSet_iff.mp (hclosed.frontier_subset hx)) 1
        have hrad1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
          rcases hbdry with hx0_eq | hrad_eq
          · dsimp [ceHalfDiskH] at hmin_le h1_ge; linarith
          · exact hrad_eq
        nlinarith [sq_nonneg (x 0)]
    · push Not at hx0_small
      have hrad1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        rcases hbdry with hx0_eq | hrad_eq <;> [linarith; exact hrad_eq]
      refine ⟨-x, fun i hi ↦ ?_⟩
      fin_cases i
      · exfalso
        have h0_le : ceHalfDiskH 0 x ≤ ceHalfDiskH 1 x := by
          rw [(mem_activeSet_iff ceHalfDiskH x 0).mp hi]
          exact pointwiseMin_le ceHalfDiskH x 1
        dsimp [ceHalfDiskH] at h0_le; linarith
      · change 0 < ⟪gradient (ceHalfDiskH 1) x, -x⟫_ℝ
        rw [show ceHalfDiskH 1 = fun y ↦ 1 - (y 0 ^ 2 + y 1 ^ 2) from rfl,
          inner_grad_one_sub_normSq]
        change 0 < -(2 * x 0 * (-x 0) + 2 * x 1 * (-x 1))
        linarith
  · intro x₀ hx₀
    have hx₀_S := (ceHalfDisk_mem_safeSet_iff x₀).mp hx₀
    let y₁ : ℝ → ℝ := fun t ↦ 1 / 2 + (x₀ 1 - 1 / 2) * Real.exp (-2 * t)
    let integrand : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * (y₁ s) ^ 2
    let y₀ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) * (x₀ 0 + ∫ s in (0 : ℝ)..t, integrand s)
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y₀ t • e₀ + y₁ t • e₁
    have hy₁_c1 : ContDiff ℝ 1 y₁ :=
      contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))
    have hint_cont : Continuous integrand :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hy₁_c1.continuous.pow 2)
    have hexp2_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s))
        (Real.exp (-2 * t) * -2) t := fun t ↦
      (by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t).exp
    have hy₁_deriv : ∀ t : ℝ, HasDerivAt y₁ (1 - 2 * y₁ t) t := fun t ↦ by
      refine (((hexp2_deriv t).const_mul (x₀ 1 - 1 / 2)).const_add (1 / 2 : ℝ)).congr_deriv ?_
      dsimp [y₁]; ring
    have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (y₁ t ^ 2 - 2 * y₀ t) t := fun t ↦ by
      have hint_d : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, integrand u) (integrand t) t :=
        intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
          (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
      refine ((hexp2_deriv t).mul (hint_d.const_add (x₀ 0))).congr_deriv ?_
      dsimp [y₀, integrand]
      have hexp_cancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination (y₁ t ^ 2) * hexp_cancel
    have hy0_coord : ∀ t : ℝ, (y t) 0 = y₀ t := fun t ↦ by simp [y, e₀, e₁]
    have hy1_coord : ∀ t : ℝ, (y t) 1 = y₁ t := fun t ↦ by simp [y, e₀, e₁]
    have hy_sol : ODE.IsGlobalForwardODESol ceHalfDiskF univ x₀ y := by
      refine ⟨?_, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      · ext i; fin_cases i <;> simp [hy0_coord, hy1_coord, y₀, y₁]
      · refine (((hy₀_deriv t).smul_const e₀).add
          ((hy₁_deriv t).smul_const e₁)).hasDerivWithinAt.congr_deriv ?_
        ext i; fin_cases i <;> simp [ceHalfDiskF, e₀, e₁, hy0_coord, hy1_coord]
    refine ⟨⟨y, hy_sol⟩, fun z hz t ht ↦ ?_⟩
    have h_eq : EqOn z y (Ici 0) :=
      ODE.eqOn_Ici_of_locallyLipschitzOn ceHalfDiskF_contDiff.locallyLipschitz.locallyLipschitzOn
        hz hy_sol
    rw [h_eq ht.le, ceHalfDisk_interior_eq]
    change 0 < (y t) 0 ∧ (y t) 0 ^ 2 + (y t) 1 ^ 2 < 1
    rw [hy0_coord, hy1_coord]
    have hy₀_pos : 0 < y₀ t := by
      have hint_pos : 0 < ∫ s in (0 : ℝ)..t, integrand s := by
        refine intervalIntegral.integral_pos ht hint_cont.continuousOn
          (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
        by_cases hx01 : x₀ 1 = 0
        · refine ⟨t, ⟨ht.le, le_rfl⟩, mul_pos (Real.exp_pos _) (sq_pos_of_pos ?_)⟩
          have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          dsimp [y₁]; rw [hx01]; linarith
        · refine ⟨0, ⟨le_rfl, ht.le⟩, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero ?_)⟩
          simpa [y₁] using hx01
      exact mul_pos (Real.exp_pos _) (by linarith [hx₀_S.1])
    have hy₁_sq_lt : ∀ s : ℝ, 0 < s → y₁ s ^ 2 < 1 := fun s hs ↦ by
      have hx01_abs : x₀ 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x₀ 0), hx₀_S.2]
      have hx01_lo : -1 ≤ x₀ 1 := by nlinarith
      have hx01_hi : x₀ 1 ≤ 1 := by nlinarith
      have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
      have hexp_lt : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hy1_hi : y₁ s < 1 := by dsimp [y₁]; nlinarith
      have hy1_lo : -1 < y₁ s := by dsimp [y₁]; nlinarith
      nlinarith
    let lam : ℝ := Real.exp (-2 * t)
    have hlam_pos : 0 < lam := Real.exp_pos _
    have hlam_lt : lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hy₀_lt : y₀ t < 1 / 2 + (x₀ 0 - 1 / 2) * lam := by
      have hint_lt : (∫ s in (0 : ℝ)..t, integrand s) < ∫ s in (0 : ℝ)..t, Real.exp (2 * s) :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
          hint_cont.continuousOn (by fun_prop)
          (fun s hs ↦ mul_le_of_le_one_right (Real.exp_pos _).le (hy₁_sq_lt s hs.1).le)
          ⟨t / 2, ⟨by linarith, by linarith⟩,
            mul_lt_of_lt_one_right (Real.exp_pos _) (hy₁_sq_lt (t / 2) (half_pos ht))⟩
      have hint_exp : (∫ s in (0 : ℝ)..t, Real.exp (2 * s)) = (Real.exp (2 * t) - 1) / 2 := by
        have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun u ↦ Real.exp (2 * u) / 2) (Real.exp (2 * s)) s := fun s _ ↦ by
          refine (((hasDerivAt_id' s).const_mul (2 : ℝ)).exp.div_const (2 : ℝ)).congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (2 * u)).intervalIntegrable 0 t)]
        simp only [mul_zero, Real.exp_zero]; ring
      have hexp_cancel : lam * Real.exp (2 * t) = 1 := by
        dsimp [lam]; rw [← Real.exp_add]; simp
      have hmul := mul_lt_mul_of_pos_left (hint_lt.trans_eq hint_exp) hlam_pos
      dsimp [y₀, lam]
      linear_combination hmul + (1 / 2 : ℝ) * hexp_cancel
    refine ⟨hy₀_pos, ?_⟩
    let u₀ : ℝ := 1 / 2 + (x₀ 0 - 1 / 2) * lam
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; nlinarith [hx₀_S.1]
    have hy₀_lt_u₀ : y₀ t < u₀ := hy₀_lt
    have hy₀_sq_lt : y₀ t ^ 2 < u₀ ^ 2 := by nlinarith
    have hconv :
        u₀ ^ 2 + y₁ t ^ 2 ≤ (1 - lam) * (1 / 2) + lam * (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by
      have hnn : 0 ≤ lam * (1 - lam) * ((x₀ 0 - 1 / 2) ^ 2 + (x₀ 1 - 1 / 2) ^ 2) := by positivity
      dsimp [u₀, y₁]; linarith
    have hbound_lt : (1 - lam) * (1 / 2) + lam * (x₀ 0 ^ 2 + x₀ 1 ^ 2) < 1 := by
      nlinarith [hx₀_S.2]
    linarith
  · intro hstrict
    have h0_front :
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (safeSet (pointwiseMin ceHalfDiskH)) := by
      have hclosed : IsClosed (safeSet (pointwiseMin ceHalfDiskH)) :=
        isClosed_pointwiseSafeSet fun i ↦ (ceHalfDiskH_contDiff i).continuous
      rw [hclosed.frontier_eq, ceHalfDisk_interior_eq]
      exact ⟨(ceHalfDisk_mem_safeSet_iff 0).mpr ⟨le_rfl, by norm_num⟩, by simp⟩
    have h0_act : (0 : Fin 2) ∈ activeSet ceHalfDiskH (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [mem_activeSet_iff]
      have hval0 : ceHalfDiskH 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
      rw [hval0]; symm
      refine le_antisymm (pointwiseMin_le ceHalfDiskH 0 0) ?_
      rw [le_pointwiseMin_iff]
      intro i; fin_cases i
      · exact le_rfl
      · change 0 ≤ (1 : ℝ) - ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2); norm_num
    have hpos := hstrict 0 h0_front 0 h0_act
    rw [Dynamics.lieDeriv_eq_inner_gradient, ceHalfDisk_inner_grad0] at hpos
    have hF0 : (ceHalfDiskF (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 := by
      dsimp [ceHalfDiskF]; norm_num
    linarith

private noncomputable def cePinchedH : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun x ↦ x 0 ^ 2 * (1 - x 0 ^ 2), fun x ↦ 1 - x 0 ^ 2]

private lemma cePinchedH_contDiff (i : Fin 2) : ContDiff ℝ 1 (cePinchedH i) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  fin_cases i
  · exact (hp0.pow 2).mul (contDiff_const.sub (hp0.pow 2))
  · exact contDiff_const.sub (hp0.pow 2)

private lemma cePinchedH_mem_safeSet_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ safeSet (pointwiseMin cePinchedH) ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 := by
  rw [mem_safeSet_iff, le_pointwiseMin_iff]
  constructor
  · intro hx; have h1 : 0 ≤ 1 - x 0 ^ 2 := hx 1; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩ i
    have h1 : 0 ≤ 1 - x 0 ^ 2 := by nlinarith
    fin_cases i
    · exact mul_nonneg (sq_nonneg _) h1
    · exact h1

private lemma cePinchedH_isCompact : IsCompact (safeSet (pointwiseMin cePinchedH)) := by
  refine isCompact_of_isClosed_normSq_le_one
    (isClosed_pointwiseSafeSet fun i ↦ (cePinchedH_contDiff i).continuous) fun x hx ↦ ?_
  rw [cePinchedH_mem_safeSet_iff] at hx
  rw [Fin.sum_univ_one]
  nlinarith [hx.1, hx.2]

private lemma cePinchedH_interior_eq :
    interior (safeSet (pointwiseMin cePinchedH)) =
      {x : EuclideanSpace ℝ (Fin 1) | -1 < x 0 ∧ x 0 < 1} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hxS := (cePinchedH_mem_safeSet_iff x).mp (interior_subset hx)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_interior.mp hx
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hdist_step : ∀ c : ℝ, |c| < r → dist (c • e₀ + x) x < r := fun c hc ↦ by
      rw [dist_add_self_left, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      exact hc
    have hcoord_step : ∀ c : ℝ, (c • e₀ + x) 0 = c + x 0 := fun c ↦ by
      change c * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 + x 0 = c + x 0; simp
    have hx_gt : -1 < x 0 := by
      by_contra hle
      have hx_eq : x 0 = -1 := le_antisymm (not_lt.mp hle) hxS.1
      have hdist := hdist_step (-(r / 2))
        (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
      have hyS := (cePinchedH_mem_safeSet_iff _).mp (hU_sub (hr_ball hdist))
      rw [hcoord_step, hx_eq] at hyS; linarith [hyS.1]
    have hx_lt : x 0 < 1 := by
      by_contra hge
      have hx_eq : x 0 = 1 := le_antisymm hxS.2 (not_lt.mp hge)
      have hdist := hdist_step (r / 2)
        (by rw [abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
      have hyS := (cePinchedH_mem_safeSet_iff _).mp (hU_sub (hr_ball hdist))
      rw [hcoord_step, hx_eq] at hyS; linarith [hyS.2]
    exact ⟨hx_gt, hx_lt⟩
  · have hp0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | -1 < y 0 ∧ y 0 < 1} :=
      (isOpen_lt continuous_const hp0).inter (isOpen_lt hp0 continuous_const)
    have hsub : {y : EuclideanSpace ℝ (Fin 1) | -1 < y 0 ∧ y 0 < 1} ⊆
        safeSet (pointwiseMin cePinchedH) :=
      fun y hy ↦ (cePinchedH_mem_safeSet_iff y).mpr ⟨hy.1.le, hy.2.le⟩
    exact interior_maximal hsub hopen hx

private lemma cePinchedH_pointwiseMin_zero :
    pointwiseMin cePinchedH (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
  have h0 : cePinchedH 0 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by simp [cePinchedH]
  have h1 : cePinchedH 1 (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by simp [cePinchedH]
  rw [← h0]
  refine le_antisymm (pointwiseMin_le cePinchedH 0 0) (le_pointwiseMin_iff _ _ _ |>.mpr fun i ↦ ?_)
  fin_cases i <;> [exact le_rfl; exact by change cePinchedH 0 0 ≤ cePinchedH 1 0; linarith]

private lemma cePinchedH_inner_grad0 (x v : EuclideanSpace ℝ (Fin 1)) :
    ⟪gradient (cePinchedH 0) x, v⟫_ℝ = (2 * x 0 - 4 * x 0 ^ 3) * v 0 := by
  rw [inner_gradient_left]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd0 := hasFDerivAt_coord_sq (0 : Fin 1) x
  have hd1 : HasFDerivAt (cePinchedH 1) (-(2 * x 0) • p0) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub hd0).congr_fderiv (by ext w; simp [p0])
  have hd : HasFDerivAt (cePinchedH 0) ((2 * x 0 - 4 * x 0 ^ 3) • p0) x :=
    (hd0.mul hd1).congr_fderiv (by
      ext w
      change x 0 ^ 2 * (-(2 * x 0) * p0 w) + (1 - x 0 ^ 2) * (2 * x 0 * p0 w) =
        (2 * x 0 - 4 * x 0 ^ 3) * p0 w
      ring)
  rw [hd.fderiv]; simp [p0]

private lemma cePinchedH_inner_grad1 (x v : EuclideanSpace ℝ (Fin 1)) :
    ⟪gradient (cePinchedH 1) x, v⟫_ℝ = (-2 * x 0) * v 0 := by
  rw [inner_gradient_left]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd1 : HasFDerivAt (cePinchedH 1) ((-2 * x 0) • p0) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_coord_sq (0 : Fin 1) x)).congr_fderiv
      (by ext w; simp [p0])
  rw [hd1.fderiv]; simp [p0]

/-- **Section III.B counterexample 2 (`ECC2025.tex`, lines 472–474)**:
even on a compact safe set $[-1, 1] \subset \mathbb{R}$, the zero level set
$\{x \mid \hat{h}(x) = 0\}$ can intersect $\mathrm{Int}(\hat{\mathcal{S}})$ (so
$0 \in T_\varepsilon$ for every $\varepsilon > 0$), falsifying the claim that $T_\varepsilon$
shrinks to $\partial \hat{\mathcal{S}}$. -/
theorem counterexample_interior_zero_level_compact :
    ∃ (N : ℕ) (_ : NeZero N) (h : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : EuclideanSpace ℝ (Fin 1)),
      (∀ i, ContDiff ℝ 1 (h i)) ∧
      IsCompact (safeSet (pointwiseMin h)) ∧
      x ∈ interior (safeSet (pointwiseMin h)) ∧
      pointwiseMin h x = 0 ∧
      ∀ ε > (0 : ℝ), x ∈ epsTube h ε := by
  refine ⟨2, inferInstance, cePinchedH, 0, cePinchedH_contDiff, cePinchedH_isCompact, ?_,
    cePinchedH_pointwiseMin_zero, fun ε hε ↦
      ⟨cePinchedH_pointwiseMin_zero.ge, cePinchedH_pointwiseMin_zero.le.trans hε.le⟩⟩
  rw [cePinchedH_interior_eq]; simp

/-- **Section III.B counterexample 3 (strengthened failure of Lemma 1 and Theorem 3 under
`StrictLieBoundary` alone)**: on the compact safe set $[-1, 1] \subset \mathbb{R}$ defined by
$h_0(x) = x^2(1 - x^2)$ and $h_1(x) = 1 - x^2$ with smooth vector field $F(x) = -x$,
`SatisfiesMFCQ`, `IsStrictlySafe`, and `StrictLieBoundary` (on $\partial \hat{\mathcal{S}} =
\{-1, 1\}$) all hold, yet $x = 0$ is an interior zero of $\hat{h}$ with $L_F h_0(0) = 0$,
refuting `StrictLieBoundaryOnZeroSet`, the active $\varepsilon$-tube positivity property in
Lemma 1 (`ECC2025.tex`, Eq. (24)), and `IsCBF` for `softMin h θ` for every $\theta \ge 8$. -/
theorem counterexample_strictLieBoundary_not_cbf_compact :
    ∃ (N : ℕ) (_ : NeZero N) (h : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 F ∧
      (∀ i, ContDiff ℝ 1 (h i)) ∧
      IsCompact (safeSet (pointwiseMin h)) ∧
      SatisfiesMFCQ h ∧
      IsStrictlySafe F (safeSet (pointwiseMin h)) ∧
      StrictLieBoundary h F ∧
      ¬ StrictLieBoundaryOnZeroSet h F ∧
      (∀ ε > (0 : ℝ), ∃ x ∈ epsTube h ε, ∃ i ∈ activeSet h x,
        lieDeriv (h i) (F x) x ≤ 0) ∧
      (∀ θ ≥ (8 : ℝ), ¬ IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ)) := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
  have hF_c1 : ContDiff ℝ 1 F := contDiff_id.neg
  have hfront_pos :
      ∀ x ∈ frontier (safeSet (pointwiseMin cePinchedH)),
        ∀ i : Fin 2, 0 < ⟪gradient (cePinchedH i) x, F x⟫_ℝ := by
    intro x hx i
    have hclosed : IsClosed (safeSet (pointwiseMin cePinchedH)) :=
      isClosed_pointwiseSafeSet fun j ↦ (cePinchedH_contDiff j).continuous
    rw [hclosed.frontier_eq, cePinchedH_interior_eq] at hx
    have hxS := (cePinchedH_mem_safeSet_iff x).mp hx.1
    have hx_sq : x 0 ^ 2 = 1 := by
      by_cases hgt : -1 < x 0
      · have hx1 : x 0 = 1 := le_antisymm hxS.2 (not_lt.mp fun hlt ↦ hx.2 ⟨hgt, hlt⟩)
        rw [hx1]; norm_num
      · have hxm1 : x 0 = -1 := le_antisymm (not_lt.mp hgt) hxS.1
        rw [hxm1]; norm_num
    have hFx0 : (F x) 0 = -x 0 := rfl
    fin_cases i
    · change 0 < ⟪gradient (cePinchedH 0) x, F x⟫_ℝ
      rw [cePinchedH_inner_grad0, hFx0]; nlinarith [hx_sq]
    · change 0 < ⟪gradient (cePinchedH 1) x, F x⟫_ℝ
      rw [cePinchedH_inner_grad1, hFx0]; nlinarith [hx_sq]
  have hstrict_safe : IsStrictlySafe F (safeSet (pointwiseMin cePinchedH)) := by
    intro x₀ hx₀
    have hx₀_S := (cePinchedH_mem_safeSet_iff x₀).mp hx₀
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • x₀
    have hy_sol : ODE.IsGlobalForwardODESol F univ x₀ y := by
      refine ODE.isGlobalForwardODESol_iff.mpr ⟨by simp [y], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      refine (h1.smul_const x₀).hasDerivWithinAt.congr_deriv ?_
      simp [F, y, neg_smul]
    refine ⟨⟨y, hy_sol⟩, fun z hz t ht ↦ ?_⟩
    have h_eq : EqOn z y (Ici 0) :=
      ODE.eqOn_Ici_of_locallyLipschitzOn hF_c1.locallyLipschitz.locallyLipschitzOn hz hy_sol
    rw [h_eq ht.le, cePinchedH_interior_eq]
    change -1 < (y t) 0 ∧ (y t) 0 < 1
    have hy0 : (y t) 0 = Real.exp (-t) * x₀ 0 := rfl
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    rw [hy0]
    exact ⟨by nlinarith [hx₀_S.1], by nlinarith [hx₀_S.2]⟩
  have h0_act : (0 : Fin 2) ∈ activeSet cePinchedH (0 : EuclideanSpace ℝ (Fin 1)) := by
    rw [mem_activeSet_iff, cePinchedH_pointwiseMin_zero]; simp [cePinchedH]
  have hL0_zero : lieDeriv (cePinchedH 0) (F 0) 0 = 0 := by
    rw [lieDeriv_def, cePinchedH_inner_grad0]; simp [F]
  have hnot_zero : ¬ StrictLieBoundaryOnZeroSet cePinchedH F := fun hzero ↦ by
    have hlt : 0 < lieDeriv (cePinchedH 0) (F 0) 0 := hzero 0 cePinchedH_pointwiseMin_zero 0 h0_act
    linarith
  have htube_nonpos :
      ∀ ε > (0 : ℝ), ∃ x ∈ epsTube cePinchedH ε, ∃ i ∈ activeSet cePinchedH x,
        lieDeriv (cePinchedH i) (F x) x ≤ 0 := fun ε hε ↦
    ⟨0, ⟨cePinchedH_pointwiseMin_zero.ge, cePinchedH_pointwiseMin_zero.le.trans hε.le⟩,
      0, h0_act, hL0_zero.le⟩
  have hnot_cbf :
      ∀ θ ≥ (8 : ℝ), ¬ IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin cePinchedH θ) := by
    intro θ hθ ⟨_, α, hα, hspec⟩
    have hθ_pos : 0 < θ := by linarith
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have he₀_coord : ∀ s : ℝ, (s • e₀) 0 = s := fun s ↦ by
      change s * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = s; simp
    let φ : ℝ → ℝ := fun s ↦ softMin cePinchedH θ (s • e₀)
    have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) :=
      ((continuous_softMin (fun i ↦ (cePinchedH_contDiff i).continuous) θ).comp
        (continuous_id.smul continuous_const)).continuousOn
    have hφ0_neg : φ 0 < 0 := by
      dsimp [φ]
      rw [zero_smul, softMin_def, Fin.sum_univ_two,
        show cePinchedH 0 (0 : EuclideanSpace ℝ (Fin 1)) = 0 by simp [cePinchedH],
        show cePinchedH 1 (0 : EuclideanSpace ℝ (Fin 1)) = 1 by simp [cePinchedH] ]
      simp only [mul_zero, Real.exp_zero, mul_one]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr hθ_pos))
        (Real.log_pos (by linarith [Real.exp_pos (-θ)]))
    have htwo_lt_exp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hlog2_lt_one : Real.log 2 < 1 :=
      (Real.log_lt_log (by norm_num) htwo_lt_exp1).trans_eq (Real.log_exp 1)
    have hφhalf_pos : 0 < φ (1 / 2) := by
      let x₁ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
      have hx₁0 : x₁ 0 = 1 / 2 := he₀_coord (1 / 2)
      have hv0 : cePinchedH 0 x₁ = 3 / 16 := by dsimp [cePinchedH]; rw [hx₁0]; norm_num
      have hv1 : cePinchedH 1 x₁ = 3 / 4 := by dsimp [cePinchedH]; rw [hx₁0]; norm_num
      have hmin_eq : pointwiseMin cePinchedH x₁ = 3 / 16 := by
        rw [← hv0]
        refine le_antisymm (pointwiseMin_le cePinchedH x₁ 0)
          (le_pointwiseMin_iff _ _ _ |>.mpr fun i ↦ ?_)
        fin_cases i <;> [exact le_rfl; exact by change cePinchedH 0 x₁ ≤ cePinchedH 1 x₁; linarith]
      have hlb := pointwiseMin_sub_log_div_le_softMin hθ_pos cePinchedH x₁
      have hdiv_le : Real.log 2 / θ ≤ Real.log 2 / 8 :=
        div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le (by norm_num) hθ
      change 0 < softMin cePinchedH θ x₁
      linarith
    obtain ⟨t, ht_Icc, ht_eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hφ_cont ⟨hφ0_neg.le, hφhalf_pos.le⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 fun h0 ↦ by rw [← h0] at ht_eq; linarith
    have ht_lt : t < 1 / 2 := lt_of_le_of_ne ht_Icc.2 fun h12 ↦ by rw [h12] at ht_eq; linarith
    let x : EuclideanSpace ℝ (Fin 1) := t • e₀
    have hx_coord : x 0 = t := he₀_coord t
    have hx_soft0 : softMin cePinchedH θ x = 0 := ht_eq
    have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have ht_sq_lt : t ^ 2 < 1 / 4 := by nlinarith
    have hgap_gt : 9 / 16 < cePinchedH 1 x - cePinchedH 0 x := by
      rw [show cePinchedH 1 x - cePinchedH 0 x = (1 - t ^ 2) ^ 2 by
        dsimp [cePinchedH]; rw [hx_coord]; ring]
      nlinarith
    have hexp4_lt : (16 : ℝ) < Real.exp (θ * (cePinchedH 1 x - cePinchedH 0 x)) := by
      have h16 : (16 : ℝ) < Real.exp 4 := by
        have hp := pow_lt_pow_left₀ htwo_lt_exp1 (by norm_num) (by decide : 4 ≠ 0)
        rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; exact hp
      exact h16.trans (Real.exp_lt_exp.mpr (by nlinarith))
    have hw_lt :
        softMinWeight cePinchedH θ 1 x < (1 / 16) * softMinWeight cePinchedH θ 0 x := by
      rw [softMinWeight_def, softMinWeight_def]
      have hden_pos : 0 < ∑ j : Fin 2, Real.exp (-θ * cePinchedH j x) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hexp_mul : 16 * Real.exp (-θ * cePinchedH 1 x) < Real.exp (-θ * cePinchedH 0 x) := by
        have h1 := mul_lt_mul_of_pos_right hexp4_lt (Real.exp_pos (-θ * cePinchedH 1 x))
        rw [← Real.exp_add, show θ * (cePinchedH 1 x - cePinchedH 0 x) + -θ * cePinchedH 1 x =
          -θ * cePinchedH 0 x by ring] at h1
        exact h1
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hden_pos]
      linarith
    have hlie_neg : lieDeriv (softMin cePinchedH θ) (F x) x < 0 := by
      rw [lieDeriv_def,
        gradient_softMin hθ_pos.ne'
          (fun i ↦ (cePinchedH_contDiff i).differentiable one_ne_zero x),
        sum_inner, Fin.sum_univ_two]
      simp_rw [real_inner_smul_left]
      rw [cePinchedH_inner_grad0, cePinchedH_inner_grad1]
      have hFx0 : (F x) 0 = -t := by change -(x 0) = -t; rw [hx_coord]
      rw [hx_coord, hFx0]
      have hL0 : (2 * t - 4 * t ^ 3) * -t ≤ -t ^ 2 := by
        rw [show (2 * t - 4 * t ^ 3) * -t = -2 * t ^ 2 * (1 - 2 * t ^ 2) by ring]; nlinarith
      rw [show -2 * t * -t = 2 * t ^ 2 by ring]
      set w₀ := softMinWeight cePinchedH θ 0 x
      have hw₀_pos : 0 < w₀ := softMinWeight_pos cePinchedH θ 0 x
      have hterm0 := mul_le_mul_of_nonneg_left hL0 hw₀_pos.le
      have hterm1 := mul_lt_mul_of_pos_right hw_lt (by positivity : 0 < 2 * t ^ 2)
      have hwt_pos : 0 < w₀ * t ^ 2 := mul_pos hw₀_pos ht_sq_pos
      linarith
    obtain ⟨_, _, hlt⟩ :=
      hspec x (mem_safeSet_iff.mpr hx_soft0.ge)
        (-lieDeriv (softMin cePinchedH θ) (F x) x) (neg_pos.mpr hlie_neg)
    rw [hx_soft0, hα.map_zero] at hlt
    change -0 - -lieDeriv (softMin cePinchedH θ) (F x) x <
      lieDeriv (softMin cePinchedH θ) (F x) x at hlt
    linarith
  exact ⟨2, inferInstance, cePinchedH, F, hF_c1, cePinchedH_contDiff, cePinchedH_isCompact,
    fun x hx ↦ ⟨F x, fun i _ ↦ hfront_pos x hx i⟩, hstrict_safe,
    (strictLieBoundary_def cePinchedH F).mpr fun x hx i _ ↦ hfront_pos x hx i,
    hnot_zero, htube_nonpos, hnot_cbf⟩

private noncomputable def ceDiskCapH : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2), fun x ↦ 1 / 2 + x 0]

private noncomputable def ceDiskCapF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 + 1 / 4, -x 1]

private lemma ceDiskCapH_contDiff (i : Fin 2) : ContDiff ℝ 1 (ceDiskCapH i) := by
  fin_cases i
  · exact contDiff_one_sub_normSq
  · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

private lemma ceDiskCapF_contDiff : ContDiff ℝ 1 ceDiskCapF := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : ceDiskCapF = fun x ↦
      (-x 0 + 1 / 4) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (-x 1) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext x i; fin_cases i <;> simp [ceDiskCapF]
  rw [heq]
  exact ((hp0.neg.add contDiff_const).smul contDiff_const).add (hp1.neg.smul contDiff_const)

private lemma ceDiskCap_mem_safeSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ safeSet (pointwiseMin ceDiskCapH) ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ -1 / 2 ≤ x 0 := by
  rw [mem_safeSet_iff, le_pointwiseMin_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> dsimp [ceDiskCapH] <;> linarith⟩
  have hx0 : 0 ≤ 1 - (x 0 ^ 2 + x 1 ^ 2) := hx 0
  have hx1 : 0 ≤ 1 / 2 + x 0 := hx 1
  exact ⟨by linarith, by linarith⟩

private lemma ceDiskCap_isCompact : IsCompact (safeSet (pointwiseMin ceDiskCapH)) := by
  refine isCompact_of_isClosed_normSq_le_one
    (isClosed_pointwiseSafeSet fun i ↦ (ceDiskCapH_contDiff i).continuous) fun x hx ↦ ?_
  rw [Fin.sum_univ_two]; exact ((ceDiskCap_mem_safeSet_iff x).mp hx).1

private lemma ceDiskCap_nonempty : (safeSet (pointwiseMin ceDiskCapH)).Nonempty :=
  ⟨0, (ceDiskCap_mem_safeSet_iff 0).mpr ⟨by norm_num, by norm_num⟩⟩

private lemma ceDiskCap_mem_interior {x : EuclideanSpace ℝ (Fin 2)}
    (hrad : x 0 ^ 2 + x 1 ^ 2 < 1) (hx0 : -1 / 2 < x 0) :
    x ∈ interior (safeSet (pointwiseMin ceDiskCapH)) := by
  have hp0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ -1 / 2 < y 0} :=
    (isOpen_lt ((hp0.pow 2).add (hp1.pow 2)) continuous_const).inter
      (isOpen_lt continuous_const hp0)
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ -1 / 2 < y 0} ⊆
      safeSet (pointwiseMin ceDiskCapH) :=
    fun y hy ↦ (ceDiskCap_mem_safeSet_iff y).mpr ⟨hy.1.le, hy.2.le⟩
  exact interior_maximal hsub hopen ⟨hrad, hx0⟩

private lemma ceDiskCap_inner_grad1 (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (ceDiskCapH 1) x, v⟫_ℝ = v 0 := by
  rw [inner_gradient_left]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hd : HasFDerivAt (ceDiskCapH 1) p0 x :=
    ((hasFDerivAt_const (1 / 2 : ℝ) x).add (p0.hasFDerivAt (x := x))).congr_fderiv
      (by ext w; simp [p0])
  rw [hd.fderiv]; rfl

private lemma ceDiskCap_strictLieBoundaryOnZeroSet :
    StrictLieBoundaryOnZeroSet ceDiskCapH ceDiskCapF := by
  intro x hx i hi
  have hi_eq : ceDiskCapH i x = 0 := by rw [← hx]; exact (mem_activeSet_iff ceDiskCapH x i).mp hi
  fin_cases i
  · change 0 < lieDeriv (ceDiskCapH 0) (ceDiskCapF x) x
    rw [lieDeriv_def, show ceDiskCapH 0 = fun y ↦ 1 - (y 0 ^ 2 + y 1 ^ 2) from rfl,
      inner_grad_one_sub_normSq]
    change 0 < -(2 * x 0 * (-x 0 + 1 / 4) + 2 * x 1 * -x 1)
    have hx_sq_eq : x 0 ^ 2 + x 1 ^ 2 = 1 := by dsimp [ceDiskCapH] at hi_eq; linarith
    nlinarith
  · change 0 < lieDeriv (ceDiskCapH 1) (ceDiskCapF x) x
    rw [lieDeriv_def, ceDiskCap_inner_grad1]
    change 0 < -x 0 + 1 / 4
    have hx0_eq : x 0 = -1 / 2 := by dsimp [ceDiskCapH] at hi_eq; linarith
    linarith

private lemma ceDiskCap_satisfiesMFCQ : SatisfiesMFCQ ceDiskCapH := by
  intro x hx
  have hclosed : IsClosed (safeSet (pointwiseMin ceDiskCapH)) :=
    isClosed_pointwiseSafeSet fun i ↦ (ceDiskCapH_contDiff i).continuous
  have hxS := (ceDiskCap_mem_safeSet_iff x).mp (hclosed.frontier_subset hx)
  have hmin_ge : 0 ≤ pointwiseMin ceDiskCapH x :=
    mem_safeSet_iff.mp (hclosed.frontier_subset hx)
  have hmin_le : pointwiseMin ceDiskCapH x ≤ 0 := by
    by_cases hrad : x 0 ^ 2 + x 1 ^ 2 = 1
    · have h0 : ceDiskCapH 0 x = 0 := by dsimp [ceDiskCapH]; linarith
      rw [← h0]; exact pointwiseMin_le ceDiskCapH x 0
    · have hx0 : x 0 = -1 / 2 := by
        by_contra hne
        exact hx.2 (ceDiskCap_mem_interior
          (lt_of_le_of_ne hxS.1 hrad) (lt_of_le_of_ne hxS.2 (Ne.symm hne)))
      have h1 : ceDiskCapH 1 x = 0 := by dsimp [ceDiskCapH]; linarith
      rw [← h1]; exact pointwiseMin_le ceDiskCapH x 1
  refine ⟨ceDiskCapF x, fun i hi ↦ ?_⟩
  rw [← lieDeriv_def]
  exact ceDiskCap_strictLieBoundaryOnZeroSet x (le_antisymm hmin_le hmin_ge) i hi

private lemma ceDiskCap_isStrictlySafe :
    IsStrictlySafe ceDiskCapF (safeSet (pointwiseMin ceDiskCapH)) := by
  intro x₀ hx₀
  have hx₀_S := (ceDiskCap_mem_safeSet_iff x₀).mp hx₀
  let y₀ : ℝ → ℝ := fun t ↦ 1 / 4 + Real.exp (-t) * (x₀ 0 - 1 / 4)
  let y₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * x₀ 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![y₀ t, y₁ t]
  have hy_eq : y = fun t ↦ y₀ t • e₀ + y₁ t • e₁ := by
    ext t i; fin_cases i <;> simp [y, y₀, y₁, e₀, e₁]
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    fun t ↦ by simpa using (hasDerivAt_id' t).neg.exp
  have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (-y₀ t + 1 / 4) t := fun t ↦ by
    refine (((hexp_deriv t).mul_const (x₀ 0 - 1 / 4)).const_add (1 / 4 : ℝ)).congr_deriv ?_
    dsimp [y₀]; ring
  have hy₁_deriv : ∀ t : ℝ, HasDerivAt y₁ (-y₁ t) t := fun t ↦ by
    refine ((hexp_deriv t).mul_const (x₀ 1)).congr_deriv ?_
    dsimp [y₁]; ring
  have hy0_coord : ∀ t : ℝ, (y t) 0 = y₀ t := fun _ ↦ rfl
  have hy1_coord : ∀ t : ℝ, (y t) 1 = y₁ t := fun _ ↦ rfl
  have hy_sol : ODE.IsGlobalForwardODESol ceDiskCapF univ x₀ y := by
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨?_, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    · ext i; fin_cases i <;> simp [hy0_coord, hy1_coord, y₀, y₁]
    · rw [hy_eq]
      refine (((hy₀_deriv t).smul_const e₀).add
        ((hy₁_deriv t).smul_const e₁)).hasDerivWithinAt.congr_deriv ?_
      ext i; fin_cases i <;> simp [ceDiskCapF, e₀, e₁]
  refine ⟨⟨y, hy_sol⟩, fun z hz t ht ↦ ?_⟩
  have h_eq : EqOn z y (Ici 0) :=
    ODE.eqOn_Ici_of_locallyLipschitzOn ceDiskCapF_contDiff.locallyLipschitz.locallyLipschitzOn
      hz hy_sol
  rw [h_eq ht.le]
  refine ceDiskCap_mem_interior ?_ ?_
  · rw [hy0_coord, hy1_coord]
    let lam : ℝ := Real.exp (-t)
    have hlam_pos : 0 < lam := Real.exp_pos _
    have hlam_lt : lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hid :
        (1 / 4 + lam * (x₀ 0 - 1 / 4)) ^ 2 + (lam * x₀ 1) ^ 2 +
            lam * (1 - lam) * ((x₀ 0 - 1 / 4) ^ 2 + x₀ 1 ^ 2) =
          (1 - lam) * (1 / 16) + lam * (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by
      ring
    have hnn : 0 ≤ lam * (1 - lam) * ((x₀ 0 - 1 / 4) ^ 2 + x₀ 1 ^ 2) := by positivity
    have hbound : (1 - lam) * (1 / 16) + lam * (x₀ 0 ^ 2 + x₀ 1 ^ 2) < 1 := by
      nlinarith [hx₀_S.1]
    change (1 / 4 + lam * (x₀ 0 - 1 / 4)) ^ 2 + (lam * x₀ 1) ^ 2 < 1
    linarith
  · rw [hy0_coord]
    let lam : ℝ := Real.exp (-t)
    have hlam_pos : 0 < lam := Real.exp_pos _
    have hlam_lt : lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    change -1 / 2 < 1 / 4 + lam * (x₀ 0 - 1 / 4)
    nlinarith [hx₀_S.2]

/-- **Section III.B counterexample 4 (`ECC2025.tex`, Eq. (25),
lines 496–497, 538–551)**: on the compact 2D disk-cap safe set
$\hat{\mathcal{S}} = \{x \in \mathbb{R}^2 \mid x_0^2 + x_1^2 \le 1,\; x_0 \ge -1/2\}$ with
$h_0(x) = 1 - (x_0^2 + x_1^2)$, $h_1(x) = 1/2 + x_0$, and $F(x) = (-x_0 + 1/4, -x_1)$, all
Lemma 1 hypotheses (`ContDiff`, `IsCompact`, `Nonempty`, `SatisfiesMFCQ`, `IsStrictlySafe`, and
`StrictLieBoundaryOnZeroSet`) hold simultaneously, yet near the boundary corners
$(-1/2, \pm\sqrt{3}/2)$, for every $\varepsilon > 0$ there exist $x \in T_\varepsilon$ and
inactive $j \in \mathcal{P}(x)$ with $\delta_j(x)$ arbitrarily small, so
$\inf_{x \in T_\varepsilon} \min_{j \in \mathcal{P}(x)} \delta_j(x) = 0$ and no uniform positive
lower bound $\min_{j \in \mathcal{P}(x)} \delta_j(x) \ge d > 0$ holds on $T_\varepsilon$. -/
theorem counterexample_inactive_gap_not_bounded_below :
    ∃ (N : ℕ) (_ : NeZero N) (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ContDiff ℝ 1 (h i)) ∧
      ContDiff ℝ 1 F ∧
      IsCompact (safeSet (pointwiseMin h)) ∧
      (safeSet (pointwiseMin h)).Nonempty ∧
      SatisfiesMFCQ h ∧
      IsStrictlySafe F (safeSet (pointwiseMin h)) ∧
      StrictLieBoundaryOnZeroSet h F ∧
      ∀ ε > (0 : ℝ), ¬ ∃ d > (0 : ℝ),
        ∀ x ∈ epsTube h ε, ∀ j ∈ inactiveSet h x, d ≤ gap h j x := by
  refine ⟨2, inferInstance, ceDiskCapH, ceDiskCapF, ceDiskCapH_contDiff, ceDiskCapF_contDiff,
    ceDiskCap_isCompact, ceDiskCap_nonempty, ceDiskCap_satisfiesMFCQ, ceDiskCap_isStrictlySafe,
    ceDiskCap_strictLieBoundaryOnZeroSet, fun ε hε ⟨d, hd, hbound⟩ ↦ ?_⟩
  let δ : ℝ := min (1 / 4) (min (ε / 2) (d / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hε) (half_pos hd))
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_d : δ < d :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd))
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, Real.sqrt (3 / 4 - δ)]
  have hx0_coord : x 0 = -1 / 2 := rfl
  have hx1_coord : x 1 = Real.sqrt (3 / 4 - δ) := rfl
  have hx0 : ceDiskCapH 0 x = δ := by
    dsimp [ceDiskCapH]
    rw [hx0_coord, hx1_coord, Real.sq_sqrt (by linarith)]
    ring
  have hx1 : ceDiskCapH 1 x = 0 := by
    dsimp [ceDiskCapH]
    rw [hx0_coord]
    ring
  have hmin : pointwiseMin ceDiskCapH x = 0 := by
    rw [← hx1]
    refine le_antisymm (pointwiseMin_le ceDiskCapH x 1) ?_
    rw [le_pointwiseMin_iff]
    intro i; fin_cases i
    · change ceDiskCapH 1 x ≤ ceDiskCapH 0 x; linarith
    · exact le_rfl
  have hx_tube : x ∈ epsTube ceDiskCapH ε := ⟨hmin.ge, hmin.le.trans hε.le⟩
  have h0_inact : (0 : Fin 2) ∈ inactiveSet ceDiskCapH x := by
    rw [mem_inactiveSet_iff, hx0, hmin]; exact hδ_pos.ne'
  have hgap : gap ceDiskCapH 0 x = δ := by rw [gap_def, hx0, hmin, sub_zero]
  have hle := hbound x hx_tube 0 h0_inact
  linarith

end Counterexamples

/-! ## 2. Joint Non-Vacuity Witness -/

section JointWitness

/-- **Joint non-vacuity witness for `isCBF_softMin_compact_openLoop`**: on
`EuclideanSpace ℝ (Fin 2)` with `h 0 x = 1 - (x 0 ^ 2 + x 1 ^ 2)`, `h 1 x = 1 / 2 + x 0`,
bounded scalar control `Uset = Icc (-1 : ℝ) 1`, control-affine dynamics
`f x u = (-x 0 + 1 / 4 + u, -x 1)`, and admissible feedback `k x = 0`, all hypotheses of
`isCBF_softMin_compact_openLoop` hold jointly on a nonempty compact safe set and yield a strictly
positive threshold `θ_star` above which `softMin h θ` is a CBF for `(f, Uset)`. -/
theorem witness_compactSoftMin_fin2 :
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2), fun x ↦ 1 / 2 + x 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ WithLp.toLp 2 ![-x 0 + 1 / 4 + u, -x 1]
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let Uset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ f x (k x)
    (∀ i : Fin 2, ContDiff ℝ 1 (h i)) ∧
    ContDiff ℝ 1 F ∧
    (∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset) ∧
    IsCompact (safeSet (pointwiseMin h)) ∧
    (safeSet (pointwiseMin h)).Nonempty ∧
    StrictLieBoundaryOnZeroSet h F ∧
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsCBF f Uset (softMin h θ) := by
  dsimp only
  have hF_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![-x 0 + 1 / 4 + (0 : ℝ), -x 1]) = ceDiskCapF := by
    ext x i
    fin_cases i <;> simp [ceDiskCapF]
  have hF_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![-x 0 + 1 / 4 + (0 : ℝ), -x 1]) := by
    rw [hF_eq]
    exact ceDiskCapF_contDiff
  have hpos : StrictLieBoundaryOnZeroSet ceDiskCapH
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![-x 0 + 1 / 4 + (0 : ℝ), -x 1]) := by
    rw [hF_eq]
    exact ceDiskCap_strictLieBoundaryOnZeroSet
  have hk_mem : ∀ x ∈ safeSet (pointwiseMin ceDiskCapH), (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  exact ⟨ceDiskCapH_contDiff, hF_c1, hk_mem, ceDiskCap_isCompact, ceDiskCap_nonempty, hpos,
    isCBF_softMin_compact_openLoop hF_c1.locallyLipschitz ceDiskCapH_contDiff
      ceDiskCap_isCompact hk_mem hpos⟩

end JointWitness

end Papers.arxiv_2511_13499
