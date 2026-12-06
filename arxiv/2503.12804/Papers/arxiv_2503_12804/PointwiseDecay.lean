module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyou Wang, "A remark on isolated
   removable singularity of harmonic maps in dimension two", arXiv:2503.12804,
   https://arxiv.org/abs/2503.12804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UniformSpace.Cauchy
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Pointwise Gradient Decay and Continuous Extension Across an Isolated Singularity

Given a smooth solution `U : B_R(0) \ {0} → ℝ^L` (taking values in a compact set `K ⊆ W`) of a
quadratic-gradient semilinear elliptic system `ΔU + B(U)(∇U, ∇U) = 0` in dimension two, satisfying
a self-similar gradient bound `|∇U(x)| ≤ C₀ / |x|` together with Morrey-type Dirichlet energy decay
`∫_{B_r(0)} |∇U|² ≤ M r^{2α}` (`0 < α < 1`), this module establishes under standard Lean axioms:

1. **Unit-disk Newtonian potential gradient estimate**: localizing on `B_1(0) ⊂ ℂ` after
   subtracting the mean over `B_{7/8}(0)` and representing the cut-off function via convolution with
   `TauCeti.planarNewtonianKernel`, Hölder's inequality (`p = 4`) near the origin combined with the
   Poincaré–Wirtinger inequality on the outer annulus bounds `‖DU(0)‖`.
2. **Two-pass dyadic rescaling on `B_{‖z‖/2}(z)`**: rescaling around `z ≠ 0` first improves
   `‖DU(z)‖ = O(‖z‖⁻¹)` to `O(‖z‖^{α/2 - 1})`, and a second pass upgrades this to the sharp power
   decay `‖DU(z)‖ ≤ C₁ ‖x‖^{α - 1}`.
3. **Continuous extension across the origin**: integrating the power gradient bound along chords and
   reparameterized rays yields Hölder oscillation decay near `0`, proving that `U` has a limit
   `u₀ ∈ K` at `0` and extends continuously to `B_R(0)`.

## Main declarations

* `Papers.«arxiv-2503.12804».exists_continuous_extension_and_fderiv_rpow_bound`: sharp pointwise
  gradient decay `‖fderiv ℝ U x‖ ≤ C₁ * ‖x‖ ^ (α - 1)` near `0` and continuous `K`-valued extension
  across `0`.

## Source correspondence

* `main.tex`, Section 2, Proof of Theorem 1.2 (`\ref{removability}`,
  lines 460–466): passage from the Morrey Dirichlet energy bound and self-similar gradient bound to
  Hölder continuity across `0` and quantitative first-derivative power decay.
-/

public section

namespace Papers.arxiv_2503_12804

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff

/-! ### 1. Euclidean Norm, Coordinate Projection, and Compactness Helpers -/

private noncomputable abbrev e2C : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma ball_half_norm_bounds {E : Type*} [SeminormedAddCommGroup E] {z x : E}
    (hx : x ∈ ball z (‖z‖ / 2)) : ‖z‖ / 2 < ‖x‖ ∧ ‖x‖ < (3 / 2 : ℝ) * ‖z‖ := by
  have hxz : ‖x - z‖ < ‖z‖ / 2 := mem_ball_iff_norm.mp hx
  have h1 := norm_sub_norm_le z x
  have h2 := norm_add_le (x - z) z
  rw [norm_sub_rev] at h1
  rw [sub_add_cancel] at h2
  exact ⟨by linarith, by linarith⟩

private lemma norm_le_sum_abs_coord {L : ℕ} (w : EuclideanSpace ℝ (Fin L)) :
    ‖w‖ ≤ ∑ ℓ : Fin L, |w ℓ| := by
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun ℓ _ ↦ abs_nonneg (w ℓ))

private lemma fderiv_coord_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {U : E → EuclideanSpace ℝ (Fin L)} {x : E} (hU : DifferentiableAt ℝ U x) (ℓ : Fin L) :
    fderiv ℝ (fun y ↦ U y ℓ) x =
      (EuclideanSpace.proj ℓ : EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ).comp (fderiv ℝ U x) := by
  let π : EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ := EuclideanSpace.proj ℓ
  change fderiv ℝ (π ∘ U) x = π.comp (fderiv ℝ U x)
  rw [fderiv_comp x π.differentiableAt hU, π.fderiv]

private lemma opNorm_le_sum_coord_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {U : E → EuclideanSpace ℝ (Fin L)} {x : E} (hU : DifferentiableAt ℝ U x) :
    ‖fderiv ℝ U x‖ ≤ ∑ ℓ : Fin L, ‖fderiv ℝ (fun y ↦ U y ℓ) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  calc ‖fderiv ℝ U x v‖
      ≤ ∑ ℓ : Fin L, |fderiv ℝ U x v ℓ| := norm_le_sum_abs_coord _
    _ = ∑ ℓ : Fin L, ‖fderiv ℝ (fun y ↦ U y ℓ) x v‖ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [fderiv_coord_eq hU ℓ, ContinuousLinearMap.comp_apply, Real.norm_eq_abs]; rfl
    _ ≤ ∑ ℓ : Fin L, ‖fderiv ℝ (fun y ↦ U y ℓ) x‖ * ‖v‖ :=
        Finset.sum_le_sum fun ℓ _ ↦ ContinuousLinearMap.le_opNorm _ v
    _ = (∑ ℓ : Fin L, ‖fderiv ℝ (fun y ↦ U y ℓ) x‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma norm_coord_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {U : E → EuclideanSpace ℝ (Fin L)} {x : E} (hU : DifferentiableAt ℝ U x) (ℓ : Fin L) :
    ‖fderiv ℝ (fun y ↦ U y ℓ) x‖ ≤ ‖fderiv ℝ U x‖ := by
  rw [fderiv_coord_eq hU ℓ]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  exact (PiLp.norm_apply_le (fderiv ℝ U x v) ℓ).trans (ContinuousLinearMap.le_opNorm _ v)

private lemma opNorm_sq_le_sum_single_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  set S := ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  suffices h : ‖A‖ ≤ Real.sqrt S by
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hS)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hv_norm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hAv : ‖A v‖ ≤ |v 0| * ‖A (EuclideanSpace.single 0 1)‖ +
      |v 1| * ‖A (EuclideanSpace.single 1 1)‖ := by
    calc ‖A v‖ = ‖v 0 • A (EuclideanSpace.single 0 1) + v 1 • A (EuclideanSpace.single 1 1)‖ := by
          conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]
      _ ≤ ‖v 0 • A (EuclideanSpace.single 0 1)‖ + ‖v 1 • A (EuclideanSpace.single 1 1)‖ :=
          norm_add_le _ _
      _ = _ := by simp [norm_smul, Real.norm_eq_abs]
  rw [← Real.sqrt_sq (norm_nonneg (A v)), ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hS]
  refine Real.sqrt_le_sqrt ?_
  have hS_eq : S = ‖A (EuclideanSpace.single 0 1)‖ ^ 2 + ‖A (EuclideanSpace.single 1 1)‖ ^ 2 :=
    Fin.sum_univ_two _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hAv 2
  nlinarith [sq_nonneg (|v 0| * ‖A (EuclideanSpace.single 1 1)‖ -
    |v 1| * ‖A (EuclideanSpace.single 0 1)‖), sq_abs (v 0), sq_abs (v 1), hS_eq, hv_norm]

private lemma sum_single_sq_le_two_opNorm_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] F) :
    ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 := by
  rw [Fin.sum_univ_two]
  have h0 : ‖A (EuclideanSpace.single 0 1)‖ ≤ ‖A‖ := by
    simpa [PiLp.norm_single] using A.le_opNorm (EuclideanSpace.single 0 1)
  have h1 : ‖A (EuclideanSpace.single 1 1)‖ ≤ ‖A‖ := by
    simpa [PiLp.norm_single] using A.le_opNorm (EuclideanSpace.single 1 1)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h0 2, pow_le_pow_left₀ (norm_nonneg _) h1 2]

private lemma exists_bilinear_norm_bound {L : ℕ}
    {W K : Set (EuclideanSpace ℝ (Fin L))} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {B : EuclideanSpace ℝ (Fin L) →
      (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L))}
    (hB : ContDiffOn ℝ ∞ B W) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ y ∈ K, ‖B y‖ ≤ C_B := by
  have hBK : ContinuousOn B K := fun y hy ↦
    (hB.contDiffAt (hW.mem_nhds (hKW hy))).continuousAt.continuousWithinAt
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hBK
  exact ⟨max C' 0, le_max_right _ _, fun y hy ↦ (hC' y hy).trans (le_max_left _ _)⟩

/-! ### 2. Unit-Disk Gradient Estimate via the Planar Newtonian Potential -/

open scoped Convolution Gradient NNReal Topology in
private lemma exists_unit_disk_fderiv_zero_bound :
    ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ {v g : ℂ → ℝ} {A₀ M₁ E₀ : ℝ},
        0 ≤ A₀ → 0 ≤ M₁ → 0 ≤ E₀ →
        ContDiffOn ℝ ∞ v (ball (0 : ℂ) 1) →
        ContinuousOn g (ball (0 : ℂ) 1) →
        (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) →
        (∀ z ∈ ball (0 : ℂ) 1, g z ≤ M₁ ^ 2) →
        (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ ^ 2 ≤ g z) →
        (∀ z ∈ ball (0 : ℂ) 1, |Δ v z| ≤ A₀ * g z) →
        (∫ z in ball (0 : ℂ) 1, g z ≤ E₀) →
        ‖fderiv ℝ v 0‖ ≤
          C_u * (A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) + A₀ * E₀ + E₀ ^ (1 / 2 : ℝ)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℂ → ℝ) := b.contDiff
  have hcb : HasCompactSupport (b : ℂ → ℝ) := b.hasCompactSupport
  obtain ⟨C_b1, hC_b1_pos, -, hgrad_b⟩ :=
    (hb.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcb
  obtain ⟨C_b2, hΔ_b⟩ :=
    ((hb.laplacian (m := 0) (by simp)).continuous.norm).bddAbove_range_of_hasCompactSupport
      hcb.laplacian.norm
  let C_b := max C_b1 (max C_b2 0)
  have hC_b_nonneg : 0 ≤ C_b := hC_b1_pos.trans (le_max_left _ _)
  have hgrad_b' (z : ℂ) : ‖∇ (b : ℂ → ℝ) z‖ ≤ C_b := (hgrad_b z).trans (le_max_left _ _)
  have hΔ_b' (z : ℂ) : |Δ (b : ℂ → ℝ) z| ≤ C_b := by
    rw [← Real.norm_eq_abs]
    exact (hΔ_b ⟨z, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  let Ω₇₈ : Set ℂ := ball (0 : ℂ) (7 / 8)
  have hΩ_pos : (volume : Measure ℂ) Ω₇₈ ≠ 0 := (measure_ball_pos volume (0 : ℂ) (by norm_num)).ne'
  have hΩ_fin : (volume : Measure ℂ) Ω₇₈ ≠ ⊤ := measure_ball_lt_top.ne
  let V₇₈ : ℝ := Real.sqrt (volume.real Ω₇₈)
  have hV₇₈_nonneg : 0 ≤ V₇₈ := Real.sqrt_nonneg _
  let C_PW : ℝ :=
    volume.real (ball (0 : ℂ) 1) * Metric.diam Ω₇₈ ^ (Module.finrank ℝ ℂ + 1) / volume.real Ω₇₈
  have hC_PW_nonneg : 0 ≤ C_PW := by have := Metric.diam_nonneg (s := Ω₇₈); positivity
  let C_R : ℝ :=
    (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) * ((4 : ℝ) - 1) /
        ((4 : ℝ) - Module.finrank ℝ ℂ)) ^ (1 - 1 / (4 : ℝ)) *
      (1 / 2 : ℝ) ^ (1 - Module.finrank ℝ ℂ / (4 : ℝ))
  have hC_R_nonneg : 0 ≤ C_R := by
    have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by exact_mod_cast Complex.finrank_real_complex
    dsimp only [C_R]; rw [hfin]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
  let C_u : ℝ :=
    max ((2 * Real.pi)⁻¹ * C_R) (max Real.pi⁻¹ (Real.pi⁻¹ * (2 * C_b * V₇₈ + C_b * C_PW * V₇₈)))
  have hC_u_nonneg : 0 ≤ C_u := (mul_nonneg (by positivity) hC_R_nonneg).trans (le_max_left _ _)
  refine ⟨C_u, hC_u_nonneg, ?_⟩
  intro v g A₀ M₁ E₀ hA₀ hM₁ hE₀ hv hg_cont hg_nonneg hg_le hdv_le hΔv_le hg_int_le
  have hg_int : IntegrableOn g (ball (0 : ℂ) 1) volume := by
    refine (integrableOn_const (C := M₁ ^ 2) measure_ball_lt_top.ne).mono'
      (hg_cont.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simpa [Real.norm_of_nonneg (hg_nonneg z hz)] using hg_le z hz
  have hg_lint : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (g z) ≤ ENNReal.ofReal E₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ hg_nonneg z hz)]
    exact ENNReal.ofReal_le_ofReal hg_int_le
  let m : ℝ := ⨍ z in Ω₇₈, v z
  let u : ℂ → ℝ := v - fun _ ↦ m
  have hu : ContDiffOn ℝ ∞ u (ball (0 : ℂ) 1) := hv.sub contDiffOn_const
  have hdu (z : ℂ) : fderiv ℝ u z = fderiv ℝ v z := fderiv_sub_const m
  have hgrad_u (z : ℂ) : ∇ u z = ∇ v z := by simp [_root_.gradient, hdu]
  have hΔu {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Δ u z = Δ v z := by
    have hv2 : ContDiffAt ℝ 2 v z := (hv.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
    simpa [u] using hv2.laplacian_sub (contDiffAt_const (c := m))
  have hb_supp : tsupport (b : ℂ → ℝ) ⊆ ball (0 : ℂ) 1 :=
    b.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))
  let w : ℂ → ℝ := fun z ↦ b z • u z
  have hw : ContDiff ℝ ∞ w :=
    hu.contDiff_smul_of_tsupport_subset isOpen_ball hb.contDiffOn hb_supp
  have hcw : HasCompactSupport w := hcb.smul_right
  have hw_tsupp : tsupport w ⊆ closedBall (0 : ℂ) (3 / 4) := by
    rw [← b.tsupport_eq]
    refine closure_minimal ?_ (isClosed_tsupport _)
    exact (Function.support_smul_subset_left (b : ℂ → ℝ) u).trans (subset_tsupport _)
  let f : ℂ → ℝ := -Δ w
  have hf : ContDiff ℝ 2 f := (hw.laplacian (m := 2) (by simp)).neg
  have hcf : HasCompactSupport f := hcw.laplacian.neg
  have hint_f : ∫ z, f z = 0 := by
    change ∫ z, -Δ w z = 0
    rw [integral_neg, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport
      (hw.of_le (by simp)) hcw, neg_zero]
  have htend_w : Filter.Tendsto
      (fun z ↦ w z - TauCeti.planarNewtonianKernel z • ∫ y, f y) (Filter.cocompact ℂ) (𝓝 0) := by
    simp only [hint_f, smul_zero, sub_zero]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hcw.isCompact.compl_mem_cocompact] with z hz
    exact (image_eq_zero_of_notMem_tsupport hz).symm
  have hw_conv : w = TauCeti.planarNewtonianKernel ⋆ f :=
    TauCeti.eq_planarNewtonianKernel_convolution_of_laplacian_eq_neg hf hcf
      (hw.of_le (by simp)) (by simp [f]) htend_w
  have hfw0 : fderiv ℝ w 0 = fderiv ℝ v 0 := by
    have hwu : w =ᶠ[𝓝 (0 : ℂ)] u := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_self (by norm_num))] with z hz
      simp [w, hz]
    rw [hwu.fderiv_eq, hdu]
  let B_rhs : ℝ :=
    C_u * (A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) + A₀ * E₀ + E₀ ^ (1 / 2 : ℝ))
  have hB_rhs_nonneg : 0 ≤ B_rhs := by positivity
  suffices hunit : ∀ e : ℂ, ‖e‖ ≤ 1 → ‖fderiv ℝ v 0 e‖ ≤ B_rhs by
    refine ContinuousLinearMap.opNorm_le_bound _ hB_rhs_nonneg fun e ↦ ?_
    rcases eq_or_ne e 0 with rfl | he
    · simp
    · have hn : 0 < ‖e‖ := norm_pos_iff.mpr he
      have h := hunit (‖e‖⁻¹ • e) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_le_iff₀ hn] at h
      rwa [mul_comm]
  intro e he
  have hconv_deriv : fderiv ℝ v 0 e =
      ∫ y, fderiv ℝ TauCeti.planarNewtonianKernel y e * f (0 - y) := by
    rw [← hfw0, hw_conv]
    exact hcf.fderiv_planarNewtonianKernel_convolution_apply (hf.of_le (by norm_num)) 0 e
  let K_e : ℂ → ENNReal := fun y ↦ ‖fderiv ℝ TauCeti.planarNewtonianKernel y e * f (0 - y)‖ₑ
  have hKe_supp (y : ℂ) (hy : y ∉ closedBall (0 : ℂ) (3 / 4)) : K_e y = 0 := by
    have hnot : -y ∉ tsupport (Δ w) := fun h ↦
      (by simpa using hy : -y ∉ closedBall (0 : ℂ) (3 / 4))
        (hw_tsupp (TauCeti.tsupport_laplacian_subset w h))
    simp [K_e, f, image_eq_zero_of_notMem_tsupport hnot]
  have hKe_split : ∫⁻ y, K_e y ≤
      (∫⁻ y in ball (0 : ℂ) (1 / 2), K_e y) +
        ∫⁻ y in closedBall (0 : ℂ) (3 / 4) \ ball (0 : ℂ) (1 / 2), K_e y := by
    have hsub : closedBall (0 : ℂ) (3 / 4) ⊆
        ball (0 : ℂ) (1 / 2) ∪ (closedBall (0 : ℂ) (3 / 4) \ ball (0 : ℂ) (1 / 2)) :=
      fun y hy ↦ by by_cases h : y ∈ ball (0 : ℂ) (1 / 2) <;> [exact Or.inl h; exact Or.inr ⟨hy, h⟩]
    calc ∫⁻ y, K_e y
        = ∫⁻ y in closedBall (0 : ℂ) (3 / 4), K_e y := by
            rw [← lintegral_indicator measurableSet_closedBall]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ closedBall (0 : ℂ) (3 / 4) <;> simp [hy, hKe_supp]
      _ ≤ _ := (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℂ)
  have hemb_neg := (MeasurableEquiv.neg ℂ).measurableEmbedding
  -- (a) Inner disk `ball 0 (1 / 2)` via Hölder (`p = 4`).
  have h_inner : ∫⁻ y in ball (0 : ℂ) (1 / 2), K_e y ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * C_R * A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ)) := by
    have hpt (y : ℂ) (hy : y ∈ ball (0 : ℂ) (1 / 2)) :
        K_e y ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (‖Δ v (-y)‖ₑ * ‖(0 : ℂ) - y‖ₑ ^ (1 - (Module.finrank ℝ ℂ : ℝ))) := by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp [K_e, TauCeti.fderiv_planarNewtonianKernel]
      have hny : -y ∈ ball (0 : ℂ) (1 / 2) := by simpa using hy
      have hwu : w =ᶠ[𝓝 (-y)] u := by
        filter_upwards [b.eventuallyEq_one_of_mem_ball hny] with z hz; simp [w, hz]
      have hΔw : Δ w (-y) = Δ v (-y) := by
        rw [(laplacian_congr_nhds hwu).eq_of_nhds,
          hΔu (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hny)]
      have hker : ‖fderiv ℝ TauCeti.planarNewtonianKernel y e‖ ≤ (2 * Real.pi)⁻¹ * ‖y‖⁻¹ :=
        ((ContinuousLinearMap.le_opNorm _ e).trans
          (mul_le_mul_of_nonneg_left he (norm_nonneg _))).trans_eq
            (by rw [mul_one, TauCeti.norm_fderiv_planarNewtonianKernel, mul_inv])
      have hfin : 1 - (Module.finrank ℝ ℂ : ℝ) = -1 := by
        rw [Complex.finrank_real_complex]; norm_num
      have hrpow : ENNReal.ofReal (‖y‖⁻¹) = ‖(0 : ℂ) - y‖ₑ ^ (1 - (Module.finrank ℝ ℂ : ℝ)) := by
        rw [hfin, zero_sub, eNorm_neg, ← ofReal_norm, ← Real.rpow_neg_one,
          ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hy0)]
      calc K_e y = ‖fderiv ℝ TauCeti.planarNewtonianKernel y e‖ₑ * ‖Δ v (-y)‖ₑ := by
              simp [K_e, f, hΔw]
        _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖y‖⁻¹) * ‖Δ v (-y)‖ₑ := by
              gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hker
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), hrpow]; ring
    have hmeas_Δ : AEMeasurable (fun y : ℂ ↦ ‖Δ v (-y)‖ₑ)
        (volume.restrict (ball (0 : ℂ) (1 / 2))) := by
      have hΔv_cont := (hv.of_le (by simp)).continuousOn_laplacian isOpen_ball
      refine ContinuousOn.aemeasurable
        ((hΔv_cont.comp continuous_neg.continuousOn fun y hy ↦ ?_).eNorm) measurableSet_ball
      exact ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (by simpa using hy)
    have hriesz := TauCeti.setLIntegral_mul_enorm_sub_rpow_one_sub_finrank_le (μ := volume)
      (x := (0 : ℂ)) (Ω := ball (0 : ℂ) (1 / 2)) (D := 1 / 2) (p := (4 : NNReal))
      ball_subset_closedBall hmeas_Δ (by rw [Complex.finrank_real_complex]; norm_num)
    have hL4 : ∫⁻ y in ball (0 : ℂ) (1 / 2), ‖Δ v (-y)‖ₑ ^ (4 : ℝ) ≤
        ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6 * E₀) := by
      have hpt4 (y : ℂ) (hy : y ∈ ball (0 : ℂ) (1 / 2)) :
          ‖Δ v (-y)‖ₑ ^ (4 : ℝ) ≤ ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6) * ENNReal.ofReal (g (-y)) := by
        have hny : -y ∈ ball (0 : ℂ) 1 :=
          ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (by simpa using hy)
        have h1 := hΔv_le (-y) hny
        have h2 := hg_le (-y) hny
        have h3 := hg_nonneg (-y) hny
        have hpow : |Δ v (-y)| ^ 4 ≤ A₀ ^ 4 * M₁ ^ 6 * g (-y) :=
          calc |Δ v (-y)| ^ 4 ≤ (A₀ * g (-y)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
            _ = A₀ ^ 4 * g (-y) ^ 3 * g (-y) := by ring
            _ ≤ A₀ ^ 4 * (M₁ ^ 2) ^ 3 * g (-y) := by gcongr
            _ = A₀ ^ 4 * M₁ ^ 6 * g (-y) := by ring
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hpow
      have hneg_pre : Neg.neg ⁻¹' ball (0 : ℂ) (1 / 2) = ball (0 : ℂ) (1 / 2) := by ext y; simp
      have hneg_int : ∫⁻ y in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (g (-y)) =
          ∫⁻ z in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (g z) := by
        conv_lhs => rw [← hneg_pre]
        exact hmp_neg.setLIntegral_comp_preimage_emb hemb_neg
          (fun z ↦ ENNReal.ofReal (g z)) (ball (0 : ℂ) (1 / 2))
      calc ∫⁻ y in ball (0 : ℂ) (1 / 2), ‖Δ v (-y)‖ₑ ^ (4 : ℝ)
          ≤ ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6) *
              ∫⁻ y in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (g (-y)) :=
            (setLIntegral_mono' measurableSet_ball hpt4).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6) * ENNReal.ofReal E₀ := by
            rw [hneg_int]; gcongr
            exact (lintegral_mono_set (ball_subset_ball (by norm_num))).trans hg_lint
        _ = ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6 * E₀) := (ENNReal.ofReal_mul (by positivity)).symm
    have hpow_simp : (A₀ ^ 4 * M₁ ^ 6 * E₀) ^ (1 / 4 : ℝ) =
        A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hE₀, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast A₀, ← Real.rpow_mul hA₀, ← Real.rpow_natCast M₁, ← Real.rpow_mul hM₁]
      norm_num
    have hriesz' : ∫⁻ y in ball (0 : ℂ) (1 / 2),
        ‖Δ v (-y)‖ₑ * ‖(0 : ℂ) - y‖ₑ ^ (1 - (Module.finrank ℝ ℂ : ℝ)) ≤
          ENNReal.ofReal C_R * (ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6 * E₀)) ^ (1 / 4 : ℝ) := by
      refine hriesz.trans ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hL4 (by norm_num)) bot_le
    calc ∫⁻ y in ball (0 : ℂ) (1 / 2), K_e y
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ y in ball (0 : ℂ) (1 / 2),
              ‖Δ v (-y)‖ₑ * ‖(0 : ℂ) - y‖ₑ ^ (1 - (Module.finrank ℝ ℂ : ℝ)) :=
          (setLIntegral_mono' measurableSet_ball hpt).trans_eq
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            (ENNReal.ofReal C_R * (ENNReal.ofReal (A₀ ^ 4 * M₁ ^ 6 * E₀)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hriesz' bot_le
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4),
            hpow_simp, ← ENNReal.ofReal_mul hC_R_nonneg, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- (b) Outer annulus `closedBall 0 (3 / 4) \ ball 0 (1 / 2)`.
  have h_outer : ∫⁻ y in closedBall (0 : ℂ) (3 / 4) \ ball (0 : ℂ) (1 / 2), K_e y ≤
      ENNReal.ofReal (Real.pi⁻¹ * A₀ * E₀ +
        Real.pi⁻¹ * (2 * C_b * V₇₈ + C_b * C_PW * V₇₈) * E₀ ^ (1 / 2 : ℝ)) := by
    let S_ann := closedBall (0 : ℂ) (3 / 4) \ ball (0 : ℂ) (1 / 2)
    have hpt_ann (y : ℂ) (hy : y ∈ S_ann) :
        K_e y ≤ ENNReal.ofReal Real.pi⁻¹ * ‖Δ w (-y)‖ₑ := by
      have hy_ge : (1 / 2 : ℝ) ≤ ‖y‖ := by simpa [mem_ball] using hy.2
      have hker : ‖fderiv ℝ TauCeti.planarNewtonianKernel y e‖ ≤ Real.pi⁻¹ :=
        calc ‖fderiv ℝ TauCeti.planarNewtonianKernel y e‖
            ≤ ‖fderiv ℝ TauCeti.planarNewtonianKernel y‖ * 1 :=
              (ContinuousLinearMap.le_opNorm _ e).trans
                (mul_le_mul_of_nonneg_left he (norm_nonneg _))
          _ = (2 * Real.pi * ‖y‖)⁻¹ := by
              rw [mul_one, TauCeti.norm_fderiv_planarNewtonianKernel]
          _ ≤ (2 * Real.pi * (1 / 2))⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hy_ge (by positivity))
          _ = Real.pi⁻¹ := by ring_nf
      calc K_e y = ‖fderiv ℝ TauCeti.planarNewtonianKernel y e‖ₑ * ‖Δ w (-y)‖ₑ := by simp [K_e, f]
        _ ≤ _ := by gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hker
    have hneg_cb : Neg.neg ⁻¹' closedBall (0 : ℂ) (3 / 4) = closedBall (0 : ℂ) (3 / 4) := by
      ext y; simp
    have hΔw_le_Ω : ∫⁻ y in S_ann, ‖Δ w (-y)‖ₑ ≤ ∫⁻ z in Ω₇₈, ‖Δ w z‖ₑ := by
      calc ∫⁻ y in S_ann, ‖Δ w (-y)‖ₑ
          ≤ ∫⁻ y in closedBall (0 : ℂ) (3 / 4), ‖Δ w (-y)‖ₑ := lintegral_mono_set sdiff_subset
        _ = ∫⁻ z in closedBall (0 : ℂ) (3 / 4), ‖Δ w z‖ₑ := by
            conv_lhs => rw [← hneg_cb]
            exact hmp_neg.setLIntegral_comp_preimage_emb hemb_neg
              (fun z ↦ ‖Δ w z‖ₑ) (closedBall (0 : ℂ) (3 / 4))
        _ ≤ ∫⁻ z in Ω₇₈, ‖Δ w z‖ₑ := lintegral_mono_set (closedBall_subset_ball (by norm_num))
    have hΔw_pt (z : ℂ) (hz : z ∈ Ω₇₈) :
        ‖Δ w z‖ₑ ≤ ENNReal.ofReal A₀ * ENNReal.ofReal (g z) +
          ENNReal.ofReal (2 * C_b) * ‖fderiv ℝ v z‖ₑ + ENNReal.ofReal C_b * ‖u z‖ₑ := by
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 1) hz
      have hleib : Δ w z = b z * Δ u z + 2 * ⟪∇ (b : ℂ → ℝ) z, ∇ u z⟫_ℝ + u z * Δ (b : ℂ → ℝ) z :=
        (hb.contDiffAt.of_le (by simp)).laplacian_fun_mul
          ((hu.contDiffAt (isOpen_ball.mem_nhds hz1)).of_le (by simp))
      have habs : |Δ w z| ≤ A₀ * g z + 2 * C_b * ‖fderiv ℝ v z‖ + C_b * ‖u z‖ := by
        rw [hleib, hΔu hz1, hgrad_u]
        have h1 : |b z * Δ v z| ≤ A₀ * g z := by
          rw [abs_mul, abs_of_nonneg b.nonneg]
          exact (mul_le_mul b.le_one (hΔv_le z hz1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 : |2 * ⟪∇ (b : ℂ → ℝ) z, ∇ v z⟫_ℝ| ≤ 2 * C_b * ‖fderiv ℝ v z‖ := by
          have hnorm_grad : ‖∇ v z‖ = ‖fderiv ℝ v z‖ := by
            rw [_root_.gradient, LinearIsometryEquiv.norm_map]
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← hnorm_grad]
          linarith [abs_real_inner_le_norm (∇ (b : ℂ → ℝ) z) (∇ v z),
            mul_le_mul_of_nonneg_right (hgrad_b' z) (norm_nonneg (∇ v z))]
        have h3 : |u z * Δ (b : ℂ → ℝ) z| ≤ C_b * ‖u z‖ := by
          rw [abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hΔ_b' z) (abs_nonneg _)
        linarith [abs_add_three (b z * Δ v z) (2 * ⟪∇ (b : ℂ → ℝ) z, ∇ v z⟫_ℝ)
          (u z * Δ (b : ℂ → ℝ) z)]
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal habs).trans ?_
      have hg0 : 0 ≤ g z := hg_nonneg z hz1
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hA₀, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hC_b_nonneg, ofReal_norm, ofReal_norm]
    have hg_Ω : ∫⁻ z in Ω₇₈, ENNReal.ofReal (g z) ≤ ENNReal.ofReal E₀ :=
      (lintegral_mono_set (ball_subset_ball (by norm_num))).trans hg_lint
    have hdv_sq_Ω : ∫⁻ z in Ω₇₈, ‖fderiv ℝ v z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal E₀ := by
      refine (setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_).trans hg_Ω
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (hdv_le z (ball_subset_ball (by norm_num) hz))
    have hv1_Ω : ContDiffOn ℝ 1 v Ω₇₈ :=
      (hv.of_le (by simp)).mono (ball_subset_ball (by norm_num))
    have hmeas_dv : AEMeasurable (fun z ↦ ‖fderiv ℝ v z‖ₑ) (volume.restrict Ω₇₈) :=
      (hv1_Ω.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).eNorm.aemeasurable measurableSet_ball
    have hmeas_u : AEMeasurable (fun z ↦ ‖u z‖ₑ) (volume.restrict Ω₇₈) :=
      ((hv1_Ω.continuousOn.sub continuousOn_const).eNorm).aemeasurable measurableSet_ball
    have hvol_Ω : (∫⁻ _ in Ω₇₈, (1 : ENNReal) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal V₇₈ := by
      simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul]
      rw [← ENNReal.ofReal_toReal hΩ_fin,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.sqrt_eq_rpow]
      rfl
    have hdv_L1_Ω : ∫⁻ z in Ω₇₈, ‖fderiv ℝ v z‖ₑ ≤ ENNReal.ofReal (V₇₈ * E₀ ^ (1 / 2 : ℝ)) := by
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω₇₈)
        Real.HolderConjugate.two_two hmeas_dv aemeasurable_const (g := fun _ ↦ 1)
      simp only [Pi.mul_apply, mul_one] at hcs
      rw [hvol_Ω] at hcs
      refine hcs.trans ?_
      calc (∫⁻ z in Ω₇₈, ‖fderiv ℝ v z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal V₇₈
          ≤ (ENNReal.ofReal E₀) ^ (1 / 2 : ℝ) * ENNReal.ofReal V₇₈ :=
            mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hdv_sq_Ω (by norm_num)) bot_le
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg hE₀ (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hE₀ _), mul_comm]
    have hu_L2_Ω : ∫⁻ z in Ω₇₈, ‖u z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C_PW ^ 2 * E₀) := by
      have hpw := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := volume)
        (convex_ball 0 (7 / 8)) isBounded_ball hv1_Ω Subset.rfl hΩ_pos one_le_two
      refine hpw.trans ?_
      calc ENNReal.ofReal (C_PW ^ (2 : ℝ)) * ∫⁻ z in Ω₇₈, ‖fderiv ℝ v z‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal (C_PW ^ (2 : ℝ)) * ENNReal.ofReal E₀ :=
            mul_le_mul_of_nonneg_left hdv_sq_Ω bot_le
        _ = _ := by rw [Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hu_L1_Ω : ∫⁻ z in Ω₇₈, ‖u z‖ₑ ≤ ENNReal.ofReal (C_PW * V₇₈ * E₀ ^ (1 / 2 : ℝ)) := by
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω₇₈)
        Real.HolderConjugate.two_two hmeas_u aemeasurable_const (g := fun _ ↦ 1)
      simp only [Pi.mul_apply, mul_one] at hcs
      rw [hvol_Ω] at hcs
      have hroot : (C_PW ^ 2 * E₀) ^ (1 / 2 : ℝ) = C_PW * E₀ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (sq_nonneg _) hE₀, ← Real.sqrt_eq_rpow (C_PW ^ 2),
          Real.sqrt_sq hC_PW_nonneg]
      refine hcs.trans ?_
      calc (∫⁻ z in Ω₇₈, ‖u z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal V₇₈
          ≤ (ENNReal.ofReal (C_PW ^ 2 * E₀)) ^ (1 / 2 : ℝ) * ENNReal.ofReal V₇₈ :=
            mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hu_L2_Ω (by norm_num)) bot_le
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
              hroot, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hmeas_g : AEMeasurable (fun z ↦ ENNReal.ofReal (g z)) (volume.restrict Ω₇₈) :=
      ((hg_cont.mono (ball_subset_ball (by norm_num))).aemeasurable
        measurableSet_ball).ennreal_ofReal
    have hsum_Ω : ∫⁻ z in Ω₇₈, ‖Δ w z‖ₑ ≤
        ENNReal.ofReal (A₀ * E₀ + (2 * C_b * V₇₈ + C_b * C_PW * V₇₈) * E₀ ^ (1 / 2 : ℝ)) := by
      calc ∫⁻ z in Ω₇₈, ‖Δ w z‖ₑ
          ≤ ENNReal.ofReal A₀ * (∫⁻ z in Ω₇₈, ENNReal.ofReal (g z)) +
              ENNReal.ofReal (2 * C_b) * (∫⁻ z in Ω₇₈, ‖fderiv ℝ v z‖ₑ) +
              ENNReal.ofReal C_b * (∫⁻ z in Ω₇₈, ‖u z‖ₑ) := by
            refine (setLIntegral_mono' (s := Ω₇₈) measurableSet_ball hΔw_pt).trans_eq ?_
            change ∫⁻ z in Ω₇₈, (ENNReal.ofReal A₀ * ENNReal.ofReal (g z) +
              ENNReal.ofReal (2 * C_b) * ‖fderiv ℝ v z‖ₑ + ENNReal.ofReal C_b * ‖u z‖ₑ) = _
            rw [lintegral_add_left' ((hmeas_g.const_mul _).fun_add (hmeas_dv.const_mul _)),
              lintegral_add_left' (hmeas_g.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal A₀ * ENNReal.ofReal E₀ +
              ENNReal.ofReal (2 * C_b) * ENNReal.ofReal (V₇₈ * E₀ ^ (1 / 2 : ℝ)) +
              ENNReal.ofReal C_b * ENNReal.ofReal (C_PW * V₇₈ * E₀ ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hC_b_nonneg,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    calc ∫⁻ y in S_ann, K_e y
        ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ y in S_ann, ‖Δ w (-y)‖ₑ :=
          (setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_ball) hpt_ann).trans_eq
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal Real.pi⁻¹ *
            ENNReal.ofReal (A₀ * E₀ + (2 * C_b * V₇₈ + C_b * C_PW * V₇₈) * E₀ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hΔw_le_Ω.trans hsum_Ω) bot_le
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have htot_enn : ‖fderiv ℝ v 0 e‖ₑ ≤ ENNReal.ofReal B_rhs := by
    have t1 : (2 * Real.pi)⁻¹ * C_R * (A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ)) ≤
        C_u * (A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have t2 : Real.pi⁻¹ * (A₀ * E₀) ≤ C_u * (A₀ * E₀) :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    have t3 : Real.pi⁻¹ * (2 * C_b * V₇₈ + C_b * C_PW * V₇₈) * E₀ ^ (1 / 2 : ℝ) ≤
        C_u * E₀ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    calc ‖fderiv ℝ v 0 e‖ₑ
        = ‖∫ y, fderiv ℝ TauCeti.planarNewtonianKernel y e * f (0 - y)‖ₑ := by rw [hconv_deriv]
      _ ≤ _ := (eNorm_integral_le_lintegral_eNorm _).trans
          (hKe_split.trans (add_le_add h_inner h_outer))
      _ ≤ ENNReal.ofReal B_rhs := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [B_rhs]; linarith)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn
  rwa [ENNReal.toReal_ofReal hB_rhs_nonneg, toReal_eNorm] at hreal

/-! ### 3. Rescaling from `B_{‖z‖/2}(z)` to the Unit Disk -/

private lemma setIntegral_unit_disk_rescale
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ w in ball (0 : ℂ) 1, ρ ^ 2 * F (z + ρ • e2C.symm w) = ∫ x in ball z ρ, F x := by
  have hmp : MeasurePreserving e2C.symm volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr
  have hpre : e2C.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = ball (0 : ℂ) 1 := by ext w; simp
  have h1 : ∫ w in ball (0 : ℂ) 1, F (z + ρ • e2C.symm w) =
      ∫ u in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F (z + ρ • u) := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb e2C.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun u ↦ F (z + ρ • u)) _
  have hind : (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun u ↦ F (z + ρ • u)) =
      fun u ↦ (ball z ρ).indicator F (ρ • u + z) := by
    ext u
    have hmem : z + ρ • u ∈ ball z ρ ↔ u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ.le,
        mul_lt_iff_lt_one_right hρ, mem_ball_zero_iff]
    by_cases hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · have hzu : ρ • u + z ∈ ball z ρ := by rw [add_comm]; exact hmem.mpr hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hzu, add_comm]
    · have hzu : ρ • u + z ∉ ball z ρ := by rw [add_comm]; exact mt hmem.mp hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hzu]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h2 : ∫ u in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F (z + ρ • u) =
      (ρ ^ 2)⁻¹ * ∫ x in ball z ρ, F x := by
    rw [← integral_indicator measurableSet_ball, hind,
      Measure.integral_comp_smul volume (fun y ↦ (ball z ρ).indicator F (y + z)) ρ,
      hfin, abs_of_pos (by positivity), smul_eq_mul,
      integral_add_right_eq_self ((ball z ρ).indicator F) z,
      integral_indicator measurableSet_ball]
  rw [integral_const_mul, h1, h2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'), one_mul]

private lemma single_rescaling_step
    {L : ℕ} {R C_B C_u : ℝ} (hC_B : 0 ≤ C_B)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ ∞ U (ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}, ∀ ℓ : Fin L,
      |Δ (fun y ↦ U y ℓ) x| ≤
        C_B * ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2)
    (h_unit : ∀ {v g : ℂ → ℝ} {A₀ M₁ E₀ : ℝ},
      0 ≤ A₀ → 0 ≤ M₁ → 0 ≤ E₀ →
      ContDiffOn ℝ ∞ v (ball (0 : ℂ) 1) →
      ContinuousOn g (ball (0 : ℂ) 1) →
      (∀ w ∈ ball (0 : ℂ) 1, 0 ≤ g w) →
      (∀ w ∈ ball (0 : ℂ) 1, g w ≤ M₁ ^ 2) →
      (∀ w ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v w‖ ^ 2 ≤ g w) →
      (∀ w ∈ ball (0 : ℂ) 1, |Δ v w| ≤ A₀ * g w) →
      (∫ w in ball (0 : ℂ) 1, g w ≤ E₀) →
      ‖fderiv ℝ v 0‖ ≤
        C_u * (A₀ * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) + A₀ * E₀ + E₀ ^ (1 / 2 : ℝ)))
    {z : EuclideanSpace ℝ (Fin 2)} (hz0 : z ≠ 0) (hzR : (3 / 2 : ℝ) * ‖z‖ < R)
    {M₁ E₀ : ℝ} (hM₁ : 0 ≤ M₁) (hE₀ : 0 ≤ E₀)
    (hgrad_ball : ∀ x ∈ ball z (‖z‖ / 2),
      (‖z‖ / 2) ^ 2 * (∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2) ≤ M₁ ^ 2)
    (henergy_ball : ∫ x in ball z (‖z‖ / 2),
      (∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2) ≤ E₀) :
    ‖fderiv ℝ U z‖ ≤ (‖z‖ / 2)⁻¹ * (L : ℝ) *
      (C_u * (C_B * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) + C_B * E₀ + E₀ ^ (1 / 2 : ℝ))) := by
  set ρ : ℝ := ‖z‖ / 2 with hρ_def
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hρ : 0 < ρ := half_pos hz_pos
  let Φ : ℂ → EuclideanSpace ℝ (Fin 2) := fun w ↦ z + ρ • e2C.symm w
  have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_const.add (e2C.symm.contDiff.const_smul ρ)
  have hΦ_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : Φ w ∈ ball z ρ := by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ.le,
      LinearIsometryEquiv.norm_map]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.mp hw)
  have hball_sub {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball z ρ) : x ∈ ball 0 R \ {0} := by
    obtain ⟨hgt, hlt⟩ := ball_half_norm_bounds hx
    exact ⟨mem_ball_zero_iff.mpr (hlt.trans hzR), norm_pos_iff.mp ((half_pos hz_pos).trans hgt)⟩
  have hz_mem : z ∈ ball 0 R \ {0} := hball_sub (mem_ball_self hρ)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2
  let g : ℂ → ℝ := fun w ↦ ρ ^ 2 * F (Φ w)
  have hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hF_cont : ContinuousOn F (ball 0 R \ {0}) := by
    have hdf := (hU_smooth.of_le (by simp)).continuousOn_fderiv_of_isOpen hU_open le_rfl
    have heq : F = fun x ↦ ‖fderiv ℝ U x (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ U x (EuclideanSpace.single 1 1)‖ ^ 2 := funext fun _ ↦ Fin.sum_univ_two _
    rw [heq]
    exact (((hdf.clm_apply continuousOn_const).norm).pow 2).add
      (((hdf.clm_apply continuousOn_const).norm).pow 2)
  have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) :=
    continuousOn_const.mul
      (hF_cont.comp hΦ_smooth.continuous.continuousOn fun _ hw ↦ hball_sub (hΦ_ball hw))
  have hg_nonneg (w : ℂ) (_ : w ∈ ball (0 : ℂ) 1) : 0 ≤ g w :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg_le (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : g w ≤ M₁ ^ 2 := hgrad_ball (Φ w) (hΦ_ball hw)
  have hg_int : ∫ w in ball (0 : ℂ) 1, g w ≤ E₀ := by
    rw [setIntegral_unit_disk_rescale F z hρ]; exact henergy_ball
  have hcoord (ℓ : Fin L) : ‖fderiv ℝ (fun y ↦ U y ℓ) z‖ ≤ ρ⁻¹ *
      (C_u * (C_B * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) + C_B * E₀ + E₀ ^ (1 / 2 : ℝ))) := by
    let π : EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ := EuclideanSpace.proj ℓ
    let f_ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ U y ℓ
    let v_ℓ : ℂ → ℝ := fun w ↦ f_ℓ (Φ w)
    have hf_ℓ_smooth : ContDiffOn ℝ ∞ f_ℓ (ball 0 R \ {0}) := π.contDiff.comp_contDiffOn hU_smooth
    have hv_ℓ_smooth : ContDiffOn ℝ ∞ v_ℓ (ball (0 : ℂ) 1) :=
      hf_ℓ_smooth.comp hΦ_smooth.contDiffOn fun _ hw ↦ hball_sub (hΦ_ball hw)
    have hfv_fderiv (w : ℂ) : ‖fderiv ℝ v_ℓ w‖ = ρ * ‖fderiv ℝ f_ℓ (Φ w)‖ := by
      change ‖fderiv ℝ ((fun u ↦ f_ℓ (z + ρ • u)) ∘
        (e2C.symm.toLinearIsometry.toContinuousLinearMap)) w‖ = _
      rw [ContinuousLinearMap.fderiv_comp_right_of_rightInverse
          e2C.symm.toLinearIsometry.toContinuousLinearMap
          e2C.toLinearIsometry.toContinuousLinearMap
          (fun x ↦ e2C.symm_apply_apply x) (fun u ↦ f_ℓ (z + ρ • u)) w,
        TauCeti.fderiv_comp_add_smul, ContinuousLinearMap.smul_comp, norm_smul,
        Real.norm_of_nonneg hρ.le]
      congr 1
      change ‖(fderiv ℝ f_ℓ (Φ w)).comp e2C.symm.toLinearIsometry.toContinuousLinearMap‖ =
        ‖fderiv ℝ f_ℓ (Φ w)‖
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
        simpa using (fderiv ℝ f_ℓ (Φ w)).le_opNorm (e2C.symm u)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
        have h := ((fderiv ℝ f_ℓ (Φ w)).comp
          e2C.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e2C u)
        rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
          LinearIsometryEquiv.norm_map] at h
        exact h
    have hdv_ℓ_le (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖fderiv ℝ v_ℓ w‖ ^ 2 ≤ g w := by
      have hdiffU : DifferentiableAt ℝ U (Φ w) :=
        (hU_smooth.contDiffAt (hU_open.mem_nhds (hball_sub (hΦ_ball hw)))).differentiableAt
          (by simp)
      rw [hfv_fderiv w, mul_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) (norm_coord_fderiv_le hdiffU ℓ) 2).trans
          (opNorm_sq_le_sum_single_sq _)) (sq_nonneg ρ)
    have hΔv_ℓ_eq (w : ℂ) : Δ v_ℓ w = ρ ^ 2 * Δ f_ℓ (Φ w) := by
      have hcomp : v_ℓ = ((fun u ↦ (fun y ↦ f_ℓ (y + z)) (ρ • u)) ∘ e2C.symm) := by
        ext x; simp [v_ℓ, Φ, add_comm]
      rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right e2C.symm
          (fun u ↦ (fun y ↦ f_ℓ (y + z)) (ρ • u)),
        Function.comp_apply, TauCeti.laplacian_comp_smul_right ρ (fun y ↦ f_ℓ (y + z)),
        TauCeti.laplacian_comp_add_right f_ℓ z]
      simp [Φ, add_comm, smul_eq_mul]
    have hΔv_ℓ_le (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : |Δ v_ℓ w| ≤ C_B * g w := by
      rw [hΔv_ℓ_eq w, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      have h := hU_lap (Φ w) (hball_sub (hΦ_ball hw)) ℓ
      dsimp only [g]
      nlinarith [sq_nonneg ρ]
    have hv0 := h_unit hC_B hM₁ hE₀ hv_ℓ_smooth hg_cont hg_nonneg hg_le hdv_ℓ_le hΔv_ℓ_le hg_int
    have hfv0 : ‖fderiv ℝ v_ℓ 0‖ = ρ * ‖fderiv ℝ f_ℓ z‖ := by simpa [Φ] using hfv_fderiv 0
    rw [hfv0] at hv0
    rwa [le_inv_mul_iff₀ hρ]
  have hdiffUz : DifferentiableAt ℝ U z :=
    (hU_smooth.contDiffAt (hU_open.mem_nhds hz_mem)).differentiableAt (by simp)
  calc ‖fderiv ℝ U z‖
      ≤ ∑ ℓ : Fin L, ‖fderiv ℝ (fun y ↦ U y ℓ) z‖ := opNorm_le_sum_coord_fderiv hdiffUz
    _ ≤ ∑ _ : Fin L, ρ⁻¹ *
          (C_u * (C_B * M₁ ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) + C_B * E₀ + E₀ ^ (1 / 2 : ℝ))) :=
        Finset.sum_le_sum fun ℓ _ ↦ hcoord ℓ
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 4. Oscillation Decay from Power Gradient Bound and Continuous Extension -/

private lemma norm_sub_chord_le {L : ℕ} {R δ C₁ α : ℝ}
    (hδR : δ ≤ R) (hC₁ : 0 ≤ C₁) (hα : α ∈ Ioo 0 1)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ ∞ U (ball 0 R \ {0}))
    (hfderiv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ \ {0},
      ‖fderiv ℝ U x‖ ≤ C₁ * ‖x‖ ^ (α - 1))
    {r : ℝ} (hr : r ∈ Ioo 0 δ) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ ⟪u, v⟫_ℝ) :
    ‖U (r • v) - U (r • u)‖ ≤ 2 ^ (2 - α) * C₁ * r ^ α := by
  have hr0 : 0 < r := hr.1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ r • u + t • (r • v - r • u)
  have hγ_eq (t : ℝ) : γ t = (1 - t) • (r • u) + t • (r • v) := by ext i; simp [γ]; ring
  have hγ_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ ball 0 δ \ {0} ∧ r / 2 ≤ ‖γ t‖ := by
    have hcomb : γ t = r • ((1 - t) • u + t • v) := by
      rw [hγ_eq]; simp [smul_add, smul_smul, mul_comm]
    have hlow_unit : (1 / 2 : ℝ) ≤ ‖(1 - t) • u + t • v‖ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1,
        real_inner_smul_left, real_inner_smul_right]
      have hmid : 0 ≤ 2 * ((1 - t) * (t * ⟪u, v⟫_ℝ)) :=
        mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 huv))
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hnorm_low : r / 2 ≤ ‖γ t‖ := by
      rw [hcomb, norm_smul, Real.norm_of_nonneg hr0.le]
      linarith [mul_le_mul_of_nonneg_left hlow_unit hr0.le]
    have hnorm_hi : ‖γ t‖ < δ := by
      rw [hγ_eq]
      calc ‖(1 - t) • (r • u) + t • (r • v)‖
          ≤ ‖(1 - t) • (r • u)‖ + ‖t • (r • v)‖ := norm_add_le _ _
        _ = r := by
            rw [norm_smul, norm_smul, norm_smul, norm_smul, hu, hv,
              Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1,
              Real.norm_of_nonneg hr0.le]
            ring
        _ < δ := hr.2
    exact ⟨⟨mem_ball_zero_iff.mpr hnorm_hi, norm_pos_iff.mp (by linarith)⟩, hnorm_low⟩
  have hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  let g' : ℝ → EuclideanSpace ℝ (Fin L) := fun t ↦ fderiv ℝ U (γ t) (r • v - r • u)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ U (γ s)) (g' t) (Icc 0 1) t := by
    have hγR : γ t ∈ ball 0 R \ {0} := ⟨ball_subset_ball hδR (hγ_mem ht).1.1, (hγ_mem ht).1.2⟩
    have hUd : HasFDerivAt U (fderiv ℝ U (γ t)) (γ t) :=
      ((hU_smooth.contDiffAt (hU_open.mem_nhds hγR)).differentiableAt (by simp)).hasFDerivAt
    have hγd : HasDerivAt γ (r • v - r • u) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (r • v - r • u)).const_add (r • u)
    exact (hUd.comp_hasDerivAt t hγd).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g' t‖ ≤ 2 ^ (2 - α) * C₁ * r ^ α := by
    obtain ⟨hmem, hlow⟩ := hγ_mem (Ico_subset_Icc_self ht)
    have hpow : ‖γ t‖ ^ (α - 1) ≤ (r / 2) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hr0) hlow (by linarith [hα.2])
    have hdiff_vec : ‖r • v - r • u‖ ≤ 2 * r :=
      (norm_sub_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, hu, hv, Real.norm_of_nonneg hr0.le]; ring)
    have halg : C₁ * (r / 2) ^ (α - 1) * (2 * r) = 2 ^ (2 - α) * C₁ * r ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow hr0.le (by norm_num),
        show ((2 : ℝ)⁻¹) ^ (α - 1) = (2 : ℝ) ^ (1 - α) by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two]; congr 1; ring,
        show (2 : ℝ) ^ (2 - α) = 2 * (2 : ℝ) ^ (1 - α) by
          rw [show (2 : ℝ) ^ (2 - α) = (2 : ℝ) ^ ((1 : ℝ) + (1 - α)) by congr 1; ring,
            Real.rpow_add zero_lt_two, Real.rpow_one]]
      have hr_pow : r ^ (α - 1) * r = r ^ α := by rw [← Real.rpow_add_one hr0.ne', sub_add_cancel]
      calc C₁ * (r ^ (α - 1) * (2 : ℝ) ^ (1 - α)) * (2 * r)
          = 2 * (2 : ℝ) ^ (1 - α) * C₁ * (r ^ (α - 1) * r) := by ring
        _ = 2 * (2 : ℝ) ^ (1 - α) * C₁ * r ^ α := by rw [hr_pow]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul ((hfderiv (γ t) hmem).trans (mul_le_mul_of_nonneg_left hpow hC₁))
        hdiff_vec (norm_nonneg _) (by positivity)).trans_eq halg)
  simpa [γ] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

private lemma norm_sub_ray_le {L : ℕ} {R δ C₁ α : ℝ}
    (hδR : δ ≤ R) (hC₁ : 0 ≤ C₁) (hα : α ∈ Ioo 0 1)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ ∞ U (ball 0 R \ {0}))
    (hfderiv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ \ {0},
      ‖fderiv ℝ U x‖ ≤ C₁ * ‖x‖ ^ (α - 1))
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r < δ)
    {e₀ : EuclideanSpace ℝ (Fin 2)} (he₀ : ‖e₀‖ = 1) :
    ‖U (r • e₀) - U (s • e₀)‖ ≤ C₁ / α * r ^ α := by
  have hα0 : 0 < α := hα.1
  let a : ℝ := s ^ α
  let b : ℝ := r ^ α
  have ha0 : 0 < a := Real.rpow_pos_of_pos hs α
  have hab : a ≤ b := Real.rpow_le_rpow hs.le hsr hα0.le
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t ^ (1 / α)) • e₀
  have hγ_ends : γ a = s • e₀ ∧ γ b = r • e₀ :=
    ⟨by simp only [γ, a, ← Real.rpow_mul hs.le, mul_one_div_cancel hα0.ne', Real.rpow_one],
     by simp only [γ, b, ← Real.rpow_mul (hs.trans_le hsr).le, mul_one_div_cancel hα0.ne',
          Real.rpow_one]⟩
  have hγ_mem {t : ℝ} (ht : t ∈ Icc a b) : γ t ∈ ball 0 δ \ {0} ∧ 0 < t := by
    have ht0 : 0 < t := ha0.trans_le ht.1
    have htr : t ^ (1 / α) ≤ r :=
      (Real.rpow_le_rpow ht0.le ht.2 (by positivity)).trans_eq
        (by rw [← Real.rpow_mul (hs.trans_le hsr).le, mul_one_div_cancel hα0.ne', Real.rpow_one])
    have ht_pos : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht0 _
    have hnorm : ‖γ t‖ = t ^ (1 / α) := by
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg ht_pos.le]
    exact ⟨⟨mem_ball_zero_iff.mpr (hnorm.trans_lt (htr.trans_lt hr)),
      norm_pos_iff.mp (hnorm.symm ▸ ht_pos)⟩, ht0⟩
  have hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  let g' : ℝ → EuclideanSpace ℝ (Fin L) :=
    fun t ↦ fderiv ℝ U (γ t) (((1 / α) * t ^ (1 / α - 1)) • e₀)
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun u ↦ U (γ u)) (g' t) (Icc a b) t := by
    obtain ⟨hmem, ht0⟩ := hγ_mem ht
    have hUd : HasFDerivAt U (fderiv ℝ U (γ t)) (γ t) :=
      ((hU_smooth.contDiffAt (hU_open.mem_nhds ⟨ball_subset_ball hδR hmem.1, hmem.2⟩)
        ).differentiableAt (by simp)).hasFDerivAt
    have hpowd : HasDerivAt (fun u : ℝ ↦ u ^ (1 / α)) ((1 / α) * t ^ (1 / α - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl ht0.ne')
    exact (hUd.comp_hasDerivAt t (hpowd.smul_const e₀)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Ico a b) : ‖g' t‖ ≤ C₁ / α := by
    obtain ⟨hmem, ht0⟩ := hγ_mem (Ico_subset_Icc_self ht)
    have hnorm : ‖γ t‖ = t ^ (1 / α) := by
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    have hcancel : t ^ (1 / α - 1) * (t ^ (1 / α)) ^ (α - 1) = 1 := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0,
        show 1 / α - 1 + 1 / α * (α - 1) = 0 by field_simp; ring, Real.rpow_zero]
    calc ‖g' t‖
        = (1 / α) * t ^ (1 / α - 1) * ‖fderiv ℝ U (γ t) e₀‖ := by
            dsimp only [g']; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / α) * t ^ (1 / α - 1) * (C₁ * (t ^ (1 / α)) ^ (α - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ((ContinuousLinearMap.le_opNorm _ e₀).trans_eq (by rw [he₀, mul_one])).trans
              (by rw [← hnorm]; exact hfderiv (γ t) hmem)
      _ = C₁ / α := by
            calc (1 / α) * t ^ (1 / α - 1) * (C₁ * (t ^ (1 / α)) ^ (α - 1))
                = (C₁ / α) * (t ^ (1 / α - 1) * (t ^ (1 / α)) ^ (α - 1)) := by ring
              _ = C₁ / α := by rw [hcancel, mul_one]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (right_mem_Icc.mpr hab)
  rw [hγ_ends.1, hγ_ends.2] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ha0.le) (by positivity))

private lemma exists_continuous_extension_of_fderiv_rpow_bound
    {L : ℕ} {R δ C₁ α : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδR : δ ≤ R)
    (hC₁ : 0 ≤ C₁) (hα : α ∈ Ioo 0 1)
    {K : Set (EuclideanSpace ℝ (Fin L))} (hK : IsCompact K)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ ∞ U (ball 0 R \ {0}))
    (hU_mem : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}, U x ∈ K)
    (hfderiv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ \ {0},
      ‖fderiv ℝ U x‖ ≤ C₁ * ‖x‖ ^ (α - 1)) :
    ∃ U_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L),
      EqOn U_ext U (ball 0 R \ {0}) ∧
      ContinuousOn U_ext (ball 0 R) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, U_ext x ∈ K := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₁, e₀⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have hcircle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 δ \ {0}) :
      ‖U x - U (‖x‖ • e₀)‖ ≤ 2 * (2 ^ (2 - α) * C₁) * ‖x‖ ^ α := by
    set r := ‖x‖
    have hr0 : 0 < r := norm_pos_iff.mpr hx.2
    have hr : r ∈ Ioo 0 δ := ⟨hr0, mem_ball_zero_iff.mp hx.1⟩
    let u_dir : EuclideanSpace ℝ (Fin 2) := r⁻¹ • x
    have hu_norm : ‖u_dir‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    let η : EuclideanSpace ℝ (Fin 2) := if 0 ≤ u_dir 1 then e₁ else -e₁
    have hη_norm : ‖η‖ = 1 := by dsimp only [η]; split_ifs <;> simp [he₁]
    have huη : 0 ≤ ⟪u_dir, η⟫_ℝ := by
      have hinner1 : ⟪u_dir, e₁⟫_ℝ = u_dir 1 := by simp [e₁, PiLp.inner_apply]
      dsimp only [η]; split_ifs with h
      · rwa [hinner1]
      · rw [inner_neg_right, hinner1]; linarith
    have hηe₀ : 0 ≤ ⟪η, e₀⟫_ℝ := by dsimp only [η]; split_ifs <;> simp [he₀₁]
    have hc1 := norm_sub_chord_le hδR hC₁ hα hU_smooth hfderiv hr hu_norm hη_norm huη
    have hc2 := norm_sub_chord_le hδR hC₁ hα hU_smooth hfderiv hr hη_norm he₀ hηe₀
    rw [smul_inv_smul₀ hr0.ne' x] at hc1
    linarith [norm_sub_le_norm_sub_add_norm_sub (U x) (U (r • η)) (U (r • e₀)),
      norm_sub_rev (U x) (U (r • η)), norm_sub_rev (U (r • η)) (U (r • e₀))]
  let C_osc : ℝ := 4 * (2 ^ (2 - α) * C₁) + C₁ / α
  have hC_osc : 0 ≤ C_osc := by have := hα.1; positivity
  have hosc {x y : EuclideanSpace ℝ (Fin 2)}
      (hx : x ∈ ball 0 δ \ {0}) (hy : y ∈ ball 0 δ \ {0}) :
      ‖U x - U y‖ ≤ C_osc * (max ‖x‖ ‖y‖) ^ α := by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
    have hray : ‖U (‖x‖ • e₀) - U (‖y‖ • e₀)‖ ≤ C₁ / α * (max ‖x‖ ‖y‖) ^ α := by
      rcases le_total ‖x‖ ‖y‖ with hxy | hyx
      · rw [norm_sub_rev, max_eq_right hxy]
        exact norm_sub_ray_le hδR hC₁ hα hU_smooth hfderiv hx0 hxy (mem_ball_zero_iff.mp hy.1) he₀
      · rw [max_eq_left hyx]
        exact norm_sub_ray_le hδR hC₁ hα hU_smooth hfderiv hy0 hyx (mem_ball_zero_iff.mp hx.1) he₀
    have hc_x := (hcircle hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx0.le (le_max_left ‖x‖ ‖y‖) hα.1.le) (by positivity))
    have hc_y := (hcircle hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy0.le (le_max_right ‖x‖ ‖y‖) hα.1.le) (by positivity))
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (U x) (U (‖x‖ • e₀)) (U y)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (U (‖x‖ • e₀)) (U (‖y‖ • e₀)) (U y)
    rw [norm_sub_rev (U (‖y‖ • e₀)) (U y)] at htri2
    dsimp only [C_osc]
    linarith
  have hcauchy : Cauchy (Filter.map U (nhdsWithin (0 : EuclideanSpace ℝ (Fin 2)) {0}ᶜ)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hα0 : 0 < α := hα.1
    let η : ℝ := min δ ((ε / (C_osc + 1)) ^ (1 / α))
    have hη_pos : 0 < η := lt_min hδ0 (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨U '' (ball 0 η \ {0}),
      Filter.image_mem_map (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hη_pos) {0}), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxδ : x ∈ ball 0 δ \ {0} := ⟨ball_subset_ball (min_le_left _ _) hx.1, hx.2⟩
    have hyδ : y ∈ ball 0 δ \ {0} := ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
    have hmax_lt : max ‖x‖ ‖y‖ < (ε / (C_osc + 1)) ^ (1 / α) :=
      (max_lt (mem_ball_zero_iff.mp hx.1) (mem_ball_zero_iff.mp hy.1)).trans_le (min_le_right _ _)
    have hpow_le : (max ‖x‖ ‖y‖) ^ α ≤ ε / (C_osc + 1) :=
      (Real.rpow_le_rpow ((norm_pos_iff.mpr hx.2).trans_le (le_max_left _ _)).le
        hmax_lt.le hα0.le).trans_eq
          (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one])
    rw [dist_eq_norm]
    calc ‖U x - U y‖
        ≤ C_osc * (ε / (C_osc + 1)) :=
          (hosc hxδ hyδ).trans (mul_le_mul_of_nonneg_left hpow_le hC_osc)
      _ < (C_osc + 1) * (ε / (C_osc + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨u₀, hu₀⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  have hu₀_mem : u₀ ∈ K := by
    refine hK.isClosed.mem_of_tendsto hu₀ ?_
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hR) {0}] with x hx
    exact hU_mem x hx
  classical
  let U_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L) := Function.update U 0 u₀
  refine ⟨U_ext, fun x hx ↦ Function.update_of_ne hx.2 u₀ U, ?_, ?_⟩
  · refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact continuousAt_update_same.mpr hu₀
    · have hcontU : ContinuousAt U x :=
        hU_smooth.continuousOn.continuousAt
          ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hx, hx0⟩)
      refine hcontU.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
      exact (Function.update_of_ne hy u₀ U).symm
  · intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa [U_ext] using hu₀_mem
    · rw [show U_ext x = U x from Function.update_of_ne hx0 u₀ U]
      exact hU_mem x ⟨hx, hx0⟩

/-! ### 5. Main Pointwise Gradient Decay and Continuous Extension Theorem -/

/-- For a smooth map `U : B_R(0) \ {0} → ℝ^L` taking values in a compact set `K ⊆ W`, solving the
quadratic-gradient semilinear elliptic system `ΔU + B(U)(∇U, ∇U) = 0` on `B_R(0) \ {0}` with
self-similar gradient bound `∑ᵢ ‖∂ᵢU(x)‖² ≤ C₀² / ‖x‖²` and Morrey Dirichlet energy decay
`∫_{B_r(0)} ∑ᵢ ‖∂ᵢU‖² ≤ M r^{2α}` (`0 < α < 1`), the gradient satisfies the power bound
`‖DU(x)‖ ≤ C₁ ‖x‖^{α - 1}` near `0` and `U` extends continuously across `0` with values in `K`. -/
theorem exists_continuous_extension_and_fderiv_rpow_bound
    {L : ℕ} {R r₀ C₀ M α : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Set.Ioc 0 (R / 2))
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) (hα : α ∈ Set.Ioo 0 1)
    {W K : Set (EuclideanSpace ℝ (Fin L))} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {B : EuclideanSpace ℝ (Fin L) →
      (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L))}
    (hB : ContDiffOn ℝ ∞ B W)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ ∞ U (Metric.ball 0 R \ {0}))
    (hU_mem : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}, U x ∈ K)
    (hU_pde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}, ∀ ℓ : Fin L,
      Δ (fun y ↦ U y ℓ) x +
        (∑ i : Fin 2, B (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
          (fderiv ℝ U x (EuclideanSpace.single i 1))) ℓ = 0)
    (hU_grad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0},
      ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 ≤ C₀ ^ 2 / ‖x‖ ^ 2)
    (hU_int : IntegrableOn
      (fun x ↦ ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₀))
    (hU_decay : ∀ r ∈ Set.Ioc 0 r₀,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        (∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2) ≤ M * r ^ (2 * α)) :
    (∃ δ ∈ Set.Ioo 0 r₀, ∃ C₁ ≥ 0,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ \ {0},
        ‖fderiv ℝ U x‖ ≤ C₁ * ‖x‖ ^ (α - 1)) ∧
    (∃ U_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L),
      Set.EqOn U_ext U (Metric.ball 0 R \ {0}) ∧
      ContinuousOn U_ext (Metric.ball 0 R) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, U_ext x ∈ K) := by
  obtain ⟨C_B, hC_B, hB_le⟩ := exists_bilinear_norm_bound hW hK hKW hB
  obtain ⟨C_u, hC_u, h_unit⟩ := exists_unit_disk_fderiv_zero_bound
  have hU_lap (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ ball 0 R \ {0}) (ℓ : Fin L) :
      |Δ (fun y ↦ U y ℓ) x| ≤
        C_B * ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 := by
    let S_B : EuclideanSpace ℝ (Fin L) := ∑ i : Fin 2,
      B (U x) (fderiv ℝ U x (EuclideanSpace.single i 1)) (fderiv ℝ U x (EuclideanSpace.single i 1))
    rw [eq_neg_of_add_eq_zero_left (hU_pde x hx ℓ), abs_neg]
    calc |S_B ℓ|
        ≤ ‖S_B‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le S_B ℓ
      _ ≤ ∑ i : Fin 2, ‖B (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
            (fderiv ℝ U x (EuclideanSpace.single i 1))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, C_B * ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (ContinuousLinearMap.le_opNorm₂ (B (U x)) _ _).trans ?_
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right (hB_le (U x) (hU_mem x hx)) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2
  have henergy_z {z : EuclideanSpace ℝ (Fin 2)} (hz0 : z ≠ 0) (hzr₀ : (3 / 2 : ℝ) * ‖z‖ ≤ r₀) :
      ∫ x in ball z (‖z‖ / 2), F x ≤ M * ((3 / 2 : ℝ) * ‖z‖) ^ (2 * α) := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hsub : ball z (‖z‖ / 2) ⊆ ball 0 ((3 / 2 : ℝ) * ‖z‖) :=
      fun _ hx ↦ mem_ball_zero_iff.mpr (ball_half_norm_bounds hx).2
    exact (setIntegral_mono_set (hU_int.mono_set (ball_subset_ball hzr₀))
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hsub.eventuallySubset).trans (hU_decay ((3 / 2 : ℝ) * ‖z‖) ⟨by positivity, hzr₀⟩)
  let r₁ : ℝ := min r₀ 1
  have hr₁_pos : 0 < r₁ := lt_min hr₀.1 zero_lt_one
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_one : r₁ ≤ 1 := min_le_right _ _
  have hr₀_lt_R : r₀ < R := hr₀.2.trans_lt (half_lt_self hR)
  -- Pass 1 on `ball 0 (r₁ / 2) \ {0}`.
  let K₁ : ℝ := 2 * (L : ℝ) * C_u *
    (C_B * C₀ ^ (3 / 2 : ℝ) * M ^ (1 / 4 : ℝ) + C_B * M + M ^ (1 / 2 : ℝ)) *
    (3 / 2 : ℝ) ^ (α / 2)
  have hK₁_nonneg : 0 ≤ K₁ := by positivity
  have hpass1 {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ ball 0 (r₁ / 2) \ {0}) :
      ‖fderiv ℝ U z‖ ≤ K₁ * ‖z‖ ^ (α / 2 - 1) := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hz_lt : ‖z‖ < r₁ / 2 := mem_ball_zero_iff.mp hz.1
    set s : ℝ := (3 / 2 : ℝ) * ‖z‖ with hs_def
    have hs_pos : 0 < s := by positivity
    have hs_le_one : s ≤ 1 := by linarith [hs_def]
    have hs_le_r₀ : s ≤ r₀ := by linarith [hs_def]
    have hs_lt_R : s < R := hs_le_r₀.trans_lt hr₀_lt_R
    have hgrad_z (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ ball z (‖z‖ / 2)) :
        (‖z‖ / 2) ^ 2 * F x ≤ C₀ ^ 2 := by
      obtain ⟨hx_gt, hx_lt'⟩ := ball_half_norm_bounds hx
      have hx_mem : x ∈ ball 0 R \ {0} :=
        ⟨mem_ball_zero_iff.mpr (hx_lt'.trans hs_lt_R),
          norm_pos_iff.mp ((half_pos hz_pos).trans hx_gt)⟩
      calc (‖z‖ / 2) ^ 2 * F x
          ≤ (‖z‖ / 2) ^ 2 * (C₀ ^ 2 / ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hU_grad x hx_mem) (sq_nonneg _)
        _ ≤ (‖z‖ / 2) ^ 2 * (C₀ ^ 2 / (‖z‖ / 2) ^ 2) := by gcongr
        _ = C₀ ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 (half_pos hz_pos).ne')
    set E₀ : ℝ := M * s ^ (2 * α)
    have hstep := single_rescaling_step hC_B hU_smooth hU_lap (@h_unit) hz.2 hs_lt_R
      hC₀ (by positivity) hgrad_z (henergy_z hz.2 hs_le_r₀)
    have hE4 : E₀ ^ (1 / 4 : ℝ) = M ^ (1 / 4 : ℝ) * s ^ (α / 2) := by
      rw [Real.mul_rpow hM (by positivity), ← Real.rpow_mul hs_pos.le]; congr 2; ring
    have hE2 : E₀ ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) * s ^ (α / 2) := by
      rw [Real.mul_rpow hM (by positivity), ← Real.rpow_mul hs_pos.le,
        show 2 * α * (1 / 2 : ℝ) = α by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le_one (by linarith [hα.1])) (by positivity)
    have hE1 : E₀ ≤ M * s ^ (α / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le_one (by linarith [hα.1])) hM
    have hs_pow : s ^ (α / 2) = (3 / 2 : ℝ) ^ (α / 2) * ‖z‖ ^ (α / 2) :=
      Real.mul_rpow (by norm_num) hz_pos.le
    have hz_pow : (‖z‖ / 2)⁻¹ * ‖z‖ ^ (α / 2) = 2 * ‖z‖ ^ (α / 2 - 1) := by
      rw [inv_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hz_pos]
      congr 2; ring
    calc ‖fderiv ℝ U z‖
        ≤ (‖z‖ / 2)⁻¹ * (L : ℝ) *
            (C_u * (C_B * C₀ ^ (3 / 2 : ℝ) * (M ^ (1 / 4 : ℝ) * s ^ (α / 2)) +
              C_B * (M * s ^ (α / 2)) + M ^ (1 / 2 : ℝ) * s ^ (α / 2))) :=
          hstep.trans (by gcongr; rw [hE4])
      _ = (L : ℝ) * C_u *
            (C_B * C₀ ^ (3 / 2 : ℝ) * M ^ (1 / 4 : ℝ) + C_B * M + M ^ (1 / 2 : ℝ)) *
            (3 / 2 : ℝ) ^ (α / 2) * ((‖z‖ / 2)⁻¹ * ‖z‖ ^ (α / 2)) := by rw [hs_pow]; ring
      _ = K₁ * ‖z‖ ^ (α / 2 - 1) := by rw [hz_pow]; dsimp only [K₁]; ring
  -- Pass 2 on `ball 0 δ \ {0}`, where `δ := r₁ / 6`.
  let δ : ℝ := r₁ / 6
  have hδ_def : δ = r₁ / 6 := rfl
  have hδ_mem : δ ∈ Ioo 0 r₀ := ⟨by positivity, by linarith [hδ_def]⟩
  let C_mid : ℝ :=
    C_B * (Real.sqrt 2 * K₁) ^ (3 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ (α / 2) +
    C_B * M * (3 / 2 : ℝ) ^ (2 * α) + M ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ α
  let C₁ : ℝ := 2 * (L : ℝ) * C_u * C_mid
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hpass2 (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ ball 0 δ \ {0}) :
      ‖fderiv ℝ U z‖ ≤ C₁ * ‖z‖ ^ (α - 1) := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hz_lt : ‖z‖ < r₁ / 6 := mem_ball_zero_iff.mp hz.1
    have hz_le_one : ‖z‖ ≤ 1 := by linarith
    set s : ℝ := (3 / 2 : ℝ) * ‖z‖ with hs_def
    have hs_pos : 0 < s := by positivity
    have hs_le_r₀ : s ≤ r₀ := by linarith [hs_def]
    have hs_lt_R : s < R := hs_le_r₀.trans_lt hr₀_lt_R
    set M₁_z : ℝ := Real.sqrt 2 * K₁ * (‖z‖ / 2) ^ (α / 2)
    have hgrad_z (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ ball z (‖z‖ / 2)) :
        (‖z‖ / 2) ^ 2 * F x ≤ M₁_z ^ 2 := by
      obtain ⟨hx_gt, hx_lt'⟩ := ball_half_norm_bounds hx
      have hx_lt : ‖x‖ < r₁ / 2 := by linarith
      have hp1 : ‖fderiv ℝ U x‖ ≤ K₁ * (‖z‖ / 2) ^ (α / 2 - 1) :=
        (hpass1 ⟨mem_ball_zero_iff.mpr hx_lt, norm_pos_iff.mp ((half_pos hz_pos).trans hx_gt)⟩
          ).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos hz_pos) hx_gt.le (by linarith [hα.2]))
            hK₁_nonneg)
      have hmul : (‖z‖ / 2) * (‖z‖ / 2) ^ (α / 2 - 1) = (‖z‖ / 2) ^ (α / 2) := by
        rw [mul_comm, ← Real.rpow_add_one (half_pos hz_pos).ne', sub_add_cancel]
      calc (‖z‖ / 2) ^ 2 * F x
          ≤ (‖z‖ / 2) ^ 2 * (2 * (K₁ * (‖z‖ / 2) ^ (α / 2 - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((sum_single_sq_le_two_opNorm_sq _).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp1 2) zero_le_two))
              (sq_nonneg _)
        _ = (Real.sqrt 2) ^ 2 * K₁ ^ 2 * ((‖z‖ / 2) * (‖z‖ / 2) ^ (α / 2 - 1)) ^ 2 := by
            rw [Real.sq_sqrt zero_le_two]; ring
        _ = M₁_z ^ 2 := by dsimp only [M₁_z]; rw [hmul]; ring
    set E₀ : ℝ := M * s ^ (2 * α)
    have hstep := single_rescaling_step hC_B hU_smooth hU_lap (@h_unit) hz.2 hs_lt_R
      (by positivity) (by positivity) hgrad_z (henergy_z hz.2 hs_le_r₀)
    have ht1 : C_B * M₁_z ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ) ≤
        C_B * (Real.sqrt 2 * K₁) ^ (3 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ (α / 2) *
          ‖z‖ ^ α := by
      have hα0 : 0 < α := hα.1
      have hM_pow : M₁_z ^ (3 / 2 : ℝ) ≤
          (Real.sqrt 2 * K₁) ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 * α / 4) := by
        dsimp only [M₁_z]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (half_pos hz_pos).le,
          show α / 2 * (3 / 2 : ℝ) = 3 * α / 4 by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (half_pos hz_pos).le (half_le_self hz_pos.le) (by positivity))
          (by positivity)
      have hE_pow : E₀ ^ (1 / 4 : ℝ) = M ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ (α / 2) * ‖z‖ ^ (α / 2) := by
        dsimp only [E₀]
        rw [Real.mul_rpow hM (by positivity), ← Real.rpow_mul hs_pos.le,
          show 2 * α * (1 / 4 : ℝ) = α / 2 by ring, hs_def, Real.mul_rpow (by norm_num) hz_pos.le]
        ring
      have hz_54 : ‖z‖ ^ (3 * α / 4) * ‖z‖ ^ (α / 2) ≤ ‖z‖ ^ α := by
        rw [← Real.rpow_add hz_pos, show 3 * α / 4 + α / 2 = 5 * α / 4 by ring]
        exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le_one (by linarith)
      calc C_B * M₁_z ^ (3 / 2 : ℝ) * E₀ ^ (1 / 4 : ℝ)
          ≤ C_B * ((Real.sqrt 2 * K₁) ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 * α / 4)) *
              (M ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ (α / 2) * ‖z‖ ^ (α / 2)) := by rw [hE_pow]; gcongr
        _ = C_B * (Real.sqrt 2 * K₁) ^ (3 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ (α / 2) *
              (‖z‖ ^ (3 * α / 4) * ‖z‖ ^ (α / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hz_54 (by positivity)
    have ht2 : C_B * E₀ ≤ C_B * M * (3 / 2 : ℝ) ^ (2 * α) * ‖z‖ ^ α := by
      dsimp only [E₀]
      rw [hs_def, Real.mul_rpow (by norm_num) hz_pos.le]
      calc C_B * (M * ((3 / 2 : ℝ) ^ (2 * α) * ‖z‖ ^ (2 * α)))
          = C_B * M * (3 / 2 : ℝ) ^ (2 * α) * ‖z‖ ^ (2 * α) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le_one (by linarith [hα.1]))
            (by positivity)
    have ht3 : E₀ ^ (1 / 2 : ℝ) = M ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ α * ‖z‖ ^ α := by
      dsimp only [E₀]
      rw [Real.mul_rpow hM (by positivity), ← Real.rpow_mul hs_pos.le,
        show 2 * α * (1 / 2 : ℝ) = α by ring, hs_def, Real.mul_rpow (by norm_num) hz_pos.le]
      ring
    have hz_pow : (‖z‖ / 2)⁻¹ * ‖z‖ ^ α = 2 * ‖z‖ ^ (α - 1) := by
      rw [inv_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hz_pos]
      congr 2; ring
    calc ‖fderiv ℝ U z‖
        ≤ (‖z‖ / 2)⁻¹ * (L : ℝ) * (C_u * (C_mid * ‖z‖ ^ α)) :=
          hstep.trans (by gcongr; dsimp only [C_mid]; linarith)
      _ = (L : ℝ) * C_u * C_mid * ((‖z‖ / 2)⁻¹ * ‖z‖ ^ α) := by ring
      _ = C₁ * ‖z‖ ^ (α - 1) := by rw [hz_pow]; dsimp only [C₁]; ring
  refine ⟨⟨δ, hδ_mem, C₁, hC₁_nonneg, hpass2⟩, ?_⟩
  exact exists_continuous_extension_of_fderiv_rpow_bound hR hδ_mem.1
    (hδ_mem.2.le.trans hr₀_lt_R.le) hC₁_nonneg hα hK hU_smooth hU_mem hpass2

end Papers.arxiv_2503_12804
