module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.DiscreteOperators
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Discrete Zero-Order Consistency and Constant-Sinogram Backprojection Analysis

This module formalizes Remark 3.7 (zero-order angular moment consistency of the pixel-driven forward
Radon transform) and Section 4.2.2 (constant-sinogram backprojection behavior of the pixel-driven
and ray-driven discretizations), proving both the sharp repaired theorems and explicit
counterexamples for two minor prose discrepancies under standard Lean axioms.

## Main declarations

- **Discrete zero-order consistency (Remark 3.7)**:
  `integral_convRadonFn_slice_eq`, `integral_pixelRadonFn_slice_eq`,
  `integral_pixelRadonFn_eq_setIntegral_spatialDomain`, `integral_pixelRadonFn_angle_invariant`,
  `exists_contDiff_compactSupport_pixelRadonFn_integral_ne`.
- **Constant-sinogram backprojection (Section 4.2.2)**:
  `pixelBackprojFactor`, `rayBackprojFactor`, `pixelBackprojFactor_eq_one`,
  `pixelBackprojFn_const_one`,
  `exists_grid_pixelBackprojFactor_ne_one_of_le_one_sub_inv_deltaS`,
  `abs_rayBackprojFactor_sub_one_le`, `abs_rayBackprojFn_const_one_sub_pi_le`.

## Source correspondence

From `balanced_resolutions.tex`:
- Remark 3.7 (`balanced_resolutions.tex` lines 1121--1124): zero-order data consistency for
  $\mathcal{R}_\delta^{\mathrm{pd}} f$.
- Section 4.2.2 (`\label{equ_numerics_backprojection_ray_driven_definition}`,
  `\label{equ_numerics_backprojection_pixel_driven_definition}`): constant-sinogram backprojection
  identities and error bounds.

## Formalization notes

1. **Remark 3.7 (zero-order data consistency)**: the prose states that
   $\int_{-1}^1 [\mathcal{R}_\delta^{\mathrm{pd}} f](\phi_1, s)\,ds =
   \int_{-1}^1 [\mathcal{R}_\delta^{\mathrm{pd}} f](\phi_2, s)\,ds$ holds for any
   $f \in C_c^\infty(\Omega)$. On coarse grids where a pixel overlapping $\mathrm{supp}(f)$ projects
   outside $[-1 + \delta_s/2, 1 - \delta_s/2]$ at some angle, boundary detector truncation breaks
   invariance (`exists_contDiff_compactSupport_pixelRadonFn_integral_ne`). Exact invariance holds
   whenever $\mathrm{supp}(f) \subset \overline{B(0, r)}$ with
   $r + \delta_x / \sqrt{2} \le 1 - \delta_s / 2$ (`integral_pixelRadonFn_angle_invariant`).
2. **Section 4.2.2 (constant-sinogram backprojection ring condition)**: the prose writes
   $|x_{ij}| \le 1 - 1 / \delta_s$ in place of $|x_{ij}| \le 1 - \delta_s / 2$. Both the sharp
   condition $\|x_{ij}\| \le 1 - \delta_s / 2$ (`pixelBackprojFactor_eq_one`,
   `pixelBackprojFn_const_one`) and a counterexample to $\|x_{ij}\| \le 1 - 1 / \delta_s$ at
   $\delta_s = 2$ (`exists_grid_pixelBackprojFactor_ne_one_of_le_one_sub_inv_deltaS`) are proved.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section ConsistencyAndConstantSinogram

/-- Detector integral of `convRadonFn G ω f` at any angle $\phi \in \Phi_q$. -/
theorem integral_convRadonFn_slice_eq {a b : ℝ} (G : LimitedAngleGrid a b) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {φ : ℝ} (hφ : φ ∈ G.angleCell q) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, convRadonFn G ω f (φ, s) =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        (G.deltaS * ∑ p : Fin G.ns,
          ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) *
          ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x := by
  set c : Fin G.ns → ℝ := fun p ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx,
    ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
      ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x
  have hcell : ∀ (p : Fin G.ns) {s : ℝ}, s ∈ G.detectorCell p →
      convRadonFn G ω f (φ, s) = c p := by
    intro p s hs
    rw [convRadonFn_apply, convRadonCubeFn_apply, Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · have hm : (φ, s) ∈ G.sinogramCell q p :=
          (LimitedAngleGrid.mem_sinogramCell_iff G q p _).mpr ⟨hφ, hs⟩
        rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
      · intro p' _ hp'
        have hnot : (φ, s) ∉ G.sinogramCell q p' := fun h ↦
          Set.disjoint_left.mp (G.pairwise_disjoint_detectorCell hp'.symm) hs
            ((LimitedAngleGrid.mem_sinogramCell_iff G q p' _).mp h).2
        rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun p' _ ↦ ?_
      have hnot : (φ, s) ∉ G.sinogramCell q' p' := fun h ↦
        Set.disjoint_left.mp (G.pairwise_disjoint_angleCell hq'.symm) hφ
          ((LimitedAngleGrid.mem_sinogramCell_iff G q' p' _).mp h).1
      rw [LimitedAngleGrid.sinogramBasis_apply, Set.indicator_of_notMem hnot, zero_mul]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hint_p : ∀ p : Fin G.ns,
      IntegrableOn (fun s ↦ convRadonFn G ω f (φ, s)) (G.detectorCell p) volume := fun p ↦
    IntegrableOn.congr_fun
      (integrableOn_const (hs := by
        rw [G.volume_detectorCell]; exact ENNReal.ofReal_lt_top.ne))
      (fun s hs ↦ (hcell p hs).symm) (G.measurableSet_detectorCell p)
  rw [setIntegral_congr_set Ioo_ae_eq_Ico, ← G.iUnion_detectorCell,
    integral_iUnion G.measurableSet_detectorCell G.pairwise_disjoint_detectorCell
      (integrableOn_iUnion_of_summable_integral_norm hint_p (hasSum_fintype _).summable),
    tsum_fintype]
  have hp_eval : ∀ p : Fin G.ns, ∫ s in G.detectorCell p, convRadonFn G ω f (φ, s) =
      G.deltaS * c p := fun p ↦ by
    rw [setIntegral_congr_fun (G.measurableSet_detectorCell p) (fun s hs ↦ hcell p hs),
      setIntegral_const, smul_eq_mul, Measure.real_def, G.volume_detectorCell,
      ENNReal.toReal_ofReal G.deltaS_pos.le]
  simp_rw [hp_eval]
  dsimp only [c]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Detector integral of `pixelRadonFn G f` at any angle $\phi \in \Phi_q$. -/
theorem integral_pixelRadonFn_slice_eq {a b : ℝ} (G : LimitedAngleGrid a b)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {φ : ℝ} (hφ : φ ∈ G.angleCell q) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, pixelRadonFn G f (φ, s) =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        (G.deltaS * ∑ p : Fin G.ns,
          pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
            G.detectorCenter p)) *
          ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x := by
  rw [pixelRadonFn_def]; exact integral_convRadonFn_slice_eq G _ f hφ

/-- Sharp zero-order data consistency for `pixelRadonFn` (repaired Remark 3.7): if $f$ is
integrable on $\Omega$, vanishes for $\|x\| > r$, and
$r + \delta_x / \sqrt{2} \le 1 - \delta_s / 2$,
then $\int_{-1}^1 (\mathcal{R}_\delta^{\mathrm{pd}} f)(\phi, s)\,ds = \int_\Omega f(x)\,dx$ for
every $\phi \in [a, b)$. -/
theorem integral_pixelRadonFn_eq_setIntegral_spatialDomain {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f radonSpatialDomain volume)
    {r : ℝ} (hsupp : ∀ x ∈ radonSpatialDomain, r < ‖x‖ → f x = 0)
    (hrad : r + G.deltaX / Real.sqrt 2 ≤ 1 - G.deltaS / 2)
    {φ : ℝ} (hφ : φ ∈ Set.Ico a b) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, pixelRadonFn G f (φ, s) = ∫ x in radonSpatialDomain, f x := by
  have hφ_u : φ ∈ ⋃ q : Fin G.nphi, G.angleCell q := G.iUnion_angleCell.symm ▸ hφ
  rcases Set.mem_iUnion.mp hφ_u with ⟨q, hq⟩
  rw [integral_pixelRadonFn_slice_eq G f hq]
  have hterm : ∀ i j : Fin G.nx,
      (G.deltaS * ∑ p : Fin G.ns,
        pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
          G.detectorCenter p)) *
        ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x =
        ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x := by
    intro i j
    by_cases hex : ∃ x ∈ pixelSquare G.nx i j ∩ radonSpatialDomain, f x ≠ 0
    · rcases hex with ⟨x₀, ⟨hx_sq, hx_dom⟩, hfx⟩
      have hx_le : ‖x₀‖ ≤ r := le_of_not_gt fun hgt ↦ hfx (hsupp x₀ hx_dom hgt)
      have hdist : ‖pixelCenter G.nx i j - x₀‖ ≤ G.deltaX / Real.sqrt 2 := by
        rw [norm_sub_rev, LimitedAngleGrid.deltaX_def]
        exact norm_sub_pixelCenter_le G.nx_pos i j hx_sq
      have hpc_norm : ‖pixelCenter G.nx i j‖ ≤ 1 - G.deltaS / 2 := by
        have htri := norm_le_insert' (pixelCenter G.nx i j) x₀
        linarith
      have hinner_abs : |⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ| ≤ 1 - G.deltaS / 2 :=
        (abs_real_inner_le_norm _ _).trans (by rw [norm_radonDir, mul_one]; exact hpc_norm)
      have hmem_Icc : ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ ∈
          Set.Icc (-1 + G.deltaS / 2) (1 - G.deltaS / 2) := by
        rcases abs_le.mp hinner_abs with ⟨hl, hr⟩
        exact ⟨by linarith, hr⟩
      rw [sum_pixelWeight_detectorCenter_eq_inv G hmem_Icc,
        mul_one_div_cancel G.deltaS_pos.ne', one_mul]
    · push Not at hex
      have hzero : ∫ x in pixelSquare G.nx i j, Set.indicator radonSpatialDomain f x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        by_cases hxd : x ∈ radonSpatialDomain
        · simp [Set.indicator_of_mem hxd, hex x ⟨hx, hxd⟩]
        · simp [Set.indicator_of_notMem hxd]
      rw [hzero, mul_zero]
  simp_rw [hterm]
  have hf₀_int : Integrable (Set.indicator radonSpatialDomain f) volume :=
    (integrable_indicator_iff measurableSet_radonSpatialDomain).mpr hf
  have hU : (⋃ ij : Fin G.nx × Fin G.nx, pixelSquare G.nx ij.1 ij.2) = radonUnitCube := by
    rw [← iUnion_pixelSquare G.nx_pos]; ext x; simp [Prod.exists]
  have hsupp_cube : ∀ x ∉ radonUnitCube, Set.indicator radonSpatialDomain f x = 0 := fun x hx ↦
    Set.indicator_of_notMem (fun hd ↦ hx (radonSpatialDomain_subset_unitCube hd)) f
  symm
  rw [← integral_indicator measurableSet_radonSpatialDomain,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_cube, ← hU,
    integral_iUnion_ae (s := fun ij : Fin G.nx × Fin G.nx ↦ pixelSquare G.nx ij.1 ij.2)
      (fun ij ↦ (measurableSet_pixelSquare G.nx ij.1 ij.2).nullMeasurableSet)
      (fun ij₁ ij₂ hne ↦ aeDisjoint_pixelSquare G.nx_pos hne)
      (by rw [hU]; exact hf₀_int.integrableOn),
    tsum_fintype, Fintype.sum_prod_type]

/-- Repaired Remark 3.7 angular invariance of the zero-order moment of `pixelRadonFn`. -/
theorem integral_pixelRadonFn_angle_invariant {a b : ℝ} (G : LimitedAngleGrid a b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IntegrableOn f radonSpatialDomain volume)
    {r : ℝ} (hsupp : ∀ x ∈ radonSpatialDomain, r < ‖x‖ → f x = 0)
    (hrad : r + G.deltaX / Real.sqrt 2 ≤ 1 - G.deltaS / 2)
    {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Ico a b) (hφ₂ : φ₂ ∈ Set.Ico a b) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, pixelRadonFn G f (φ₁, s) =
      ∫ s in Set.Ioo (-1 : ℝ) 1, pixelRadonFn G f (φ₂, s) := by
  rw [integral_pixelRadonFn_eq_setIntegral_spatialDomain G hf hsupp hrad hφ₁,
    integral_pixelRadonFn_eq_setIntegral_spatialDomain G hf hsupp hrad hφ₂]

/-- Explicit counterexample to unrestricted Remark 3.7: there exist a `SinogramGrid`, angles
$\phi_1, \phi_2 \in [0, \pi)$, and $f \in C_c^\infty(\Omega)$ such that
$\int_{-1}^1 (\mathcal{R}_\delta^{\mathrm{pd}} f)(\phi_1, s)\,ds \ne
\int_{-1}^1 (\mathcal{R}_\delta^{\mathrm{pd}} f)(\phi_2, s)\,ds$. -/
theorem exists_contDiff_compactSupport_pixelRadonFn_integral_ne :
    ∃ (G : SinogramGrid) (φ₁ φ₂ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      φ₁ ∈ Set.Ico 0 Real.pi ∧ φ₂ ∈ Set.Ico 0 Real.pi ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ radonSpatialDomain ∧
      ∫ s in Set.Ioo (-1 : ℝ) 1, pixelRadonFn G f (φ₁, s) ≠
        ∫ s in Set.Ioo (-1 : ℝ) 1, pixelRadonFn G f (φ₂, s) := by
  let phiMap : Fin 2 → ℝ := ![0, Real.pi / 4]
  have hmono : StrictMono phiMap := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · change (0 : ℝ) < Real.pi / 4; positivity
    · exact absurd hab (not_lt_of_gt (by decide))
    · exact absurd hab (lt_irrefl _)
  have hmem_phi : ∀ q : Fin 2, phiMap q ∈ Set.Ico 0 Real.pi := by
    intro q
    fin_cases q
    · exact ⟨le_rfl, Real.pi_pos⟩
    · change Real.pi / 4 ∈ Set.Ico 0 Real.pi
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  let G : SinogramGrid :=
    { nx := 2, nphi := 2, ns := 2
      nx_pos := by decide, nphi_pos := by decide, ns_pos := by decide
      ha := le_rfl, hab := Real.pi_pos, hb := le_rfl
      phi := phiMap, phi_strictMono := hmono, phi_mem := hmem_phi }
  let c₀ : EuclideanSpace ℝ (Fin 2) := pixelCenter 2 1 1
  let B : ContDiffBump c₀ :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := B
  have hc₀_0 : c₀.ofLp 0 = 1 / 2 := by
    simp [c₀, pixelCenter_ofLp_zero, gridCenter_def, gridStep_def]
  have hc₀_1 : c₀.ofLp 1 = 1 / 2 := by
    simp [c₀, pixelCenter_ofLp_one, gridCenter_def, gridStep_def]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hc₀_norm : ‖c₀‖ = Real.sqrt 2 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, hc₀_0, hc₀_1]
    have h12 : |((1 : ℝ) / 2)| ^ 2 + |((1 : ℝ) / 2)| ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [h12, Real.sqrt_sq (by positivity)]
  have htsupp_dom : tsupport f ⊆ radonSpatialDomain := by
    rw [B.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    dsimp [B] at hx
    rw [mem_radonSpatialDomain_iff]
    have htri := norm_le_insert' x c₀
    linarith
  have hsupp_in_11 : ∀ (i j : Fin 2), (i, j) ≠ (1, 1) →
      ∀ x ∈ pixelSquare 2 i j, Set.indicator radonSpatialDomain f x = 0 := by
    intro i j hne x hx
    have hx_not_ball : x ∉ Metric.ball c₀ (1 / 4) := by
      intro hball
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have h0 : |x.ofLp 0 - 1 / 2| < 1 / 4 := by
        rw [← hc₀_0, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (x - c₀) 0).trans_lt hball
      have h1 : |x.ofLp 1 - 1 / 2| < 1 / 4 := by
        rw [← hc₀_1, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (x - c₀) 1).trans_lt hball
      rcases (mem_pixelSquare_iff 2 i j x).mp hx with ⟨hi, hj⟩
      fin_cases i <;> fin_cases j
      · simp [gridCenter_def, gridStep_def] at hi; linarith [(abs_lt.mp h0).1]
      · simp [gridCenter_def, gridStep_def] at hi; linarith [(abs_lt.mp h0).1]
      · simp [gridCenter_def, gridStep_def] at hj; linarith [(abs_lt.mp h1).1]
      · exact hne rfl
    have hfx : f x = 0 := Function.notMem_support.mp (by rwa [B.support_eq])
    by_cases hd : x ∈ radonSpatialDomain <;> simp [hd, hfx]
  have hint_pos : 0 < ∫ x in pixelSquare 2 1 1, Set.indicator radonSpatialDomain f x := by
    have hind_eq : Set.indicator radonSpatialDomain f = f := by
      ext x; by_cases hd : x ∈ radonSpatialDomain
      · simp [hd]
      · have hfx : f x = 0 := Function.notMem_support.mp fun hm ↦
          hd (htsupp_dom (subset_tsupport f hm))
        simp [hd, hfx]
    have hsupp_sq : ∀ x ∉ pixelSquare 2 1 1, f x = 0 := fun x hx ↦ by
      by_contra hne
      have hd : x ∈ radonSpatialDomain :=
        htsupp_dom (subset_tsupport f (Function.mem_support.mpr hne))
      rcases Set.mem_iUnion.mp
        (iUnion_pixelSquare (by decide : 0 < 2) |>.symm ▸ radonSpatialDomain_subset_unitCube hd)
        with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨j, hij⟩
      by_cases heq : (i, j) = (1, 1)
      · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact hx hij
      · have hz := hsupp_in_11 i j heq x hij
        rw [hind_eq] at hz; exact hne hz
    rw [hind_eq, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_sq]
    have hf_int : Integrable f volume :=
      (B.contDiff (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport B.hasCompactSupport
    have hball_pos : 0 < (volume (Metric.closedBall c₀ (1 / 8))).toReal :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos volume c₀ (by norm_num)).ne'
        measure_closedBall_lt_top.ne
    have h1_le : ∫ _x in Metric.closedBall c₀ (1 / 8), (1 : ℝ) ≤
        ∫ x in Metric.closedBall c₀ (1 / 8), f x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        hf_int.integrableOn measurableSet_closedBall fun x hx ↦
        (B.one_of_mem_closedBall (by simpa [B] using hx)).ge
    have hset_le : ∫ x in Metric.closedBall c₀ (1 / 8), f x ≤ ∫ x, f x :=
      setIntegral_le_integral hf_int (Filter.Eventually.of_forall fun _ ↦ B.nonneg)
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1_le
    linarith
  refine ⟨G, 0, Real.pi / 4, f, hmem_phi 0, hmem_phi 1, B.contDiff, B.hasCompactSupport,
    htsupp_dom, ?_⟩
  have hq0 : (0 : ℝ) ∈ G.angleCell 0 := by simpa [G, phiMap] using G.phi_mem_angleCell 0
  have hq1 : Real.pi / 4 ∈ G.angleCell 1 := by simpa [G, phiMap] using G.phi_mem_angleCell 1
  rw [integral_pixelRadonFn_slice_eq G f hq0, integral_pixelRadonFn_slice_eq G f hq1]
  have hsum_single : ∀ w : Fin 2 → Fin 2 → ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2,
        w i j * ∫ x in pixelSquare 2 i j, Set.indicator radonSpatialDomain f x) =
        w 1 1 * ∫ x in pixelSquare 2 1 1, Set.indicator radonSpatialDomain f x := fun w ↦ by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have z00 : ∫ x in pixelSquare 2 0 0, Set.indicator radonSpatialDomain f x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (hsupp_in_11 0 0 (by decide))
    have z01 : ∫ x in pixelSquare 2 0 1, Set.indicator radonSpatialDomain f x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (hsupp_in_11 0 1 (by decide))
    have z10 : ∫ x in pixelSquare 2 1 0, Set.indicator radonSpatialDomain f x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (hsupp_in_11 1 0 (by decide))
    rw [z00, z01, z10]; ring
  change (∑ i : Fin 2, ∑ j : Fin 2, _ * ∫ x in pixelSquare 2 i j, _) ≠
    ∑ i : Fin 2, ∑ j : Fin 2, _ * ∫ x in pixelSquare 2 i j, _
  rw [hsum_single, hsum_single]
  intro heq
  have hw_eq := mul_right_cancel₀ hint_pos.ne' heq
  have hδs : G.deltaS = 1 := by simp [G, LimitedAngleGrid.deltaS_def, gridStep_def]
  have hs0 : G.detectorCenter 0 = -1 / 2 := by
    simp [G, LimitedAngleGrid.detectorCenter_def, gridCenter_def, gridStep_def]; norm_num
  have hs1 : G.detectorCenter 1 = 1 / 2 := by
    simp [G, LimitedAngleGrid.detectorCenter_def, gridCenter_def, gridStep_def]
  have hdir0 : ⟪c₀, radonDir (G.phi 0)⟫_ℝ = 1 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [G, phiMap, hc₀_0, hc₀_1]
  have hdir1 : ⟪c₀, radonDir (G.phi 1)⟫_ℝ = 1 / Real.sqrt 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [G, phiMap, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      radonDir_ofLp_zero, radonDir_ofLp_one, RCLike.inner_apply, conj_trivial, hc₀_0, hc₀_1,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hne2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt zero_le_two]; ring
  have hlhs1 : G.deltaS * (∑ p : Fin 2,
      pixelWeight G.deltaS (⟪c₀, radonDir (G.phi 0)⟫_ℝ - G.detectorCenter p)) = 1 := by
    rw [Fin.sum_univ_two, hδs, hs0, hs1, hdir0]
    simp [pixelWeight_apply]; norm_num
  have hrhs_lt : G.deltaS * (∑ p : Fin 2,
      pixelWeight G.deltaS (⟪c₀, radonDir (G.phi 1)⟫_ℝ - G.detectorCenter p)) < 1 := by
    rw [Fin.sum_univ_two, hδs, hs0, hs1, hdir1]
    have hgt_half : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith
    have hp0 : pixelWeight 1 (1 / Real.sqrt 2 - (-1 / 2)) = 0 :=
      (pixelWeight_eq_zero_iff zero_lt_one _).mpr
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hp1 : pixelWeight 1 (1 / Real.sqrt 2 - 1 / 2) = 3 / 2 - 1 / Real.sqrt 2 := by
      have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr
        (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
      rw [pixelWeight_apply, abs_of_pos (by linarith), max_eq_left (by linarith)]; ring
    rw [hp0, hp1]; linarith
  change G.deltaS * (∑ p : Fin 2,
      pixelWeight G.deltaS (⟪c₀, radonDir (G.phi 0)⟫_ℝ - G.detectorCenter p)) =
    G.deltaS * (∑ p : Fin 2,
      pixelWeight G.deltaS (⟪c₀, radonDir (G.phi 1)⟫_ℝ - G.detectorCenter p)) at hw_eq
  linarith

/-- Pixel-driven single-angle constant-sinogram factor
$F_q^{\mathrm{pd}}(ij) = \delta_s \sum_p \omega_{\delta_s}^{\mathrm{pd}}(x_{ij}\cdot\vartheta_q -
s_p)$. -/
noncomputable def pixelBackprojFactor {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) : ℝ :=
  G.deltaS * ∑ p : Fin G.ns,
    pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)

/-- Definitional unfolding of `pixelBackprojFactor`. -/
lemma pixelBackprojFactor_def {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) :
    pixelBackprojFactor G i j q =
      G.deltaS * ∑ p : Fin G.ns,
        pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
          G.detectorCenter p) := by rfl

/-- Ray-driven single-angle constant-sinogram factor
$F_q^{\mathrm{rd}}(ij) = \delta_s \sum_p \omega_{\delta_x}^{\mathrm{rd}}(\phi_q,
x_{ij}\cdot\vartheta_q - s_p)$. -/
noncomputable def rayBackprojFactor {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) : ℝ :=
  G.deltaS * ∑ p : Fin G.ns,
    rayWeight G.deltaX (G.phi q)
      (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)

/-- Definitional unfolding of `rayBackprojFactor`. -/
lemma rayBackprojFactor_def {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) :
    rayBackprojFactor G i j q =
      G.deltaS * ∑ p : Fin G.ns,
        rayWeight G.deltaX (G.phi q)
          (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) := by rfl

private lemma convBackprojFn_const_one_interior {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) (i j : Fin G.nx) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (pixelSquare G.nx i j)) :
    convBackprojFn G ω 1 x =
      ∑ q : Fin G.nphi, G.angleCellLength q *
        (G.deltaS * ∑ p : Fin G.ns,
          ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) := by
  rw [convBackprojFn_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [pixelBasis_of_mem_interior G.nx i j hx, one_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hcell : ∀ p : Fin G.ns,
          ∫ _ps in G.sinogramCell q p, (1 : ℝ × ℝ → ℝ) _ps =
            G.angleCellLength q * G.deltaS := fun p ↦ by
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          G.volume_sinogramCell,
          ENNReal.toReal_ofReal (mul_nonneg (G.angleCellLength_pos q).le G.deltaS_pos.le)]
      simp_rw [hcell]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    · intro j' _ hj'
      have hnot : x ∉ pixelSquare G.nx i j' := fun hm ↦ by
        rcases (mem_pixelSquare_iff G.nx i j' x).mp hm with ⟨_, h1'⟩
        rw [interior_pixelSquare, Set.mem_ofPred_eq] at hx
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj') with hlt | hgt
        · have := gridCenter_add_half j'
          have := gridCenter_sub_half j
          nlinarith [show (j'.1 : ℝ) + 1 ≤ j.1 by exact_mod_cast hlt,
            gridStep_pos G.nx_pos, h1'.2, hx.2.1]
        · have := gridCenter_add_half j
          have := gridCenter_sub_half j'
          nlinarith [show (j.1 : ℝ) + 1 ≤ j'.1 by exact_mod_cast hgt,
            gridStep_pos G.nx_pos, hx.2.2, h1'.1]
      rw [pixelBasis_of_notMem G.nx i j' hnot, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hnot : x ∉ pixelSquare G.nx i' j' := fun hm ↦ by
      rcases (mem_pixelSquare_iff G.nx i' j' x).mp hm with ⟨h0', _⟩
      rw [interior_pixelSquare, Set.mem_ofPred_eq] at hx
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi') with hlt | hgt
      · have := gridCenter_add_half i'
        have := gridCenter_sub_half i
        nlinarith [show (i'.1 : ℝ) + 1 ≤ i.1 by exact_mod_cast hlt,
          gridStep_pos G.nx_pos, h0'.2, hx.1.1]
      · have := gridCenter_add_half i
        have := gridCenter_sub_half i'
        nlinarith [show (i.1 : ℝ) + 1 ≤ i'.1 by exact_mod_cast hgt,
          gridStep_pos G.nx_pos, hx.1.2, h0'.1]
    rw [pixelBasis_of_notMem G.nx i' j' hnot, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Sharp Section 4.2.2 identity: $F_q^{\mathrm{pd}}(ij) = 1$ whenever
$\|x_{ij}\| \le 1 - \delta_s / 2$. -/
theorem pixelBackprojFactor_eq_one {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi)
    (hnorm : ‖pixelCenter G.nx i j‖ ≤ 1 - G.deltaS / 2) :
    pixelBackprojFactor G i j q = 1 := by
  rw [pixelBackprojFactor_def]
  have habs : |⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ| ≤ 1 - G.deltaS / 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_radonDir, mul_one]; exact hnorm)
  have hm : ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ ∈
      Set.Icc (-1 + G.deltaS / 2) (1 - G.deltaS / 2) :=
    ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  rw [sum_pixelWeight_detectorCenter_eq_inv G hm, mul_one_div_cancel G.deltaS_pos.ne']

/-- Sharp Section 4.2.2 constant-sinogram identity: on the interior of any pixel $X_{ij}$ with
$\|x_{ij}\| \le 1 - \delta_s / 2$, $[\mathcal{R}_\delta^{\mathrm{pd}*} 1](x) = \pi$. -/
theorem pixelBackprojFn_const_one (G : SinogramGrid) (i j : Fin G.nx)
    (hnorm : ‖pixelCenter G.nx i j‖ ≤ 1 - G.deltaS / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (pixelSquare G.nx i j)) :
    pixelBackprojFn G 1 x = Real.pi := by
  rw [pixelBackprojFn_apply, convBackprojFn_const_one_interior G _ i j hx]
  have h1 : ∀ q : Fin G.nphi,
      G.deltaS * (∑ p : Fin G.ns,
        pixelWeight G.deltaS (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ -
          G.detectorCenter p)) = 1 := fun q ↦ pixelBackprojFactor_eq_one G i j q hnorm
  simp_rw [h1, mul_one]
  simpa [sub_zero] using G.sum_angleCellLength

/-- Counterexample to the Section 4.2.2 prose typo $\|x_{ij}\| \le 1 - 1 / \delta_s$: at
$N_x = 4, N_\phi = 1, N_s = 1$ ($\delta_s = 2$), pixel $(2, 2)$ satisfies
$\|x_{2, 2}\| \le 1 - 1 / \delta_s$ yet $F_0^{\mathrm{pd}}(2, 2) = 7 / 8 \ne 1$. -/
theorem exists_grid_pixelBackprojFactor_ne_one_of_le_one_sub_inv_deltaS :
    ∃ (G : SinogramGrid) (i j : Fin G.nx) (q : Fin G.nphi),
      ‖pixelCenter G.nx i j‖ ≤ 1 - 1 / G.deltaS ∧
      pixelBackprojFactor G i j q ≠ 1 ∧
      pixelBackprojFn G 1 (pixelCenter G.nx i j) ≠ Real.pi := by
  let G : SinogramGrid :=
    { nx := 4, nphi := 1, ns := 1
      nx_pos := by decide, nphi_pos := by decide, ns_pos := by decide
      ha := le_rfl, hab := Real.pi_pos, hb := le_rfl
      phi := fun _ ↦ 0
      phi_strictMono := fun a b hab ↦ by
        fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
      phi_mem := fun _ ↦ ⟨le_rfl, Real.pi_pos⟩ }
  let i : Fin 4 := 2
  let j : Fin 4 := 2
  let q : Fin 1 := 0
  have hδs : G.deltaS = 2 := by
    simp [G, LimitedAngleGrid.deltaS_def, gridStep_def]
  have hc0 : (pixelCenter 4 i j).ofLp 0 = 1 / 4 := by
    rw [pixelCenter_ofLp_zero, gridCenter_def, gridStep_def]; norm_num [i]
  have hc1 : (pixelCenter 4 i j).ofLp 1 = 1 / 4 := by
    rw [pixelCenter_ofLp_one, gridCenter_def, gridStep_def]; norm_num [j]
  have hnorm : ‖pixelCenter G.nx i j‖ ≤ 1 - 1 / G.deltaS := by
    change ‖pixelCenter 4 i j‖ ≤ 1 - 1 / G.deltaS
    rw [hδs, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      hc0, hc1]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hfac : pixelBackprojFactor G i j q = 7 / 8 := by
    rw [pixelBackprojFactor_def, hδs]
    have hs0 : G.detectorCenter 0 = 0 := by
      simp [G, LimitedAngleGrid.detectorCenter_def, gridCenter_def, gridStep_def]
    have hphi0 : G.phi q = 0 := rfl
    have hdir : ⟪pixelCenter 4 i j, radonDir (G.phi q)⟫_ℝ = 1 / 4 := by
      rw [hphi0, PiLp.inner_apply, Fin.sum_univ_two]
      simp [hc0, hc1]
    change (2 : ℝ) * (∑ p : Fin 1, pixelWeight 2
      (⟪pixelCenter 4 i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) = 7 / 8
    rw [Fin.sum_univ_one, hdir, hs0, sub_zero, pixelWeight_apply, abs_of_pos (by norm_num),
      max_eq_left (by norm_num)]
    norm_num
  have hint_c : pixelCenter G.nx i j ∈ interior (pixelSquare G.nx i j) := by
    change pixelCenter 4 i j ∈ interior (pixelSquare 4 i j)
    rw [interior_pixelSquare, Set.mem_ofPred_eq, hc0, hc1, gridCenter_def, gridStep_def]
    norm_num [i, j]
  refine ⟨G, i, j, q, hnorm, by rw [hfac]; norm_num, ?_⟩
  rw [pixelBackprojFn_apply, convBackprojFn_const_one_interior G _ i j hint_c]
  change (∑ q' : Fin 1, G.angleCellLength q' * pixelBackprojFactor G i j q') ≠ Real.pi
  rw [Fin.sum_univ_one]
  have hlen : G.angleCellLength q = Real.pi := by
    have hsum := G.sum_angleCellLength
    change (∑ q' : Fin 1, G.angleCellLength q') = Real.pi - 0 at hsum
    rw [Fin.sum_univ_one, sub_zero] at hsum; exact hsum
  change G.angleCellLength q * pixelBackprojFactor G i j q ≠ Real.pi
  rw [hlen, hfac]
  intro heq; linarith [Real.pi_pos]

/-- Section 4.2.2 ray-driven bound: $|F_q^{\mathrm{rd}}(ij) - 1| \le \sqrt{8} (\delta_s / \delta_x)$
whenever $\|x_{ij}\| \le 1 - \delta_x / \sqrt{2}$. -/
theorem abs_rayBackprojFactor_sub_one_le {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi)
    (hnorm : ‖pixelCenter G.nx i j‖ ≤ 1 - G.deltaX / Real.sqrt 2) :
    |rayBackprojFactor G i j q - 1| ≤ Real.sqrt 8 * (G.deltaS / G.deltaX) := by
  have habs : |⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ| ≤ 1 - G.deltaX / Real.sqrt 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_radonDir, mul_one]; exact hnorm)
  rcases sum_rayWeight_detectorCenter_mem_Icc G i j q habs with ⟨hlow, hhigh⟩
  have hmul1 := mul_le_mul_of_nonneg_left hlow G.deltaS_pos.le
  have hmul2 := mul_le_mul_of_nonneg_left hhigh G.deltaS_pos.le
  have hs_ne : G.deltaS ≠ 0 := G.deltaS_pos.ne'
  have hx_ne : G.deltaX ≠ 0 := G.deltaX_pos.ne'
  have hl : 1 - Real.sqrt 8 * (G.deltaS / G.deltaX) ≤ rayBackprojFactor G i j q := by
    rw [rayBackprojFactor_def]
    linarith [show G.deltaS * (1 / G.deltaS - Real.sqrt 8 / G.deltaX) =
      1 - Real.sqrt 8 * (G.deltaS / G.deltaX) by field_simp]
  have hr : rayBackprojFactor G i j q ≤ 1 + Real.sqrt 8 * (G.deltaS / G.deltaX) := by
    rw [rayBackprojFactor_def]
    linarith [show G.deltaS * (1 / G.deltaS + Real.sqrt 8 / G.deltaX) =
      1 + Real.sqrt 8 * (G.deltaS / G.deltaX) by field_simp]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Section 4.2.2 ray-driven constant-sinogram error bound on interior pixel points:
$|[\mathcal{R}_\delta^{\mathrm{rd}*} 1](x) - \pi| \le \pi \sqrt{8} (\delta_s / \delta_x)$ when
$\|x_{ij}\| \le 1 - \delta_x / \sqrt{2}$. -/
theorem abs_rayBackprojFn_const_one_sub_pi_le (G : SinogramGrid) (i j : Fin G.nx)
    (hnorm : ‖pixelCenter G.nx i j‖ ≤ 1 - G.deltaX / Real.sqrt 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (pixelSquare G.nx i j)) :
    |rayBackprojFn G 1 x - Real.pi| ≤ Real.pi * Real.sqrt 8 * (G.deltaS / G.deltaX) := by
  rw [rayBackprojFn_apply, convBackprojFn_const_one_interior G _ i j hx]
  have hpi : Real.pi = ∑ q : Fin G.nphi, G.angleCellLength q := by
    simpa [sub_zero] using G.sum_angleCellLength.symm
  have hdiff : (∑ q : Fin G.nphi, G.angleCellLength q *
      (G.deltaS * ∑ p : Fin G.ns,
        rayWeight G.deltaX (G.phi q)
          (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p))) - Real.pi =
      ∑ q : Fin G.nphi, G.angleCellLength q * (rayBackprojFactor G i j q - 1) := by
    have hsub_sum : (∑ q : Fin G.nphi, G.angleCellLength q * (rayBackprojFactor G i j q - 1)) =
        (∑ q : Fin G.nphi, G.angleCellLength q * rayBackprojFactor G i j q) -
          ∑ q : Fin G.nphi, G.angleCellLength q := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsub_sum, ← hpi]; rfl
  rw [hdiff]
  calc
    |∑ q : Fin G.nphi, G.angleCellLength q * (rayBackprojFactor G i j q - 1)|
      ≤ ∑ q : Fin G.nphi, |G.angleCellLength q * (rayBackprojFactor G i j q - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin G.nphi, G.angleCellLength q * |rayBackprojFactor G i j q - 1| :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [abs_mul, abs_of_pos (G.angleCellLength_pos q)]
    _ ≤ ∑ q : Fin G.nphi, G.angleCellLength q * (Real.sqrt 8 * (G.deltaS / G.deltaX)) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (abs_rayBackprojFactor_sub_one_le G i j q hnorm) (G.angleCellLength_pos q).le
    _ = Real.pi * Real.sqrt 8 * (G.deltaS / G.deltaX) := by
        rw [← Finset.sum_mul, ← hpi]; ring

end ConsistencyAndConstantSinogram

end Papers.arxiv_2503_03069
