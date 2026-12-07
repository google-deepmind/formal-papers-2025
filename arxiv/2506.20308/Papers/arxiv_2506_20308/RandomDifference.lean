module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Assumptions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Random Difference Expansions, Noise Witnesses, and Stein Identities (`arXiv:2506.20308v2`)

This module formalizes Sections 2.1 and 2.2 of `arXiv:2506.20308v2` under standard Lean axioms:
fourth-order Taylor remainder bounds for the random difference Laplacian approximation, both
Remark 1 noise witnesses (the standard `q`-dimensional Gaussian measure and the three-point
discrete independent-component distribution), chain-rule expansions of the shifted auxiliary
function `V(s, z)` for convection-diffusion operators, and Remark 3 first- and second-order Stein
identities for Gaussian-smoothed functions.

## Main declarations

- `Papers.arxiv_2506_20308.spatialLaplacian`, `dirDeriv`: Euclidean Laplacian `\Delta` and
  directional derivative `(u^\top \partial_z)`.
- `Papers.arxiv_2506_20308.taylor_four_pointwise`, `taylor_rdm_laplacian_bound`,
  `rdm_laplacian_error_bound`: fourth-order Taylor expansion and `O(h^2)` / `O(h)` random
  difference Laplacian bounds.
- `Papers.arxiv_2506_20308.isRdmNoise_stdGaussian`, `integrable_abs_rpow_stdGaussian`:
  standard Gaussian witness for `IsRdmNoise` and finite `m`-th coordinate moments (Remark 1).
- `Papers.arxiv_2506_20308.threePointMeasure`, `threePointNoise`, `isRdmNoise_threePoint`,
  `integrable_abs_rpow_threePoint`: three-point discrete witness for `IsRdmNoise` (Remark 1).
- `Papers.arxiv_2506_20308.shiftedAuxV`, `shiftedAuxV_eq_rdmShift`, `deriv_shiftedAuxV_zero`,
  `spatialLaplacian_shiftedAuxV_zero`: convection-diffusion shifted auxiliary function and its
  chain-rule identities at `(0, 0)`.
- `Papers.arxiv_2506_20308.gaussianSmoothed`, `stein_grad_gaussianSmoothed`,
  `stein_hessian_gaussianSmoothed`: Gaussian-smoothed function and Stein's gradient and Hessian
  identities (Remark 3).

## Source correspondence

- Section 2.1 (`sec_basic`), equations `(eq_taylor)`, `(eq_condi_xi)`, `(eq_rdo_expa)`, and
  Remark 1 (`manuscript_r1.tex:389-421`).
- Section 2.2 (`sec_condiff`), equations `(eq_defVsz)`, `(eq_expandV)`, `(eq1_expandV)`,
  `(eq2_expandV)`, `(eq_expandV2)`, `(eq_rdo)`, and Remark 3 `(eq_stein)`
  (`manuscript_r1.tex:423-475`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Interval NNReal ENNReal Matrix.Norms.Frobenius

/-! ### Section 2.1: Spatial Laplacian, Taylor Expansion, and Noise Witnesses -/

section BasicExpansion

/-- Spatial Laplacian `\Delta F(z) = \sum_{i=1}^q \partial_{z_i}^2 F(z)` on `ℝ^q`. -/
noncomputable def spatialLaplacian {q : ℕ} (F : EuclideanSpace ℝ (Fin q) → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ i : Fin q, spatialPartial i (spatialPartial i F) z

theorem spatialLaplacian_def {q : ℕ} (F : EuclideanSpace ℝ (Fin q) → ℝ) :
    spatialLaplacian F = fun z ↦ ∑ i : Fin q, spatialPartial i (spatialPartial i F) z := by rfl

@[simp, grind =]
theorem spatialLaplacian_apply {q : ℕ} (F : EuclideanSpace ℝ (Fin q) → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    spatialLaplacian F z = ∑ i : Fin q, spatialPartial i (spatialPartial i F) z := by rfl

/-- Directional derivative `(u^\top \partial_z) G(z) = \sum_i u_i \partial_{z_i} G(z)` from
Eq. (6). -/
noncomputable def dirDeriv {q : ℕ} (u : EuclideanSpace ℝ (Fin q))
    (G : EuclideanSpace ℝ (Fin q) → ℝ) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ i : Fin q, u i * spatialPartial i G z

theorem dirDeriv_def {q : ℕ} (u : EuclideanSpace ℝ (Fin q))
    (G : EuclideanSpace ℝ (Fin q) → ℝ) :
    dirDeriv u G = fun z ↦ ∑ i : Fin q, u i * spatialPartial i G z := by rfl

@[simp, grind =]
theorem dirDeriv_apply {q : ℕ} (u : EuclideanSpace ℝ (Fin q))
    (G : EuclideanSpace ℝ (Fin q) → ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    dirDeriv u G z = ∑ i : Fin q, u i * spatialPartial i G z := by rfl

private lemma fderiv_eq_sum_spatialPartial {q : ℕ} (G : EuclideanSpace ℝ (Fin q) → ℝ)
    (z u : EuclideanSpace ℝ (Fin q)) :
    fderiv ℝ G z u = dirDeriv u G z := by
  have hu : u = ∑ i : Fin q, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]; simp [map_smul, smul_eq_mul]

private lemma contDiff_spatialPartial {q n : ℕ} {G : EuclideanSpace ℝ (Fin q) → ℝ}
    (hG : ContDiff ℝ (n + 1 : ℕ) G) (i : Fin q) : ContDiff ℝ n (spatialPartial i G) := by
  rw [spatialPartial_def]
  exact (hG.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_dirDeriv_iterate {q : ℕ} (u : EuclideanSpace ℝ (Fin q)) :
    ∀ (k n : ℕ) {G : EuclideanSpace ℝ (Fin q) → ℝ}, ContDiff ℝ (n + k : ℕ) G →
      ContDiff ℝ n ((dirDeriv u)^[k] G)
  | 0, _, _, hG => by simpa using hG
  | k + 1, n, _, hG => by
    rw [Function.iterate_succ_apply']
    have ih := contDiff_dirDeriv_iterate u k (n + 1) (by convert hG using 2; omega)
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_spatialPartial ih i)

/-- One-dimensional iterated derivatives along the affine line `r ↦ z₀ + r • u` coincide with
iterated directional derivatives `(dirDeriv u)^[k]`. -/
theorem iteratedDeriv_line_slice {q : ℕ} (z₀ u : EuclideanSpace ℝ (Fin q)) :
    ∀ (k n : ℕ) {G : EuclideanSpace ℝ (Fin q) → ℝ}, ContDiff ℝ (n + k : ℕ) G →
      iteratedDeriv k (fun r : ℝ ↦ G (z₀ + r • u)) =
        fun r : ℝ ↦ (dirDeriv u)^[k] G (z₀ + r • u)
  | 0, _, _, _ => by ext r; simp
  | k + 1, n, _, hG => by
    ext r
    rw [iteratedDeriv_succ,
      iteratedDeriv_line_slice z₀ u k (n + 1) (by convert hG using 2; omega),
      Function.iterate_succ_apply']
    have hdiff := (contDiff_dirDeriv_iterate u k (n + 1)
      (by convert hG using 2; omega)).differentiable (by simp)
    have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + s • u) u r := by
      simpa using ((hasDerivAt_id r).smul_const u).const_add z₀
    have hc := (hdiff (z₀ + r • u)).hasFDerivAt.comp_hasDerivAt r hlin
    rw [fderiv_eq_sum_spatialPartial] at hc
    exact hc.deriv

private lemma spatialPartial_linear_sum {q : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin q) → ℝ) (hg : ∀ a ∈ s, Differentiable ℝ (g a))
    (i : Fin q) (z : EuclideanSpace ℝ (Fin q)) :
    spatialPartial i (fun y ↦ ∑ a ∈ s, c a * g a y) z =
      ∑ a ∈ s, c a * spatialPartial i (g a) z := by
  have hfd : HasFDerivAt (fun y ↦ ∑ a ∈ s, c a * g a y)
      (∑ a ∈ s, c a • fderiv ℝ (g a) z) z :=
    HasFDerivAt.fun_sum fun a ha ↦ (hg a ha z).hasFDerivAt.const_mul (c a)
  simp [spatialPartial_apply, hfd.fderiv]

/-- Second iterated directional derivative `(u^\top \partial_z)^2 F(z)` expanded in coordinates. -/
theorem dirDeriv_two {q : ℕ} {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 2 F)
    (u z : EuclideanSpace ℝ (Fin q)) :
    (dirDeriv u)^[2] F z =
      ∑ p : Fin q × Fin q, u p.1 * u p.2 * spatialPartial p.1 (spatialPartial p.2 F) z := by
  have hF1 : ∀ j, Differentiable ℝ (spatialPartial j F) := fun j ↦
    (contDiff_spatialPartial (n := 1) hF j).differentiable one_ne_zero
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, dirDeriv_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dirDeriv_def, spatialPartial_linear_sum Finset.univ u _ (fun j _ ↦ hF1 j), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Third iterated directional derivative `(u^\top \partial_z)^3 F(z)` expanded in coordinates. -/
theorem dirDeriv_three {q : ℕ} {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 3 F)
    (u z : EuclideanSpace ℝ (Fin q)) :
    (dirDeriv u)^[3] F z = ∑ p : Fin q × Fin q × Fin q, u p.1 * u p.2.1 * u p.2.2 *
      spatialPartial p.1 (spatialPartial p.2.1 (spatialPartial p.2.2 F)) z := by
  rw [Function.iterate_succ_apply' (dirDeriv u) 2 F,
    funext (dirDeriv_two (hF.of_le (by norm_num)) u), dirDeriv_apply, Fintype.sum_prod_type]
  have hdiff : ∀ p : Fin q × Fin q,
      Differentiable ℝ (spatialPartial p.1 (spatialPartial p.2 F)) := fun p ↦
    (contDiff_spatialPartial (n := 1)
      (contDiff_spatialPartial (n := 2) hF p.2) p.1).differentiable one_ne_zero
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_linear_sum Finset.univ _ _ (fun p _ ↦ hdiff p), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Fourth iterated directional derivative `(u^\top \partial_z)^4 F(z)` expanded in coordinates. -/
theorem dirDeriv_four {q : ℕ} {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 4 F)
    (u z : EuclideanSpace ℝ (Fin q)) :
    (dirDeriv u)^[4] F z = ∑ p : Fin q × Fin q × Fin q × Fin q,
      u p.1 * u p.2.1 * u p.2.2.1 * u p.2.2.2 *
        spatialPartial p.1 (spatialPartial p.2.1
          (spatialPartial p.2.2.1 (spatialPartial p.2.2.2 F))) z := by
  rw [Function.iterate_succ_apply' (dirDeriv u) 3 F,
    funext (dirDeriv_three (hF.of_le (by norm_num)) u), dirDeriv_apply, Fintype.sum_prod_type]
  have hdiff : ∀ p : Fin q × Fin q × Fin q,
      Differentiable ℝ (spatialPartial p.1 (spatialPartial p.2.1 (spatialPartial p.2.2 F))) :=
    fun p ↦ (contDiff_spatialPartial (n := 1) (contDiff_spatialPartial (n := 2)
      (contDiff_spatialPartial (n := 3) hF p.2.2) p.2.1) p.1).differentiable one_ne_zero
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_linear_sum Finset.univ _ _ (fun p _ ↦ hdiff p), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma fderiv_const_mul_uncond {q : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin q) → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    fderiv ℝ (fun y ↦ c * f y) z = c • fderiv ℝ f z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ f z
    · exact fderiv_const_mul hd c
    · have hd' : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) z := fun h ↦
        hd (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']

/-- Homogeneity of iterated directional derivatives under scalar multiplication of the direction. -/
theorem dirDeriv_smul {q : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin q)) :
    ∀ (k : ℕ) (G : EuclideanSpace ℝ (Fin q) → ℝ),
      (dirDeriv (a • u))^[k] G = fun z ↦ a ^ k * (dirDeriv u)^[k] G z
  | 0, _ => by ext z; simp
  | k + 1, G => by
    ext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dirDeriv_smul a u k G]
    have hc : ∀ i, spatialPartial i (fun y ↦ a ^ k * (dirDeriv u)^[k] G y) z =
        a ^ k * spatialPartial i ((dirDeriv u)^[k] G) z := fun i ↦ by
      simp [spatialPartial_apply, fderiv_const_mul_uncond]
    simp only [dirDeriv_apply, PiLp.smul_apply, smul_eq_mul, hc]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma taylor_unit_lagrange {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      g 1 - ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k g 0 / (Nat.factorial k : ℝ)) =
        iteratedDeriv (n + 1) g c / (Nat.factorial (n + 1) : ℝ) := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have huniq : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := huIcc ▸ uniqueDiffOn_Icc zero_lt_one
  obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) zero_ne_one
    (hg.contDiffOn (s := Set.uIcc 0 1))
  rw [Set.uIoo_of_lt zero_lt_one] at hc
  refine ⟨c, hc, ?_⟩
  rw [taylor_within_apply] at hrem
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (1 - (0 : ℝ)) ^ k) • iteratedDerivWithin k g (Set.uIcc 0 1) 0) =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k g 0 / (Nat.factorial k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        ((hg.of_le (by norm_cast; omega)).contDiffAt) (huIcc ▸ Set.left_mem_Icc.mpr zero_le_one)]
      simp [div_eq_inv_mul]
  rw [hsum] at hrem; simpa using hrem

/-- Pointwise fourth-order Taylor expansion at `0` along `√h u` (Eq. (6)). -/
theorem taylor_four_pointwise {q : ℕ} {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 4 F)
    {h : ℝ} (hh : 0 ≤ h) (u : EuclideanSpace ℝ (Fin q)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      F (Real.sqrt h • u) = F 0 + Real.sqrt h * dirDeriv u F 0 +
        (h / 2) * (dirDeriv u)^[2] F 0 + (h * Real.sqrt h / 6) * (dirDeriv u)^[3] F 0 +
        (h ^ 2 / 24) * (dirDeriv u)^[4] F ((c * Real.sqrt h) • u) := by
  let g : ℝ → ℝ := fun r ↦ F (0 + r • (Real.sqrt h • u))
  have hg : ContDiff ℝ 4 g :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨c, hc, hrem⟩ := taylor_unit_lagrange (n := 3) hg
  refine ⟨c, hc, ?_⟩
  have hit : ∀ k ≤ 4, iteratedDeriv k g =
      fun r ↦ (Real.sqrt h) ^ k * (dirDeriv u)^[k] F ((r * Real.sqrt h) • u) := fun k hk ↦ by
    ext r
    have hFk : ContDiff ℝ ((4 - k) + k : ℕ) F := by simpa [Nat.sub_add_cancel hk] using hF
    rw [congr_fun (iteratedDeriv_line_slice 0 (Real.sqrt h • u) k (4 - k) hFk) r,
      zero_add, smul_smul, dirDeriv_smul]
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
  have hpow3 : Real.sqrt h ^ 3 = h * Real.sqrt h := by rw [pow_succ, hsq]
  have hpow4 : Real.sqrt h ^ 4 = h ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hsq]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hrem
  rw [hit 0 (by omega), hit 1 (by omega), hit 2 (by omega), hit 3 (by omega),
    hit 4 (by omega)] at hrem
  have hg1 : g 1 = F (Real.sqrt h • u) := by simp [g]
  rw [hg1, hsq, hpow3, hpow4] at hrem
  simp only [pow_zero, pow_one, zero_mul, zero_smul, Function.iterate_zero_apply,
    Function.iterate_one, Nat.factorial] at hrem
  push_cast at hrem
  linarith

/-- Fourth-order Taylor RDM expansion bound (Eq. (6), Eq. (8)). -/
theorem taylor_rdm_laplacian_bound {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)} (hξ : IsRdmNoise P ξ)
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 4 F) {M : ℝ}
    (hM : ∀ (z : EuclideanSpace ℝ (Fin q)) (i j k l : Fin q),
      |spatialPartial i (spatialPartial j (spatialPartial k (spatialPartial l F))) z| ≤ M)
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun ω ↦ F (Real.sqrt h • ξ ω)) P ∧
      |(∫ ω, F (Real.sqrt h • ξ ω) ∂P) - F 0 - (h / 2) * spatialLaplacian F 0| ≤
        (h ^ 2 / 24) * M * ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
          ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ∂P := by
  have := hξ.isProb
  let Idx4 := Fin q × Fin q × Fin q × Fin q
  let P3 : Ω → ℝ := fun ω ↦ F 0 + Real.sqrt h * dirDeriv (ξ ω) F 0 +
    (h / 2) * (dirDeriv (ξ ω))^[2] F 0 + (h * Real.sqrt h / 6) * (dirDeriv (ξ ω))^[3] F 0
  let R4 : Ω → ℝ := fun ω ↦ F (Real.sqrt h • ξ ω) - P3 ω
  let B4 : Ω → ℝ := fun ω ↦ (h ^ 2 / 24) * M *
    ∑ p : Idx4, |ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2.1 * ξ ω p.2.2.2|
  have hR4_le : ∀ ω, |R4 ω| ≤ B4 ω := fun ω ↦ by
    obtain ⟨c, _, hc⟩ := taylor_four_pointwise hF hh.le (ξ ω)
    have hsub : R4 ω = (h ^ 2 / 24) * (dirDeriv (ξ ω))^[4] F ((c * Real.sqrt h) • ξ ω) := by
      dsimp only [R4, P3]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity), dirDeriv_four hF]
    have h4 : |∑ p : Idx4, ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2.1 * ξ ω p.2.2.2 *
        spatialPartial p.1 (spatialPartial p.2.1
          (spatialPartial p.2.2.1 (spatialPartial p.2.2.2 F))) ((c * Real.sqrt h) • ξ ω)| ≤
        M * ∑ p : Idx4, |ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2.1 * ξ ω p.2.2.2| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _ p.1 p.2.1 p.2.2.1 p.2.2.2) (abs_nonneg _)
    simpa [B4, mul_assoc] using mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ h ^ 2 / 24)
  have hint1 : Integrable (fun ω ↦ dirDeriv (ξ ω) F 0) P :=
    integrable_finsetSum _ fun i _ ↦ (hξ.integrable_coord i).mul_const _
  have hint2 : Integrable (fun ω ↦ (dirDeriv (ξ ω))^[2] F 0) P := by
    simp_rw [dirDeriv_two (hF.of_le (by norm_num))]
    exact integrable_finsetSum _ fun p _ ↦ (hξ.integrable_pair p.1 p.2).mul_const _
  have hint3 : Integrable (fun ω ↦ (dirDeriv (ξ ω))^[3] F 0) P := by
    simp_rw [dirDeriv_three (hF.of_le (by norm_num))]
    exact integrable_finsetSum _ fun p _ ↦ (hξ.integrable_triple p.1 p.2.1 p.2.2).mul_const _
  have hint01 : Integrable (fun ω ↦ F 0 + Real.sqrt h * dirDeriv (ξ ω) F 0) P :=
    (integrable_const (F 0)).add (hint1.const_mul _)
  have hint012 : Integrable (fun ω ↦ F 0 + Real.sqrt h * dirDeriv (ξ ω) F 0 +
      (h / 2) * (dirDeriv (ξ ω))^[2] F 0) P :=
    hint01.add (hint2.const_mul _)
  have hint_P3 : Integrable P3 P := hint012.add (hint3.const_mul _)
  have hint_B4 : Integrable B4 P :=
    (integrable_finsetSum _ fun p _ ↦ hξ.integrable_fourth p.1 p.2.1 p.2.2.1 p.2.2.2).const_mul _
  have hmeas_F : Measurable (fun ω ↦ F (Real.sqrt h • ξ ω)) :=
    hF.continuous.measurable.comp (hξ.measurable_ξ.const_smul (Real.sqrt h))
  have hint_R4 : Integrable R4 P :=
    hint_B4.mono' (hmeas_F.aestronglyMeasurable.sub hint_P3.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hR4_le ω))
  have hint_F : Integrable (fun ω ↦ F (Real.sqrt h • ξ ω)) P := by
    have hsum : (fun ω ↦ F (Real.sqrt h • ξ ω)) = P3 + R4 := by
      ext ω; simp [R4]
    rw [hsum]
    exact hint_P3.add hint_R4
  refine ⟨hint_F, ?_⟩
  have hi1 : ∫ ω, dirDeriv (ξ ω) F 0 ∂P = 0 := by
    simp_rw [dirDeriv_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hξ.integrable_coord i).mul_const _]
    simp [integral_mul_const, hξ.mean_zero]
  have hi2 : ∫ ω, (dirDeriv (ξ ω))^[2] F 0 ∂P = spatialLaplacian F 0 := by
    simp_rw [dirDeriv_two (hF.of_le (by norm_num)), spatialLaplacian_apply]
    rw [integral_finsetSum _ fun p _ ↦ (hξ.integrable_pair p.1 p.2).mul_const _,
      Fintype.sum_prod_type]
    simp [integral_mul_const, hξ.cov_kronecker]
  have hi3 : ∫ ω, (dirDeriv (ξ ω))^[3] F 0 ∂P = 0 := by
    simp_rw [dirDeriv_three (hF.of_le (by norm_num))]
    rw [integral_finsetSum _ fun p _ ↦ (hξ.integrable_triple p.1 p.2.1 p.2.2).mul_const _]
    simp [integral_mul_const, hξ.third_moment_zero]
  have hP3 : ∫ ω, P3 ω ∂P = F 0 + (h / 2) * spatialLaplacian F 0 := by
    have h01 : ∫ ω, F 0 + Real.sqrt h * dirDeriv (ξ ω) F 0 ∂P = F 0 := by
      rw [integral_add (integrable_const _) (hint1.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hi1, mul_zero, add_zero]
    have h012 : ∫ ω, (F 0 + Real.sqrt h * dirDeriv (ξ ω) F 0) +
        (h / 2) * (dirDeriv (ξ ω))^[2] F 0 ∂P = F 0 + (h / 2) * spatialLaplacian F 0 := by
      rw [integral_add hint01 (hint2.const_mul _), h01, integral_const_mul, hi2]
    change ∫ ω, (F 0 + Real.sqrt h * dirDeriv (ξ ω) F 0 +
      (h / 2) * (dirDeriv (ξ ω))^[2] F 0) + (h * Real.sqrt h / 6) * (dirDeriv (ξ ω))^[3] F 0 ∂P = _
    rw [integral_add hint012 (hint3.const_mul _), h012, integral_const_mul, hi3, mul_zero, add_zero]
  have hdiff : (∫ ω, F (Real.sqrt h • ξ ω) ∂P) - F 0 - (h / 2) * spatialLaplacian F 0 =
      ∫ ω, R4 ω ∂P := by
    have hsub : ∫ ω, R4 ω ∂P = (∫ ω, F (Real.sqrt h • ξ ω) ∂P) - ∫ ω, P3 ω ∂P :=
      integral_sub hint_F hint_P3
    rw [hsub, hP3]; ring
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_R4.norm hint_B4 fun ω ↦
    (Real.norm_eq_abs _).trans_le (hR4_le ω)).trans_eq ?_)
  dsimp only [B4]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
    hξ.integrable_fourth p.1 p.2.1 p.2.2.1 p.2.2.2]
  simp only [Idx4, Fintype.sum_prod_type]

/-- Divided-by-`h` `O(h)` form of Eq. (8). -/
theorem rdm_laplacian_error_bound {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)} (hξ : IsRdmNoise P ξ)
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 4 F) {M : ℝ}
    (hM : ∀ (z : EuclideanSpace ℝ (Fin q)) (i j k l : Fin q),
      |spatialPartial i (spatialPartial j (spatialPartial k (spatialPartial l F))) z| ≤ M)
    {h : ℝ} (hh : 0 < h) :
    |(1 / h) * (∫ ω, (F (Real.sqrt h • ξ ω) - F 0) ∂P) - (1 / 2) * spatialLaplacian F 0| ≤
      (h / 24) * M * ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
        ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ∂P := by
  have := hξ.isProb
  obtain ⟨hint_F, hbound⟩ := taylor_rdm_laplacian_bound hξ hF hM hh
  have hsub : ∫ ω, (F (Real.sqrt h • ξ ω) - F 0) ∂P =
      (∫ ω, F (Real.sqrt h • ξ ω) ∂P) - F 0 := by
    rw [integral_sub hint_F (integrable_const _), integral_const, probReal_univ, one_smul]
  have hrew : (1 / h) * (∫ ω, (F (Real.sqrt h • ξ ω) - F 0) ∂P) -
      (1 / 2) * spatialLaplacian F 0 =
      (1 / h) * ((∫ ω, F (Real.sqrt h • ξ ω) ∂P) - F 0 - (h / 2) * spatialLaplacian F 0) := by
    rw [hsub]; field_simp [hh.ne']
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hh)]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
    (by field_simp [hh.ne'])

private lemma isRdmNoise_pi_of_coord {α : Type*} [MeasurableSpace α] (q : ℕ)
    (ν : Measure α) [IsProbabilityMeasure ν] {val : α → ℝ} (hval : Measurable val)
    (hint : ∀ n : ℕ, Integrable (fun x : α ↦ val x ^ n) ν)
    (hint_abs : ∀ n : ℕ, Integrable (fun x : α ↦ |val x| ^ n) ν)
    (hm1 : ∫ x, val x ∂ν = 0) (hm2 : ∫ x, val x ^ 2 ∂ν = 1) (hm3 : ∫ x, val x ^ 3 ∂ν = 0) :
    IsRdmNoise (Measure.pi fun _ : Fin q ↦ ν) (fun ω ↦ WithLp.toLp 2 fun i ↦ val (ω i)) := by
  have hsingle : ∀ (g : Fin q → ℝ) (m : Fin q),
      (∏ r : Fin q, g r ^ (if r = m then 1 else 0)) = g m :=
    fun g m ↦ by simp [pow_ite]
  have hp2 : ∀ (y : Fin q → α) (i j : Fin q), val (y i) * val (y j) =
      ∏ r : Fin q, val (y r) ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0)) := by
    intro y i j; simp_rw [pow_add, Finset.prod_mul_distrib, hsingle]
  have hp3 : ∀ (y : Fin q → α) (i j k : Fin q), val (y i) * val (y j) * val (y k) =
      ∏ r : Fin q, val (y r) ^
        ((if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)) := by
    intro y i j k; simp_rw [pow_add, Finset.prod_mul_distrib, hsingle]
  have hp4 : ∀ (y : Fin q → α) (i j k l : Fin q),
      |val (y i) * val (y j) * val (y k) * val (y l)| = ∏ r : Fin q, |val (y r)| ^
        ((if r = i then 1 else 0) + (if r = j then 1 else 0) +
          (if r = k then 1 else 0) + (if r = l then 1 else 0)) := by
    intro y i j k l
    rw [abs_mul, abs_mul, abs_mul]
    simp_rw [pow_add, Finset.prod_mul_distrib, hsingle]
  refine ⟨inferInstance, (MeasurableEquiv.toLp 2 (Fin q → ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ hval.comp (measurable_pi_apply i)),
    fun i ↦ by simpa using integrable_comp_eval (μ := fun _ ↦ ν) (i := i) (by simpa using hint 1),
    fun i ↦ by simpa [integral_comp_eval (μ := fun _ ↦ ν) (i := i) hval.aestronglyMeasurable]
      using hm1,
    fun i j ↦ by
      change Integrable (fun ω : Fin q → α ↦ val (ω i) * val (ω j)) _
      simp_rw [hp2]
      exact Integrable.fintype_prod fun _ ↦ hint _,
    fun i j ↦ ?_,
    fun i j k ↦ by
      change Integrable (fun ω : Fin q → α ↦ val (ω i) * val (ω j) * val (ω k)) _
      simp_rw [hp3]
      exact Integrable.fintype_prod fun _ ↦ hint _,
    fun i j k ↦ ?_,
    fun i j k l ↦ by
      change Integrable (fun ω : Fin q → α ↦
        |val (ω i) * val (ω j) * val (ω k) * val (ω l)|) _
      simp_rw [hp4]
      exact Integrable.fintype_prod fun _ ↦ hint_abs _⟩
  · change (∫ ω : Fin q → α, val (ω i) * val (ω j) ∂_) = _
    simp_rw [hp2]
    rw [integral_fintype_prod_eq_prod (E := fun _ ↦ α)
      (fun r x ↦ val x ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0)))]
    by_cases hij : i = j
    · subst hij
      exact (Finset.prod_eq_single i (fun r _ hri ↦ by simp [hri, probReal_univ])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simpa using hm2)
    · rw [ite_eq_right hij]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij] using hm1)
  · change (∫ ω : Fin q → α, val (ω i) * val (ω j) * val (ω k) ∂_) = _
    simp_rw [hp3]
    rw [integral_fintype_prod_eq_prod (E := fun _ ↦ α) (fun r x ↦
      val x ^ ((if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)))]
    by_cases hij : i = j
    · subst hij; by_cases hik : i = k
      · subst hik; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hm3)
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simpa [Ne.symm hik] using hm1)
    · by_cases hik : i = k
      · subst hik; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [Ne.symm hij] using hm1)
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij, hik] using hm1)

private lemma integrable_abs_rpow_gaussianReal {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal 0 1) := by
  have hm' : (ENNReal.ofReal m).toReal = m := ENNReal.toReal_ofReal hm
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal m)
    ENNReal.ofReal_ne_top).integrable_norm_rpow'
  simpa [Real.norm_eq_abs, hm'] using h

/-- Standard `q`-dimensional Gaussian measure `stdGaussian (EuclideanSpace ℝ (Fin q))` with
identity random vector satisfies `IsRdmNoise` (Remark 1, item 1). -/
theorem isRdmNoise_stdGaussian (q : ℕ) :
    IsRdmNoise (stdGaussian (EuclideanSpace ℝ (Fin q))) id := by
  have hint_abs : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) (gaussianReal 0 1) := fun n ↦ by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal (Nat.cast_nonneg n)
  have hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := fun n ↦
    (hint_abs n).mono' (continuous_pow n).measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  have hm2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hm3 : ∫ x, x ^ 3 ∂gaussianReal 0 1 = 0 := by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hsymm : ∫ x, x ^ 3 ∂gaussianReal 0 1 = -(∫ x, x ^ 3 ∂gaussianReal 0 1) := by
      conv_lhs => rw [← hneg]
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp_rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) from fun x ↦ by ring, integral_neg]
    linarith
  have hpi := isRdmNoise_pi_of_coord q (gaussianReal 0 1) measurable_id hint hint_abs
    integral_id_gaussianReal hm2 hm3
  rw [← map_pi_eq_stdGaussian (ι := Fin q)]
  have htoLp : Measurable (@WithLp.toLp 2 (Fin q → ℝ)) := by fun_prop
  exact ⟨inferInstance, measurable_id,
    fun i ↦ (integrable_map_measure (by fun_prop) htoLp.aemeasurable).mpr (hpi.integrable_coord i),
    fun i ↦ (integral_map htoLp.aemeasurable (by fun_prop)).trans (hpi.mean_zero i),
    fun i j ↦ (integrable_map_measure (by fun_prop) htoLp.aemeasurable).mpr
      (hpi.integrable_pair i j),
    fun i j ↦ (integral_map htoLp.aemeasurable (by fun_prop)).trans (hpi.cov_kronecker i j),
    fun i j k ↦ (integrable_map_measure (by fun_prop) htoLp.aemeasurable).mpr
      (hpi.integrable_triple i j k),
    fun i j k ↦ (integral_map htoLp.aemeasurable (by fun_prop)).trans
      (hpi.third_moment_zero i j k),
    fun i j k l ↦ (integrable_map_measure (by fun_prop) htoLp.aemeasurable).mpr
      (hpi.integrable_fourth i j k l)⟩

/-- Standard `q`-dimensional Gaussian vector has finite `m`-th absolute coordinate moments for
every `m ≥ 0` (Remark 1, item 1). -/
theorem integrable_abs_rpow_stdGaussian (q : ℕ) {m : ℝ} (hm : 0 ≤ m) (i : Fin q) :
    Integrable (fun z : EuclideanSpace ℝ (Fin q) ↦ |z i| ^ m)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) := by
  rw [← map_pi_eq_stdGaussian (ι := Fin q)]
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin q) ↦ |z i| ^ m)
      ((Measure.pi fun _ : Fin q ↦ gaussianReal 0 1).map (WithLp.toLp 2)) :=
    ((continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).rpow_const
      fun _ ↦ Or.inr hm).aestronglyMeasurable
  rw [integrable_map_measure hmeas (Measurable.aemeasurable (by fun_prop))]
  exact integrable_comp_eval (μ := fun _ : Fin q ↦ gaussianReal 0 1) (i := i)
    (integrable_abs_rpow_gaussianReal hm)

/-- Single-coordinate value map `{c, -c, 0}` on `Fin 3` for the Remark 1 discrete noise. -/
def threePointVal (c : ℝ) : Fin 3 → ℝ
  | 0 => c
  | 1 => -c
  | 2 => 0

/-- Single-coordinate measure on `Fin 3` with weights `1/(2 c^2)`, `1/(2 c^2)`, `1 - 1/c^2`. -/
noncomputable def threePointCoordMeasure (c : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (1 / (2 * c ^ 2)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (2 * c ^ 2)) • Measure.dirac 1 +
    ENNReal.ofReal (1 - 1 / c ^ 2) • Measure.dirac 2

theorem threePointCoordMeasure_def (c : ℝ) :
    threePointCoordMeasure c =
      ENNReal.ofReal (1 / (2 * c ^ 2)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / (2 * c ^ 2)) • Measure.dirac 1 +
        ENNReal.ofReal (1 - 1 / c ^ 2) • Measure.dirac 2 := by rfl

/-- Product probability measure on `Fin q → Fin 3` for the Remark 1 three-point RDM noise. -/
noncomputable def threePointMeasure (q : ℕ) (c : ℝ) : Measure (Fin q → Fin 3) :=
  Measure.pi fun _ : Fin q ↦ threePointCoordMeasure c

theorem threePointMeasure_def (q : ℕ) (c : ℝ) :
    threePointMeasure q c = Measure.pi fun _ : Fin q ↦ threePointCoordMeasure c := by rfl

/-- Three-point discrete RDM random vector taking values in `{c, -c, 0}^q` (Remark 1). -/
noncomputable def threePointNoise {q : ℕ} (c : ℝ) (ω : Fin q → Fin 3) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i ↦ threePointVal c (ω i)

theorem threePointNoise_def {q : ℕ} (c : ℝ) :
    threePointNoise (q := q) c = fun ω ↦ WithLp.toLp 2 fun i ↦ threePointVal c (ω i) := by rfl

@[simp, grind =]
theorem threePointNoise_apply {q : ℕ} (c : ℝ) (ω : Fin q → Fin 3) (i : Fin q) :
    threePointNoise c ω i = threePointVal c (ω i) := by rfl

private lemma isProbabilityMeasure_threePointCoord {c : ℝ} (hc : 1 ≤ c) :
    IsProbabilityMeasure (threePointCoordMeasure c) where
  measure_univ := by
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    have h1 : 0 ≤ 1 / (2 * c ^ 2) := by positivity
    have h2 : 0 ≤ 1 - 1 / c ^ 2 := sub_nonneg.mpr (div_le_one_of_le₀ hc2 (by positivity))
    simp only [threePointCoordMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_add (add_nonneg h1 h1) h2,
      show 1 / (2 * c ^ 2) + 1 / (2 * c ^ 2) + (1 - 1 / c ^ 2) = 1 by
        have : c ≠ 0 := by linarith
        field_simp; ring, ENNReal.ofReal_one]

private lemma isFiniteMeasure_ofReal_smul_dirac (r : ℝ) (k : Fin 3) :
    IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac k) :=
  ⟨by simp [smul_apply, ENNReal.ofReal_lt_top]⟩

private lemma integral_threePointCoord {c : ℝ} (hc : 1 ≤ c) (g : Fin 3 → ℝ) :
    ∫ k, g k ∂(threePointCoordMeasure c) =
      (1 / (2 * c ^ 2)) * g 0 + (1 / (2 * c ^ 2)) * g 1 + (1 - 1 / c ^ 2) * g 2 := by
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have := isFiniteMeasure_ofReal_smul_dirac (1 / (2 * c ^ 2)) 0
  have := isFiniteMeasure_ofReal_smul_dirac (1 / (2 * c ^ 2)) 1
  have := isFiniteMeasure_ofReal_smul_dirac (1 - 1 / c ^ 2) 2
  have : IsFiniteMeasure (ENNReal.ofReal (1 / (2 * c ^ 2)) • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal (1 / (2 * c ^ 2)) • Measure.dirac 1) := inferInstance
  rw [threePointCoordMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_one_of_le₀ hc2 (by positivity)))]

/-- Three-point discrete independent-component noise with `1 ≤ c` satisfies `IsRdmNoise`
(Remark 1, item 2). -/
theorem isRdmNoise_threePoint (q : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    IsRdmNoise (threePointMeasure q c) (threePointNoise c) := by
  have := isProbabilityMeasure_threePointCoord hc
  have hc_ne : c ≠ 0 := by linarith
  refine isRdmNoise_pi_of_coord q (threePointCoordMeasure c) (measurable_of_finite _)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) ?_ ?_ ?_
  · rw [integral_threePointCoord hc]; simp [threePointVal]
  · rw [integral_threePointCoord hc]; simp [threePointVal]; field_simp [hc_ne]; ring
  · rw [integral_threePointCoord hc]; simp [threePointVal]; ring

/-- Three-point discrete RDM noise has finite `m`-th absolute coordinate moments for every
exponent `m ∈ ℝ`. -/
theorem integrable_abs_rpow_threePoint (q : ℕ) {c : ℝ} (hc : 1 ≤ c) (m : ℝ) (i : Fin q) :
    Integrable (fun ω ↦ |threePointNoise c ω i| ^ m) (threePointMeasure q c) := by
  have := isProbabilityMeasure_threePointCoord hc
  have : IsProbabilityMeasure (threePointMeasure q c) := by rw [threePointMeasure]; infer_instance
  exact Integrable.of_finite

end BasicExpansion

/-! ### Section 2.2: Convection-Diffusion Chain-Rule Expansions and Stein's Identities -/

section ConvectionDiffusion

/-- Shifted auxiliary function `V(s, z) = v(t + s, x + s • μ₀ + σ₀ z)` from Eq. (10). -/
noncomputable def shiftedAuxV {d q : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  v (t + s) (x + s • μ₀ + σ₀.toEuclideanLin z)

theorem shiftedAuxV_def {d q : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    shiftedAuxV v t x μ₀ σ₀ = fun s z ↦ v (t + s) (x + s • μ₀ + σ₀.toEuclideanLin z) := by rfl

@[simp, grind =]
theorem shiftedAuxV_apply {d q : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    shiftedAuxV v t x μ₀ σ₀ s z = v (t + s) (x + s • μ₀ + σ₀.toEuclideanLin z) := by rfl

/-- Evaluation of `shiftedAuxV` at `(h, √h z)` with pilot coefficients recovers the shifted PDE
argument in Eq. (15) (Eq. (10)). -/
theorem shiftedAuxV_eq_rdmShift {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    shiftedAuxV v t x (μ t x (vHat t x)) (σ t x (vHat t x)) h (Real.sqrt h • z) =
      v (t + h) (x + rdmShift μ σ vHat h t x z) := by
  simp [shiftedAuxV_apply, rdmShift_apply, add_assoc]

/-- First-order chain-rule identity `\partial_s V(0, 0) = (\partial_t + μ₀^\top \partial_x) v(t, x)`
(Eq. (12)). -/
theorem deriv_shiftedAuxV_zero {d q : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, x))
    (μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    deriv (fun s ↦ shiftedAuxV v t x μ₀ σ₀ s 0) 0 =
      partialT v t x + inner ℝ μ₀ (gradX v t x) := by
  let L := fderiv ℝ (Function.uncurry v) (t, x)
  have hγ1 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hγ2 : HasDerivAt (fun s : ℝ ↦ x + s • μ₀) μ₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const μ₀).const_add x
  have hγ : HasDerivAt (fun s : ℝ ↦ (t + s, x + s • μ₀)) (1, μ₀) 0 := hγ1.prodMk hγ2
  have hv0 : DifferentiableAt ℝ (Function.uncurry v) (t + 0, x + (0 : ℝ) • μ₀) := by simpa using hv
  have hcomp : HasDerivAt (fun s ↦ shiftedAuxV v t x μ₀ σ₀ s 0) (L (1, μ₀)) 0 := by
    have hc := hv0.hasFDerivAt.comp_hasDerivAt 0 hγ
    have heq : (Function.uncurry v ∘ fun s : ℝ ↦ (t + s, x + s • μ₀)) =
        fun s ↦ shiftedAuxV v t x μ₀ σ₀ s 0 := by ext s; simp [shiftedAuxV_apply]
    have hpt : fderiv ℝ (Function.uncurry v) (t + 0, x + (0 : ℝ) • μ₀) = L := by congr 2 <;> simp
    rwa [heq, hpt] at hc
  have hγT : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hT : partialT v t x = L (1, 0) := by
    have hc := (hv.hasFDerivAt.comp_hasDerivAt t hγT).deriv
    rw [partialT_apply]; dsimp only [L]; exact hc
  have hX : inner ℝ μ₀ (gradX v t x) = L (0, μ₀) := by
    rw [← fderiv_spatial_eq_inner_gradX]
    have hvt : v t = (Function.uncurry v) ∘ (fun y ↦ (t, y)) := rfl
    rw [hvt, (hv.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv]
    rfl
  rw [hcomp.deriv, hT, hX, ← L.map_add]; congr 1; ext <;> simp

/-- Second-order chain-rule identity `\Delta_z V(0, 0) = \mathrm{Tr}(σ₀ σ₀^\top \partial_{xx} v)`
(Eq. (13)). -/
theorem spatialLaplacian_shiftedAuxV_zero {d q : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} (hv : ContDiff ℝ 2 (v t)) (x μ₀ : EuclideanSpace ℝ (Fin d))
    (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    spatialLaplacian (shiftedAuxV v t x μ₀ σ₀ 0) 0 =
      Matrix.trace (σ₀ * σ₀.transpose * hessianX v t x) := by
  let L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    σ₀.toEuclideanLin.toContinuousLinearMap
  have hw_diff : Differentiable ℝ (v t) := (hv.of_le (by norm_num)).differentiable one_ne_zero
  have hw1_diff : ∀ j : Fin d, Differentiable ℝ (spatialPartial j (v t)) := fun j ↦
    (contDiff_spatialPartial (n := 1) hv j).differentiable one_ne_zero
  have hfirst : ∀ (k : Fin q) (z : EuclideanSpace ℝ (Fin q)),
      spatialPartial k (shiftedAuxV v t x μ₀ σ₀ 0) z =
        ∑ j : Fin d, σ₀ j k * spatialPartial j (v t) (x + L z) := fun k z ↦ by
    have hsub : shiftedAuxV v t x μ₀ σ₀ 0 = (v t) ∘ fun y ↦ x + L y := by
      ext y; simp [shiftedAuxV_apply, L]
    rw [spatialPartial_apply, hsub,
      ((hw_diff (x + L z)).hasFDerivAt.comp z (L.hasFDerivAt.const_add x)).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_eq_sum_spatialPartial, dirDeriv_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [L, toEuclideanLin_coord]
  have hsecond : ∀ k : Fin q,
      spatialPartial k (spatialPartial k (shiftedAuxV v t x μ₀ σ₀ 0)) 0 =
        ∑ i : Fin d, ∑ j : Fin d, σ₀ i k * σ₀ j k * hessianX v t x i j := fun k ↦ by
    have hfirst_fun : spatialPartial k (shiftedAuxV v t x μ₀ σ₀ 0) =
        fun y ↦ ∑ j : Fin d, σ₀ j k * (spatialPartial j (v t) ∘ fun z ↦ x + L z) y := by
      ext y; exact hfirst k y
    have hlin := spatialPartial_linear_sum Finset.univ (fun j ↦ σ₀ j k)
      (fun j ↦ spatialPartial j (v t) ∘ fun z ↦ x + L z)
      (fun j _ ↦ (hw1_diff j).comp ((differentiable_const x).add L.differentiable)) k 0
    have hinner : ∀ j : Fin d,
        spatialPartial k (spatialPartial j (v t) ∘ fun z ↦ x + L z) 0 =
          ∑ i : Fin d, σ₀ i k * hessianX v t x i j := fun j ↦ by
      have h0 : x + L 0 = x := by simp
      have hc := (h0 ▸ (hw1_diff j x).hasFDerivAt).comp 0 (L.hasFDerivAt.const_add x)
      rw [spatialPartial_apply, hc.fderiv, ContinuousLinearMap.comp_apply,
        fderiv_eq_sum_spatialPartial, dirDeriv_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [L, toEuclideanLin_coord, hessianX_apply]
    rw [hfirst_fun, hlin]
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [spatialLaplacian_apply]; simp_rw [hsecond]
  have hswap : ∀ k : Fin q,
      (∑ i : Fin d, ∑ j : Fin d, σ₀ i k * σ₀ j k * hessianX v t x i j) =
        ∑ i : Fin d, ∑ j : Fin d, σ₀ j k * σ₀ i k * hessianX v t x j i :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma norm_coord_le_norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |u i| ≤ ‖u‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg u)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)

private lemma stein_ibp_stdGaussian {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (i : Fin d)
    (h_g : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (h_dg : Integrable (spatialPartial i g) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (h_zg : Integrable (fun z ↦ z i * g z) (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z, spatialPartial i g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z, z i * g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases d with _ | n
  · exact i.elim0
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have he_add : ∀ (s : ℝ) (y : Fin n → ℝ),
      e.symm (s, y) = e.symm (0, y) + s • EuclideanSpace.single i 1 := fun s y ↦ by
    ext k
    simp only [e, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove k <;> simp
  have he_self : ∀ (s : ℝ) (y : Fin n → ℝ), (e.symm (s, y)) i = s := fun s y ↦ by
    simp [e]
  have mp : MeasurePreserving e.symm
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← map_pi_eq_stdGaussian (ι := Fin (n + 1))]
    exact (MeasurePreserving.mk (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurable rfl).comp
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i).symm)
  have emb := e.symm.measurableEmbedding
  have hp_g := (mp.integrable_comp_emb emb).mpr h_g
  have hp_dg := (mp.integrable_comp_emb emb).mpr h_dg
  have hp_zg := (mp.integrable_comp_emb emb).mpr h_zg
  rw [← mp.integral_comp emb, ← mp.integral_comp emb]
  change (∫ p, (spatialPartial i g ∘ e.symm) p ∂_) =
    ∫ p, ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i * g z) ∘ e.symm) p ∂_
  rw [integral_prod_symm _ hp_dg, integral_prod_symm _ hp_zg]
  refine integral_congr_ae ?_
  filter_upwards [hp_g.swap.prod_right_ae, hp_dg.swap.prod_right_ae, hp_zg.swap.prod_right_ae]
    with y hy_g hy_dg hy_zg
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  let u := gaussianPDFReal 0 1
  let u' := fun s : ℝ ↦ -s * gaussianPDFReal 0 1 s
  let φ := fun s : ℝ ↦ g (e.symm (s, y))
  let φ' := fun s : ℝ ↦ spatialPartial i g (e.symm (s, y))
  have to_vol : ∀ {w : ℝ → ℝ}, Integrable w (gaussianReal 0 1) → Integrable (u * w) volume := by
    intro w hw
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hw
    simpa [Pi.mul_def, u, gaussianPDF_def,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), mul_comm] using hw
  have hu : ∀ s ∈ tsupport φ, HasDerivAt u (u' s) s := fun s _ ↦ by
    have hu_eq : u = fun r : ℝ ↦ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
        Real.exp (-(r - 0) ^ 2 / (2 * (1 : ℝ≥0))) := funext (gaussianPDFReal.eq_1 0 1)
    rw [hu_eq]
    have hq : HasDerivAt (fun r : ℝ ↦ -(r - 0) ^ 2 / (2 * (1 : ℝ≥0))) (-s) s := by
      have h1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
      have hfn : (fun r : ℝ ↦ -(r - 0) ^ 2 / (2 * (1 : ℝ≥0))) = fun r : ℝ ↦ -r ^ 2 / 2 := by
        ext r; simp [h1]
      rw [hfn]
      convert (((hasDerivAt_id' s).pow 2).neg).div_const (2 : ℝ) using 1
      ring
    convert (hq.exp.const_mul (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹) using 1
    simp [u', gaussianPDFReal.eq_1]; ring
  have hφ : ∀ s ∈ tsupport u, HasDerivAt φ (φ' s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ e.symm (0, y) +
        r • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) s := by
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (e.symm (0, y))
    have hc := (hg (e.symm (s, y))).hasFDerivAt.comp_hasDerivAt s
      (by simpa [← he_add] using hlin)
    simpa [φ, φ', Function.comp_def, spatialPartial_apply] using hc
  have hu'φ : Integrable (u' * φ) volume := by
    have hz := (to_vol hy_zg).neg
    convert hz using 1; ext s
    simp [Pi.mul_def, Function.comp_def, he_self, u', u, φ]; ring
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hu hφ
    (to_vol hy_dg) hu'φ (to_vol hy_g)
  simp only [Function.comp_apply, he_self]
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  change ∫ s, u s * φ' s = ∫ s, u s * (s * φ s)
  rw [hibp, ← integral_neg]; congr 1; ext s; simp [u', u, φ]; ring

/-- Gaussian-smoothed function `v_θ(x) = 𝔼_{ξ ∼ N(0, I_d)}[ψ(x + √h ξ)]` from Remark 3
(Eq. (16)). -/
noncomputable def gaussianSmoothed {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ψ (x + Real.sqrt h • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem gaussianSmoothed_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    gaussianSmoothed ψ h =
      fun x ↦ ∫ z, ψ (x + Real.sqrt h • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

@[simp, grind =]
theorem gaussianSmoothed_apply {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothed ψ h x =
      ∫ z, ψ (x + Real.sqrt h • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

private lemma spatialPartial_gaussianSmoothed_eq {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) {B₀ B₁ : ℝ}
    (hB₀ : ∀ y, |g y| ≤ B₀) (hB₁ : ∀ y i, |spatialPartial i g y| ≤ B₁)
    (h : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial i (gaussianSmoothed g h) x =
      ∫ z, spatialPartial i g (x + Real.sqrt h • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let F' (y z : EuclideanSpace ℝ (Fin d)) := fderiv ℝ g (y + Real.sqrt h • z)
  let C : ℝ := (d : ℝ) * max (0 : ℝ) B₁
  have hbound : ∀ z y, ‖F' y z‖ ≤ C := fun z y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [Real.norm_eq_abs, fderiv_eq_sum_spatialPartial, dirDeriv_apply]
    calc |∑ k : Fin d, u k * spatialPartial k g (y + Real.sqrt h • z)|
        ≤ ∑ k : Fin d, |u k| * |spatialPartial k g (y + Real.sqrt h • z)| :=
          (Finset.abs_sum_le_sum_abs (fun k ↦ u k * spatialPartial k g (y + Real.sqrt h • z))
            Finset.univ).trans_eq (by simp [abs_mul])
      _ ≤ ∑ _k : Fin d, ‖u‖ * max (0 : ℝ) B₁ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul (norm_coord_le_norm u k) ((hB₁ _ k).trans (le_max_right 0 B₁))
            (abs_nonneg _) (norm_nonneg u)
      _ = C * ‖u‖ := by simp [C, Finset.sum_const]; ring
  have hF_int : Integrable (fun z ↦ g (x + Real.sqrt h • z)) γ :=
    (integrable_const B₀).mono' (hg.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hB₀ _))
  have hF'_meas : AEStronglyMeasurable (F' x) γ :=
    ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).aestronglyMeasurable
  have hF'_int : Integrable (F' x) γ :=
    (integrable_const C).mono' hF'_meas (ae_of_all _ fun z ↦ hbound z x)
  have hfd : HasFDerivAt (gaussianSmoothed g h) (∫ z, F' x z ∂γ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun _ ↦
        (hg.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable)
      hF_int hF'_meas (ae_of_all _ fun z y _ ↦ hbound z y) (integrable_const C)
      (ae_of_all _ fun z y _ ↦ (hg.differentiable one_ne_zero _).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (Real.sqrt h • z)))
  rw [spatialPartial_apply, hfd.fderiv]
  let eval_i : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  simpa [eval_i, F', spatialPartial_apply] using (eval_i.integral_comp_comm hF'_int).symm

/-- First-order Stein identity Eq. (16) for Gaussian-smoothed functions (Remark 3):
`\partial_{x_i} v_θ(x) = 𝔼[(ξ_i / √h) ψ(x + √h ξ)]`. -/
theorem stein_grad_gaussianSmoothed {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {B₀ B₁ : ℝ}
    (hB₀ : ∀ y, |ψ y| ≤ B₀) (hB₁ : ∀ y i, |spatialPartial i ψ y| ≤ B₁)
    {h : ℝ} (hh : 0 < h) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial i (gaussianSmoothed ψ h) x =
      ∫ z, (z i / Real.sqrt h) * ψ (x + Real.sqrt h • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ψ (x + Real.sqrt h • z)
  have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hg_part : ∀ z, spatialPartial i g z =
      Real.sqrt h * spatialPartial i ψ (x + Real.sqrt h • z) := fun z ↦ by
    have haff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ x + Real.sqrt h • w)
        (Real.sqrt h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
      ((hasFDerivAt_id z).const_smul (Real.sqrt h)).const_add x
    have hc : HasFDerivAt g
        ((fderiv ℝ ψ (x + Real.sqrt h • z)).comp
          (Real.sqrt h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) z :=
      (hψ.differentiable one_ne_zero (x + Real.sqrt h • z)).hasFDerivAt.comp z haff
    rw [spatialPartial_apply, hc.fderiv]
    simp [spatialPartial_apply]
  have hibp := stein_ibp_stdGaussian (g := g)
    ((hψ.differentiable one_ne_zero).comp (by fun_prop)) i
    ((integrable_const B₀).mono' (hψ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hB₀ _)))
    ((integrable_const (Real.sqrt h * B₁)).mono'
      (by simp_rw [funext hg_part]; exact (continuous_const.mul
        ((contDiff_spatialPartial (n := 0) hψ i).continuous.comp
          (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, hg_part z, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hh)]
        exact mul_le_mul_of_nonneg_left (hB₁ _ i) (Real.sqrt_nonneg h)))
    (((integrable_abs_rpow_stdGaussian d zero_le_one i).const_mul B₀).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (hψ.continuous.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, Real.rpow_one, g]
        exact (mul_le_mul_of_nonneg_left (hB₀ _) (abs_nonneg _)).trans_eq (mul_comm _ _)))
  rw [spatialPartial_gaussianSmoothed_eq hψ hB₀ hB₁ h i x]
  have hl : ∫ z, spatialPartial i ψ (x + Real.sqrt h • z) ∂γ =
      (1 / Real.sqrt h) * ∫ z, spatialPartial i g z ∂γ := by
    rw [← integral_const_mul]; congr 1; ext z; rw [hg_part z]; field_simp [hsh]
  rw [hl, hibp, ← integral_const_mul]; congr 1; ext z; dsimp only [g]; field_simp [hsh]

/-- Second-order Stein identity Eq. (16) for Gaussian-smoothed functions (Remark 3):
`\partial_{x_i} \partial_{x_j} v_θ(x) = 𝔼[((ξ_i ξ_j - δ_{ij}) / h) ψ(x + √h ξ)]`. -/
theorem stein_hessian_gaussianSmoothed {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {B₀ B₁ B₂ : ℝ}
    (hB₀ : ∀ y, |ψ y| ≤ B₀) (hB₁ : ∀ y i, |spatialPartial i ψ y| ≤ B₁)
    (hB₂ : ∀ y i j, |spatialPartial i (spatialPartial j ψ) y| ≤ B₂)
    {h : ℝ} (hh : 0 < h) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial i (spatialPartial j (gaussianSmoothed ψ h)) x =
      ∫ z, ((z i * z j - if i = j then 1 else 0) / h) * ψ (x + Real.sqrt h • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let proj_j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have h1_eq : spatialPartial j (gaussianSmoothed ψ h) = gaussianSmoothed (spatialPartial j ψ) h :=
    funext fun y ↦ spatialPartial_gaussianSmoothed_eq (hψ.of_le (by norm_num)) hB₀ hB₁ h j y
  rw [h1_eq, stein_grad_gaussianSmoothed (contDiff_spatialPartial (n := 1) hψ j)
    (fun y ↦ hB₁ y j) (fun y k ↦ hB₂ y k j) hh i x]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (z i / h) * ψ (x + Real.sqrt h • z)
  have hψ_diff : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hg_part : ∀ z, spatialPartial j g z =
      ((if i = j then (1 : ℝ) else 0) / h) * ψ (x + Real.sqrt h • z) +
        (z i / Real.sqrt h) * spatialPartial j ψ (x + Real.sqrt h • z) := fun z ↦ by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w i / h) ((1 / h) • proj_i) z := by
      simpa [proj_i, div_eq_inv_mul, one_div] using proj_i.hasFDerivAt.const_mul h⁻¹
    have haff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ x + Real.sqrt h • w)
        (Real.sqrt h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
      ((hasFDerivAt_id z).const_smul (Real.sqrt h)).const_add x
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ψ (x + Real.sqrt h • w))
        ((fderiv ℝ ψ (x + Real.sqrt h • z)).comp
          (Real.sqrt h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) z :=
      (hψ_diff (x + Real.sqrt h • z)).hasFDerivAt.comp z haff
    have hmul : HasFDerivAt g
        ((fun w ↦ w i / h) z • ((fderiv ℝ ψ (x + Real.sqrt h • z)).comp
            (Real.sqrt h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) +
          ψ (x + Real.sqrt h • z) • ((1 / h) • proj_i)) z :=
      h1.fun_mul h2
    rw [spatialPartial_apply, hmul.fderiv]
    simp only [proj_i, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, EuclideanSpace.coe_proj, smul_eq_mul,
      ← spatialPartial_apply]
    have hdiv : z i / h * (Real.sqrt h * spatialPartial j ψ (x + Real.sqrt h • z)) =
        (z i / Real.sqrt h) * spatialPartial j ψ (x + Real.sqrt h • z) := by
      calc z i / h * (Real.sqrt h * spatialPartial j ψ (x + Real.sqrt h • z))
          = (z i * Real.sqrt h) / (Real.sqrt h * Real.sqrt h) *
              spatialPartial j ψ (x + Real.sqrt h • z) := by rw [hsq]; ring
        _ = (z i / Real.sqrt h) * spatialPartial j ψ (x + Real.sqrt h • z) := by
            rw [mul_div_mul_right _ _ hsh]
    rw [hdiv]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hint_g : Integrable g γ :=
    ((integrable_abs_rpow_stdGaussian d zero_le_one i).const_mul (B₀ / h)).mono'
      (((proj_i.continuous.div_const h).mul
        (hψ.continuous.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hh, Real.rpow_one, g]
        exact (mul_le_mul_of_nonneg_left (hB₀ _) (by positivity)).trans_eq (by ring))
  have hint_δ : Integrable (fun z ↦ ((if i = j then (1 : ℝ) else 0) / h) *
      ψ (x + Real.sqrt h • z)) γ :=
    (integrable_const (B₀ / h)).mono'
      ((continuous_const.mul (hψ.continuous.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hh]
        have hd : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        exact (mul_le_mul (div_le_div_of_nonneg_right hd hh.le) (hB₀ _) (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
  have hint_dψ : Integrable (fun z ↦ (z i / Real.sqrt h) *
      spatialPartial j ψ (x + Real.sqrt h • z)) γ :=
    ((integrable_abs_rpow_stdGaussian d zero_le_one i).const_mul (B₁ / Real.sqrt h)).mono'
      (((proj_i.continuous.div_const _).mul
        ((contDiff_spatialPartial (n := 1) hψ j).continuous.comp
          (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hh),
          Real.rpow_one]
        exact (mul_le_mul_of_nonneg_left (hB₁ _ j) (by positivity)).trans_eq (by ring))
  have hint_zg : Integrable (fun z ↦ z j * g z) γ :=
    (((isRdmNoise_stdGaussian d).integrable_pair i j).norm.const_mul (B₀ / h)).mono'
      ((proj_j.continuous.mul
        ((proj_i.continuous.div_const h).mul
          (hψ.continuous.comp (by fun_prop)))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hh, g]
        calc |z j| * (|z i| / h * |ψ _|)
            ≤ |z j| * (|z i| / h * B₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB₀ _) (by positivity))
                (abs_nonneg _)
          _ = (B₀ / h) * (|z i| * |z j|) := by ring)
  have hg_diff : Differentiable ℝ g := by
    have hp : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
    have h1d : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z i / h) := by
      simpa only [div_eq_mul_inv] using hp.mul_const h⁻¹
    exact h1d.mul (hψ_diff.comp (by fun_prop))
  have hibp := stein_ibp_stdGaussian (g := g) hg_diff
    j hint_g (by rw [funext hg_part]; exact hint_δ.add hint_dψ) hint_zg
  rw [funext hg_part, integral_add hint_δ hint_dψ] at hibp
  have hsub : ∫ z, (z i / Real.sqrt h) * spatialPartial j ψ (x + Real.sqrt h • z) ∂γ =
      ∫ z, (z j * g z - ((if i = j then (1 : ℝ) else 0) / h) * ψ (x + Real.sqrt h • z)) ∂γ := by
    rw [integral_sub hint_zg hint_δ]; linarith
  rw [hsub]; congr 1; ext z; dsimp only [g]; ring

end ConvectionDiffusion

end Papers.arxiv_2506_20308
