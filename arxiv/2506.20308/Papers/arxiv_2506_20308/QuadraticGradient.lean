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

public import Papers.arxiv_2506_20308.RandomDifference
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Random Difference Approximations for Gradient and Quadratic Gradient (`arXiv:2506.20308v2`)

This module formalizes Appendix E of `arXiv:2506.20308v2` under standard Lean axioms: the
third-order pointwise Taylor expansion along `√h u`, the `O(h)` random difference gradient
approximation for `∂_x v(t, x)`, and the debiased `O(h)` quadratic-gradient approximation for
`‖∂_x v(t, x)‖^2` using two independent noise copies `ξ` and `ξBar`.

## Main declarations

- `Papers.arxiv_2506_20308.rdmGradApprox`, `rdmQuadGradApprox`: random difference estimators
  for `\partial_x v(t, x)` and `‖\partial_x v(t, x)‖^2`.
- `Papers.arxiv_2506_20308.taylor_three_pointwise`, `rdm_grad_function_bound`,
  `norm_rdmGradApprox_sub_le`: third-order Taylor expansion and `O(h)` coordinatewise and
  Euclidean gradient approximation bounds.
- `Papers.arxiv_2506_20308.rdmQuadGradApprox_eq_inner`,
  `abs_rdmQuadGradApprox_sub_norm_sq_le`: debiasing inner-product factorization under
  independence and `O(h)` quadratic-gradient error bound.

## Source correspondence

- Appendix E (`sec_rdm_quad`), equations `(eq_taylor2)`, `(eq_taylor3)`, `(eq_rdm_grad)`,
  `(eq_rdm_grad_v)`, `(eq_rdm_grad2)`, and the unlabeled Remark ("Connection to RS-PINNs")
  (`manuscript_r1.tex:2304-2356`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

/-! ### Appendix E: Random Difference Gradient and Quadratic Gradient Approximations -/

section QuadraticGradientRDM

private lemma contDiff_spatialPartial {q n : ℕ} {G : EuclideanSpace ℝ (Fin q) → ℝ}
    (hG : ContDiff ℝ (n + 1 : ℕ) G) (i : Fin q) : ContDiff ℝ n (spatialPartial i G) := by
  rw [spatialPartial_def]
  exact (hG.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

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

/-- Pointwise third-order Taylor expansion at `0` along `√h u` (Eq. (177)). -/
theorem taylor_three_pointwise {q : ℕ} {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 3 F)
    {h : ℝ} (hh : 0 ≤ h) (u : EuclideanSpace ℝ (Fin q)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      F (Real.sqrt h • u) = F 0 + Real.sqrt h * dirDeriv u F 0 +
        (h / 2) * (dirDeriv u)^[2] F 0 +
        (h * Real.sqrt h / 6) * (dirDeriv u)^[3] F ((c * Real.sqrt h) • u) := by
  let g : ℝ → ℝ := fun r ↦ F (0 + r • (Real.sqrt h • u))
  have hg : ContDiff ℝ 3 g :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨c, hc, hrem⟩ := taylor_unit_lagrange (n := 2) hg
  refine ⟨c, hc, ?_⟩
  have hit : ∀ k ≤ 3, iteratedDeriv k g =
      fun r ↦ (Real.sqrt h) ^ k * (dirDeriv u)^[k] F ((r * Real.sqrt h) • u) := fun k hk ↦ by
    ext r
    have hFk : ContDiff ℝ ((3 - k) + k : ℕ) F := by simpa [Nat.sub_add_cancel hk] using hF
    rw [congr_fun (iteratedDeriv_line_slice 0 (Real.sqrt h • u) k (3 - k) hFk) r,
      zero_add, smul_smul, dirDeriv_smul]
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
  have hpow3 : Real.sqrt h ^ 3 = h * Real.sqrt h := by rw [pow_succ, hsq]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hrem
  rw [hit 0 (by omega), hit 1 (by omega), hit 2 (by omega), hit 3 (by omega)] at hrem
  have hg1 : g 1 = F (Real.sqrt h • u) := by simp [g]
  rw [hg1, hsq, hpow3] at hrem
  simp only [pow_zero, pow_one, zero_mul, zero_smul, Function.iterate_zero_apply,
    Function.iterate_one, Nat.factorial] at hrem
  push_cast at hrem
  linarith

/-- Random difference approximation `𝔼[(v(t, x + √h ξ) / √h) ξ]` to `\partial_x v(t, x)` from
Eq. (180). -/
noncomputable def rdmGradApprox {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, (v t (x + Real.sqrt h • ξ ω) / Real.sqrt h) • ξ ω ∂P

theorem rdmGradApprox_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rdmGradApprox P ξ h v =
      fun t x ↦ ∫ ω, (v t (x + Real.sqrt h • ξ ω) / Real.sqrt h) • ξ ω ∂P := by rfl

@[simp, grind =]
theorem rdmGradApprox_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rdmGradApprox P ξ h v t x =
      ∫ ω, (v t (x + Real.sqrt h • ξ ω) / Real.sqrt h) • ξ ω ∂P := by rfl

/-- Debiased random difference approximation `𝔼[(\langle ξ, \bar{ξ}\rangle / h) v(t, x + √h ξ)
v(t, x + √h \bar{ξ})]` to `‖\partial_x v(t, x)‖^2` from Eq. (181). -/
noncomputable def rdmQuadGradApprox {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (ξ ξBar : Ω → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (inner ℝ (ξ ω) (ξBar ω) / h) *
    v t (x + Real.sqrt h • ξ ω) * v t (x + Real.sqrt h • ξBar ω) ∂P

theorem rdmQuadGradApprox_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (ξ ξBar : Ω → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rdmQuadGradApprox P ξ ξBar h v = fun t x ↦
      ∫ ω, (inner ℝ (ξ ω) (ξBar ω) / h) *
        v t (x + Real.sqrt h • ξ ω) * v t (x + Real.sqrt h • ξBar ω) ∂P := by rfl

@[simp, grind =]
theorem rdmQuadGradApprox_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (ξ ξBar : Ω → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rdmQuadGradApprox P ξ ξBar h v t x =
      ∫ ω, (inner ℝ (ξ ω) (ξBar ω) / h) *
        v t (x + Real.sqrt h • ξ ω) * v t (x + Real.sqrt h • ξBar ω) ∂P := by rfl

/-- Coordinatewise `O(h)` gradient approximation bound for `F ∈ C^3(ℝ^q)`
(Eq. (179)). -/
theorem rdm_grad_function_bound {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)} (hξ : IsRdmNoise P ξ)
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : ContDiff ℝ 3 F) {M : ℝ}
    (hM : ∀ (z : EuclideanSpace ℝ (Fin q)) (j k l : Fin q),
      |spatialPartial j (spatialPartial k (spatialPartial l F)) z| ≤ M)
    {h : ℝ} (hh : 0 < h) (i : Fin q) :
    Integrable (fun ω ↦ (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω)) P ∧
      |(∫ ω, (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω) ∂P) - spatialPartial i F 0| ≤
        (h / 6) * M * ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
          ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ∂P := by
  have := hξ.isProb
  have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  let Idx3 := Fin q × Fin q × Fin q
  let Q2 : Ω → ℝ := fun ω ↦ (F 0 / Real.sqrt h) * ξ ω i +
    (ξ ω i * dirDeriv (ξ ω) F 0) + (Real.sqrt h / 2) * (ξ ω i * (dirDeriv (ξ ω))^[2] F 0)
  let R3 : Ω → ℝ := fun ω ↦ (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω) - Q2 ω
  let B3 : Ω → ℝ := fun ω ↦ (h / 6) * M *
    ∑ p : Idx3, |ξ ω i * ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2|
  have hR3_le : ∀ ω, |R3 ω| ≤ B3 ω := fun ω ↦ by
    obtain ⟨c, _, hrem⟩ := taylor_three_pointwise hF hh.le (ξ ω)
    let d1 := dirDeriv (ξ ω) F 0
    let d2 := (dirDeriv (ξ ω))^[2] F 0
    let d3 := (dirDeriv (ξ ω))^[3] F ((c * Real.sqrt h) • ξ ω)
    have h1 : (ξ ω i / Real.sqrt h) * ((h / 2) * d2) = (Real.sqrt h / 2) * (ξ ω i * d2) := by
      calc (ξ ω i / Real.sqrt h) * ((h / 2) * d2)
          = (ξ ω i / Real.sqrt h) * ((Real.sqrt h * Real.sqrt h / 2) * d2) := by rw [hsq]
        _ = (Real.sqrt h / 2) * (ξ ω i * d2) := by field_simp [hsh]
    have h2 : (ξ ω i / Real.sqrt h) * ((h * Real.sqrt h / 6) * d3) = (h / 6) * (ξ ω i * d3) := by
      field_simp [hsh]
    have hsub : R3 ω = (h / 6) * (ξ ω i * d3) := by
      dsimp only [R3, Q2]
      rw [hrem]
      change (ξ ω i / Real.sqrt h) * (F 0 + Real.sqrt h * d1 + (h / 2) * d2 +
        (h * Real.sqrt h / 6) * d3) -
        ((F 0 / Real.sqrt h) * ξ ω i + ξ ω i * d1 + (Real.sqrt h / 2) * (ξ ω i * d2)) =
        (h / 6) * (ξ ω i * d3)
      rw [mul_add, mul_add, mul_add, h1, h2]
      have h0 : (ξ ω i / Real.sqrt h) * (Real.sqrt h * d1) = ξ ω i * d1 := by
        field_simp [hsh]
      rw [h0]
      ring
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    dsimp only [d3]
    rw [dirDeriv_three hF, Finset.mul_sum]
    have h3 : |∑ p : Idx3, ξ ω i * (ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2 *
        spatialPartial p.1 (spatialPartial p.2.1 (spatialPartial p.2.2 F))
          ((c * Real.sqrt h) • ξ ω))| ≤
        M * ∑ p : Idx3, |ξ ω i * ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      have hrew : ξ ω i * (ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2 *
          spatialPartial p.1 (spatialPartial p.2.1 (spatialPartial p.2.2 F))
            ((c * Real.sqrt h) • ξ ω)) =
          (ξ ω i * ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2) *
            spatialPartial p.1 (spatialPartial p.2.1 (spatialPartial p.2.2 F))
              ((c * Real.sqrt h) • ξ ω) := by ring
      rw [hrew, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _ p.1 p.2.1 p.2.2) (abs_nonneg _)
    simpa [B3, mul_assoc] using mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ h / 6)
  have hint_a : Integrable (fun ω ↦ (F 0 / Real.sqrt h) * ξ ω i) P :=
    (hξ.integrable_coord i).const_mul _
  have hint1 : Integrable (fun ω ↦ ξ ω i * dirDeriv (ξ ω) F 0) P := by
    simp_rw [dirDeriv_apply, Finset.mul_sum, ← mul_assoc]
    exact integrable_finsetSum _ fun j _ ↦ (hξ.integrable_pair i j).mul_const _
  have hint2 : Integrable (fun ω ↦ ξ ω i * (dirDeriv (ξ ω))^[2] F 0) P := by
    simp_rw [dirDeriv_two (hF.of_le (by norm_num)), Finset.mul_sum, ← mul_assoc]
    exact integrable_finsetSum _ fun p _ ↦ (hξ.integrable_triple i p.1 p.2).mul_const _
  have hint_c : Integrable (fun ω ↦ (Real.sqrt h / 2) * (ξ ω i * (dirDeriv (ξ ω))^[2] F 0)) P :=
    hint2.const_mul _
  have hint_Q2 : Integrable Q2 P := (hint_a.add hint1).add hint_c
  have hint_B3 : Integrable B3 P :=
    (integrable_finsetSum _ fun p _ ↦ hξ.integrable_fourth i p.1 p.2.1 p.2.2).const_mul _
  have hmeas : Measurable (fun ω ↦ (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hξ.measurable_ξ).div_const _).mul
      (hF.continuous.measurable.comp (hξ.measurable_ξ.const_smul (Real.sqrt h)))
  have hint_R3 : Integrable R3 P :=
    hint_B3.mono' (hmeas.aestronglyMeasurable.sub hint_Q2.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hR3_le ω))
  have hint_main : Integrable (fun ω ↦ (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω)) P :=
    (hint_Q2.add hint_R3).congr (ae_of_all _ fun ω ↦ by simp [Q2, R3])
  refine ⟨hint_main, ?_⟩
  have hi1 : ∫ ω, ξ ω i * dirDeriv (ξ ω) F 0 ∂P = spatialPartial i F 0 := by
    simp_rw [dirDeriv_apply, Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun j _ ↦ (hξ.integrable_pair i j).mul_const _]
    simp [integral_mul_const, hξ.cov_kronecker]
  have hi2 : ∫ ω, ξ ω i * (dirDeriv (ξ ω))^[2] F 0 ∂P = 0 := by
    simp_rw [dirDeriv_two (hF.of_le (by norm_num)), Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun p _ ↦ (hξ.integrable_triple i p.1 p.2).mul_const _]
    simp [integral_mul_const, hξ.third_moment_zero]
  have hQ2 : ∫ ω, Q2 ω ∂P = spatialPartial i F 0 := by
    change ∫ ω, ((F 0 / Real.sqrt h) * ξ ω i + ξ ω i * dirDeriv (ξ ω) F 0) +
      (Real.sqrt h / 2) * (ξ ω i * (dirDeriv (ξ ω))^[2] F 0) ∂P = spatialPartial i F 0
    rw [integral_add
        (f := fun ω ↦ (F 0 / Real.sqrt h) * ξ ω i + ξ ω i * dirDeriv (ξ ω) F 0)
        (g := fun ω ↦ (Real.sqrt h / 2) * (ξ ω i * (dirDeriv (ξ ω))^[2] F 0))
        (hint_a.add hint1) hint_c,
      integral_add (f := fun ω ↦ (F 0 / Real.sqrt h) * ξ ω i)
        (g := fun ω ↦ ξ ω i * dirDeriv (ξ ω) F 0) hint_a hint1,
      integral_const_mul, integral_const_mul, hξ.mean_zero i, hi1, hi2]
    ring
  have hdiff : (∫ ω, (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω) ∂P) - spatialPartial i F 0 =
      ∫ ω, R3 ω ∂P := by rw [integral_sub hint_main hint_Q2, hQ2]
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_R3.norm hint_B3 fun ω ↦
    (Real.norm_eq_abs _).trans_le (hR3_le ω)).trans_eq ?_)
  dsimp only [B3]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hξ.integrable_fourth i p.1 p.2.1 p.2.2]
  simp only [Idx3, Fintype.sum_prod_type]

/-- `O(h)` Euclidean error bound for the RDM gradient approximation `rdmGradApprox`
(Eq. (180)). -/
theorem norm_rdmGradApprox_sub_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : IsRdmNoise P ξ)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (hv : ContDiff ℝ 3 (v t)) {M : ℝ}
    (hM : ∀ (y : EuclideanSpace ℝ (Fin d)) (j k l : Fin d),
      |spatialPartial j (spatialPartial k (spatialPartial l (v t))) y| ≤ M)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (v t (x + Real.sqrt h • ξ ω) / Real.sqrt h) • ξ ω) P ∧
      ‖rdmGradApprox P ξ h v t x - gradX v t x‖ ≤
        (h / 6) * M * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ∂P := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ v t (x + z)
  have hF : ContDiff ℝ 3 F := hv.comp (contDiff_const.add contDiff_id)
  have hsp : ∀ {n : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (n + 1 : ℕ) g →
      ∀ (k : Fin d) (z : EuclideanSpace ℝ (Fin d)),
        spatialPartial k (fun y ↦ g (x + y)) z = spatialPartial k g (x + z) := by
    intro n g hg k z
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ x + y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
      (hasFDerivAt_id z).const_add x
    have hc : HasFDerivAt (fun y ↦ g (x + y))
        ((fderiv ℝ g (x + z)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) z :=
      ((hg.of_le (by norm_cast; omega)).differentiable one_ne_zero (x + z)).hasFDerivAt.comp z haff
    rw [spatialPartial_apply, hc.fderiv]
    simp [spatialPartial_apply]
  have hF_M : ∀ z j k l, |spatialPartial j (spatialPartial k (spatialPartial l F)) z| ≤ M := by
    intro z j k l
    have h1 : spatialPartial l F = fun y ↦ spatialPartial l (v t) (x + y) :=
      funext (hsp hv l)
    have h2 : spatialPartial k (spatialPartial l F) =
        fun y ↦ spatialPartial k (spatialPartial l (v t)) (x + y) := by
      rw [h1]; exact funext (hsp (contDiff_spatialPartial (n := 2) hv l) k)
    rw [h2, hsp (contDiff_spatialPartial (n := 1) (contDiff_spatialPartial (n := 2) hv l) k) j z]
    exact hM (x + z) j k l
  have hcoord := fun i ↦ rdm_grad_function_bound hξ hF hF_M hh i
  have hint_vec : Integrable (fun ω ↦ (v t (x + Real.sqrt h • ξ ω) / Real.sqrt h) • ξ ω) P := by
    have heq : (fun ω ↦ (v t (x + Real.sqrt h • ξ ω) / Real.sqrt h) • ξ ω) =
        fun ω ↦ ∑ i : Fin d, ((ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω)) •
          EuclideanSpace.single i (1 : ℝ) := by
      ext ω j; simp [F, Pi.single_apply]; ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ (hcoord i).1.smul_const _
  refine ⟨hint_vec, ?_⟩
  have hproj : ∀ i : Fin d, (rdmGradApprox P ξ h v t x) i =
      ∫ ω, (ξ ω i / Real.sqrt h) * F (Real.sqrt h • ξ ω) ∂P := fun i ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (rdmGradApprox P ξ h v t x) = _
    rw [rdmGradApprox_apply, ← hp]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [F]; ring
  have hnorm_le : ‖rdmGradApprox P ξ h v t x - gradX v t x‖ ≤
      ∑ i : Fin d, |(rdmGradApprox P ξ h v t x - gradX v t x) i| := by
    let u := rdmGradApprox P ξ h v t x - gradX v t x
    have hnn : 0 ≤ ∑ i : Fin d, |u i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    rw [← sq_le_sq₀ (norm_nonneg u) hnn, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (u i)
  refine hnorm_le.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
  rw [PiLp.sub_apply, hproj i, gradX_apply, ← spatialPartial_apply,
    show spatialPartial i (v t) x = spatialPartial i F 0 by
      simpa using (hsp hv i 0).symm]
  exact (hcoord i).2

/-- Debiasing factorization `rdmQuadGradApprox = \langle rdmGradApprox ξ, rdmGradApprox \bar{ξ}
\rangle` for independent `ξ, \bar{ξ}` (Eq. (181)). -/
theorem rdmQuadGradApprox_eq_inner {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {ξ ξBar : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : IsRdmNoise P ξ) (hξBar : IsRdmNoise P ξBar) (hindep : IndepFun ξ ξBar P)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (hv : ContDiff ℝ 3 (v t)) {M : ℝ}
    (hM : ∀ (y : EuclideanSpace ℝ (Fin d)) (j k l : Fin d),
      |spatialPartial j (spatialPartial k (spatialPartial l (v t))) y| ≤ M)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    rdmQuadGradApprox P ξ ξBar h v t x =
      inner ℝ (rdmGradApprox P ξ h v t x) (rdmGradApprox P ξBar h v t x) := by
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  let φ (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (z i / Real.sqrt h) * v t (x + Real.sqrt h • z)
  have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.div_const _).mul
      (hv.continuous.measurable.comp (by fun_prop))
  have hind_i : ∀ i, IndepFun (φ i ∘ ξ) (φ i ∘ ξBar) P := fun i ↦
    hindep.comp (hφ_meas i) (hφ_meas i)
  have hint_vec1 := (norm_rdmGradApprox_sub_le hξ hv hM hh x).1
  have hint_vec2 := (norm_rdmGradApprox_sub_le hξBar hv hM hh x).1
  have hint1 : ∀ i, Integrable (φ i ∘ ξ) P := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_vec1).congr
      (ae_of_all _ fun ω ↦ by simp [φ]; ring)
  have hint2 : ∀ i, Integrable (φ i ∘ ξBar) P := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_vec2).congr
      (ae_of_all _ fun ω ↦ by simp [φ]; ring)
  have heq : (fun ω ↦ (inner ℝ (ξ ω) (ξBar ω) / h) *
      v t (x + Real.sqrt h • ξ ω) * v t (x + Real.sqrt h • ξBar ω)) =
      fun ω ↦ ∑ i : Fin d, (φ i ∘ ξ) ω * (φ i ∘ ξBar) ω := by
    ext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Function.comp_apply, φ, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiv : (ξBar ω i * ξ ω i) / h = (ξ ω i / Real.sqrt h) * (ξBar ω i / Real.sqrt h) := by
      rw [div_mul_div_comm, hsq, mul_comm (ξ ω i)]
    calc ((ξBar ω i * ξ ω i) / h) * v t (x + Real.sqrt h • ξ ω) * v t (x + Real.sqrt h • ξBar ω)
        = (ξ ω i / Real.sqrt h) * (ξBar ω i / Real.sqrt h) *
            v t (x + Real.sqrt h • ξ ω) * v t (x + Real.sqrt h • ξBar ω) := by rw [hdiv]
      _ = (ξ ω i / Real.sqrt h * v t (x + Real.sqrt h • ξ ω)) *
            (ξBar ω i / Real.sqrt h * v t (x + Real.sqrt h • ξBar ω)) := by ring
  have hint_prod : ∀ i : Fin d, Integrable (fun ω ↦ (φ i ∘ ξ) ω * (φ i ∘ ξBar) ω) P := fun i ↦
    (hind_i i).integrable_mul (hint1 i) (hint2 i)
  rw [rdmQuadGradApprox_apply, heq, integral_finsetSum Finset.univ fun i _ ↦ hint_prod i]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul := (hind_i i).integral_mul_eq_mul_integral (hint1 i).aestronglyMeasurable
    (hint2 i).aestronglyMeasurable
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec1
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec2
  simp only [EuclideanSpace.coe_proj, ← rdmGradApprox_apply] at hp1 hp2
  rw [Pi.mul_def] at hmul
  rw [hmul, mul_comm (rdmGradApprox P ξBar h v t x i)]
  refine congr_arg₂ (· * ·) ?_ ?_
  · rw [← hp1]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [φ]; ring)
  · rw [← hp2]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [φ]; ring)

/-- `O(h)` error bound for the debiased RDM quadratic gradient approximation `rdmQuadGradApprox`
(Eq. (181)). -/
theorem abs_rdmQuadGradApprox_sub_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {ξ ξBar : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : IsRdmNoise P ξ) (hξBar : IsRdmNoise P ξBar) (hindep : IndepFun ξ ξBar P)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (hv : ContDiff ℝ 3 (v t)) {M : ℝ}
    (hM : ∀ (y : EuclideanSpace ℝ (Fin d)) (j k l : Fin d),
      |spatialPartial j (spatialPartial k (spatialPartial l (v t))) y| ≤ M)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    let E₁ := (M / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ∂P
    let E₂ := (M / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      ∫ ω, |ξBar ω i * ξBar ω j * ξBar ω k * ξBar ω l| ∂P
    |rdmQuadGradApprox P ξ ξBar h v t x - ‖gradX v t x‖ ^ 2| ≤
      h * (‖gradX v t x‖ * (E₁ + E₂) + h * E₁ * E₂) := by
  intro E₁ E₂
  rw [rdmQuadGradApprox_eq_inner hξ hξBar hindep hv hM hh x]
  let g := gradX v t x
  let g₁ := rdmGradApprox P ξ h v t x
  let g₂ := rdmGradApprox P ξBar h v t x
  have hb1 : ‖g₁ - g‖ ≤ h * E₁ :=
    (norm_rdmGradApprox_sub_le hξ hv hM hh x).2.trans_eq (by dsimp only [E₁]; ring)
  have hb2 : ‖g₂ - g‖ ≤ h * E₂ :=
    (norm_rdmGradApprox_sub_le hξBar hv hM hh x).2.trans_eq (by dsimp only [E₂]; ring)
  have hE1_nn : 0 ≤ h * E₁ := (norm_nonneg _).trans hb1
  have hdecomp : inner ℝ g₁ g₂ - ‖g‖ ^ 2 =
      inner ℝ (g₁ - g) g + inner ℝ g (g₂ - g) + inner ℝ (g₁ - g) (g₂ - g) := by
    have hg_sq : ‖g‖ ^ 2 = inner ℝ g g := (real_inner_self_eq_norm_sq g).symm
    rw [hg_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hdecomp]
  calc |inner ℝ (g₁ - g) g + inner ℝ g (g₂ - g) + inner ℝ (g₁ - g) (g₂ - g)|
      ≤ |inner ℝ (g₁ - g) g| + |inner ℝ g (g₂ - g)| + |inner ℝ (g₁ - g) (g₂ - g)| := by
        linarith [abs_add_le (inner ℝ (g₁ - g) g + inner ℝ g (g₂ - g)) (inner ℝ (g₁ - g) (g₂ - g)),
          abs_add_le (inner ℝ (g₁ - g) g) (inner ℝ g (g₂ - g))]
    _ ≤ ‖g₁ - g‖ * ‖g‖ + ‖g‖ * ‖g₂ - g‖ + ‖g₁ - g‖ * ‖g₂ - g‖ := by
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
    _ ≤ (h * E₁) * ‖g‖ + ‖g‖ * (h * E₂) + (h * E₁) * (h * E₂) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hb1 (norm_nonneg g))
          (mul_le_mul_of_nonneg_left hb2 (norm_nonneg g)))
          (mul_le_mul hb1 hb2 (norm_nonneg _) hE1_nn)
    _ = h * (‖g‖ * (E₁ + E₂) + h * E₁ * E₂) := by ring

end QuadraticGradientRDM

end Papers.arxiv_2506_20308
