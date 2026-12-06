module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import Papers.arxiv_2511_20491.ExpDiffeomorph
public import Papers.arxiv_2511_20491.OptimalControl
public import Papers.arxiv_2511_20491.SubRiemannianLimit

import Papers.arxiv_2511_20491.Extremals
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Geodesic Optimality, First Caustic, Cut Locus, and Injectivity Radius

Formalization of Sections 6, 7, and 9 (and eq. (20)) of Yu. Sachkov, *"Family of Riemannian
problems on the Heisenberg group"* (`arXiv:2511.20491v1`):

- Explicit controls `expControl`, `expControlCircle`, admissibility, slab distance
  `dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet`, and `dist_heisenbergSpace_vertical`.
- Section 6 (Theorem 1, lines 286–313): optimality for `θ = 0`, sharp half-open criterion
  `isTimeOptimalTrajectory_expEpsCircle_iff`, and `isTimeOptimalTrajectory_endpoint_counterexample`.
- Section 7 (Theorem 2, lines 314–349): `cutTime_unitTangentVec_eq_firstConjugateTime`,
  `cutDomain_heisenbergSpace_zero`, `firstCaustic_eq_cutSetFamily`, `cutLocus_heisenbergSpace_zero`.
- Section 9 (lines 381–391) & eq. (20) (line 487): `injectivityRadius_heisenbergSpace`,
  `sSup_shortest_geodesic_radius`, and `riemannianSphereSet_eq_sphereParamEps`.

## Source correspondence

- `riem_heis.tex`, Sections 6, 7, 9 (Theorem 1 / *Теорема 1*, Theorem 2 / *Теорема 2*,
  Corollary 1 / *Следствие 1*) and Subsection 10.3 (eq. (20)).

## Formalization notes

- Section 6, Theorem 1(2) writes `(0, 2π ε / |sin θ|)`, whereas the proof, Section 7
  (`t_cut = 2π ε / |sin θ|`), and distance continuity yield `(0, 2π ε / |sin θ|]`
  (`isTimeOptimalTrajectory_endpoint_counterexample`). The proof also prints `2π / ε` and
  `2π / (ε sin θ)` in place of `2π ε` and `2π ε / sin θ`.
-/

public section

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Explicit Optimal Control for `expEps` and `expEpsCircle` -/

/-- Explicit unit-sphere control steering the geodesic `expEps ε θ φ` in problem `P_ε`. -/
@[nolint defsWithUnderscore]
def expControl (ε θ φ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ * Real.cos (φ + Real.sin θ / ε * t),
    Real.cos θ * Real.sin (φ + Real.sin θ / ε * t), Real.sin θ)

theorem expControl_def (ε θ φ t : ℝ) : expControl ε θ φ t =
    (Real.cos θ * Real.cos (φ + Real.sin θ / ε * t),
      Real.cos θ * Real.sin (φ + Real.sin θ / ε * t), Real.sin θ) := by rfl

@[simp] theorem expControl_fst (ε θ φ t : ℝ) :
    (expControl ε θ φ t).1 = Real.cos θ * Real.cos (φ + Real.sin θ / ε * t) := by rfl

@[simp] theorem expControl_snd_fst (ε θ φ t : ℝ) :
    (expControl ε θ φ t).2.1 = Real.cos θ * Real.sin (φ + Real.sin θ / ε * t) := by rfl

@[simp] theorem expControl_snd_snd (ε θ φ t : ℝ) : (expControl ε θ φ t).2.2 = Real.sin θ := by rfl

private lemma expControl_norm_sq (ε θ φ t : ℝ) :
    (expControl ε θ φ t).1 ^ 2 + (expControl ε θ φ t).2.1 ^ 2 +
      (expControl ε θ φ t).2.2 ^ 2 = 1 := by
  rw [expControl_fst, expControl_snd_fst, expControl_snd_snd]
  linear_combination
    Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq (φ + Real.sin θ / ε * t) + Real.cos_sq_add_sin_sq θ

/-- Periodicity `expControl ε θ (φ + 2π) t = expControl ε θ φ t`. -/
theorem periodic_expControl (ε θ t : ℝ) :
    Function.Periodic (fun φ ↦ expControl ε θ φ t) (2 * Real.pi) := fun φ ↦ by
  dsimp only; rw [expControl_def, expControl_def,
    show φ + 2 * Real.pi + Real.sin θ / ε * t = (φ + Real.sin θ / ε * t) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Explicit unit-sphere control steering `expEpsCircle ε θ φ` for `φ ∈ ℝ/(2πℤ)`. -/
@[nolint defsWithUnderscore]
def expControlCircle (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ × ℝ × ℝ :=
  (periodic_expControl ε θ t).lift φ

theorem expControlCircle_def (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (t : ℝ) :
    expControlCircle ε θ φ t = (periodic_expControl ε θ t).lift φ := by rfl

@[simp] theorem expControlCircle_coe (ε θ φ t : ℝ) :
    expControlCircle ε θ (φ : AddCircle (2 * Real.pi)) t = expControl ε θ φ t := by
  exact (periodic_expControl ε θ t).lift_coe φ

/-- Every control value `expControl ε θ φ t` lies in `controlSet`. -/
theorem expControl_mem_controlSet (ε θ φ t : ℝ) : expControl ε θ φ t ∈ controlSet :=
  mem_controlSet_iff.mpr (expControl_norm_sq ε θ φ t).le

/-- Every control value `expControlCircle ε θ φ t` lies in `controlSet`. -/
theorem expControlCircle_mem_controlSet (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (t : ℝ) :
    expControlCircle ε θ φ t ∈ controlSet := by
  induction φ using QuotientAddGroup.induction_on with | H φ₀ =>
  simpa only [expControlCircle_coe] using expControl_mem_controlSet ε θ φ₀ t

private lemma deriv_expEps_eq_frame {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    deriv (expEps ε θ φ) t = (expControl ε θ φ t).1 • frameX₁ (expEps ε θ φ t) +
      (expControl ε θ φ t).2.1 • frameX₂ (expEps ε θ φ t) +
      (ε * (expControl ε θ φ t).2.2) • frameX₃ (expEps ε θ φ t) := by
  obtain ⟨-, -, hode, -, -, -⟩ := (isNormalSubRiemannianExtremalOn_heisenbergFrame_iff ε
    (expEps ε θ φ) (adjointCovector ε θ φ) Set.univ).mp
    (isNormalSubRiemannianExtremalOn_expEps hε θ φ) t (mem_univ t)
  have hx1 : adjointCovector ε θ φ t (frameX₁ (expEps ε θ φ t)) = (expControl ε θ φ t).1 := by
    rw [adjointCovector_apply, contactOneForm_frameX₁, frameX₁_apply]; simp
  have hx2 : adjointCovector ε θ φ t (frameX₂ (expEps ε θ φ t)) = (expControl ε θ φ t).2.1 := by
    rw [adjointCovector_apply, contactOneForm_frameX₂, frameX₂_apply]; simp
  have hx3 : ε ^ 2 * adjointCovector ε θ φ t (frameX₃ (expEps ε θ φ t)) =
      ε * (expControl ε θ φ t).2.2 := by
    rw [adjointCovector_apply, contactOneForm_frameX₃, frameX₃_apply, expControl_snd_snd]
    simp only [mul_zero, zero_add, mul_one]; field_simp [hε]
  rw [hode, hx1, hx2, hx3]

theorem hasDerivAt_expEps_eq_frame {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    HasDerivAt (expEps ε θ φ)
      ((expControl ε θ φ t).1 • frameX₁ (expEps ε θ φ t) +
        (expControl ε θ φ t).2.1 • frameX₂ (expEps ε θ φ t) +
        (ε * (expControl ε θ φ t).2.2) • frameX₃ (expEps ε θ φ t)) t := by
  rw [← deriv_expEps_eq_frame hε θ φ t]
  exact ((contDiff_expEps ε θ φ).differentiable (by simp) t).hasDerivAt

/-- Admissibility of `(expEps ε θ φ, expControl ε θ φ)` on `[0, t₁]` (`ε > 0`, `0 ≤ t₁`). -/
theorem isAdmissibleTrajectory_expEps {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissibleTrajectory ε (expEps ε θ φ) (expControl ε θ φ) (expEps ε θ φ t₁) t₁ := by
  refine isAdmissibleTrajectory_of_contDiff ht₁ ((contDiff_expEps ε θ φ).of_le (by simp))
    (expEps_zero_time ε θ φ) rfl ?_ (fun t _ ↦ expControl_mem_controlSet ε θ φ t)
    fun t _ ↦ deriv_expEps_eq_frame hε.ne' θ φ t
  have hcont : Continuous (expControl ε θ φ) := by unfold expControl; fun_prop
  exact hcont.aestronglyMeasurable

/-- Admissibility of `(expEpsCircle ε θ φ, expControlCircle ε θ φ)` (`ε > 0`, `0 ≤ t₁`). -/
theorem isAdmissibleTrajectory_expEpsCircle {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissibleTrajectory ε (expEpsCircle ε θ φ) (expControlCircle ε θ φ)
      (expEpsCircle ε θ φ t₁) t₁ := by
  induction φ using QuotientAddGroup.induction_on with | H φ₀ =>
  rw [show expEpsCircle ε θ (φ₀ : AddCircle (2 * Real.pi)) = expEps ε θ φ₀ from
      funext (expEpsCircle_coe ε θ φ₀),
    show expControlCircle ε θ (φ₀ : AddCircle (2 * Real.pi)) = expControl ε θ φ₀ from
      funext (expControlCircle_coe ε θ φ₀)]
  exact isAdmissibleTrajectory_expEps hε θ φ₀ ht₁

/-- `(expEpsCircle ε θ φ, expControlCircle ε θ φ)` is admissible on `[0, t₁]` iff `0 ≤ t₁`. -/
theorem isAdmissibleTrajectory_expEpsCircle_iff {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} :
    IsAdmissibleTrajectory ε (expEpsCircle ε θ φ) (expControlCircle ε θ φ)
      (expEpsCircle ε θ φ t₁) t₁ ↔ 0 ≤ t₁ :=
  ⟨fun h ↦ h.1, isAdmissibleTrajectory_expEpsCircle hε θ φ⟩

/-- Time-optimality of `expEpsCircle` (`ε > 0`, `t₁ > 0`) iff `d_ε(0, Exp_ε(θ, φ, t₁)) = t₁`. -/
theorem isTimeOptimalTrajectory_expEpsCircle_iff_dist_eq {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsTimeOptimalTrajectory ε (expEpsCircle ε θ φ) (expControlCircle ε θ φ)
      (expEpsCircle ε θ φ t₁) t₁ ↔
      dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEpsCircle ε θ φ t₁)) = t₁ := by
  rw [isTimeOptimalTrajectory_iff_dist_eq hε]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨isAdmissibleTrajectory_expEpsCircle hε θ φ ht₁.le, h.symm⟩⟩

/-! ### 2. Master Slab Distance Formula and Explicit Vertical Distance -/

/-- Explicit norm of a tangent vector at the origin `0` in `HeisenbergSpace ε hε`. -/
theorem norm_tangentSpaceCastModel_symm_zero {ε : ℝ} (hε : 0 < ε) (v : ℝ × ℝ × ℝ) :
    ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v‖ =
      Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2 / ε) ^ 2) := by
  set V := (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v
  rw [← Real.sqrt_sq (norm_nonneg V), heisenbergSpace_norm_sq_eq]; congr 1
  simp only [V, ContinuousLinearEquiv.apply_symm_apply, ofHeisenberg_toHeisenberg,
    contactOneForm_apply, Prod.fst_zero, Prod.snd_zero, zero_div, zero_mul, add_zero, sub_zero]
  field_simp [hε.ne']

/-- Identification of `riemannianExp` along `t • unitTangentVec ε hε θ φ` with `expEpsCircle`. -/
theorem riemannianExp_unitTangentVec {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (φ : AddCircle (2 * Real.pi))
    (t : ℝ) : riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
      (t • unitTangentVec ε hε θ φ) = toHeisenberg ε hε (expEpsCircle ε θ φ t) := by
  rw [unitTangentVec_def, ← map_smul, riemannianExp_heisenbergSpace_eq hε,
    expEpsCircle_eq_cartExpEps_smul]

private lemma smul_unitTangent_mem_cartSlabSet {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hlt : t * |Real.sin θ| < 2 * Real.pi * ε) : t • unitTangent ε θ φ ∈ cartSlabSet ε := by
  rw [mem_cartSlabSet_iff]; simp only [Prod.smul_snd, smul_eq_mul, unitTangent_snd_snd]
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos hε]; nlinarith

private lemma cast_symm_smul_unitTangent (ε : ℝ) (hε : 0 < ε) (θ φ t : ℝ) :
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm (t • unitTangent ε θ φ) =
      t • unitTangentVec ε hε θ (φ : AddCircle (2 * Real.pi)) := by
  rw [unitTangentVec_def, unitTangentCircle_coe, map_smul]

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;>
    norm_num

private lemma conjTime_coords_and_abs_ge {ε : ℝ} (hε : 0 < ε) {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (φ : AddCircle (2 * Real.pi)) :
    let q := expEpsCircle ε θ φ (2 * Real.pi * ε / |Real.sin θ|)
    q.1 = 0 ∧ q.2.1 = 0 ∧ |q.2.2| = Real.pi * ε ^ 2 * ((1 + Real.sin θ ^ 2) / Real.sin θ ^ 2) ∧
      2 * Real.pi * ε ^ 2 ≤ |q.2.2| := by
  intro q; have hconj := expEpsCircle_conjTime hε hsin φ
  have habs : |q.2.2| = Real.pi * ε ^ 2 * ((1 + Real.sin θ ^ 2) / Real.sin θ ^ 2) := by
    rw [show q = _ from hconj]; dsimp only
    rw [abs_mul, abs_sign_of_ne_zero hsin, one_mul,
      abs_of_pos (mul_pos (by positivity) (div_pos (by positivity) (sq_pos_of_ne_zero hsin)))]
  have hge : 2 ≤ (1 + Real.sin θ ^ 2) / Real.sin θ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_ne_zero hsin)).mpr (by linarith [Real.sin_sq_le_one θ])
  exact ⟨congrArg Prod.fst hconj, congrArg (·.2.1) hconj, habs,
    by rw [habs]; nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ Real.pi * ε ^ 2)]⟩

private lemma exists_minimizing_expEps {ε : ℝ} (hε : 0 < ε) {q₁ : ℝ × ℝ × ℝ} (hq₁ : q₁ ≠ 0) :
    let r := dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)
    0 < r ∧ ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : ℝ,
      expEps ε θ φ r = q₁ ∧ r * |Real.sin θ| ≤ 2 * Real.pi * ε := by
  intro r; obtain ⟨q, u, hadm⟩ := exists_isAdmissibleTrajectory hε q₁
  obtain ⟨hr_pos, θ, hθ, φ, hEqOn, _⟩ := isTimeOptimalTrajectory_eq_expEps hε
    ((isTimeOptimalTrajectory_iff_dist_eq hε).mpr ⟨hadm, rfl⟩) hq₁
  have hexp : expEps ε θ φ r = q₁ := (hEqOn (right_mem_Icc.mpr hr_pos.le)).symm.trans hadm.2.2.2.1
  refine ⟨hr_pos, θ, hθ, φ, hexp, ?_⟩
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · rw [hsin0, abs_zero, mul_zero]; positivity
  · have hdist_u : dist (toHeisenberg ε hε 0)
        (riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
          (r • unitTangentVec ε hε θ (φ : AddCircle (2 * Real.pi)))) = r := by
      rw [riemannianExp_unitTangentVec hε θ _ r, expEpsCircle_coe, hexp]
    have hle := (le_cutTime_of_dist_eq hr_pos.le hdist_u).trans
      ((cutTime_le_firstConjugateTime _ (norm_unitTangentVec ε hε θ _)).trans_eq
        (firstConjugateTime_unitTangentVec_of_sin_ne_zero hε hsin _))
    exact (le_div_iff₀ (abs_pos.mpr hsin)).mp
      ((ENNReal.ofReal_le_ofReal_iff (div_pos (by positivity) (abs_pos.mpr hsin)).le).mp hle)

private lemma mul_abs_sin_lt_of_mem_cartSlabTargetSet {ε r θ φ : ℝ} (hε : 0 < ε)
    (hle : r * |Real.sin θ| ≤ 2 * Real.pi * ε)
    (hmem : expEps ε θ φ r ∈ cartSlabTargetSet ε) : r * |Real.sin θ| < 2 * Real.pi * ε :=
  lt_of_le_of_ne hle fun heq ↦ by
    have hsin : Real.sin θ ≠ 0 := fun hs0 ↦
      (by positivity : (0 : ℝ) < 2 * Real.pi * ε).ne (by rwa [hs0, abs_zero, mul_zero] at heq)
    obtain ⟨hc1, hc2, -, hc_ge⟩ :=
      conjTime_coords_and_abs_ge hε hsin (φ : AddCircle (2 * Real.pi))
    rw [expEpsCircle_coe, ← eq_div_of_mul_eq (abs_pos.mpr hsin).ne' heq] at hc1 hc2 hc_ge
    exact not_lt_of_ge hc_ge (mem_cartSlabTargetSet_iff.mp hmem ⟨hc1, hc2⟩)

/-- **Master Slab Distance Formula**: for `v ∈ cartSlabSet ε` (`|v₃| < 2π ε²`),
`d_ε(0, cartExpEps ε v)` equals the tangent norm of `v` at `0`. -/
theorem dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet {ε : ℝ} (hε : 0 < ε)
    {v : ℝ × ℝ × ℝ} (hv : v ∈ cartSlabSet ε) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (cartExpEps ε v)) =
      ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hq₁_target : cartExpEps ε v ∈ cartSlabTargetSet ε :=
      image_cartExpEps_cartSlabSet hε ▸ ⟨v, hv, rfl⟩
    have hq₁_ne : cartExpEps ε v ≠ 0 := fun h0 ↦ hv0 (injOn_cartExpEps_cartSlabSet hε hv
      (mem_cartSlabSet_iff.mpr (by simp only [Prod.snd_zero, abs_zero]; positivity))
      (h0.trans (cartExpEps_zero ε).symm))
    obtain ⟨hr_pos, θ', _, φ', hexp', hr_sin⟩ := exists_minimizing_expEps hε hq₁_ne
    set r := dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (cartExpEps ε v))
    have hv'_slab := smul_unitTangent_mem_cartSlabSet hε θ' φ' hr_pos.le
      (mul_abs_sin_lt_of_mem_cartSlabTargetSet hε hr_sin (hexp'.symm ▸ hq₁_target))
    rw [← injOn_cartExpEps_cartSlabSet hε hv'_slab hv (expEps_def ε θ' φ' r ▸ hexp'),
      cast_symm_smul_unitTangent ε hε θ' φ' r, norm_smul, Real.norm_of_nonneg hr_pos.le,
      norm_unitTangentVec, mul_one]

/-- Explicit coordinate formula for `dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet`. -/
theorem dist_heisenbergSpace_cartExpEps_eq_sqrt_of_mem_cartSlabSet {ε : ℝ} (hε : 0 < ε)
    {v : ℝ × ℝ × ℝ} (hv : v ∈ cartSlabSet ε) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (cartExpEps ε v)) =
      Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2 / ε) ^ 2) :=
  (dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet hε hv).trans
    (norm_tangentSpaceCastModel_symm_zero hε v)

/-- Along the vertical `z`-axis, `cartExpEps ε (0, 0, z) = (0, 0, z)` for `ε ≠ 0`. -/
@[simp] theorem cartExpEps_vertical {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    cartExpEps ε (0, 0, z) = (0, 0, z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact cartExpEps_zero ε
  · simpa using cartExpEps_smul_of_v3_ne_zero hε (v := (0, 0, z)) hz 1

/-- Vertical-axis Riemannian distance for `|z| ≥ 2π ε²`: `√(4π |z| - 4π² ε²)`. -/
theorem dist_heisenbergSpace_vertical_of_ge {ε : ℝ} (hε : 0 < ε) {z : ℝ}
    (hz : 2 * Real.pi * ε ^ 2 ≤ |z|) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (0, 0, z)) =
      Real.sqrt (4 * Real.pi * |z| - 4 * Real.pi ^ 2 * ε ^ 2) := by
  have hq_ne : ((0, 0, z) : ℝ × ℝ × ℝ) ≠ 0 := fun h0 ↦
    (abs_pos.mp (lt_of_lt_of_le (by positivity) hz)) (congrArg (·.2.2) h0)
  obtain ⟨hr_pos, θ', _, φ', hexp', hr_sin⟩ := exists_minimizing_expEps hε hq_ne
  set r := dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (0, 0, z))
  have hr_eq_mul : r * |Real.sin θ'| = 2 * Real.pi * ε := le_antisymm hr_sin (le_of_not_gt fun hlt ↦
    have hmem : ((0, 0, z) : ℝ × ℝ × ℝ) ∈ cartSlabTargetSet ε := image_cartExpEps_cartSlabSet hε ▸
      ⟨_, smul_unitTangent_mem_cartSlabSet hε θ' φ' hr_pos.le hlt, expEps_def ε θ' φ' r ▸ hexp'⟩
    not_lt_of_ge hz (mem_cartSlabTargetSet_iff.mp hmem ⟨rfl, rfl⟩))
  have hsin : Real.sin θ' ≠ 0 := fun hs0 ↦
    (by positivity : (0 : ℝ) < 2 * Real.pi * ε).ne (by rwa [hs0, abs_zero, mul_zero] at hr_eq_mul)
  have hr_div : r = 2 * Real.pi * ε / |Real.sin θ'| :=
    eq_div_of_mul_eq (abs_pos.mpr hsin).ne' hr_eq_mul
  obtain ⟨-, -, habs_z, -⟩ := conjTime_coords_and_abs_ge hε hsin (φ' : AddCircle (2 * Real.pi))
  rw [expEpsCircle_coe, ← hr_div, hexp'] at habs_z
  have hsq : 4 * Real.pi * |z| - 4 * Real.pi ^ 2 * ε ^ 2 = r ^ 2 := by
    rw [habs_z, hr_div, div_pow, sq_abs]; field_simp [hsin]; ring
  rw [hsq, Real.sqrt_sq hr_pos.le]

/-- Vertical-axis Riemannian distance on `|z| ≤ 2π ε²`: `d_ε(0, (0, 0, z)) = |z| / ε`. -/
theorem dist_heisenbergSpace_vertical_of_le {ε : ℝ} (hε : 0 < ε) {z : ℝ}
    (hz : |z| ≤ 2 * Real.pi * ε ^ 2) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (0, 0, z)) = |z| / ε := by
  rcases hz.lt_or_eq with hlt | heq
  · have h := dist_heisenbergSpace_cartExpEps_eq_sqrt_of_mem_cartSlabSet hε
      (mem_cartSlabSet_iff.mpr hlt : ((0, 0, z) : ℝ × ℝ × ℝ) ∈ cartSlabSet ε)
    rw [cartExpEps_vertical hε.ne'] at h
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hε] using h
  · rw [dist_heisenbergSpace_vertical_of_ge hε heq.symm.le, heq,
      show 4 * Real.pi * (2 * Real.pi * ε ^ 2) - 4 * Real.pi ^ 2 * ε ^ 2 =
        (2 * Real.pi * ε) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]; field_simp [hε.ne']

/-- Explicit vertical-axis Riemannian distance `d_ε(0, (0, 0, z))` for all `z ∈ ℝ`. -/
theorem dist_heisenbergSpace_vertical {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (0, 0, z)) =
      if |z| ≤ 2 * Real.pi * ε ^ 2 then |z| / ε
      else Real.sqrt (4 * Real.pi * |z| - 4 * Real.pi ^ 2 * ε ^ 2) := by
  split_ifs with hz
  · exact dist_heisenbergSpace_vertical_of_le hε hz
  · exact dist_heisenbergSpace_vertical_of_ge hε (le_of_not_ge hz)

/-! ### 3. Section 6: Time-Optimality of Geodesics and Endpoint Counterexample -/

private lemma dist_expEps_of_mul_abs_sin_lt {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hlt : t * |Real.sin θ| < 2 * Real.pi * ε) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEps ε θ φ t)) = t := by
  rw [expEps_def, dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet hε
      (smul_unitTangent_mem_cartSlabSet hε θ φ ht hlt),
    cast_symm_smul_unitTangent ε hε θ φ t, norm_smul, Real.norm_of_nonneg ht, norm_unitTangentVec,
    mul_one]

/-- Every horizontal geodesic `expEpsCircle ε 0 φ` (`θ = 0`) is globally minimizing (`t₁ ≥ 0`). -/
theorem dist_heisenbergSpace_expEpsCircle_zero_theta {ε : ℝ} (hε : 0 < ε)
    (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEpsCircle ε 0 φ t₁)) = t₁ := by
  induction φ using QuotientAddGroup.induction_on with | H φ₀ =>
  simpa only [expEpsCircle_coe] using dist_expEps_of_mul_abs_sin_lt hε 0 φ₀ ht₁
    (by rw [Real.sin_zero, abs_zero, mul_zero]; positivity)

/-- Every horizontal geodesic `expEpsCircle ε 0 φ` (`θ = 0`) is time-optimal for all `t₁ > 0`. -/
theorem isTimeOptimalTrajectory_expEpsCircle_zero_theta {ε : ℝ} (hε : 0 < ε)
    (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsTimeOptimalTrajectory ε (expEpsCircle ε 0 φ) (expControlCircle ε 0 φ)
      (expEpsCircle ε 0 φ t₁) t₁ :=
  (isTimeOptimalTrajectory_expEpsCircle_iff_dist_eq hε 0 φ ht₁).mpr
    (dist_heisenbergSpace_expEpsCircle_zero_theta hε φ ht₁.le)

private lemma sin_ne_zero_of_mem_Icc_of_ne_zero {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hθ0 : θ ≠ 0) : Real.sin θ ≠ 0 := by
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hθ.1, Real.pi_pos])).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hθ.2, Real.pi_pos])).ne'

/-- When `sin θ ≠ 0` and `t₁ ≥ 0`, `d_ε(0, Exp_ε(θ, φ, t₁)) = t₁ ↔ t₁ ≤ 2π ε / |sin θ|`. -/
theorem dist_heisenbergSpace_expEpsCircle_eq_self_iff_of_sin_ne_zero {ε θ : ℝ} (hε : 0 < ε)
    (hsin : Real.sin θ ≠ 0) (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEpsCircle ε θ φ t₁)) = t₁ ↔
      t₁ ≤ 2 * Real.pi * ε / |Real.sin θ| := by
  set t_c := 2 * Real.pi * ε / |Real.sin θ|
  have htc_pos : 0 < t_c := div_pos (by positivity) (abs_pos.mpr hsin)
  refine ⟨fun hdist ↦ ?_, fun hle ↦ ?_⟩
  · rw [← riemannianExp_unitTangentVec hε θ φ t₁] at hdist
    exact (ENNReal.ofReal_le_ofReal_iff htc_pos.le).mp ((le_cutTime_of_dist_eq ht₁ hdist).trans
      ((cutTime_le_firstConjugateTime _ (norm_unitTangentVec ε hε θ φ)).trans_eq
        (firstConjugateTime_unitTangentVec_of_sin_ne_zero hε hsin φ)))
  · induction φ using QuotientAddGroup.induction_on with | H φ₀ =>
    rw [expEpsCircle_coe]
    refine (isClosed_eq (continuous_const.dist
      ((toHeisenbergDiffeomorph ε hε).continuous.comp (contDiff_expEps ε θ φ₀).continuous))
      continuous_id).closure_subset_iff.mpr (fun s (hs : s ∈ Ico 0 t_c) ↦
        dist_expEps_of_mul_abs_sin_lt hε θ φ₀ hs.1 ((lt_div_iff₀ (abs_pos.mpr hsin)).mp hs.2)) ?_
    rw [closure_Ico htc_pos.ne]; exact ⟨ht₁, hle⟩

/-- For `θ ∈ [-π/2, π/2] \ {0}` (`t₁ ≥ 0`), `d_ε(0, Exp_ε(θ, φ, t₁)) = t₁ ↔ t₁ ≤ 2π ε / |sin θ|`. -/
theorem dist_heisenbergSpace_expEpsCircle_eq_self_iff {ε θ : ℝ} (hε : 0 < ε)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hθ0 : θ ≠ 0) (φ : AddCircle (2 * Real.pi))
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEpsCircle ε θ φ t₁)) = t₁ ↔
      t₁ ≤ 2 * Real.pi * ε / |Real.sin θ| :=
  dist_heisenbergSpace_expEpsCircle_eq_self_iff_of_sin_ne_zero hε
    (sin_ne_zero_of_mem_Icc_of_ne_zero hθ hθ0) φ ht₁

/-- Sharp half-open optimality (`θ ∈ [-π/2, π/2] \ {0}`, `t₁ > 0`):
optimal iff `t₁ ∈ (0, 2π ε / |sin θ|]`. -/
theorem isTimeOptimalTrajectory_expEpsCircle_iff {ε θ : ℝ} (hε : 0 < ε)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hθ0 : θ ≠ 0)
    (φ : AddCircle (2 * Real.pi)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsTimeOptimalTrajectory ε (expEpsCircle ε θ φ) (expControlCircle ε θ φ)
      (expEpsCircle ε θ φ t₁) t₁ ↔ t₁ ∈ Ioc 0 (2 * Real.pi * ε / |Real.sin θ|) := by
  rw [isTimeOptimalTrajectory_iff_dist_eq hε, isAdmissibleTrajectory_expEpsCircle_iff hε θ φ,
    mem_Ioc]
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨ht₁, (dist_heisenbergSpace_expEpsCircle_eq_self_iff hε hθ hθ0 φ
      ht₁.le).mp hd.symm⟩,
    fun ⟨_, hle⟩ ↦ ⟨ht₁.le, ((dist_heisenbergSpace_expEpsCircle_eq_self_iff hε hθ hθ0 φ
      ht₁.le).mpr hle).symm⟩⟩

/-- Endpoint counterexample at `ε = 1`, `θ = π/2`, `φ = 0`, `t₁ = 2π` (`2π ∉ (0, 2π)`). -/
theorem isTimeOptimalTrajectory_endpoint_counterexample :
    0 < (2 * Real.pi : ℝ) ∧
      IsTimeOptimalTrajectory 1 (expEpsCircle 1 (Real.pi / 2) 0)
        (expControlCircle 1 (Real.pi / 2) 0)
        (expEpsCircle 1 (Real.pi / 2) 0 (2 * Real.pi)) (2 * Real.pi) ∧
      (2 * Real.pi : ℝ) ∉ Ioo 0 (2 * Real.pi * 1 / |Real.sin (Real.pi / 2)|) := by
  refine ⟨Real.two_pi_pos, ?_, ?_⟩
  · rw [isTimeOptimalTrajectory_expEpsCircle_iff zero_lt_one ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by positivity) 0 Real.two_pi_pos, Real.sin_pi_div_two, abs_one, mul_one, div_one]
    exact ⟨Real.two_pi_pos, le_rfl⟩
  · rw [Real.sin_pi_div_two, abs_one, mul_one, div_one, mem_Ioo]; exact fun h ↦ lt_irrefl _ h.2

/-! ### 4. Section 7: First Caustic, Cut Time, Cut Domain, and Cut Locus -/

/-- Cut time along `unitTangentVec ε hε θ φ` when `sin θ ≠ 0`: `2π ε / |sin θ|`. -/
theorem cutTime_unitTangentVec_of_sin_ne_zero {ε θ : ℝ} (hε : 0 < ε) (hsin : Real.sin θ ≠ 0)
    (φ : AddCircle (2 * Real.pi)) : cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
      (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) =
      ENNReal.ofReal (2 * Real.pi * ε / |Real.sin θ|) := by
  have htc_pos : 0 < 2 * Real.pi * ε / |Real.sin θ| := div_pos (by positivity) (abs_pos.mpr hsin)
  refine le_antisymm ((cutTime_le_firstConjugateTime _ (norm_unitTangentVec ε hε θ φ)).trans_eq
    (firstConjugateTime_unitTangentVec_of_sin_ne_zero hε hsin φ))
    (le_cutTime_of_dist_eq htc_pos.le ?_)
  rw [riemannianExp_unitTangentVec hε θ φ]
  exact (dist_heisenbergSpace_expEpsCircle_eq_self_iff_of_sin_ne_zero hε hsin φ htc_pos.le).mpr
    le_rfl

/-- Cut time along `unitTangentVec ε hε θ φ` when `sin θ = 0` is `⊤`. -/
theorem cutTime_unitTangentVec_of_sin_eq_zero {ε θ : ℝ} (hε : 0 < ε) (hsin : Real.sin θ = 0)
    (φ : AddCircle (2 * Real.pi)) : cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
      (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]; refine le_cutTime_of_dist_eq r.coe_nonneg ?_
  rw [riemannianExp_unitTangentVec hε θ φ (r : ℝ)]
  induction φ using QuotientAddGroup.induction_on with | H φ₀ =>
  simpa only [expEpsCircle_coe] using dist_expEps_of_mul_abs_sin_lt hε θ φ₀ r.coe_nonneg
    (by rw [hsin, abs_zero, mul_zero]; positivity)

/-- Cut time along the horizontal unit tangent vector (`θ = 0`) is `⊤`. -/
@[simp] theorem cutTime_unitTangentVec_zero {ε : ℝ} (hε : 0 < ε) (φ : AddCircle (2 * Real.pi)) :
    cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
        (unitTangentVec ε hε 0 φ) = ⊤ :=
  cutTime_unitTangentVec_of_sin_eq_zero hε Real.sin_zero φ

/-- Unified `ℝ≥0∞` quotient formula `cutTime = ofReal (2π ε) / ofReal |sin θ|` for all `θ : ℝ`. -/
theorem cutTime_unitTangentVec_eq_div {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (φ : AddCircle (2 * Real.pi)) :
    cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
        (unitTangentVec ε hε θ φ) =
      ENNReal.ofReal (2 * Real.pi * ε) / ENNReal.ofReal |Real.sin θ| := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin | hsin
  · rw [cutTime_unitTangentVec_of_sin_eq_zero hε hsin φ, hsin, abs_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  · rw [cutTime_unitTangentVec_of_sin_ne_zero hε hsin φ,
      ENNReal.ofReal_div_of_pos (abs_pos.mpr hsin)]

/-- Equality `firstConjugateTime = cutTime` along every unit geodesic from the origin. -/
theorem cutTime_unitTangentVec_eq_firstConjugateTime {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    (φ : AddCircle (2 * Real.pi)) : firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
      (toHeisenberg ε hε 0) (unitTangentVec ε hε θ φ) =
      cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0)
        (unitTangentVec ε hε θ φ) :=
  (firstConjugateTime_unitTangentVec_eq_div hε θ φ).trans
    (cutTime_unitTangentVec_eq_div hε θ φ).symm

private lemma unit_tangent_cast_coords_sq {ε : ℝ} (hε : 0 < ε)
    {u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)} (hu : ‖u‖ = 1) :
    let w := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) u
    w.1 ^ 2 + w.2.1 ^ 2 + (w.2.2 / ε) ^ 2 = 1 := by
  intro w; have h : 1 = Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + (w.2.2 / ε) ^ 2) := by
    rw [← hu, ← (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm_apply_apply u,
      norm_tangentSpaceCastModel_symm_zero hε w]
  nlinarith [h, Real.sq_sqrt (by positivity : 0 ≤ w.1 ^ 2 + w.2.1 ^ 2 + (w.2.2 / ε) ^ 2)]

/-- Coordinate formula `ofReal (2π ε²) / ofReal |u₃|` for `cutTime` at `0` (`‖u‖ = 1`). -/
theorem cutTime_heisenbergSpace_zero {ε : ℝ} (hε : 0 < ε)
    {u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)} (hu : ‖u‖ = 1) :
    cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) u =
      ENNReal.ofReal (2 * Real.pi * ε ^ 2) /
        ENNReal.ofReal |(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) u).2.2| := by
  let cast₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)
  obtain ⟨θ, _, φ, hunit⟩ := exists_unitTangent_eq hε.ne' (unit_tangent_cast_coords_sq hε hu)
  have hu_eq : u = unitTangentVec ε hε θ (φ : AddCircle (2 * Real.pi)) := by
    rw [unitTangentVec_def, unitTangentCircle_coe, hunit]; exact (cast₀.symm_apply_apply u).symm
  rw [hu_eq, cutTime_unitTangentVec_eq_div,
    show |(cast₀ (unitTangentVec ε hε θ (φ : AddCircle (2 * Real.pi)))).2.2| = ε * |Real.sin θ| by
      rw [← hu_eq, ← hunit, unitTangent_snd_snd, abs_mul, abs_of_pos hε]]
  rcases eq_or_ne (Real.sin θ) 0 with hsin | hsin
  · rw [hsin, abs_zero, mul_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne',
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  · rw [← ENNReal.ofReal_div_of_pos (abs_pos.mpr hsin),
      ← ENNReal.ofReal_div_of_pos (mul_pos hε (abs_pos.mpr hsin))]
    congr 1; field_simp [hε.ne', (abs_pos.mpr hsin).ne']

private lemma ofReal_lt_slab_div_iff {ε r a : ℝ} (hε : 0 < ε) (hr : 0 < r) (ha : 0 ≤ a) :
    ENNReal.ofReal r < ENNReal.ofReal (2 * Real.pi * ε ^ 2) / ENNReal.ofReal (r⁻¹ * a) ↔
      a < 2 * Real.pi * ε ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [mul_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact ⟨fun _ ↦ by positivity, fun _ ↦ ENNReal.ofReal_lt_top⟩
  · have hden : 0 < r⁻¹ * a := mul_pos (inv_pos.mpr hr) ha_pos
    rw [← ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_lt_ofReal_iff
      (div_pos (by positivity) hden), lt_div_iff₀ hden, ← mul_assoc, mul_inv_cancel₀ hr.ne',
      one_mul]

/-- Exact identification of `cutDomain` at `0` with the open tangent slab `cartSlabSet ε`. -/
theorem cutDomain_heisenbergSpace_zero {ε : ℝ} (hε : 0 < ε) :
    cutDomain 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm '' cartSlabSet ε := by
  let cast₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)
  have hmem (w) : w ∈ cutDomain 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) ↔
      cast₀ w ∈ cartSlabSet ε := by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp only [map_zero, mem_cartSlabSet_iff, Prod.snd_zero, abs_zero]
      exact ⟨fun _ ↦ by positivity, fun _ ↦ zero_mem_cutDomain _⟩
    · have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
      have hiff : ENNReal.ofReal ‖w‖ < cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0) (‖w‖⁻¹ • w) ↔ |(cast₀ w).2.2| < 2 * Real.pi * ε ^ 2 := by
        rw [cutTime_heisenbergSpace_zero hε hu, map_smul]
        simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
        exact ofReal_lt_slab_div_iff hε hr (abs_nonneg _)
      exact ⟨fun hw ↦ mem_cartSlabSet_iff.mpr (hiff.mp (hw.resolve_left hw0)),
        fun hv ↦ Or.inr (hiff.mpr (mem_cartSlabSet_iff.mp hv))⟩
  ext w; rw [hmem]
  exact ⟨fun hw ↦ ⟨cast₀ w, hw, cast₀.symm_apply_apply w⟩,
    fun ⟨v, hv, hvw⟩ ↦ by rwa [← hvw, cast₀.apply_symm_apply]⟩

/-- Complement of `cartSlabTargetSet ε` in `ℝ³` equals `cutSetFamily ε` for `ε > 0`. -/
theorem compl_cartSlabTargetSet_eq_cutSetFamily {ε : ℝ} (hε : 0 < ε) :
    (cartSlabTargetSet ε)ᶜ = cutSetFamily ε := by
  ext q; simp only [mem_compl_iff, mem_cartSlabTargetSet_iff, mem_cutSetFamily_of_ne_zero hε.ne',
    Classical.not_imp, not_lt, and_assoc]

/-- First caustic `Conj^1_ε` from the origin: first conjugate points along unit-speed geodesics
in `HeisenbergSpace ε hε` (`TauCeti.Manifold.firstConjugateTime` + `riemannianExp`). -/
@[nolint defsWithUnderscore]
def firstCaustic (ε : ℝ) (hε : 0 < ε) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0), ‖u‖ = 1 ∧
    ∃ t : ℝ, 0 < t ∧
      ENNReal.ofReal t = firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) u ∧
      ofHeisenberg ε hε (riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
        (toHeisenberg ε hε 0) (t • u)) = q}

theorem firstCaustic_def (ε : ℝ) (hε : 0 < ε) : firstCaustic ε hε =
    {q | ∃ u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0), ‖u‖ = 1 ∧
      ∃ t : ℝ, 0 < t ∧
        ENNReal.ofReal t = firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0) u ∧
        ofHeisenberg ε hε (riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
          (toHeisenberg ε hε 0) (t • u)) = q} := by rfl

@[simp] theorem mem_firstCaustic_iff {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ} :
    q ∈ firstCaustic ε hε ↔
      ∃ u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0), ‖u‖ = 1 ∧
        ∃ t : ℝ, 0 < t ∧
          ENNReal.ofReal t = firstConjugateTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (toHeisenberg ε hε 0) u ∧
          ofHeisenberg ε hε (riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (toHeisenberg ε hε 0) (t • u)) = q := by rfl

/-- Angle-parameterized characterization of the intrinsic first caustic `firstCaustic ε hε`. -/
theorem mem_firstCaustic_iff_exists_angle {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ} :
    q ∈ firstCaustic ε hε ↔
      ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : AddCircle (2 * Real.pi),
        θ ≠ 0 ∧ expEpsCircle ε θ φ (2 * Real.pi * ε / |Real.sin θ|) = q := by
  constructor
  · rintro ⟨u, hu, t, ht_pos, ht_conj, rfl⟩
    let cast₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)
    obtain ⟨θ, hθ, φ₀, hunit⟩ := exists_unitTangent_eq hε.ne' (unit_tangent_cast_coords_sq hε hu)
    let φ : AddCircle (2 * Real.pi) := φ₀
    have hu_eq : u = unitTangentVec ε hε θ φ := by
      rw [unitTangentVec_def, unitTangentCircle_coe, hunit]
      exact (cast₀.symm_apply_apply u).symm
    have hsin : Real.sin θ ≠ 0 := by
      intro h0
      rw [hu_eq, firstConjugateTime_unitTangentVec_of_sin_eq_zero hε h0 φ] at ht_conj
      exact ENNReal.ofReal_ne_top ht_conj
    have hθ0 : θ ≠ 0 := fun h0 ↦ hsin (by rw [h0, Real.sin_zero])
    have ht_eq : t = 2 * Real.pi * ε / |Real.sin θ| := by
      rw [hu_eq, firstConjugateTime_unitTangentVec_of_sin_ne_zero hε hsin φ] at ht_conj
      exact (ENNReal.ofReal_eq_ofReal_iff ht_pos.le
        (div_nonneg (by positivity) (abs_nonneg _))).mp ht_conj
    refine ⟨θ, hθ, φ, hθ0, ?_⟩
    rw [← ht_eq, hu_eq, riemannianExp_unitTangentVec hε θ φ t, ofHeisenberg_toHeisenberg]
  · rintro ⟨θ, hθ, φ, hθ0, rfl⟩
    have hsin : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_Icc_of_ne_zero hθ hθ0
    refine ⟨unitTangentVec ε hε θ φ, norm_unitTangentVec ε hε θ φ,
      2 * Real.pi * ε / |Real.sin θ|, div_pos (by positivity) (abs_pos.mpr hsin), ?_, ?_⟩
    · exact (firstConjugateTime_unitTangentVec_of_sin_ne_zero hε hsin φ).symm
    · rw [riemannianExp_unitTangentVec hε θ φ, ofHeisenberg_toHeisenberg]

/-- Identification `firstCaustic ε hε = cutSetFamily ε = {(0, 0, z) | |z| ≥ 2π ε²}` for `ε > 0`. -/
theorem firstCaustic_eq_cutSetFamily {ε : ℝ} (hε : 0 < ε) :
    firstCaustic ε hε = cutSetFamily ε := by
  ext q; rw [mem_firstCaustic_iff_exists_angle, mem_cutSetFamily_of_ne_zero hε.ne']; constructor
  · rintro ⟨θ, hθ, φ, hθ0, rfl⟩
    obtain ⟨hc1, hc2, -, hc_ge⟩ :=
      conjTime_coords_and_abs_ge hε (sin_ne_zero_of_mem_Icc_of_ne_zero hθ hθ0) φ
    exact ⟨hc1, hc2, hc_ge⟩
  · rintro ⟨hq1, hq2, hqz⟩
    set z := q.2.2; have hq_eq : q = (0, 0, z) := Prod.ext hq1 (Prod.ext hq2 rfl)
    have hz_ne : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hqz)
    have hden_ge : Real.pi * ε ^ 2 ≤ |z| - Real.pi * ε ^ 2 := by linarith
    have hden_pos : 0 < |z| - Real.pi * ε ^ 2 := lt_of_lt_of_le (by positivity) hden_ge
    set a := Real.pi * ε ^ 2 / (|z| - Real.pi * ε ^ 2)
    have ha_pos : 0 < a := div_pos (by positivity) hden_pos
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    set u := Real.sign z * Real.sqrt a
    have hu_mem : u ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
      rw [abs_mul, abs_sign_of_ne_zero hz_ne, one_mul, abs_of_pos hsqrt_pos]
      exact Real.sqrt_le_one.mpr ((div_le_one hden_pos).mpr hden_ge))
    have hsign_u : Real.sign u * |z| = z := by
      dsimp only [u]; rcases lt_or_gt_of_ne hz_ne with hn | hp
      · rw [Real.sign_of_neg hn, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hsqrt_pos),
          abs_of_neg hn]; ring
      · rw [Real.sign_of_pos hp, one_mul, Real.sign_of_pos hsqrt_pos, abs_of_pos hp]; ring
    have hsin_θ : Real.sin (Real.arcsin u) = u := Real.sin_arcsin hu_mem.1 hu_mem.2
    have hsin_ne : Real.sin (Real.arcsin u) ≠ 0 := fun h0 ↦ hz_ne (by
      rw [hsin_θ] at h0; rw [h0, Real.sign_zero, zero_mul] at hsign_u; exact hsign_u.symm)
    refine ⟨Real.arcsin u, Real.arcsin_mem_Icc u, 0,
      fun h0 ↦ hsin_ne (by rw [h0, Real.sin_zero]), ?_⟩
    rw [expEpsCircle_conjTime hε hsin_ne 0, hq_eq]; refine Prod.ext rfl (Prod.ext rfl ?_)
    have hsin_sq : Real.sin (Real.arcsin u) ^ 2 = a := by
      rw [hsin_θ, mul_pow, ← sq_abs (Real.sign z), abs_sign_of_ne_zero hz_ne, one_pow, one_mul,
        Real.sq_sqrt ha_pos.le]
    have hmag : Real.pi * ε ^ 2 *
        ((1 + Real.sin (Real.arcsin u) ^ 2) / Real.sin (Real.arcsin u) ^ 2) = |z| := by
      rw [hsin_sq]; dsimp only [a]; field_simp [hden_pos.ne', hε.ne']; ring
    rw [hmag, hsin_θ, hsign_u]

/-- Identification `cutLocus ... 0 = toHeisenberg ε hε '' cutSetFamily ε`. -/
theorem cutLocus_heisenbergSpace_zero {ε : ℝ} (hε : 0 < ε) :
    cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) =
      toHeisenberg ε hε '' cutSetFamily ε := by
  change (riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) ''
    cutDomain 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0))ᶜ = _
  rw [cutDomain_heisenbergSpace_zero hε, ← image_comp,
    show (riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) ∘
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm) =
      toHeisenberg ε hε ∘ cartExpEps ε from funext (riemannianExp_heisenbergSpace_eq hε),
    image_comp, image_cartExpEps_cartSlabSet hε, ← (toHeisenberg ε hε).image_compl,
    compl_cartSlabTargetSet_eq_cutSetFamily hε]

/-- Coordinate cut locus `ofHeisenberg ε hε '' cutLocus ... 0` equals `cutSetFamily ε`. -/
theorem image_ofHeisenberg_cutLocus_zero {ε : ℝ} (hε : 0 < ε) :
    ofHeisenberg ε hε ''
      cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) = cutSetFamily ε := by
  rw [cutLocus_heisenbergSpace_zero hε, ← image_comp]; simp [Function.comp_def]

/-- Equality of the first caustic and the coordinate cut locus from the origin (`Conj^1 = Cut`). -/
theorem firstCaustic_eq_image_ofHeisenberg_cutLocus_zero {ε : ℝ} (hε : 0 < ε) :
    firstCaustic ε hε = ofHeisenberg ε hε ''
      cutLocus 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) :=
  (firstCaustic_eq_cutSetFamily hε).trans (image_ofHeisenberg_cutLocus_zero hε).symm

/-! ### 5. Section 9: Injectivity Radius, Conjugate Radius, and Metric Spheres -/

/-- Injectivity radius at the origin `0` of `HeisenbergSpace ε hε` equals `2π ε`. -/
theorem injectivityRadiusAt_heisenbergSpace_zero {ε : ℝ} (hε : 0 < ε) :
    injectivityRadiusAt 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (toHeisenberg ε hε 0) =
      ENNReal.ofReal (2 * Real.pi * ε) := by
  refine le_antisymm ?_ ?_
  · have hle := injectivityRadiusAt_le_cutTime (toHeisenberg ε hε 0)
      (norm_unitTangentVec ε hε (Real.pi / 2) 0)
    rwa [cutTime_unitTangentVec_of_sin_ne_zero hε (by simp [Real.sin_pi_div_two]) 0,
      Real.sin_pi_div_two, abs_one, div_one] at hle
  · rw [injectivityRadiusAt_def]; refine le_iInf fun v ↦ ?_
    have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq := unit_tangent_cast_coords_sq hε hv_norm
    set w := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) v.1
    have hw3_le : |w.2.2| ≤ ε := (div_le_one hε).mp (by
      rw [← abs_of_pos hε, ← abs_div, ← sq_le_one_iff_abs_le_one]
      nlinarith [sq_nonneg w.1, sq_nonneg w.2.1])
    rw [cutTime_heisenbergSpace_zero hε hv_norm]
    calc ENNReal.ofReal (2 * Real.pi * ε)
        = ENNReal.ofReal (2 * Real.pi * ε ^ 2) / ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_div_of_pos hε]; congr 1; field_simp [hε.ne']
      _ ≤ ENNReal.ofReal (2 * Real.pi * ε ^ 2) / ENNReal.ofReal |w.2.2| :=
          ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hw3_le) _

private lemma injectivityRadiusAt_isom_le {ε : ℝ} {hε : 0 < ε}
    (Φ : TauCeti.Isom 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)) (x : HeisenbergSpace ε hε) :
    injectivityRadiusAt 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (Φ x) ≤
      injectivityRadiusAt 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) x := by
  rw [injectivityRadiusAt_def x]; refine le_iInf fun v ↦
    (injectivityRadiusAt_le_cutTime (Φ x)
      ((Φ.norm_mfderiv x v.1).trans (mem_sphere_zero_iff_norm.mp v.2))).trans
      (le_of_not_gt fun hlt ↦ ?_)
  set b := cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) x v.1
  have hb_top : b ≠ ⊤ := ne_top_of_lt hlt
  have hb_lt : ENNReal.ofReal b.toReal <
      cutTime 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (Φ x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ x v.1) := by rwa [ENNReal.ofReal_toReal hb_top]
  obtain ⟨t', ht', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime ENNReal.toReal_nonneg hb_lt
  rw [← map_smul, Φ.riemannianExp_mfderiv x (t' • v.1),
    (TauCeti.RiemannianIsometry.instIsometryClass.isometry Φ).dist_eq] at hmin
  have ht'_pos : 0 < t' := ENNReal.toReal_nonneg.trans_lt ht'
  have hb_lt_t' : b < ENNReal.ofReal t' := by
    rw [← ENNReal.ofReal_toReal hb_top]; exact (ENNReal.ofReal_lt_ofReal_iff ht'_pos).mpr ht'
  exact not_le_of_gt hb_lt_t' (le_cutTime_of_dist_eq ht'_pos.le hmin)

private lemma injectivityRadiusAt_isom_eq {ε : ℝ} {hε : 0 < ε}
    (Φ : TauCeti.Isom 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)) (x : HeisenbergSpace ε hε) :
    injectivityRadiusAt 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (Φ x) =
      injectivityRadiusAt 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) x :=
  le_antisymm (injectivityRadiusAt_isom_le Φ x)
    (by simpa only [Φ.symm_apply_apply] using injectivityRadiusAt_isom_le Φ.symm (Φ x))

/-- Pointwise injectivity radius at every point `p` of `HeisenbergSpace ε hε` equals `2π ε`. -/
theorem injectivityRadiusAt_heisenbergSpace {ε : ℝ} (hε : 0 < ε) (p : HeisenbergSpace ε hε) :
    injectivityRadiusAt 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p =
      ENNReal.ofReal (2 * Real.pi * ε) := by
  have hp : leftMulIsometry ε hε (ofHeisenberg ε hε p) (toHeisenberg ε hε 0) = p := by
    rw [leftMulIsometry_apply, ofHeisenberg_toHeisenberg, Heisenberg.symmMul_zero,
      toHeisenberg_ofHeisenberg]
  rw [← hp, injectivityRadiusAt_isom_eq, injectivityRadiusAt_heisenbergSpace_zero hε]

/-- Global injectivity radius of `HeisenbergSpace ε hε` equals `2π ε`. -/
theorem injectivityRadius_heisenbergSpace {ε : ℝ} (hε : 0 < ε) :
    injectivityRadius 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) =
      ENNReal.ofReal (2 * Real.pi * ε) := by
  rw [injectivityRadius_def]; simp [injectivityRadiusAt_heisenbergSpace hε]

/-- Global conjugate radius of `HeisenbergSpace ε hε` equals `2π ε`. -/
theorem conjugateRadius_heisenbergSpace {ε : ℝ} (hε : 0 < ε) :
    conjugateRadius 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) =
      ENNReal.ofReal (2 * Real.pi * ε) := by
  refine le_antisymm ?_
    (injectivityRadius_heisenbergSpace hε ▸ injectivityRadius_le_conjugateRadius)
  have hle := conjugateRadius_le_firstConjugateTime (toHeisenberg ε hε 0)
    (norm_unitTangentVec ε hε (Real.pi / 2) 0)
  rwa [firstConjugateTime_unitTangentVec_of_sin_ne_zero hε (by simp [Real.sin_pi_div_two]) 0,
    Real.sin_pi_div_two, abs_one, div_one] at hle

/-- Interval `(0, 2π ε]` of positive horizons where all unit geodesics from `0` minimize. -/
theorem shortest_geodesic_times_eq_Ioc {ε : ℝ} (hε : 0 < ε) :
    {t₁ : ℝ | 0 < t₁ ∧ ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ φ : AddCircle (2 * Real.pi),
      dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEpsCircle ε θ φ t₁)) = t₁} =
      Ioc 0 (2 * Real.pi * ε) := by
  ext t₁; rw [mem_ofPred_eq, mem_Ioc]
  refine ⟨fun ⟨ht₁, hall⟩ ↦ ⟨ht₁, ?_⟩, fun ⟨ht₁, hle⟩ ↦ ⟨ht₁, fun θ hθ φ ↦ ?_⟩⟩
  · have hle := (dist_heisenbergSpace_expEpsCircle_eq_self_iff hε
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by positivity) 0 ht₁.le).mp
      (hall (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩ 0)
    rwa [Real.sin_pi_div_two, abs_one, div_one] at hle
  · rcases eq_or_ne θ 0 with rfl | hθ0
    · exact dist_heisenbergSpace_expEpsCircle_zero_theta hε φ ht₁.le
    · exact (dist_heisenbergSpace_expEpsCircle_eq_self_iff hε hθ hθ0 φ ht₁.le).mpr
        ((le_div_iff₀ (abs_pos.mpr (sin_ne_zero_of_mem_Icc_of_ne_zero hθ hθ0))).mpr
          ((mul_le_of_le_one_right ht₁.le (Real.abs_sin_le_one θ)).trans hle))

/-- Supremum characterization `r_i = 2π ε` over universally minimizing geodesic horizons. -/
theorem sSup_shortest_geodesic_radius {ε : ℝ} (hε : 0 < ε) :
    sSup {t₁ : ℝ | 0 < t₁ ∧ ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ φ : AddCircle (2 * Real.pi),
      dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEpsCircle ε θ φ t₁)) = t₁} =
      2 * Real.pi * ε := by
  rw [shortest_geodesic_times_eq_Ioc hε]; exact csSup_Ioc (by positivity)

/-- Equivalent supremum characterization `r_i = 2π ε` in terms of `IsTimeOptimalTrajectory`. -/
theorem sSup_timeOptimal_geodesic_radius {ε : ℝ} (hε : 0 < ε) :
    sSup {t₁ : ℝ | 0 < t₁ ∧ ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ φ : AddCircle (2 * Real.pi),
      IsTimeOptimalTrajectory ε (expEpsCircle ε θ φ) (expControlCircle ε θ φ)
        (expEpsCircle ε θ φ t₁) t₁} = 2 * Real.pi * ε := by
  rw [← sSup_shortest_geodesic_radius hε]; congr 1; ext t₁
  exact and_congr_right fun ht₁ ↦ forall₂_congr fun θ _ ↦ forall_congr' fun φ ↦
    isTimeOptimalTrajectory_expEpsCircle_iff_dist_eq hε θ φ ht₁

/-- Coordinate Riemannian sphere `S_ε(r) = {q ∈ ℝ³ | d_ε(0, q) = r}` centered at `0`. -/
@[nolint defsWithUnderscore]
def riemannianSphereSet (ε : ℝ) (hε : 0 < ε) (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) = r}

theorem riemannianSphereSet_def (ε : ℝ) (hε : 0 < ε) (r : ℝ) : riemannianSphereSet ε hε r =
    {q | dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) = r} := by rfl

@[simp] theorem mem_riemannianSphereSet_iff {ε : ℝ} {hε : 0 < ε} {r : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ riemannianSphereSet ε hε r ↔ dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) = r := by rfl

/-- Image of `riemannianSphereSet ε hε r` under `toHeisenberg ε hε` is `Metric.sphere`. -/
theorem image_toHeisenberg_riemannianSphereSet (ε : ℝ) (hε : 0 < ε) (r : ℝ) :
    toHeisenberg ε hε '' riemannianSphereSet ε hε r = Metric.sphere (toHeisenberg ε hε 0) r := by
  ext p; simp only [mem_image, mem_riemannianSphereSet_iff, Metric.mem_sphere]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by rw [← hqp, dist_comm]; exact hq,
    fun hp ↦ ⟨ofHeisenberg ε hε p, by rw [toHeisenberg_ofHeisenberg, dist_comm]; exact hp,
      toHeisenberg_ofHeisenberg p⟩⟩

/-- Exact identification `riemannianSphereSet ε hε r = sphereParamEps ε r` (`ε > 0`, `r > 0`). -/
theorem riemannianSphereSet_eq_sphereParamEps {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    riemannianSphereSet ε hε r = sphereParamEps ε r := by
  ext q; rw [mem_riemannianSphereSet_iff, mem_sphereParamEps_iff]
  refine ⟨fun hdist ↦ ?_, ?_⟩
  · obtain ⟨_, θ, hθ, φ, hexp, hr_sin⟩ := exists_minimizing_expEps hε
      (fun (h0 : q = 0) ↦ hr.ne (by rwa [h0, dist_self] at hdist))
    rw [hdist] at hexp hr_sin
    exact ⟨θ, hθ, (φ : AddCircle (2 * Real.pi)), hr_sin, by rw [expEpsCircle_coe]; exact hexp⟩
  · rintro ⟨θ, hθ, φ, hdom, rfl⟩
    rcases eq_or_ne θ 0 with rfl | hθ0
    · exact dist_heisenbergSpace_expEpsCircle_zero_theta hε φ hr.le
    · exact (dist_heisenbergSpace_expEpsCircle_eq_self_iff hε hθ hθ0 φ hr.le).mpr
        ((le_div_iff₀ (abs_pos.mpr (sin_ne_zero_of_mem_Icc_of_ne_zero hθ hθ0))).mpr hdom)

end Papers.arxiv_2511_20491
