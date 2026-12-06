module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagna Wiśniewska, "Two-boost problem for
   the Newtonian potential at the infinity", arXiv:2512.13373v2,
   https://arxiv.org/abs/2512.13373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13373.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hamiltonian Vector Fields, Poisson Brackets, and Radial Confinement

This module establishes the explicit coordinate formulas for the Hamiltonian vector fields and
Poisson brackets of `planarCoriolisHam` (`H₀`) and `totalHam V` (`H = H₀ - V`) on `T*ℝ²`, derives
the first and second time derivatives of the radial coordinate along a cotangent Reeb chord, and
proves the energy-angular-momentum bound and radial confinement for rotationally invariant
admissible potentials (`arXiv:2512.13373v2`).

## Main declarations

* `Papers.arxiv_2512_13373.hamVecField_totalHam`: explicit formula for `X_H` on `T*ℝ²`.
* `Papers.arxiv_2512_13373.poissonBracket_planarCoriolisHam_norm`,
  `Papers.arxiv_2512_13373.poissonBracket_totalHam_norm`,
  `Papers.arxiv_2512_13373.poissonBracket_totalHam_twice_norm`,
  `Papers.arxiv_2512_13373.poissonBracket_totalHam_angMom`: Poisson bracket identities
  `{H₀, r} = p_r`, `{H, r} = p_r`, `{H, {H, r}} = p_θ² / r³ + ∂_r V`, and `{H, p_θ} = -∂_θ V`.
* `Papers.arxiv_2512_13373.hasDerivWithinAt_norm_of_isCotangentReebChord`,
  `Papers.arxiv_2512_13373.hasDerivWithinAt_poissonBracket_norm_of_isCotangentReebChord`,
  `Papers.arxiv_2512_13373.poissonBracket_norm_eq_zero_and_twice_nonpos_of_isMaxOn`:
  first and second derivatives of `‖(v t).1‖` and necessary interior maximum conditions
  `{H, r}(v(t₁)) = 0` and `{H, {H, r}}(v(t₁)) ≤ 0`.
* `Papers.arxiv_2512_13373.lem_energy`,
  `Papers.arxiv_2512_13373.lem_energy_source_threshold`,
  `Papers.arxiv_2512_13373.lem_empty`, `Papers.arxiv_2512_13373.prop_rotBound`,
  `Papers.arxiv_2512_13373.prop_rotBound_source_threshold_counterexample`:
  energy-angular-momentum estimate, non-existence of exterior radial maxima in `{H - p_θ > 0}`,
  radial confinement `v([0, 1]) ⊆ T*B(R₁)` for rotationally invariant potentials, and genuine
  counterexample showing Proposition 2.1 (`main2.tex:177`) fails under `c > √(2 a R₁²)` when
  `0 < R₁ < 1`.

## Source correspondence

* Proposition 2.1 (`main2.tex:176-178`, proof `main2.tex:239-270`): `prop_rotBound`
* Lemma 2.2 (`main2.tex:183-211`): `lem_energy`, `lem_energy_source_threshold`
* Lemma 2.3 (`main2.tex:215-234`): `lem_empty`

## Formalization Notes

* In `main2.tex:177` (Proposition 2.1), the energy threshold is stated as `c > √(2 a R₁²)`, whereas
  the proof (`main2.tex:260`) requires `c > √(2 a R₁)`. When `0 < R₁ < 1` and
  `√(2 a R₁²) < c < √(2 a R₁)`, Proposition 2.1 fails
  (`prop_rotBound_source_threshold_counterexample`).
  Lemma 2.2 (`main2.tex:184-187`) states the same `c > √(2 a R₁²)` bound, under which its stated
  conclusion holds whenever `‖x.1‖ ∈ [R₁, c² / (2 a))` (`lem_energy_source_threshold`), although
  the proof steps (`main2.tex:198, 207`) require `c > √(2 a R₁)` for `[R₁, c² / (2 a))` to be
  non-empty. `lem_energy` and `prop_rotBound` formalize the sharp `Real.sqrt (2 * a * R₁) < c`
  bound matching `main2.tex:119, 131, 260`.
* `lem_energy`, `lem_energy_source_threshold`, `lem_empty`, and `prop_rotBound` include the
  explicit positivity assumption `0 < R₁`, matching the paper's implicit positive-radius
  convention for the ball `B(R₁)` (`main2.tex:112, 176, 192`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13373

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff ENNReal Interval

/-! ### Hamiltonian Vector Fields and Poisson Brackets on `PhaseSpace` -/

private lemma inner_planarRotVec_left (u v : Plane) :
    ⟪RabinowitzFloer.planarRotVec u, v⟫_ℝ = -⟪u, RabinowitzFloer.planarRotVec v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    RabinowitzFloer.planarRotVec_apply_zero, RabinowitzFloer.planarRotVec_apply_one, star_trivial]
  ring

private lemma inner_planarRotVec_momVec_left (p : StrongDual ℝ Plane) (q : Plane) :
    ⟪RabinowitzFloer.planarRotVec (RabinowitzFloer.planarMomVec p), q⟫_ℝ =
      RabinowitzFloer.planarMomVec p 0 * q 1 - RabinowitzFloer.planarMomVec p 1 * q 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    RabinowitzFloer.planarRotVec_apply_zero, RabinowitzFloer.planarRotVec_apply_one, star_trivial]
  ring

/-- Explicit formula for the Hamiltonian vector field `X_H` of `H(q, p) = H₀(q, p) - V(q)` at a
point where `V` is differentiable. -/
theorem hamVecField_totalHam {V : Plane → ℝ} {x : PhaseSpace} (hV : DifferentiableAt ℝ V x.1) :
    RabinowitzFloer.cotangentHamVecField (totalHam V) x =
      (RabinowitzFloer.planarMomVec x.2 - RabinowitzFloer.planarRotVec x.1,
        -InnerProductSpace.toDual ℝ Plane
          (RabinowitzFloer.planarRotVec (RabinowitzFloer.planarMomVec x.2)) + fderiv ℝ V x.1) := by
  apply RabinowitzFloer.cotangentHamVecField_eq_of_hasFDerivAt
  have hteq : totalHam V = fun y : PhaseSpace ↦ RabinowitzFloer.planarCoriolisHam y - V y.1 :=
    funext (totalHam_def V)
  rw [hteq]
  have hsub := (RabinowitzFloer.hasFDerivAt_planarCoriolisHam x).sub
    (hV.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)).hasFDerivAt)
  refine hsub.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp only [add_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    neg_add_rev, neg_neg, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, neg_apply]
  abel

private lemma hasFDerivAt_norm_fst {x : PhaseSpace} (hx : x.1 ≠ 0) :
    HasFDerivAt (fun y : PhaseSpace ↦ ‖y.1‖)
      ((‖x.1‖⁻¹ • InnerProductSpace.toDual ℝ Plane x.1).comp
        (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) x := by
  have hnorm : HasFDerivAt (fun q : Plane ↦ ‖q‖)
      (‖x.1‖⁻¹ • InnerProductSpace.toDual ℝ Plane x.1) x.1 := by
    have heq : (fun q : Plane ↦ ‖q‖) = fun q : Plane ↦ Real.sqrt ⟪q, q⟫_ℝ := by
      ext q
      rw [norm_eq_sqrt_real_inner]
    rw [heq]
    have hpos : 0 < ⟪x.1, x.1⟫_ℝ := real_inner_self_pos.mpr hx
    have hsq := ((hasFDerivAt_id x.1).inner ℝ (hasFDerivAt_id x.1)).sqrt hpos.ne'
    refine hsq.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun δq ↦ ?_
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul,
      real_inner_comm δq x.1]
    rw [← norm_eq_sqrt_real_inner]
    have hnr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hnr]
    ring
  exact hnorm.comp x (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)).hasFDerivAt

/-- `{H₀, r}(q, p) = p_r(q, p)` for `q ≠ 0`. -/
theorem poissonBracket_planarCoriolisHam_norm {x : PhaseSpace} (hx : x.1 ≠ 0) :
    RabinowitzFloer.cotangentPoissonBracket
        RabinowitzFloer.planarCoriolisHam (fun y ↦ ‖y.1‖) x =
      RabinowitzFloer.planarRadialMom x := by
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, (hasFDerivAt_norm_fst hx).fderiv,
    RabinowitzFloer.cotangentHamVecField_planarCoriolisHam]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    ContinuousLinearMap.coe_fst', InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_sub_right, RabinowitzFloer.inner_self_planarRotVec, sub_zero,
    RabinowitzFloer.planarRadialMom_def, div_eq_inv_mul]
  rw [real_inner_comm, RabinowitzFloer.planarMomVec_apply]

/-- `{H, r}(q, p) = p_r(q, p)` for `H = H₀ - V` and `q ≠ 0`. -/
theorem poissonBracket_totalHam_norm {V : Plane → ℝ} {x : PhaseSpace} (hx : x.1 ≠ 0)
    (hV : DifferentiableAt ℝ V x.1) :
    RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖) x =
      RabinowitzFloer.planarRadialMom x := by
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, (hasFDerivAt_norm_fst hx).fderiv,
    hamVecField_totalHam hV]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    ContinuousLinearMap.coe_fst', InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_sub_right, RabinowitzFloer.inner_self_planarRotVec, sub_zero,
    RabinowitzFloer.planarRadialMom_def, div_eq_inv_mul]
  rw [real_inner_comm, RabinowitzFloer.planarMomVec_apply]

private lemma hasFDerivAt_radialMom {x : PhaseSpace} (hx : x.1 ≠ 0) :
    HasFDerivAt RabinowitzFloer.planarRadialMom
      (((‖x.1‖⁻¹ • x.2 -
          (x.2 x.1 / ‖x.1‖ ^ 3) • InnerProductSpace.toDual ℝ Plane x.1).comp
          (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) +
       ((‖x.1‖⁻¹ • ContinuousLinearMap.apply ℝ ℝ x.1).comp
          (ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane)))) x := by
  have hreq : RabinowitzFloer.planarRadialMom = fun y : PhaseSpace ↦ y.2 y.1 * ‖y.1‖⁻¹ :=
    funext fun y ↦ by rw [RabinowitzFloer.planarRadialMom_def, div_eq_mul_inv]
  rw [hreq]
  have heval : HasFDerivAt (fun y : PhaseSpace ↦ y.2 y.1)
      ((x.2.comp (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) +
       ((ContinuousLinearMap.apply ℝ ℝ x.1).comp
          (ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane)))) x := by
    have hbil := (isBoundedBilinearMap_apply (𝕜 := ℝ)).hasFDerivAt (x.2, x.1)
    have hcomp := hbil.comp x
      ((ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane)).prod
        (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp
  have hnorm := hasFDerivAt_norm_fst hx
  have hinv := (hasFDerivAt_inv' (norm_ne_zero_iff.mpr hx)).comp x hnorm
  have hdiv := heval.mul hinv
  refine hdiv.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.mulLeftRight_apply, neg_apply,
    smul_eq_mul]
  have hnr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnr]
  ring

/-- `{H, {H, r}}(q, p) = p_θ² / r³ + ∂_r V(q)` for `H = H₀ - V` and `q ≠ 0`. -/
theorem poissonBracket_totalHam_twice_norm {V : Plane → ℝ} {x : PhaseSpace} (hx : x.1 ≠ 0)
    (hV : ∀ᶠ q in 𝓝 x.1, DifferentiableAt ℝ V q) :
    RabinowitzFloer.cotangentPoissonBracket (totalHam V)
        (RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖)) x =
      RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 + radialDeriv V x.1 := by
  have hev : RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖) =ᶠ[nhds x]
      RabinowitzFloer.planarRadialMom := by
    have hopen : IsOpen {y : PhaseSpace | y.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hVnhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y.1 :=
      continuous_fst.continuousAt.eventually hV
    filter_upwards [hopen.mem_nhds hx, hVnhds] with y hy hVy
    exact poissonBracket_totalHam_norm hy hVy
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hev.fderiv_eq,
    (hasFDerivAt_radialMom hx).fderiv, hamVecField_totalHam hV.self_of_nhds]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    neg_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, map_sub]
  rw [← RabinowitzFloer.planarMomVec_apply x.2 (RabinowitzFloer.planarMomVec x.2),
    ← RabinowitzFloer.planarMomVec_apply x.2 (RabinowitzFloer.planarRotVec x.1),
    RabinowitzFloer.inner_self_planarRotVec]
  have hpol := RabinowitzFloer.planarCoriolisHam_eq_polar hx
  rw [RabinowitzFloer.planarCoriolisHam_def, RabinowitzFloer.planarRadialMom_def] at hpol
  have hmom_sq : ‖x.2‖ ^ 2 =
      (x.2 x.1 / ‖x.1‖) ^ 2 + RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 2 := by
    linear_combination 2 * hpol
  have hr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialDeriv_eq_inv_norm_mul]
  calc
    ‖x.1‖⁻¹ * ⟪RabinowitzFloer.planarMomVec x.2, RabinowitzFloer.planarMomVec x.2⟫_ℝ -
        x.2 x.1 / ‖x.1‖ ^ 3 * ⟪x.1, RabinowitzFloer.planarMomVec x.2⟫_ℝ -
        (‖x.1‖⁻¹ * ⟪RabinowitzFloer.planarMomVec x.2, RabinowitzFloer.planarRotVec x.1⟫_ℝ -
          x.2 x.1 / ‖x.1‖ ^ 3 * 0) +
        ‖x.1‖⁻¹ *
          (-⟪RabinowitzFloer.planarRotVec (RabinowitzFloer.planarMomVec x.2), x.1⟫_ℝ +
            fderiv ℝ V x.1 x.1)
      = ‖x.1‖⁻¹ * (‖x.2‖ ^ 2 - (x.2 x.1 / ‖x.1‖) ^ 2) + ‖x.1‖⁻¹ * fderiv ℝ V x.1 x.1 := by
        rw [real_inner_self_eq_norm_sq, RabinowitzFloer.norm_planarMomVec, real_inner_comm,
          RabinowitzFloer.planarMomVec_apply, inner_planarRotVec_left]
        field_simp [hr]
        ring
    _ = ‖x.1‖⁻¹ * (RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 2) +
          ‖x.1‖⁻¹ * fderiv ℝ V x.1 x.1 := by
        rw [hmom_sq, add_sub_cancel_left]
    _ = RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 + ‖x.1‖⁻¹ * fderiv ℝ V x.1 x.1 := by
        field_simp [hr]

/-- `{H, p_θ}(q, p) = -∂_θ V(q)` for `H = H₀ - V`. -/
theorem poissonBracket_totalHam_angMom {V : Plane → ℝ} {x : PhaseSpace}
    (hV : DifferentiableAt ℝ V x.1) :
    RabinowitzFloer.cotangentPoissonBracket (totalHam V) RabinowitzFloer.planarAngMom x =
      -angDeriv V x.1 := by
  have hd : HasFDerivAt RabinowitzFloer.planarAngMom
      (((InnerProductSpace.toDual ℝ Plane
          (RabinowitzFloer.planarRotVec (RabinowitzFloer.planarMomVec x.2))).comp
          (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) +
       ((ContinuousLinearMap.apply ℝ ℝ (-RabinowitzFloer.planarRotVec x.1)).comp
          (ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane)))) x := by
    have h0 := RabinowitzFloer.hasFDerivAt_planarCoriolisHam x
    let hm : PhaseSpace →L[ℝ] Plane :=
      (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane))
    have hkin : HasFDerivAt (fun y : PhaseSpace ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2)
        ((InnerProductSpace.toDual ℝ Plane (RabinowitzFloer.planarMomVec x.2)).comp hm) x := by
      have heq : (fun y : PhaseSpace ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2) =
          fun y : PhaseSpace ↦ (1 / 2 : ℝ) * ⟪hm y, hm y⟫_ℝ := by
        ext y
        dsimp only [hm, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_snd']
        rw [← RabinowitzFloer.norm_planarMomVec, real_inner_self_eq_norm_sq,
          RabinowitzFloer.planarMomVec_def]
        rfl
      rw [heq]
      refine (((hm.hasFDerivAt (x := x)).inner ℝ (hm.hasFDerivAt (x := x))).const_mul
        (1 / 2 : ℝ)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun δ ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      have hmx : hm x = RabinowitzFloer.planarMomVec x.2 := by
        rw [RabinowitzFloer.planarMomVec_def]
        rfl
      rw [hmx, real_inner_comm (hm δ) (RabinowitzFloer.planarMomVec x.2)]
      ring
    have hang_eq : RabinowitzFloer.planarAngMom =
        fun y : PhaseSpace ↦ RabinowitzFloer.planarCoriolisHam y - (1 / 2 : ℝ) * ‖y.2‖ ^ 2 := by
      ext y
      rw [RabinowitzFloer.planarCoriolisHam_def]
      ring
    rw [hang_eq]
    refine (h0.sub hkin).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp only [add_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
      InnerProductSpace.toDual_apply_apply, map_sub]
    have h1 : hm δ = RabinowitzFloer.planarMomVec δ.2 := by
      rw [RabinowitzFloer.planarMomVec_def]
      rfl
    rw [h1, ← RabinowitzFloer.planarMomVec_apply,
      real_inner_comm (RabinowitzFloer.planarMomVec x.2) (RabinowitzFloer.planarMomVec δ.2),
      RabinowitzFloer.planarMomVec_apply, map_neg]
    ring
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hd.fderiv, hamVecField_totalHam hV]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    neg_apply, map_neg, InnerProductSpace.toDual_apply_apply]
  have h0 : ⟪RabinowitzFloer.planarRotVec (RabinowitzFloer.planarMomVec x.2),
      RabinowitzFloer.planarMomVec x.2⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (RabinowitzFloer.inner_self_planarRotVec _)
  rw [inner_sub_right, h0, angDeriv_def]
  ring

/-! ### Radial Derivatives and Interior Maximum Conditions along Reeb Chords -/

/-- Time derivative of `t ↦ ‖(v t).1‖` along a cotangent Reeb chord of `H` away from `q = 0`. -/
theorem hasDerivWithinAt_norm_of_isCotangentReebChord {H : PhaseSpace → ℝ} (hH : ContDiff ℝ 1 H)
    {c : ℝ} {q₀ q₁ : Plane} {v : RabinowitzFloer.CotangentW12Path Plane} {η : ℝ}
    (hv : RabinowitzFloer.IsCotangentReebChord H c q₀ q₁ v η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : (v t).1 ≠ 0) :
    HasDerivWithinAt (fun s ↦ ‖(v s).1‖)
      (η * RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v t)) (Set.Icc 0 1) t := by
  have hn := (hasFDerivAt_norm_fst hx).comp_hasDerivWithinAt t
    (RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord hH hv ht)
  refine hn.congr_deriv ?_
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, (hasFDerivAt_norm_fst hx).fderiv,
    map_smul, smul_eq_mul]

/-- Time derivative of `t ↦ {H, r}(v t)` along a cotangent Reeb chord of a `C²` Hamiltonian away
from `q = 0`. -/
theorem hasDerivWithinAt_poissonBracket_norm_of_isCotangentReebChord
    {H : PhaseSpace → ℝ} (hH : ContDiff ℝ 2 H)
    {c : ℝ} {q₀ q₁ : Plane} {v : RabinowitzFloer.CotangentW12Path Plane} {η : ℝ}
    (hv : RabinowitzFloer.IsCotangentReebChord H c q₀ q₁ v η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : (v t).1 ≠ 0) :
    HasDerivWithinAt (fun s ↦ RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v s))
      (η * RabinowitzFloer.cotangentPoissonBracket H
        (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t)) (Set.Icc 0 1) t := by
  have hcd : ContDiffAt ℝ 1 (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t) := by
    have hnorm2 : ContDiffAt ℝ 2 (fun y : PhaseSpace ↦ ‖y.1‖) (v t) :=
      (contDiff_fst (E := Plane) (F := StrongDual ℝ Plane)).contDiffAt.norm ℝ hx
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun y : PhaseSpace ↦ ‖y.1‖)) (v t) :=
      hnorm2.fderiv_right (m := 1) le_rfl
    have hX : ContDiff ℝ 1 (RabinowitzFloer.cotangentHamVecField H) := by
      rw [show RabinowitzFloer.cotangentHamVecField H =
          TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField H from
        funext (RabinowitzFloer.cotangentHamVecField_def H)]
      exact TauCeti.strongDualCotangentSymplecticForm.contDiff_hamiltonianVectorField
        (n := 1) (by simpa only [one_add_one_eq_two] using hH)
    have heq : RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) =
        fun y ↦ fderiv ℝ (fun z : PhaseSpace ↦ ‖z.1‖) y
          (RabinowitzFloer.cotangentHamVecField H y) :=
      funext (RabinowitzFloer.cotangentPoissonBracket_eq_fderiv H _)
    rw [heq]
    exact hfd.clm_apply hX.contDiffAt
  have hcomp := ((hcd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t
    (RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord (hH.of_le one_le_two) hv ht))
  refine hcomp.congr_deriv ?_
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, map_smul, smul_eq_mul]

/-- Necessary first- and second-order conditions `{H, r}(v(t₁)) = 0` and
`{H, {H, r}}(v(t₁)) ≤ 0` at an interior maximum of `t ↦ ‖(v t).1‖` exceeding `R₁`. -/
theorem poissonBracket_norm_eq_zero_and_twice_nonpos_of_isMaxOn {H : PhaseSpace → ℝ}
    (hH : ContDiff ℝ 2 H) {c : ℝ} {q₀ q₁ : Plane}
    {v : RabinowitzFloer.CotangentW12Path Plane} {η : ℝ}
    (hv : RabinowitzFloer.IsCotangentReebChord H c q₀ q₁ v η) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hq₀ : ‖q₀‖ ≤ R₁) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn (fun t ↦ ‖(v t).1‖) (Set.Icc 0 1) t₁) (hgt : R₁ < ‖(v t₁).1‖) :
    RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v t₁) = 0 ∧
      RabinowitzFloer.cotangentPoissonBracket H
        (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t₁) ≤ 0 := by
  have hH1 : ContDiff ℝ 1 H := hH.of_le one_le_two
  have hη : η ≠ 0 := by
    rintro rfl
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = v 0 := by
      intro t ht
      have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v 0 (Set.Icc 0 1) s := fun s hs ↦ by
        simpa using RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord hH1 hv hs
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := v) (f' := fun _ ↦ 0) (C := 0) hd (fun _ _ ↦ by simp)
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
      simpa [sub_eq_zero] using hmv
    have heq0 : v t₁ = v 0 := hconst t₁ (Ioo_subset_Icc_self ht₁)
    have h0 : ‖(v 0).1‖ ≤ R₁ := by
      rw [hv.left_eq]
      exact hq₀
    linarith [congrArg (fun y : PhaseSpace ↦ ‖y.1‖) heq0]
  have hx₁ : (v t₁).1 ≠ 0 := norm_ne_zero_iff.mp (hR₁.trans hgt).ne'
  have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t₁ := Icc_mem_nhds ht₁.1 ht₁.2
  have hd1 : HasDerivAt (fun t ↦ ‖(v t).1‖)
      (η * RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v t₁)) t₁ :=
    (hasDerivWithinAt_norm_of_isCotangentReebChord hH1 hv
      (Ioo_subset_Icc_self ht₁) hx₁).hasDerivAt hIcc_nhds
  have hlmax : IsLocalMax (fun t ↦ ‖(v t).1‖) t₁ := hmax.isLocalMax hIcc_nhds
  have hpb1_prod : η * RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v t₁) = 0 :=
    hlmax.hasDerivAt_eq_zero hd1
  have hpb1 : RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v t₁) = 0 :=
    (mul_eq_zero.mp hpb1_prod).resolve_left hη
  refine ⟨hpb1, ?_⟩
  by_contra hpos
  push Not at hpos
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have hprod_pos : 0 < η * (η * RabinowitzFloer.cotangentPoissonBracket H
      (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t₁)) := by
    have : η * (η * RabinowitzFloer.cotangentPoissonBracket H
        (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t₁)) =
        η ^ 2 * RabinowitzFloer.cotangentPoissonBracket H
          (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t₁) := by ring
    rw [this]
    exact mul_pos hη2 hpos
  let g : ℝ → ℝ := fun t ↦ η * RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖) (v t)
  have hgd : HasDerivAt g
      (η * (η * RabinowitzFloer.cotangentPoissonBracket H
        (RabinowitzFloer.cotangentPoissonBracket H (fun y ↦ ‖y.1‖)) (v t₁))) t₁ :=
    ((hasDerivWithinAt_poissonBracket_norm_of_isCotangentReebChord hH hv
      (Ioo_subset_Icc_self ht₁) hx₁).hasDerivAt hIcc_nhds).const_mul η
  have hgt1 : g t₁ = 0 := by simp [g, hpb1]
  have hsl := hgd.tendsto_slope_zero_right
  rw [hgt1] at hsl
  obtain ⟨ε, hε_pos, hε⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl _ hprod_pos
  have hne_ev : ∀ᶠ t in 𝓝 t₁, (v t).1 ≠ 0 :=
    (isOpen_ne.preimage (continuous_fst.comp v.continuous)).mem_nhds hx₁
  have hopen_ev : ∀ᶠ t in 𝓝 t₁, t ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht₁
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hne_ev.and hopen_ev)
  let t₂ := t₁ + min (δ / 2) (ε / 2)
  have ht₁_lt_t₂ : t₁ < t₂ := by
    have : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ_pos) (half_pos hε_pos)
    linarith
  have hdist : dist t₂ t₁ < min δ ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_lt_t₂)]
    have : t₂ - t₁ = min (δ / 2) (ε / 2) := by ring
    rw [this]
    exact lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      ((min_le_right _ _).trans_lt (half_lt_self hε_pos))
  have hsub_lt_δ : t₂ - t₁ < δ := by
    have h1 : dist t₂ t₁ < δ := hdist.trans_le (min_le_left _ _)
    rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_lt_t₂)] at h1
  have hsub_lt_ε : t₂ - t₁ < ε := by
    have h1 : dist t₂ t₁ < ε := hdist.trans_le (min_le_right _ _)
    rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_lt_t₂)] at h1
  have hsub_Icc : Set.Icc t₁ t₂ ⊆ Set.Icc 0 1 := by
    intro s hs
    have hs_dist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_sub_right hs.2 t₁).trans_lt hsub_lt_δ
    exact Ioo_subset_Icc_self (hδ hs_dist).2
  have hdiff_on : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt (fun u ↦ ‖(v u).1‖) (g s) (Set.Icc t₁ t₂) s := by
    intro s hs
    have hs_dist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_sub_right hs.2 t₁).trans_lt hsub_lt_δ
    exact (hasDerivWithinAt_norm_of_isCotangentReebChord
      hH1 hv (hsub_Icc hs) (hδ hs_dist).1).mono hsub_Icc
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ‖(v u).1‖) g
    ht₁_lt_t₂ (fun s hs ↦ (hdiff_on s hs).continuousWithinAt)
    (fun s hs ↦ (hdiff_on s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hξ_sub_pos : 0 < ξ - t₁ := sub_pos.mpr hξ_mem.1
  have hξ_dist : dist (ξ - t₁) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_sub_pos]
    exact (sub_lt_sub_right hξ_mem.2 t₁).trans hsub_lt_ε
  have hgξ : 0 < g ξ := by
    have hball := hε (x := ξ - t₁) hξ_sub_pos hξ_dist
    rw [Real.dist_eq, sub_zero, abs_lt, smul_eq_mul, add_sub_cancel] at hball
    have hpos_prod : 0 < (ξ - t₁)⁻¹ * g ξ := by linarith [hball.1]
    have hmul := mul_pos hξ_sub_pos hpos_prod
    rwa [mul_inv_cancel_left₀ hξ_sub_pos.ne'] at hmul
  have hgt_max : ‖(v t₁).1‖ < ‖(v t₂).1‖ := by
    have hmul : 0 < g ξ * (t₂ - t₁) := mul_pos hgξ (sub_pos.mpr ht₁_lt_t₂)
    rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr ht₁_lt_t₂.ne')] at hmul
    linarith
  exact hgt_max.not_ge (hmax (hsub_Icc (right_mem_Icc.mpr ht₁_lt_t₂.le)))

/-! ### Boundary and Infimum Properties of Admissible Potentials -/

/-- By continuity from `R₁ < ‖q‖`, an admissible potential satisfies `V(q) ≤ a / ‖q‖` and
`∂_r V(q) + (2 / ‖q‖) V(q) ≥ 0` on the closed exterior `‖q‖ ≥ R₁`. -/
theorem isAdmissiblePotential_le_div_and_virial_of_le {V : Plane → ℝ} {R₁ a : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) {q : Plane} (hq : R₁ ≤ ‖q‖) :
    V q ≤ a / ‖q‖ ∧ 0 ≤ radialDeriv V q + 2 / ‖q‖ * V q := by
  rw [isAdmissiblePotential_iff] at hV
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (hR₁.trans_le hq).ne'
  let seq : ℕ → Plane := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • q
  have hseq_gt : ∀ n : ℕ, R₁ < ‖seq n‖ := by
    intro n
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hpos.le]
    have h1 : 1 < 1 + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hq_pos : 0 < ‖q‖ := hR₁.trans_le hq
    nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 q) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [seq] using h1.smul (tendsto_const_nhds (x := q))
  have hV_cont : Continuous V := hV.1.continuous
  have hnorm_cont : Continuous (fun x : Plane ↦ ‖x‖) := continuous_norm
  have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have hrd_cont : ContinuousAt (radialDeriv V) q := by
    have heq : radialDeriv V = fun x : Plane ↦ ‖x‖⁻¹ * fderiv ℝ V x x :=
      funext (radialDeriv_eq_inv_norm_mul V)
    rw [heq]
    refine (hnorm_cont.continuousAt.inv₀ (norm_ne_zero_iff.mpr hq0)).mul ?_
    exact ((hV.1.of_le hle1).continuous_fderiv
      one_ne_zero).continuousAt.clm_apply continuousAt_id
  refine ⟨?_, ?_⟩
  · refine le_of_tendsto_of_tendsto (hV_cont.continuousAt.tendsto.comp hseq_tendsto)
      ((continuousAt_const.div hnorm_cont.continuousAt (norm_ne_zero_iff.mpr hq0)).tendsto.comp
        hseq_tendsto) ?_
    exact Eventually.of_forall fun n ↦ (hV.2.2.2 (seq n) (hseq_gt n)).1
  · refine ge_of_tendsto
      ((hrd_cont.add ((continuousAt_const.div hnorm_cont.continuousAt
        (norm_ne_zero_iff.mpr hq0)).mul hV_cont.continuousAt)).tendsto.comp hseq_tendsto) ?_
    exact Eventually.of_forall fun n ↦ (hV.2.2.2 (seq n) (hseq_gt n)).2

/-- An admissible potential is bounded above on `ℝ²`. -/
theorem bddAbove_range_of_isAdmissiblePotential {V : Plane → ℝ} {R₁ a : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) :
    BddAbove (Set.range V) := by
  rw [isAdmissiblePotential_iff] at hV
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Plane) R₁).bddAbove_image hV.1.continuous.continuousOn
  refine ⟨max M (a / R₁), ?_⟩
  rintro _ ⟨q, rfl⟩
  rcases le_or_gt ‖q‖ R₁ with hle | hgt
  · refine (hM ⟨q, ?_, rfl⟩).trans (le_max_left _ _)
    simp [Metric.mem_closedBall, dist_zero_right, hle]
  · have hle1 : V q ≤ a / ‖q‖ := (hV.2.2.2 q hgt).1
    have hle2 : a / ‖q‖ ≤ a / R₁ :=
      div_le_div_of_nonneg_left hV.2.2.1.le hR₁ hgt.le
    exact (hle1.trans hle2).trans (le_max_right _ _)

/-- Every value `V(q)` of an admissible potential is bounded above by `sSup (Set.range V)`. -/
theorem le_sSup_range_of_isAdmissiblePotential {V : Plane → ℝ} {R₁ a : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (q : Plane) :
    V q ≤ sSup (Set.range V) :=
  le_csSup (bddAbove_range_of_isAdmissiblePotential hR₁ hV) (Set.mem_range_self q)

/-- Every admissible potential satisfies `inf_{q ∈ ℝ²} V(q) = 0`. -/
theorem sInf_range_eq_zero_of_isAdmissiblePotential {V : Plane → ℝ} {R₁ a : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) :
    sInf (Set.range V) = 0 := by
  rw [isAdmissiblePotential_iff] at hV
  have hnonneg : ∀ y ∈ Set.range V, (0 : ℝ) ≤ y := by
    rintro _ ⟨q, rfl⟩
    exact hV.2.1 q
  have hge : 0 ≤ sInf (Set.range V) := le_csInf (Set.range_nonempty V) hnonneg
  have hle : sInf (Set.range V) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let r := max (R₁ + 1) (a / ε + 1)
    have hr_gt_R₁ : R₁ < r := by
      have : R₁ < R₁ + 1 := by linarith
      exact this.trans_le (le_max_left _ _)
    have hr_pos : 0 < r := hR₁.trans hr_gt_R₁
    have hr_gt_a : a / ε < r := by
      have : a / ε < a / ε + 1 := by linarith
      exact this.trans_le (le_max_right _ _)
    let q := polarPt r 0
    have hq_norm : ‖q‖ = r := norm_polarPt hr_pos.le 0
    have hVq : V q ≤ a / r := by
      rw [← hq_norm]
      exact (hV.2.2.2 q (hq_norm ▸ hr_gt_R₁)).1
    have har : a / r ≤ ε := by
      rw [div_le_iff₀ hr_pos]
      have hae : a < ε * r := (div_lt_iff₀' hε).mp hr_gt_a
      linarith
    have hVq' : V q ≤ ε := hVq.trans har
    exact (csInf_le ⟨0, hnonneg⟩ (Set.mem_range_self q)).trans hVq'
  exact le_antisymm hle hge

/-! ### Energy-Angular-Momentum Estimate and Radial Confinement (`main2.tex:176-270`) -/

private lemma lem_energy_pointwise {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hc_pos : 0 < c)
    {x : PhaseSpace} (hx : x ∈ (totalHam V) ⁻¹' {c})
    (hr : ‖x.1‖ ∈ Set.Ico R₁ (c ^ 2 / (2 * a))) :
    (c ^ 2 - 2 * a * ‖x.1‖) / (2 * (c + ‖x.1‖ ^ 2)) < c - RabinowitzFloer.planarAngMom x := by
  have hV_le : V x.1 ≤ a / ‖x.1‖ :=
    (isAdmissiblePotential_le_div_and_virial_of_le hR₁ hV hr.1).1
  rw [isAdmissiblePotential_iff] at hV
  have ha : 0 < a := hV.2.2.1
  have hr_ge : R₁ ≤ ‖x.1‖ := hr.1
  have hr_lt : ‖x.1‖ < c ^ 2 / (2 * a) := hr.2
  have hr_pos : 0 < ‖x.1‖ := hR₁.trans_le hr_ge
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hnum_pos : 0 < c ^ 2 - 2 * a * ‖x.1‖ := by
    have : ‖x.1‖ * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp hr_lt
    linarith
  have hden_pos : 0 < 2 * (c + ‖x.1‖ ^ 2) := by positivity
  have hHc : RabinowitzFloer.planarCoriolisHam x - V x.1 = c := by
    have hx' : totalHam V x = c := hx
    rwa [totalHam_def] at hx'
  have hpol := RabinowitzFloer.planarCoriolisHam_eq_polar hx0
  set e := c - RabinowitzFloer.planarAngMom x
  have hang_eq : RabinowitzFloer.planarAngMom x = c - e := by ring
  have he_ge : e ≥ RabinowitzFloer.planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2) - a / ‖x.1‖ := by
    have hpr2 : 0 ≤ RabinowitzFloer.planarRadialMom x ^ 2 / 2 := by positivity
    linarith
  have hquad : e ^ 2 - 2 * (c + ‖x.1‖ ^ 2) * e + (c ^ 2 - 2 * a * ‖x.1‖) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left he_ge (show (0 : ℝ) ≤ 2 * ‖x.1‖ ^ 2 by positivity)
    have hr2_ne : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    have hr_ne : ‖x.1‖ ≠ 0 := hr_pos.ne'
    have hsimp : 2 * ‖x.1‖ ^ 2 *
        (RabinowitzFloer.planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2) - a / ‖x.1‖) =
        (c - e) ^ 2 - 2 * a * ‖x.1‖ := by
      rw [hang_eq]
      field_simp [hr_ne, hr2_ne]
    linarith
  have he_pos : 0 < e := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ e ^ 2 := sq_nonneg e
    have h2 : 0 ≤ -2 * (c + ‖x.1‖ ^ 2) * e := by nlinarith
    linarith
  have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he_pos
  have hstrict : c ^ 2 - 2 * a * ‖x.1‖ < 2 * (c + ‖x.1‖ ^ 2) * e := by
    linarith
  exact (div_lt_iff₀' hden_pos).mpr hstrict

/-- Lower bound on `c - p_θ` on `H⁻¹(c)` for `‖q‖ ∈ [R₁, c² / (2 a))` and monotonicity on
`[R₁, R₂]` under the sharp energy threshold `c > √(2 a R₁)`. -/
theorem lem_energy {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hc : Real.sqrt (2 * a * R₁) < c) :
    (∀ x ∈ (totalHam V) ⁻¹' {c}, ‖x.1‖ ∈ Set.Ico R₁ (c ^ 2 / (2 * a)) →
      (c ^ 2 - 2 * a * ‖x.1‖) / (2 * (c + ‖x.1‖ ^ 2)) <
        c - RabinowitzFloer.planarAngMom x) ∧
    (∀ R₂ ∈ Set.Ioo R₁ (c ^ 2 / (2 * a)), ∀ x ∈ (totalHam V) ⁻¹' {c}, ‖x.1‖ ∈ Set.Icc R₁ R₂ →
      (c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) ≤ c - RabinowitzFloer.planarAngMom x ∧
        0 < (c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2))) := by
  have ha : 0 < a := (isAdmissiblePotential_iff V R₁ a).mp hV |>.2.2.1
  have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  refine ⟨fun x hx hr ↦ lem_energy_pointwise hR₁ hV hc_pos hx hr, ?_⟩
  intro R₂ hR₂ x hx hr
  have hR₂_pos : 0 < R₂ := hR₁.trans hR₂.1
  have hnum_pos : 0 < c ^ 2 - 2 * a * R₂ := by
    have : R₂ * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp hR₂.2
    linarith
  have hden_pos : 0 < 2 * (c + R₂ ^ 2) := by positivity
  have hpos : 0 < (c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) := div_pos hnum_pos hden_pos
  have hpt := lem_energy_pointwise hR₁ hV hc_pos hx ⟨hr.1, hr.2.trans_lt hR₂.2⟩
  have hmon : (c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) ≤
      (c ^ 2 - 2 * a * ‖x.1‖) / (2 * (c + ‖x.1‖ ^ 2)) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hr_nonneg : 0 ≤ ‖x.1‖ := norm_nonneg _
    have hdiff_nonneg : 0 ≤ R₂ - ‖x.1‖ := sub_nonneg.mpr hr.2
    have hfac_nonneg : 0 ≤ c ^ 2 * (R₂ + ‖x.1‖) + 2 * a * c - 2 * a * ‖x.1‖ * R₂ := by
      have h1 : 0 ≤ c ^ 2 * R₂ := by positivity
      have h2 : 0 ≤ ‖x.1‖ * (c ^ 2 - 2 * a * R₂) := mul_nonneg hr_nonneg hnum_pos.le
      have h3 : 0 ≤ 2 * a * c := by positivity
      linarith
    have hid : (c ^ 2 - 2 * a * ‖x.1‖) * (2 * (c + R₂ ^ 2)) -
        (c ^ 2 - 2 * a * R₂) * (2 * (c + ‖x.1‖ ^ 2)) =
        2 * (R₂ - ‖x.1‖) * (c ^ 2 * (R₂ + ‖x.1‖) + 2 * a * c - 2 * a * ‖x.1‖ * R₂) := by ring
    nlinarith
  exact ⟨hmon.trans hpt.le, hpos⟩

/-- Lower bound on `c - p_θ` on `H⁻¹(c)` under the source statement's threshold
`c > √(2 a R₁²)` whenever `‖x.1‖ ∈ [R₁, c² / (2 a))`. -/
theorem lem_energy_source_threshold {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a)
    (hc : Real.sqrt (2 * a * R₁ ^ 2) < c)
    {x : PhaseSpace} (hx : x ∈ (totalHam V) ⁻¹' {c})
    (hr : ‖x.1‖ ∈ Set.Ico R₁ (c ^ 2 / (2 * a))) :
    (c ^ 2 - 2 * a * ‖x.1‖) / (2 * (c + ‖x.1‖ ^ 2)) <
      c - RabinowitzFloer.planarAngMom x := by
  have ha : 0 < a := (isAdmissiblePotential_iff V R₁ a).mp hV |>.2.2.1
  have hR₁_lt : R₁ < c ^ 2 / (2 * a) := hr.1.trans_lt hr.2
  have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  have hc_repaired : Real.sqrt (2 * a * R₁) < c := by
    rw [Real.sqrt_lt' hc_pos]
    have : R₁ * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp hR₁_lt
    linarith
  exact (lem_energy hR₁ hV hc_repaired).1 x hx hr

/-- No point in `T*(ℝ² \ B(R₁)) ∩ {H - p_θ > 0}` can simultaneously satisfy `{H, r} = 0` and
`{H, {H, r}} ≤ 0`. -/
theorem lem_empty {V : Plane → ℝ} {R₁ a : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) :
    {x | RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖) x = 0} ∩
      {x | RabinowitzFloer.cotangentPoissonBracket (totalHam V)
        (RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖)) x ≤ 0} ∩
      {x | 0 < totalHam V x - RabinowitzFloer.planarAngMom x} ∩
      {x | R₁ < ‖x.1‖} = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨hpb1, hpb2⟩, hpos⟩, hgt⟩
  have hr_pos : 0 < ‖x.1‖ := hR₁.trans hgt
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have hV_contDiff : ContDiff ℝ ∞ V := (isAdmissiblePotential_iff V R₁ a).mp hV |>.1
  have hVdiff : DifferentiableAt ℝ V x.1 :=
    (hV_contDiff.of_le hle1).differentiable one_ne_zero x.1
  have hpr : RabinowitzFloer.planarRadialMom x = 0 := by
    rw [← poissonBracket_totalHam_norm hx0 hVdiff]
    exact hpb1
  have hpol := RabinowitzFloer.planarCoriolisHam_eq_polar hx0
  rw [hpr] at hpol
  have hvir := ((isAdmissiblePotential_iff V R₁ a).mp hV |>.2.2.2 x.1 hgt).2
  have htwice := poissonBracket_totalHam_twice_norm hx0
    (Eventually.of_forall fun q ↦
      (hV_contDiff.of_le hle1).differentiable one_ne_zero q)
  have hr_ne : ‖x.1‖ ≠ 0 := hr_pos.ne'
  have hr2_ne : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hr3_ne : ‖x.1‖ ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
  have hid : RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 + radialDeriv V x.1 =
      (2 / ‖x.1‖) * (totalHam V x - RabinowitzFloer.planarAngMom x) +
        (radialDeriv V x.1 + 2 / ‖x.1‖ * V x.1) := by
    rw [totalHam_def, hpol]
    field_simp [hr_ne, hr2_ne, hr3_ne]
    ring
  have hgt0 : 0 < RabinowitzFloer.cotangentPoissonBracket (totalHam V)
      (RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖)) x := by
    rw [htwice, hid]
    have hterm1 : 0 < (2 / ‖x.1‖) * (totalHam V x - RabinowitzFloer.planarAngMom x) :=
      mul_pos (div_pos two_pos hr_pos) hpos
    linarith
  linarith

/-- Radial confinement: if `V` is admissible and rotationally invariant outside `B(R₁)` and
`c > √(2 a R₁)`, then every Reeb chord `(v, η)` of `H = H₀ - V` at energy `c` with endpoints in
`B(R₁)` remains inside `T*B(R₁)` for all `t ∈ [0, 1]`. -/
theorem prop_rotBound {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a)
    (hrot : ∀ q : Plane, R₁ ≤ ‖q‖ → angDeriv V q = 0)
    (hc : Real.sqrt (2 * a * R₁) < c)
    {q₀ q₁ : Plane} (hq₀ : ‖q₀‖ ≤ R₁) (hq₁ : ‖q₁‖ ≤ R₁)
    {v : RabinowitzFloer.CotangentW12Path Plane} {η : ℝ}
    (hv : RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ v η) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ∈ cotangentBall R₁ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_out, ht_out, hgt_out⟩ := hnot
  rw [mem_cotangentBall_iff, not_le] at hgt_out
  obtain ⟨t₁, ht₁_Icc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp (continuous_fst.comp v.continuous)).continuousOn
  have hgt₁ : R₁ < ‖(v t₁).1‖ := hgt_out.trans_le (hmax ht_out)
  have ht₁_ne0 : t₁ ≠ 0 := by
    rintro rfl
    rw [hv.left_eq] at hgt₁
    linarith
  have ht₁_ne1 : t₁ ≠ 1 := by
    rintro rfl
    rw [hv.right_eq] at hgt₁
    linarith
  have ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₁_Icc.1 ht₁_ne0.symm, lt_of_le_of_ne ht₁_Icc.2 ht₁_ne1⟩
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have hH2 : ContDiff ℝ 2 (totalHam V) :=
    (contDiff_totalHam hV_spec.1).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨hpb1, hpb2⟩ := poissonBracket_norm_eq_zero_and_twice_nonpos_of_isMaxOn
    hH2 hv hR₁ hq₀ ht₁ hmax hgt₁
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₁ | ‖(v t).1‖ ≤ R₁}
  have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht₁_Icc.1, by rw [hv.left_eq]; exact hq₀⟩⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_norm.comp (continuous_fst.comp v.continuous))
      continuous_const)
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ne1 : t₀ ≠ t₁ := by
    intro h
    rw [h] at ht₀_mem
    linarith [ht₀_mem.2]
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne1
  have hgt_Ioc : ∀ t ∈ Set.Ioc t₀ t₁, R₁ < ‖(v t).1‖ := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact ht.1.not_ge (le_csSup hS_bdd htS)
  have ht₀_ge : R₁ ≤ ‖(v t₀).1‖ := by
    have hcont : ContinuousWithinAt (fun t ↦ ‖(v t).1‖) (Set.Ioc t₀ t₁) t₀ :=
      (continuous_norm.comp (continuous_fst.comp v.continuous)).continuousWithinAt
    have hne_bot : (𝓝[Set.Ioc t₀ t₁] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]
      infer_instance
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hcont
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hgt_Ioc t ht).le)
  have ht₀_norm : ‖(v t₀).1‖ = R₁ := le_antisymm ht₀_mem.2 ht₀_ge
  have hang_const : ∀ t ∈ Set.Icc t₀ t₁,
      RabinowitzFloer.planarAngMom (v t) = RabinowitzFloer.planarAngMom (v t₀) := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc t₀ t₁,
        HasDerivWithinAt (fun u ↦ RabinowitzFloer.planarAngMom (v u)) 0 (Set.Icc t₀ t₁) s := by
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans ht₁_Icc.2⟩
      have hang_diff : DifferentiableAt ℝ RabinowitzFloer.planarAngMom (v s) :=
        (RabinowitzFloer.contDiff_planarAngMom (n := 1)).differentiable one_ne_zero (v s)
      have hcomp := (hang_diff.hasFDerivAt.comp_hasDerivWithinAt s
        (RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord
          (hH2.of_le one_le_two) hv hs01)).mono
        (fun u (hu : u ∈ Set.Icc t₀ t₁) ↦ ⟨ht₀_mem.1.1.trans hu.1, hu.2.trans ht₁_Icc.2⟩)
      have hge_R₁ : R₁ ≤ ‖(v s).1‖ := by
        rcases hs.1.eq_or_lt with rfl | hlt
        · exact ht₀_norm.ge
        · exact (hgt_Ioc s ⟨hlt, hs.2⟩).le
      have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
      have hzero_deriv : fderiv ℝ RabinowitzFloer.planarAngMom (v s)
          (η • RabinowitzFloer.cotangentHamVecField (totalHam V) (v s)) = 0 := by
        rw [map_smul, smul_eq_mul, ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv,
          poissonBracket_totalHam_angMom
            ((hV_spec.1.of_le hle1).differentiable one_ne_zero (v s).1),
          hrot (v s).1 hge_R₁, neg_zero, mul_zero]
      rwa [hzero_deriv] at hcomp
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ RabinowitzFloer.planarAngMom (v u)) (f' := fun _ ↦ 0) (C := 0) hd
      (fun _ _ ↦ by simp) (convex_Icc t₀ t₁) (left_mem_Icc.mpr ht₀_lt.le) ht
    simpa [sub_eq_zero] using hmv
  have ha : 0 < a := hV_spec.2.2.1
  have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  have hR₁_lt : R₁ < c ^ 2 / (2 * a) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq := (Real.sqrt_lt' hc_pos).mp hc
    linarith
  have ht₀_01 : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁_Icc.2⟩
  have he_t₀ := (lem_energy hR₁ hV hc).1 (v t₀) (hv.level_eq ht₀_01)
    ⟨ht₀_norm.ge, ht₀_norm ▸ hR₁_lt⟩
  have hnum_pos : 0 < c ^ 2 - 2 * a * ‖(v t₀).1‖ := by
    rw [ht₀_norm]
    have : R₁ * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp hR₁_lt
    linarith
  have hfrac_pos : 0 < (c ^ 2 - 2 * a * ‖(v t₀).1‖) / (2 * (c + ‖(v t₀).1‖ ^ 2)) :=
    div_pos hnum_pos (by positivity)
  have hpos_t₁ : 0 < totalHam V (v t₁) - RabinowitzFloer.planarAngMom (v t₁) := by
    rw [hv.level_eq ht₁_Icc, hang_const t₁ (right_mem_Icc.mpr ht₀_lt.le)]
    exact hfrac_pos.trans he_t₀
  have hmem_empty : v t₁ ∈
      {x | RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖) x = 0} ∩
      {x | RabinowitzFloer.cotangentPoissonBracket (totalHam V)
        (RabinowitzFloer.cotangentPoissonBracket (totalHam V) (fun y ↦ ‖y.1‖)) x ≤ 0} ∩
      {x | 0 < totalHam V x - RabinowitzFloer.planarAngMom x} ∩
      {x | R₁ < ‖x.1‖} :=
    ⟨⟨⟨hpb1, hpb2⟩, hpos_t₁⟩, hgt₁⟩
  rw [lem_empty hR₁ hV] at hmem_empty
  exact hmem_empty

/-! ### Genuine Counterexample to the Literal `c > √(2 a R₁²)` Threshold of `prop:RotBound` -/

private def cePot (q : Plane) : ℝ :=
  if q = 0 then 0 else Real.smoothTransition (16 * ‖q‖ - 1) * (1 / (2 * ‖q‖ ^ 2))

private lemma cePot_eq_of_ge {q : Plane} (hq : 1 / 8 ≤ ‖q‖) :
    cePot q = 1 / (2 * ‖q‖ ^ 2) := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖q‖).ne'
  rw [cePot, ite_eq_right_iff.mpr fun h ↦ absurd h hq0,
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma cePot_contDiff : ContDiff ℝ ∞ cePot := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases lt_or_ge ‖q‖ (1 / 16) with hlt | hge
  · have hev : cePot =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : Plane | ‖y‖ < 1 / 16} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      by_cases hy0 : y = 0
      · simp [cePot, hy0]
      · simp [cePot, hy0, Real.smoothTransition.zero_of_nonpos (by linarith : 16 * ‖y‖ - 1 ≤ 0)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖q‖).ne'
    have hev : cePot =ᶠ[𝓝 q] fun y : Plane ↦
        Real.smoothTransition (16 * ‖y‖ - 1) * (2 * ⟪y, y⟫_ℝ)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hq0] with y hy
      rw [cePot, ite_eq_right_iff.mpr fun h ↦ absurd h hy, one_div, real_inner_self_eq_norm_sq]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hnorm : ContDiffAt ℝ ∞ (fun y : Plane ↦ ‖y‖) q :=
      (contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)).contDiffAt.norm ℝ hq0
    have hcut : ContDiffAt ℝ ∞ (fun y : Plane ↦ Real.smoothTransition (16 * ‖y‖ - 1)) q :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp q
        ((contDiffAt_const.mul hnorm).sub contDiffAt_const)
    have hden : ContDiffAt ℝ ∞ (fun y : Plane ↦ 2 * ⟪y, y⟫_ℝ) q :=
      contDiffAt_const.mul ((contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)).contDiffAt.inner ℝ
        (contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)).contDiffAt)
    have hne : 2 * ⟪q, q⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0))
    exact hcut.mul (hden.inv hne)

private lemma cePot_hasFDerivAt {q : Plane} (hq : 1 / 8 < ‖q‖) :
    HasFDerivAt cePot (-(‖q‖ ^ 4)⁻¹ • InnerProductSpace.toDual ℝ Plane q) q := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖q‖).ne'
  have hr_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  have hev : cePot =ᶠ[𝓝 q] fun y : Plane ↦ (2 * ⟪y, y⟫_ℝ)⁻¹ := by
    have hopen : IsOpen {y : Plane | 1 / 8 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hq] with y hy
    rw [cePot_eq_of_ge hy.le, one_div, real_inner_self_eq_norm_sq]
  have hsq : HasFDerivAt (fun y : Plane ↦ 2 * ⟪y, y⟫_ℝ)
      (4 • InnerProductSpace.toDual ℝ Plane q) q := by
    refine (((hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)).const_mul (2 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, id_eq, real_inner_comm v q, smul_eq_mul]
    ring
  have hne : 2 * ⟪q, q⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne)
  refine (((hasFDerivAt_inv' hne).comp q hsq).congr_fderiv ?_).congr_of_eventuallyEq hev
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hmul : ∀ a b c : ℝ, ContinuousLinearMap.mulLeftRight ℝ ℝ a b c = a * c * b :=
    fun _ _ _ ↦ rfl
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, hmul, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp [hr_ne]
  ring

private lemma cePot_admissible : IsAdmissiblePotential cePot (1 / 2) 1 := by
  rw [isAdmissiblePotential_iff]
  refine ⟨cePot_contDiff, fun q ↦ ?_, one_pos, fun q hq ↦ ?_⟩
  · by_cases hq0 : q = 0
    · simp [cePot, hq0]
    · rw [cePot, ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  · have hq8 : 1 / 8 < ‖q‖ := by linarith
    have hr_pos : 0 < ‖q‖ := by linarith
    have hr_ne : ‖q‖ ≠ 0 := hr_pos.ne'
    rw [cePot_eq_of_ge hq8.le]
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
    · rw [radialDeriv_eq_inv_norm_mul, (cePot_hasFDerivAt hq8).fderiv]
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      field_simp [hr_ne]
      ring_nf
      exact le_rfl

private lemma cePot_angDeriv_eq_zero {q : Plane} (hq : 1 / 2 ≤ ‖q‖) :
    angDeriv cePot q = 0 := by
  have hq8 : 1 / 8 < ‖q‖ := by linarith
  rw [angDeriv_def, (cePot_hasFDerivAt hq8).fderiv]
  simp [RabinowitzFloer.inner_self_planarRotVec]

private def ceTime (t : ℝ) : ℝ :=
  1 / 2 + (t - 1 / 2) *
    (Real.smoothTransition (16 * t + 1) * Real.smoothTransition (16 * (1 - t) + 1))

private lemma ceTime_contDiff : ContDiff ℝ ∞ ceTime := by
  have heq : ceTime = fun t : ℝ ↦ 1 / 2 + (t - 1 / 2) *
      (Real.smoothTransition (16 * t + 1) * Real.smoothTransition (16 * (1 - t) + 1)) := rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (16 * t + 1)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (16 * (1 - t) + 1)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const)
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul (h1.mul h2))

private lemma ceTime_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ceTime t = t := by
  rw [ceTime, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2])]
  ring

private lemma ceTime_abs_sub_lt (t : ℝ) : |ceTime t - 1 / 2| < 9 / 16 := by
  rw [ceTime, add_sub_cancel_left]
  by_cases h1 : 16 * t + 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul, mul_zero, abs_zero]
    norm_num
  · by_cases h2 : 16 * (1 - t) + 1 ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero, mul_zero, abs_zero]
      norm_num
    · push Not at h1 h2
      have hnonneg : 0 ≤ Real.smoothTransition (16 * t + 1) *
          Real.smoothTransition (16 * (1 - t) + 1) :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hle1 : Real.smoothTransition (16 * t + 1) *
          Real.smoothTransition (16 * (1 - t) + 1) ≤ 1 := by
        have ha0 := Real.smoothTransition.nonneg (16 * t + 1)
        have ha1 := Real.smoothTransition.le_one (16 * t + 1)
        have hb0 := Real.smoothTransition.nonneg (16 * (1 - t) + 1)
        have hb1 := Real.smoothTransition.le_one (16 * (1 - t) + 1)
        nlinarith
      rw [abs_mul, abs_of_nonneg hnonneg]
      have habs : |t - 1 / 2| < 9 / 16 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (t - 1 / 2)]

private def ceU (s : ℝ) : ℝ := 25 / 36 - 16 / 9 * (s - 1 / 2) ^ 2

private def ceR (s : ℝ) : ℝ := Real.sqrt (ceU s)

private def cePr (s : ℝ) : ℝ := -(8 / 13) * (s - 1 / 2) / ceR s

private def ceTheta (s : ℝ) : ℝ :=
  -(26 / 9) * s -
    (6 / 5) * (Real.log (1 + 8 / 5 * (s - 1 / 2)) - Real.log (1 - 8 / 5 * (s - 1 / 2)))

private def ceGamma0 (s : ℝ) : PhaseSpace :=
  polarPhasePt (ceR s) (ceTheta s) (cePr s) (12 / 13)

private def ceGamma (t : ℝ) : PhaseSpace :=
  ceGamma0 (ceTime t)

private lemma ce_bounds_of_abs_lt {s : ℝ} (hs : |s - 1 / 2| < 9 / 16) :
    19 / 144 < ceU s ∧ 0 < ceR s ∧ ceR s ^ 2 = ceU s ∧
      1 / 10 < 1 + 8 / 5 * (s - 1 / 2) ∧ 1 / 10 < 1 - 8 / 5 * (s - 1 / 2) := by
  have habs := abs_lt.mp hs
  have hsq : (s - 1 / 2) ^ 2 < (9 / 16 : ℝ) ^ 2 := by nlinarith
  have hU : 19 / 144 < ceU s := by
    rw [ceU]
    linarith
  have hR_pos : 0 < ceR s := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : ceR s ^ 2 = ceU s := Real.sq_sqrt (by linarith)
  exact ⟨hU, hR_pos, hR_sq, by linarith, by linarith⟩

private lemma ceR_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ ceR s := by
  have hU_ge : 1 / 4 ≤ ceU s := by
    have hsq : (s - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    rw [ceU]
    linarith
  calc
    (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ = Real.sqrt (1 / 4) := by norm_num
    _ ≤ Real.sqrt (ceU s) := Real.sqrt_le_sqrt hU_ge

private lemma ceGamma_contDiff : ContDiff ℝ 1 ceGamma := by
  have hU_cd : ContDiff ℝ 1 (fun t : ℝ ↦ ceU (ceTime t)) :=
    contDiff_const.sub (contDiff_const.mul ((ceTime_contDiff.sub contDiff_const).pow 2 |>.of_le
      (by simp)))
  have hU_ne : ∀ t : ℝ, ceU (ceTime t) ≠ 0 := fun t ↦ by
    linarith [(ce_bounds_of_abs_lt (ceTime_abs_sub_lt t)).1]
  have hR_cd : ContDiff ℝ 1 (fun t : ℝ ↦ ceR (ceTime t)) :=
    ContDiff.sqrt hU_cd hU_ne
  have hR_ne : ∀ t : ℝ, ceR (ceTime t) ≠ 0 := fun t ↦
    (ce_bounds_of_abs_lt (ceTime_abs_sub_lt t)).2.1.ne'
  have ha_cd : ContDiff ℝ 1 (fun t : ℝ ↦ 1 + 8 / 5 * (ceTime t - 1 / 2)) :=
    contDiff_const.add (contDiff_const.mul ((ceTime_contDiff.of_le (by simp)).sub contDiff_const))
  have hb_cd : ContDiff ℝ 1 (fun t : ℝ ↦ 1 - 8 / 5 * (ceTime t - 1 / 2)) :=
    contDiff_const.sub (contDiff_const.mul ((ceTime_contDiff.of_le (by simp)).sub contDiff_const))
  have ha_ne : ∀ t : ℝ, 1 + 8 / 5 * (ceTime t - 1 / 2) ≠ 0 := fun t ↦ by
    linarith [(ce_bounds_of_abs_lt (ceTime_abs_sub_lt t)).2.2.2.1]
  have hb_ne : ∀ t : ℝ, 1 - 8 / 5 * (ceTime t - 1 / 2) ≠ 0 := fun t ↦ by
    linarith [(ce_bounds_of_abs_lt (ceTime_abs_sub_lt t)).2.2.2.2]
  have hTh_cd : ContDiff ℝ 1 (fun t : ℝ ↦ ceTheta (ceTime t)) :=
    (contDiff_const.mul (ceTime_contDiff.of_le (by simp))).sub
      (contDiff_const.mul ((ha_cd.log ha_ne).sub (hb_cd.log hb_ne)))
  have hPr_cd : ContDiff ℝ 1 (fun t : ℝ ↦ cePr (ceTime t)) :=
    (contDiff_const.mul ((ceTime_contDiff.of_le (by simp)).sub contDiff_const)).div hR_cd hR_ne
  have hcos_cd : ContDiff ℝ 1 (fun t : ℝ ↦ Real.cos (ceTheta (ceTime t))) := hTh_cd.cos
  have hsin_cd : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sin (ceTheta (ceTime t))) := hTh_cd.sin
  have hmk : ∀ (f g : ℝ → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ContDiff ℝ 1 (fun t ↦ mkPlane (f t) (g t)) := by
    intro f g hf hg
    have heq : (fun t ↦ mkPlane (f t) (g t)) =
        (fun t ↦ f t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          fun t ↦ g t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext t i
      simp [mkPlane_def]
    rw [heq]
    exact (hf.smul contDiff_const).add (hg.smul contDiff_const)
  have hfst : ContDiff ℝ 1 (fun t : ℝ ↦ (ceGamma t).1) := by
    have heq : (fun t : ℝ ↦ (ceGamma t).1) = fun t ↦
        mkPlane (ceR (ceTime t) * Real.cos (ceTheta (ceTime t)))
          (ceR (ceTime t) * Real.sin (ceTheta (ceTime t))) := by
      funext t
      rw [ceGamma, ceGamma0, polarPhasePt_fst, polarPt_def]
    rw [heq]
    exact hmk _ _ (hR_cd.mul hcos_cd) (hR_cd.mul hsin_cd)
  have hpv : ContDiff ℝ 1 (fun t : ℝ ↦
      mkPlane
        (cePr (ceTime t) * Real.cos (ceTheta (ceTime t)) +
          ((12 / 13 : ℝ) / ceR (ceTime t)) * Real.sin (ceTheta (ceTime t)))
        (cePr (ceTime t) * Real.sin (ceTheta (ceTime t)) -
          ((12 / 13 : ℝ) / ceR (ceTime t)) * Real.cos (ceTheta (ceTime t)))) :=
    hmk _ _
      ((hPr_cd.mul hcos_cd).add ((contDiff_const.div hR_cd hR_ne).mul hsin_cd))
      ((hPr_cd.mul hsin_cd).sub ((contDiff_const.div hR_cd hR_ne).mul hcos_cd))
  have hsnd : ContDiff ℝ 1 (fun t : ℝ ↦ (ceGamma t).2) := by
    have heq : (fun t : ℝ ↦ (ceGamma t).2) = fun t ↦ InnerProductSpace.toDual ℝ Plane
        (mkPlane
          (cePr (ceTime t) * Real.cos (ceTheta (ceTime t)) +
            ((12 / 13 : ℝ) / ceR (ceTime t)) * Real.sin (ceTheta (ceTime t)))
          (cePr (ceTime t) * Real.sin (ceTheta (ceTime t)) -
            ((12 / 13 : ℝ) / ceR (ceTime t)) * Real.cos (ceTheta (ceTime t)))) := by
      funext t
      rw [ceGamma, ceGamma0, polarPhasePt_snd]
    rw [heq]
    exact
      (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        hpv
  exact hfst.prodMk hsnd

private lemma ceR_hasDerivAt {s : ℝ} (hs : |s - 1 / 2| < 9 / 16) :
    HasDerivAt ceR ((26 / 9) * cePr s) s := by
  obtain ⟨hU, hR_pos, _, _, _⟩ := ce_bounds_of_abs_lt hs
  have hdU : HasDerivAt ceU (-(32 / 9) * (s - 1 / 2)) s := by
    have hpow : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2) (2 * (s - 1 / 2) ^ 1 * 1) s :=
      ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 2
    have h := (hasDerivAt_const s (25 / 36 : ℝ)).sub (hpow.const_mul (16 / 9 : ℝ))
    refine h.congr_deriv ?_
    ring
  have hdR := hdU.sqrt (by linarith)
  refine hdR.congr_deriv ?_
  have hr_ne : ceR s ≠ 0 := hR_pos.ne'
  rw [cePr, ceR]
  field_simp [hr_ne]
  ring

private lemma cePr_hasDerivAt {s : ℝ} (hs : |s - 1 / 2| < 9 / 16) :
    HasDerivAt cePr ((26 / 9) * ((12 / 13) ^ 2 / ceR s ^ 3 - 1 / ceR s ^ 3)) s := by
  obtain ⟨_, hR_pos, hR_sq, _, _⟩ := ce_bounds_of_abs_lt hs
  have hr_ne : ceR s ≠ 0 := hR_pos.ne'
  have hdnum : HasDerivAt (fun x : ℝ ↦ -(8 / 13 : ℝ) * (x - 1 / 2)) (-(8 / 13)) s := by
    have h := ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).const_mul (-(8 / 13 : ℝ))
    refine h.congr_deriv ?_
    ring
  have hd := hdnum.div (ceR_hasDerivAt hs) hr_ne
  refine hd.congr_deriv ?_
  rw [cePr]
  field_simp [hr_ne]
  rw [hR_sq, ceU]
  ring

private lemma ceTheta_hasDerivAt {s : ℝ} (hs : |s - 1 / 2| < 9 / 16) :
    HasDerivAt ceTheta (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1)) s := by
  obtain ⟨_, hR_pos, hR_sq, ha_gt, hb_gt⟩ := ce_bounds_of_abs_lt hs
  have hr_ne : ceR s ≠ 0 := hR_pos.ne'
  have ha_ne : 1 + 8 / 5 * (s - 1 / 2) ≠ 0 := by linarith
  have hb_ne : 1 - 8 / 5 * (s - 1 / 2) ≠ 0 := by linarith
  have hda : HasDerivAt (fun x : ℝ ↦ 1 + 8 / 5 * (x - 1 / 2)) (8 / 5) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).add
      (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).const_mul (8 / 5 : ℝ))
    exact h.congr_deriv (by ring)
  have hdb : HasDerivAt (fun x : ℝ ↦ 1 - 8 / 5 * (x - 1 / 2)) (-(8 / 5)) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub
      (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).const_mul (8 / 5 : ℝ))
    exact h.congr_deriv (by ring)
  have hlog := ((Real.hasDerivAt_log ha_ne).comp s hda).sub
    ((Real.hasDerivAt_log hb_ne).comp s hdb)
  have hlin : HasDerivAt (fun x : ℝ ↦ -(26 / 9 : ℝ) * x) (-(26 / 9)) s :=
    ((hasDerivAt_id s).const_mul (-(26 / 9 : ℝ))).congr_deriv (by ring)
  have hfull := hlin.sub (hlog.const_mul (6 / 5 : ℝ))
  refine hfull.congr_deriv ?_
  have hprod : (1 + 8 / 5 * (s - 1 / 2)) * (1 - 8 / 5 * (s - 1 / 2)) =
      (36 / 25 : ℝ) * ceR s ^ 2 := by
    rw [hR_sq, ceU]
    ring
  have hsum : (1 + 8 / 5 * (s - 1 / 2))⁻¹ * (8 / 5) -
      (1 - 8 / 5 * (s - 1 / 2))⁻¹ * -(8 / 5) = (20 / 9 : ℝ) / ceR s ^ 2 := by
    let A := 1 + 8 / 5 * (s - 1 / 2)
    let B := 1 - 8 / 5 * (s - 1 / 2)
    have hAB : A * B ≠ 0 := mul_ne_zero ha_ne hb_ne
    have h1 : (A⁻¹ * (8 / 5) - B⁻¹ * -(8 / 5)) * (A * B) = 16 / 5 := by
      rw [sub_mul]
      have hA : A⁻¹ * (8 / 5) * (A * B) = (8 / 5) * B := by
        calc
          A⁻¹ * (8 / 5) * (A * B) = (A⁻¹ * A) * ((8 / 5) * B) := by ring
          _ = 1 * ((8 / 5) * B) := by rw [inv_mul_cancel₀ ha_ne]
          _ = (8 / 5) * B := one_mul _
      have hB : B⁻¹ * -(8 / 5) * (A * B) = -((8 / 5) * A) := by
        calc
          B⁻¹ * -(8 / 5) * (A * B) = (B⁻¹ * B) * (-(8 / 5) * A) := by ring
          _ = 1 * (-(8 / 5) * A) := by rw [inv_mul_cancel₀ hb_ne]
          _ = -((8 / 5) * A) := by ring
      rw [hA, hB]
      dsimp only [A, B]
      ring
    have hdiv : A⁻¹ * (8 / 5) - B⁻¹ * -(8 / 5) = (16 / 5) / (A * B) :=
      eq_div_of_mul_eq hAB h1
    change A⁻¹ * (8 / 5) - B⁻¹ * -(8 / 5) = _
    rw [hdiv]
    change (16 / 5 : ℝ) / ((1 + 8 / 5 * (s - 1 / 2)) * (1 - 8 / 5 * (s - 1 / 2))) = _
    rw [hprod]
    field_simp [hr_ne]
    ring
  rw [hsum]
  ring

private lemma ceGamma0_hasDerivAt {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ceGamma0
      ((26 / 9 : ℝ) • RabinowitzFloer.cotangentHamVecField (totalHam cePot) (ceGamma0 s)) s := by
  have habs : |s - 1 / 2| < 9 / 16 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨_, hR_pos, _, _, _⟩ := ce_bounds_of_abs_lt habs
  have hr_ge : 1 / 2 ≤ ceR s := ceR_mem_Icc (Ioo_subset_Icc_self hs)
  have hr_ne : ceR s ≠ 0 := hR_pos.ne'
  have hdR := ceR_hasDerivAt habs
  have hdPr := cePr_hasDerivAt habs
  have hdTh := ceTheta_hasDerivAt habs
  have hdcos : HasDerivAt (fun x ↦ Real.cos (ceTheta x))
      (-Real.sin (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))) s :=
    (Real.hasDerivAt_cos (ceTheta s)).comp s hdTh
  have hdsin : HasDerivAt (fun x ↦ Real.sin (ceTheta x))
      (Real.cos (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))) s :=
    (Real.hasDerivAt_sin (ceTheta s)).comp s hdTh
  have hdq0 := hdR.mul hdcos
  have hdq1 := hdR.mul hdsin
  have hdinr : HasDerivAt (fun x ↦ (12 / 13 : ℝ) / ceR x)
      ((-(12 / 13) * ((26 / 9) * cePr s)) / ceR s ^ 2) s := by
    have h := (hasDerivAt_const s (12 / 13 : ℝ)).div hdR hr_ne
    refine h.congr_deriv ?_
    ring
  have hdp0 := (hdPr.mul hdcos).add (hdinr.mul hdsin)
  have hdp1 := (hdPr.mul hdsin).sub (hdinr.mul hdcos)
  let e0 : Plane := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Plane := EuclideanSpace.single (1 : Fin 2) 1
  have hfst : HasDerivAt (fun x ↦ (ceGamma0 x).1)
      (mkPlane
        (((26 / 9) * cePr s) * Real.cos (ceTheta s) +
          ceR s * (-Real.sin (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))))
        (((26 / 9) * cePr s) * Real.sin (ceTheta s) +
          ceR s * (Real.cos (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))))) s := by
    have heq : (fun x ↦ (ceGamma0 x).1) =
        fun x ↦ (ceR x * Real.cos (ceTheta x)) • e0 + (ceR x * Real.sin (ceTheta x)) • e1 := by
      funext x
      rw [ceGamma0, polarPhasePt_fst, polarPt_def, mkPlane_def]
    rw [heq, mkPlane_def]
    exact (hdq0.smul_const e0).add (hdq1.smul_const e1)
  let toDualL := (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap
  have hsnd : HasDerivAt (fun x ↦ (ceGamma0 x).2)
      (InnerProductSpace.toDual ℝ Plane (mkPlane
        (((26 / 9) * ((12 / 13) ^ 2 / ceR s ^ 3 - 1 / ceR s ^ 3)) * Real.cos (ceTheta s) +
          cePr s * (-Real.sin (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))) +
          (((-(12 / 13) * ((26 / 9) * cePr s)) / ceR s ^ 2) * Real.sin (ceTheta s) +
            ((12 / 13) / ceR s) *
              (Real.cos (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1)))))
        (((26 / 9) * ((12 / 13) ^ 2 / ceR s ^ 3 - 1 / ceR s ^ 3)) * Real.sin (ceTheta s) +
          cePr s * (Real.cos (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))) -
          (((-(12 / 13) * ((26 / 9) * cePr s)) / ceR s ^ 2) * Real.cos (ceTheta s) +
            ((12 / 13) / ceR s) *
              (-Real.sin (ceTheta s) * (-(26 / 9) * ((12 / 13) / ceR s ^ 2 + 1))))))) s := by
    have heq : (fun x ↦ (ceGamma0 x).2) = fun x ↦ toDualL
        ((cePr x * Real.cos (ceTheta x) + ((12 / 13 : ℝ) / ceR x) * Real.sin (ceTheta x)) • e0 +
          (cePr x * Real.sin (ceTheta x) -
            ((12 / 13 : ℝ) / ceR x) * Real.cos (ceTheta x)) • e1) := by
      funext x
      rw [ceGamma0, polarPhasePt_snd, mkPlane_def]
      rfl
    rw [heq, mkPlane_def]
    exact toDualL.hasFDerivAt.comp_hasDerivAt s ((hdp0.smul_const e0).add (hdp1.smul_const e1))
  refine (HasFDerivAt.hasDerivAt (hfst.prodMk hsnd)).congr_deriv ?_
  have hq_norm : ‖(ceGamma0 s).1‖ = ceR s := by
    rw [ceGamma0, polarPhasePt_fst, norm_polarPt hR_pos.le]
  have hq8 : 1 / 8 < ‖(ceGamma0 s).1‖ := by
    rw [hq_norm]
    linarith
  have hX := hamVecField_totalHam (cePot_hasFDerivAt hq8).differentiableAt
  rw [hX, (cePot_hasFDerivAt hq8).fderiv]
  have plane_ext : ∀ u v : Plane, u 0 = v 0 → u 1 = v 1 → u = v := fun u v h0 h1 ↦ by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  refine Prod.ext ?_ ?_
  · refine plane_ext _ _ ?_ ?_
    · simp only [Prod.smul_fst, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ceGamma0, polarPhasePt_fst, polarPhasePt_snd, RabinowitzFloer.planarMomVec_toDual,
        RabinowitzFloer.planarRotVec_apply_zero, polarPt_apply_one, mkPlane_apply_zero]
      field_simp [hr_ne]; ring
    · simp only [Prod.smul_fst, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ceGamma0, polarPhasePt_fst, polarPhasePt_snd, RabinowitzFloer.planarMomVec_toDual,
        RabinowitzFloer.planarRotVec_apply_one, polarPt_apply_zero, mkPlane_apply_one]
      field_simp [hr_ne]; ring
  · apply (InnerProductSpace.toDual ℝ Plane).symm.injective
    refine plane_ext _ _ ?_ ?_
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, Prod.smul_snd, map_smul, map_add, map_neg,
        LinearIsometryEquiv.symm_apply_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
        smul_eq_mul, ceGamma0, polarPhasePt_fst, polarPhasePt_snd,
        RabinowitzFloer.planarMomVec_toDual, RabinowitzFloer.planarRotVec_apply_zero,
        polarPt_apply_zero, mkPlane_apply_zero, mkPlane_apply_one, norm_polarPt hR_pos.le]
      field_simp [hr_ne]; ring
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, Prod.smul_snd, map_smul, map_add, map_neg,
        LinearIsometryEquiv.symm_apply_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
        smul_eq_mul, ceGamma0, polarPhasePt_fst, polarPhasePt_snd,
        RabinowitzFloer.planarMomVec_toDual, RabinowitzFloer.planarRotVec_apply_one,
        polarPt_apply_one, mkPlane_apply_zero, mkPlane_apply_one, norm_polarPt hR_pos.le]
      field_simp [hr_ne]; ring

/-- Counterexample showing that the literal energy threshold `c > √(2 a R₁²)` of Proposition 2.1
(`main2.tex:177`) fails when `0 < R₁ < 1`: for `R₁ = 1 / 2`, `a = 1`, `c = 138 / 169`, `V = cePot`,
and `η = 26 / 9`, a smooth admissible rotationally invariant Reeb chord starts and ends on `∂B(R₁)`
and reaches `‖v(1 / 2).1‖ = 5 / 6 > 1 / 2`. -/
theorem prop_rotBound_source_threshold_counterexample :
    ∃ (V : Plane → ℝ) (R₁ a c : ℝ) (q₀ q₁ : Plane)
      (v : RabinowitzFloer.CotangentW12Path Plane) (η : ℝ),
      0 < R₁ ∧ IsAdmissiblePotential V R₁ a ∧
      (∀ q : Plane, R₁ ≤ ‖q‖ → angDeriv V q = 0) ∧
      Real.sqrt (2 * a * R₁ ^ 2) < c ∧
      ‖q₀‖ ≤ R₁ ∧ ‖q₁‖ ≤ R₁ ∧
      RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ v η ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, v t ∉ cotangentBall R₁ := by
  let v := RabinowitzFloer.CotangentW12Path.ofSmooth ceGamma ceGamma_contDiff
  let q₀ := (ceGamma0 0).1
  let q₁ := (ceGamma0 1).1
  refine ⟨cePot, 1 / 2, 1, 138 / 169, q₀, q₁, v, 26 / 9,
    by norm_num, cePot_admissible, fun _ hq ↦ cePot_angDeriv_eq_zero hq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · have hR0 : ceR 0 = 1 / 2 := by
      have hU0 : ceU 0 = (1 / 2 : ℝ) ^ 2 := by rw [ceU]; norm_num
      rw [ceR, hU0, Real.sqrt_sq (by norm_num)]
    simp [q₀, ceGamma0, hR0, norm_polarPt]
  · have hR1 : ceR 1 = 1 / 2 := by
      have hU1 : ceU 1 = (1 / 2 : ℝ) ^ 2 := by rw [ceU]; norm_num
      rw [ceR, hU1, Real.sqrt_sq (by norm_num)]
    simp [q₁, ceGamma0, hR1, norm_polarPt]
  · rw [RabinowitzFloer.isCotangentReebChord_iff]
    have hv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = ceGamma0 t := fun t ht ↦ by
      rw [RabinowitzFloer.CotangentW12Path.ofSmooth_apply _ _ ht, ceGamma,
        ceTime_eq_of_mem_Icc ht]
    refine ⟨?_, ?_, fun t ht ↦ ?_, ?_⟩
    · rw [hv_eq 0 (left_mem_Icc.mpr zero_le_one)]
    · rw [hv_eq 1 (right_mem_Icc.mpr zero_le_one)]
    · rw [hv_eq t ht, totalHam_def, ceGamma0]
      have habs : |t - 1 / 2| < 9 / 16 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨_, hR_pos, hR_sq, _, _⟩ := ce_bounds_of_abs_lt habs
      have hnorm : ‖(polarPhasePt (ceR t) (ceTheta t) (cePr t) (12 / 13)).1‖ = ceR t := by
        rw [polarPhasePt_fst, norm_polarPt hR_pos.le]
      have hr8 : 1 / 8 ≤ ‖(polarPhasePt (ceR t) (ceTheta t) (cePr t) (12 / 13)).1‖ := by
        rw [hnorm]
        linarith [ceR_mem_Icc ht]
      rw [planarCoriolisHam_polarPhasePt hR_pos, cePot_eq_of_ge hr8, hnorm, cePr]
      have hr_ne : ceR t ≠ 0 := hR_pos.ne'
      have hU_ne : ceU t ≠ 0 := by linarith [(ce_bounds_of_abs_lt habs).1]
      have hsplit : (-(8 / 13 : ℝ) * (t - 1 / 2) / ceR t) ^ 2 / 2 +
          (12 / 13) ^ 2 / (2 * ceR t ^ 2) + 12 / 13 - 1 / (2 * ceR t ^ 2) =
          ((-(8 / 13 : ℝ) * (t - 1 / 2)) ^ 2 / 2 + (12 / 13) ^ 2 / 2 - 1 / 2) / ceR t ^ 2 +
            12 / 13 := by
        field_simp [hr_ne]
        ring
      rw [hsplit, hR_sq]
      have htop : (-(8 / 13 : ℝ) * (t - 1 / 2)) ^ 2 / 2 + (12 / 13) ^ 2 / 2 - 1 / 2 =
          -(18 / 169 : ℝ) * ceU t := by
        rw [ceU]
        ring
      rw [htop, mul_div_cancel_right₀ _ hU_ne]
      ring
    · have hXcont : Continuous (fun t ↦
          (26 / 9 : ℝ) • RabinowitzFloer.cotangentHamVecField (totalHam cePot) (v t)) := by
        have hH1 : ContDiff ℝ 1 (totalHam cePot) :=
          (contDiff_totalHam cePot_contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
        have hXc : Continuous (RabinowitzFloer.cotangentHamVecField (totalHam cePot)) := by
          rw [show RabinowitzFloer.cotangentHamVecField (totalHam cePot) =
              TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField (totalHam cePot)
              from funext (RabinowitzFloer.cotangentHamVecField_def _)]
          exact (TauCeti.strongDualCotangentSymplecticForm.contDiff_hamiltonianVectorField
            (n := 0) (by simpa using hH1)).continuous
        exact (hXc.comp v.continuous).const_smul (26 / 9 : ℝ)
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (v.continuous.locallyIntegrable.locallyIntegrableOn (Set.Ioo (0 : ℝ) 1))
        (hXcont.locallyIntegrable.locallyIntegrableOn (Set.Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
      have hev : v =ᶠ[𝓝 t] ceGamma0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hv_eq s (Ioo_subset_Icc_self hs)
      have hdt := ((ceGamma0_hasDerivAt ht).congr_of_eventuallyEq hev).congr_deriv
        (by rw [(hv_eq t (Ioo_subset_Icc_self ht)).symm])
      simpa using hdt.hasFDerivAt.hasLineDerivAt 1
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_cotangentBall_iff, not_le,
      RabinowitzFloer.CotangentW12Path.ofSmooth_apply _ _ ⟨by norm_num, by norm_num⟩,
      ceGamma, ceTime_eq_of_mem_Icc ⟨by norm_num, by norm_num⟩, ceGamma0, polarPhasePt_fst]
    have hRhalf : ceR (1 / 2) = 5 / 6 := by
      have hUh : ceU (1 / 2) = (5 / 6 : ℝ) ^ 2 := by rw [ceU]; norm_num
      rw [ceR, hUh, Real.sqrt_sq (by norm_num)]
    rw [norm_polarPt (by rw [hRhalf]; norm_num), hRhalf]
    norm_num

end Papers.arxiv_2512_13373

end
