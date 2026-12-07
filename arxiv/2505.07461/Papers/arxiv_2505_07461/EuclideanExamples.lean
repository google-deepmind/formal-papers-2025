/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07461.CharacteristicClasses
public import Papers.arxiv_2505_07461.Transgression
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow

/-!
# Non-Vacuity Witnesses and Normalization Counterexamples on Euclidean Manifolds

This module constructs smooth coordinate, Liouville, and Darboux symplectic differential forms
on the `2m`-dimensional Euclidean manifold `DarbouxSpace m := (Fin m × Fin 2) → ℝ`, establishes
top-power non-vanishing `(symplecticTwoForm m)^{∧ m} ≠ 0` for every `m : ℕ`, exhibits an
intended-domain smooth `3 × 3` matrix-valued connection `genericAffineConn6` on `DarbouxSpace 3`
(`D = 6`) jointly witnessing non-abelianity, non-skew-symmetric curvature, non-vanishing odd-`n`
Pontryagin density `\mathcal{P}_6(\omega) ≠ 0`, and non-vanishing Chern-Simons `5`-form
transgression `d\mathcal{K}_5(\omega) = \mathcal{P}_6(\omega)`, and provides genuine-carrier
`4`-manifold counterexamples refuting the unnormalized equality in Eq. (1.7).

## Main declarations

* `Papers.arxiv_2505_07461.DarbouxSpace`, `Papers.arxiv_2505_07461.darbouxCoordForm`,
  `Papers.arxiv_2505_07461.darbouxOneForm`, `Papers.arxiv_2505_07461.liouvilleForm`, and
  `Papers.arxiv_2505_07461.symplecticTwoForm`: smooth Darboux coordinate and symplectic forms
  on `2m`-dimensional Euclidean space, reusable across arbitrary even dimensions `D = 2m`.
* `Papers.arxiv_2505_07461.symplecticTwoForm_formPow_eval` and
  `Papers.arxiv_2505_07461.formPow_symplecticTwoForm_ne_zero`: top wedge power evaluation `m!`
  on the canonical Darboux basis and non-vanishing `(symplecticTwoForm m)^{∧ m} ≠ 0`.
* `Papers.arxiv_2505_07461.genericAffineConn6` and
  `Papers.arxiv_2505_07461.genericAffineConn6_joint_nonvacuity`: smooth
  `Matrix (Fin 3) (Fin 3) ℝ` connection `1`-form on `6`-dimensional `DarbouxSpace 3` jointly
  witnessing `ω ∧ ω ≠ 0`, `Rᵀ ≠ -R`, `\mathcal{P}_6(\omega) ≠ 0`, `\mathcal{K}_5(\omega) ≠ 0`,
  and `d\mathcal{K}_5(\omega) = \mathcal{P}_6(\omega)`.
* `Papers.arxiv_2505_07461.erratumConn4Real`,
  `Papers.arxiv_2505_07461.erratum_eq_1_7_real_counterexample`,
  `Papers.arxiv_2505_07461.complexCsPotential3`,
  `Papers.arxiv_2505_07461.erratumConn4Complex`, and
  `Papers.arxiv_2505_07461.erratum_eq_1_7_complex_counterexample`: `4`-manifold smooth
  connection counterexamples on `Matrix (Fin 2) (Fin 2) ℝ` and `Matrix (Fin 2) (Fin 2) ℂ`.

## Source correspondence

* Section 1 (`\label{sec:intro}`, lines 218–220) and Section 4 (lines 715–718): non-vanishing
  Pontryagin densities `\mathcal{P}_{2n}` for odd `n` (`D = 6`, `D = 4k - 2`) via generic
  metric-incompatible affine connections whose curvature is not skew-symmetric.
* Section 1 (`\label{eq:P4_CS4}`, Eqs. (1.7)–(1.8)): `D = 4` transgression
  normalization between `\mathrm{ch}_2(F)` and `d\mathcal{K}_3(A)`.

## Formalization Notes

* Section 1, Eqs. (1.7)–(1.8) in `arXiv:2505.07461v3`
  write `\mathrm{ch}_2(F) = d\mathcal{K}_3(A)` with
  `\mathcal{K}_3(A) = \mathrm{Tr}(A \wedge dA + \frac{2}{3} A \wedge A \wedge A)`, whereas by
  Eqs. (1.4)–(1.5) (`\mathrm{ch}_2(F) = -(8\pi^2)^{-1} \mathrm{Tr}(F \wedge F)`) and
  `d\mathcal{K}_3(A) = \mathrm{Tr}(F \wedge F)` the factor `-(8\pi^2)^{-1}` is omitted. The
  declarations `erratum_eq_1_7_real_counterexample` and `erratum_eq_1_7_complex_counterexample`
  exhibit smooth connections on a `4`-dimensional manifold for which `\mathrm{ch}_2(F) ≠
  d\mathcal{K}_3(A)`.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Smooth Coordinate, Liouville, and Symplectic Forms on `DarbouxSpace m` -/

/-- The `2m`-dimensional Euclidean coordinate space `(Fin m × Fin 2) → ℝ`, equipped with its
canonical smooth manifold structure over `𝓘(ℝ, DarbouxSpace m)`. -/
abbrev DarbouxSpace (m : ℕ) : Type := Fin m × Fin 2 → ℝ

/-- The real vector-space dimension of `DarbouxSpace m` equals `2 * m`. -/
theorem finrank_darbouxSpace (m : ℕ) :
    Module.finrank ℝ (DarbouxSpace m) = 2 * m := by
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- Smooth coordinate `0`-form `x ↦ x p` on `DarbouxSpace m` for a coordinate index
`p : Fin m × Fin 2`. -/
def darbouxCoordForm (m : ℕ) (p : Fin m × Fin 2) :
    SmoothForm 𝓘(ℝ, DarbouxSpace m) (DarbouxSpace m) ℝ 0 :=
  SmoothForm.ofFunction
    ⟨ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p,
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : ℕ∞ω))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p)).contMDiff⟩

theorem darbouxCoordForm_def (m : ℕ) (p : Fin m × Fin 2) :
    darbouxCoordForm m p =
      SmoothForm.ofFunction
        ⟨ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p,
          (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : ℕ∞ω))
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p)).contMDiff⟩ := by
  rfl

/-- Evaluating `darbouxCoordForm m p` at a point `x` extracts the `p`-th coordinate `x p`. -/
@[simp]
theorem darbouxCoordForm_apply (m : ℕ) (p : Fin m × Fin 2) (x : DarbouxSpace m)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, DarbouxSpace m) x) :
    (darbouxCoordForm m p).1 x v = x p := by
  have hv : v = 0 := Subsingleton.elim v 0
  subst hv
  rw [darbouxCoordForm_def]
  exact congrFun
    (SmoothForm.ofFunction_apply_zero
      ⟨ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p,
        (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : ℕ∞ω))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p)).contMDiff⟩) x

/-- Smooth coordinate `1`-form `dx_p` on `DarbouxSpace m`, defined as the exterior derivative of
`darbouxCoordForm m p`. -/
def darbouxOneForm (m : ℕ) (p : Fin m × Fin 2) :
    SmoothForm 𝓘(ℝ, DarbouxSpace m) (DarbouxSpace m) ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 0 (darbouxCoordForm m p)

theorem darbouxOneForm_def (m : ℕ) (p : Fin m × Fin 2) :
    darbouxOneForm m p = mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 0 (darbouxCoordForm m p) := by
  rfl

/-- Exterior derivative of `darbouxCoordForm m p` is `darbouxOneForm m p`. -/
@[simp]
theorem mextDerivₗ_darbouxCoordForm (m : ℕ) (p : Fin m × Fin 2) :
    mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 0 (darbouxCoordForm m p) = darbouxOneForm m p := by
  rfl

/-- Coordinate `1`-forms on `DarbouxSpace m` are closed (`d(dx_p) = 0`). -/
@[simp]
theorem mextDerivₗ_darbouxOneForm (m : ℕ) (p : Fin m × Fin 2) :
    mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 1 (darbouxOneForm m p) = 0 := by
  rw [darbouxOneForm_def]
  exact mextDerivₗ_twice (darbouxCoordForm m p)

/-- Evaluating `darbouxOneForm m p` on a single tangent vector `v` returns `v p`. -/
@[simp]
theorem darbouxOneForm_apply_single (m : ℕ) (p : Fin m × Fin 2) (x : DarbouxSpace m)
    (v : TangentSpace 𝓘(ℝ, DarbouxSpace m) x) :
    (darbouxOneForm m p).1 x ![v] = v p := by
  let projCLM : DarbouxSpace m →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m × Fin 2 ↦ ℝ) p
  let φ : RoughForm 𝓘(ℝ, DarbouxSpace m) (DarbouxSpace m) ℝ 0 := (darbouxCoordForm m p).1
  have hcoe : φ = RoughForm.ofFunction 𝓘(ℝ, DarbouxSpace m) projCLM := by
    rw [RoughForm.eq_ofFunction φ]
    exact congrArg (RoughForm.ofFunction 𝓘(ℝ, DarbouxSpace m))
      (funext fun y ↦ darbouxCoordForm_apply m p y 0)
  rw [darbouxOneForm_def, mextDerivₗ_apply]
  change mextDeriv φ x ![v] = v p
  rw [hcoe, mextDeriv_ofFunction_apply, mfderiv_eq_fderiv, projCLM.fderiv]
  rfl

section RealWedgeHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private def realIdCyclicTrace : CyclicTrace ℝ where
  tr := ContinuousLinearMap.id ℝ ℝ
  tr_mul_comm a b := mul_comm a b

private theorem trForm_realIdCyclicTrace {k : ℕ} (α : SmoothForm I M ℝ k) :
    trForm realIdCyclicTrace α = α := by
  rw [trForm_def, realIdCyclicTrace, SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-- Anticommutativity of the wedge product of two real-valued smooth `1`-forms. -/
theorem formWedge_real_oneForm_comm (α β : SmoothForm I M ℝ 1) :
    formWedge α β = -formWedge β α := by
  have h := trForm_wedge_comm realIdCyclicTrace α β
  rw [trForm_realIdCyclicTrace, trForm_realIdCyclicTrace, mul_one, pow_one,
    castForm_rfl, neg_one_smul] at h
  exact h

/-- Any real-valued smooth `1`-form wedges with itself to zero (`α ∧ α = 0`). -/
@[simp]
theorem formWedge_oneForm_self (α : SmoothForm I M ℝ 1) :
    formWedge α α = 0 := by
  have h := formWedge_real_oneForm_comm α α
  have h2 : (2 : ℝ) • formWedge α α = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The wedge square of a decomposable real `2`-form `α ∧ β` (`α, β` real `1`-forms) vanishes. -/
theorem formWedge_two_oneForms_sq_eq_zero (α β : SmoothForm I M ℝ 1) :
    formWedge (formWedge α β) (formWedge α β) = 0 := by
  have hassoc1 :
      formWedge (formWedge α β) (formWedge α β) =
        formWedge α (formWedge β (formWedge α β)) := by
    have h := formWedge_assoc α β (formWedge α β)
    rw [castForm_rfl] at h
    exact h
  have hassoc2 :
      formWedge β (formWedge α β) = formWedge (formWedge β α) β := by
    have h := formWedge_assoc β α β
    rw [castForm_rfl] at h
    exact h.symm
  have hassoc3 :
      formWedge (formWedge α β) β = formWedge α (formWedge β β) := by
    have h := formWedge_assoc α β β
    rw [castForm_rfl] at h
    exact h
  rw [hassoc1, hassoc2, formWedge_real_oneForm_comm β α, formWedge_neg_left, hassoc3,
    formWedge_oneForm_self, formWedge_zero_right, neg_zero, formWedge_zero_right]

private theorem formPow_real_eq_wedgePow {k : ℕ} (φ : SmoothForm I M ℝ k) (m : ℕ) :
    formPow φ m = φ.wedgePow m := by
  induction m with
  | zero =>
    ext x v
    rw [formPow_zero]
    have hL : (constOneForm : SmoothForm I M ℝ (k * 0)).1 x v = 1 := constOneForm_apply x v
    have hR : (φ.wedgePow 0).1 x v = 1 := by
      have h1 := congrArg (fun ψ : TangentSpace I x [⋀^Fin (k * 0)]→L[ℝ] ℝ ↦ ψ v)
        (SmoothForm.wedgePow_apply φ 0 x)
      exact h1.trans (ContinuousAlternatingMap.wedgePow_zero_apply (φ.1 x) v)
    exact hL.trans hR.symm
  | succ m ih =>
    rw [formPow_succ, ih, SmoothForm.wedgePow_succ, formWedge_def, SmoothForm.wedge_def]

end RealWedgeHelpers

/-- Canonical Liouville `1`-form `\sum_{i=0}^{m-1} x_{(i,0)} \, dx_{(i,1)}` on
`DarbouxSpace m`. -/
def liouvilleForm (m : ℕ) : SmoothForm 𝓘(ℝ, DarbouxSpace m) (DarbouxSpace m) ℝ 1 :=
  ∑ i : Fin m,
    castForm (zero_add 1) (formWedge (darbouxCoordForm m (i, 0)) (darbouxOneForm m (i, 1)))

theorem liouvilleForm_def (m : ℕ) :
    liouvilleForm m =
      ∑ i : Fin m,
        castForm (zero_add 1)
          (formWedge (darbouxCoordForm m (i, 0)) (darbouxOneForm m (i, 1))) := by
  rfl

/-- Canonical Darboux symplectic `2`-form `d(liouvilleForm m)` on `DarbouxSpace m`. -/
def symplecticTwoForm (m : ℕ) : SmoothForm 𝓘(ℝ, DarbouxSpace m) (DarbouxSpace m) ℝ 2 :=
  mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 1 (liouvilleForm m)

theorem symplecticTwoForm_def (m : ℕ) :
    symplecticTwoForm m = mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 1 (liouvilleForm m) := by
  rfl

/-- Exterior derivative of `liouvilleForm m` is `symplecticTwoForm m`. -/
@[simp]
theorem mextDerivₗ_liouvilleForm (m : ℕ) :
    mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 1 (liouvilleForm m) = symplecticTwoForm m := by
  rfl

/-- The Darboux symplectic `2`-form is closed (`d(symplecticTwoForm m) = 0`). -/
@[simp]
theorem mextDerivₗ_symplecticTwoForm (m : ℕ) :
    mextDerivₗ 𝓘(ℝ, DarbouxSpace m) 2 (symplecticTwoForm m) = 0 := by
  rw [symplecticTwoForm_def]
  exact mextDerivₗ_twice (liouvilleForm m)

/-- Expansion of `symplecticTwoForm m` as `\sum_{i=0}^{m-1} dx_{(i,0)} \wedge dx_{(i,1)}`. -/
theorem symplecticTwoForm_eq_sum (m : ℕ) :
    symplecticTwoForm m =
      ∑ i : Fin m, formWedge (darbouxOneForm m (i, 0)) (darbouxOneForm m (i, 1)) := by
  rw [symplecticTwoForm_def, liouvilleForm_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mextDerivₗ_castForm, mextDerivₗ_formWedge, mextDerivₗ_darbouxCoordForm,
    mextDerivₗ_darbouxOneForm, formWedge_zero_right, castForm_zero, smul_zero, add_zero,
    castForm_castForm]
  exact castForm_rfl _

private theorem smoothForm_sum_eval {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (s : Finset ι) (f : ι → SmoothForm I M F k) (x : M) (v : Fin k → TangentSpace I x) :
    (∑ i ∈ s, f i).1 x v = ∑ i ∈ s, (f i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact congrArg ((f j).1 x v + ·) ih

/-- Pointwise evaluation of `symplecticTwoForm m` on a pair of tangent vectors `v, w`. -/
theorem symplecticTwoForm_apply_two (m : ℕ) (x : DarbouxSpace m)
    (v w : TangentSpace 𝓘(ℝ, DarbouxSpace m) x) :
    (symplecticTwoForm m).1 x ![v, w] =
      ∑ i : Fin m, (v (i, 0) * w (i, 1) - w (i, 0) * v (i, 1)) := by
  rw [symplecticTwoForm_eq_sum, smoothForm_sum_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [formWedge_def, SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply', darbouxOneForm_apply_single, darbouxOneForm_apply_single,
    darbouxOneForm_apply_single, darbouxOneForm_apply_single]

/-- Evaluating the `m`-th wedge power `(symplecticTwoForm m)^{∧ m}` at any point `x` on the
ordered Darboux basis `(e_{(0,0)}, e_{(0,1)}, \dots, e_{(m-1,0)}, e_{(m-1,1)})` yields `m!`. -/
theorem symplecticTwoForm_formPow_eval (m : ℕ) (x : DarbouxSpace m) :
    (formPow (symplecticTwoForm m) m).1 x
      (fun r ↦ Pi.single (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)) 1) =
      m.factorial := by
  rw [formPow_real_eq_wedgePow]
  change (((symplecticTwoForm m).wedgePow m).1 x)
    (fun r ↦ Pi.single (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)) 1) = m.factorial
  rw [SmoothForm.wedgePow_apply]
  let b : Fin m × Fin 2 → TangentSpace 𝓘(ℝ, DarbouxSpace m) x := fun p ↦ Pi.single p (1 : ℝ)
  refine ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv
    ((symplecticTwoForm m).1 x) b ?_ ?_
  · intro i j
    rw [symplecticTwoForm_apply_two]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h1 : b (j, 0) (k, 1) = 0 := Pi.single_eq_of_ne (by simp) _
    have h2 : b (i, 0) (k, 1) = 0 := Pi.single_eq_of_ne (by simp) _
    rw [h1, h2, mul_zero, mul_zero, sub_self]
  · intro i j
    rw [symplecticTwoForm_apply_two]
    have hsum :
        (∑ k : Fin m, (b (i, 0) (k, 0) * b (j, 1) (k, 1) - b (j, 1) (k, 0) * b (i, 0) (k, 1))) =
          ∑ k : Fin m, b (i, 0) (k, 0) * b (j, 1) (k, 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h0 : b (j, 1) (k, 0) = 0 := Pi.single_eq_of_ne (by simp) _
      rw [h0, zero_mul, sub_zero]
    rw [hsum]
    split_ifs with hij
    · subst hij
      rw [Finset.sum_eq_single i]
      · have hi0 : b (i, 0) (i, 0) = 1 := Pi.single_eq_same (i, 0) 1
        have hi1 : b (i, 1) (i, 1) = 1 := Pi.single_eq_same (i, 1) 1
        rw [hi0, hi1, mul_one]
      · intro k _ hki
        have hk0 : b (i, 0) (k, 0) = 0 := Pi.single_eq_of_ne (by simp [hki]) _
        rw [hk0, zero_mul]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        have hkj : b (j, 1) (k, 1) = 0 := Pi.single_eq_of_ne (by simp [hij]) _
        rw [hkj, mul_zero]
      · have hki' : b (i, 0) (k, 0) = 0 := Pi.single_eq_of_ne (by simp [hki]) _
        rw [hki', zero_mul]

/-- For every `m : ℕ`, the top wedge power `(symplecticTwoForm m)^{∧ m}` is non-zero. -/
theorem formPow_symplecticTwoForm_ne_zero (m : ℕ) :
    formPow (symplecticTwoForm m) m ≠ 0 := by
  intro hzero
  have heval := symplecticTwoForm_formPow_eval m 0
  rw [hzero] at heval
  have h0 :
      (0 : SmoothForm 𝓘(ℝ, DarbouxSpace m) (DarbouxSpace m) ℝ (2 * m)).1 0
        (fun r ↦ Pi.single (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)) 1) = 0 :=
    rfl
  rw [h0] at heval
  exact (Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero m) heval.symm

/-! ### 2. Elementary Matrix Embeddings and Intended-Domain `D = 6` Non-Vacuity Witness -/

private def toNormedCLM₂ {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f : F₁ →ₗ[ℝ] F₂) : F₁ →L[ℝ] F₂ :=
  f.toContinuousLinearMap

private theorem toNormedCLM₂_apply {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f : F₁ →ₗ[ℝ] F₂) (x : F₁) :
    toNormedCLM₂ f x = f x := by
  rw [toNormedCLM₂, LinearMap.coe_toContinuousLinearMap']

/-- Continuous `ℝ`-linear map embedding a real scalar `t` into entry `(a, b)` of `Matrix ι ι ℝ`
with respect to the Frobenius norm topology. -/
def matrixSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) ℝ
      (inferInstance : NormedAddCommGroup ℝ).toUniformSpace.toTopologicalSpace
      (inferInstance : NormedAddCommGroup ℝ).toAddCommGroup.toAddCommMonoid
      (Matrix ι ι ℝ)
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toAddCommGroup.toAddCommMonoid
      (inferInstance : NormedSpace ℝ ℝ).toModule
      (inferInstance : NormedSpace ℝ (Matrix ι ι ℝ)).toModule :=
  toNormedCLM₂ (F₁ := ℝ) (F₂ := Matrix ι ι ℝ)
    { toFun := fun t ↦ t • Matrix.single a b (1 : ℝ)
      map_add' := fun t₁ t₂ ↦ add_smul t₁ t₂ (Matrix.single a b (1 : ℝ))
      map_smul' := fun c t ↦ mul_smul c t (Matrix.single a b (1 : ℝ)) }

/-- Applying `matrixSingleCLM a b` to `t : ℝ` produces `Matrix.single a b t`. -/
@[simp]
theorem matrixSingleCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (t : ℝ) :
    matrixSingleCLM a b t = Matrix.single a b t := by
  refine (toNormedCLM₂_apply (F₁ := ℝ) (F₂ := Matrix ι ι ℝ) _ t).trans ?_
  change t • Matrix.single a b (1 : ℝ) = Matrix.single a b t
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-- Continuous `ℝ`-linear matrix transpose map on `Matrix ι ι ℝ` with respect to the Frobenius
norm topology. -/
def matrixTransposeCLM (ι : Type*) [Fintype ι] :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ)
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toAddCommGroup.toAddCommMonoid
      (Matrix ι ι ℝ)
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toAddCommGroup.toAddCommMonoid
      (inferInstance : NormedSpace ℝ (Matrix ι ι ℝ)).toModule
      (inferInstance : NormedSpace ℝ (Matrix ι ι ℝ)).toModule :=
  toNormedCLM₂ (F₁ := Matrix ι ι ℝ) (F₂ := Matrix ι ι ℝ)
    { toFun := Matrix.transpose
      map_add' := fun A B ↦ Matrix.transpose_add A B
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

/-- Applying `matrixTransposeCLM ι` to a matrix `A` returns `A.transpose`. -/
@[simp]
theorem matrixTransposeCLM_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    matrixTransposeCLM ι A = A.transpose :=
  toNormedCLM₂_apply (F₁ := Matrix ι ι ℝ) (F₂ := Matrix ι ι ℝ) _ A

private theorem matrixEntryForm_zero {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [Fintype ι] {k : ℕ} (a b : ι) :
    matrixEntryForm (0 : SmoothForm I M (Matrix ι ι ℝ) k) a b = 0 := by
  rw [matrixEntryForm_def, map_zero]

private theorem matrixEntryForm_add {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [Fintype ι] {k : ℕ}
    (α β : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) :
    matrixEntryForm (α + β) a b = matrixEntryForm α a b + matrixEntryForm β a b := by
  rw [matrixEntryForm_def, map_add, ← matrixEntryForm_def, ← matrixEntryForm_def]

private theorem matrixEntryForm_smul {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [Fintype ι] {k : ℕ}
    (c : ℝ) (α : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) :
    matrixEntryForm (c • α) a b = c • matrixEntryForm α a b := by
  rw [matrixEntryForm_def, map_smul, ← matrixEntryForm_def]

private theorem matrixEntryForm_mextDerivₗ {E H M ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [Fintype ι] {k : ℕ}
    (α : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) :
    matrixEntryForm (mextDerivₗ I k α) a b = mextDerivₗ I k (matrixEntryForm α a b) := by
  rw [matrixEntryForm_def, matrixEntryForm_def, ← SmoothForm.mextDerivₗ_mapCoeff]

private theorem matrixEntryForm_single {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (a b i j : ι) (α : SmoothForm I M ℝ k) :
    matrixEntryForm (SmoothForm.mapCoeff (matrixSingleCLM a b) α) i j =
      if a = i ∧ b = j then α else 0 := by
  ext x v
  rw [matrixEntryForm_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    matrixSingleCLM_apply, Matrix.single_apply]
  split_ifs <;> rfl

private theorem matrixEntryForm_of_diag {E H M ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Fintype ι] [DecidableEq ι] {k l : ℕ}
    (α : SmoothForm I M (Matrix ι ι ℝ) k) (β : SmoothForm I M (Matrix ι ι ℝ) l)
    (hα : ∀ i j : ι, i ≠ j → matrixEntryForm α i j = 0)
    (hβ : ∀ i j : ι, i ≠ j → matrixEntryForm β i j = 0) (i j : ι) :
    matrixEntryForm (formWedge α β) i j =
      if i = j then formWedge (matrixEntryForm α i i) (matrixEntryForm β i i) else 0 := by
  rw [matrixEntryForm_formWedge]
  split_ifs with hij
  · subst hij
    rw [Finset.sum_eq_single i]
    · intro b _ hbi
      rw [hα i b hbi.symm, formWedge_zero_left]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbi : b = i
    · subst hbi
      rw [hβ b j hij, formWedge_zero_right]
    · rw [hα i b (Ne.symm hbi), formWedge_zero_left]

private theorem trForm_formPow_three_of_diag {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (R : SmoothForm I M (Matrix (Fin 3) (Fin 3) ℝ) 2)
    (hR : ∀ i j : Fin 3, i ≠ j → matrixEntryForm R i j = 0) :
    trForm (matrixCyclicTrace (Fin 3)) (formPow R 3) =
      formPow (matrixEntryForm R 0 0) 3 + formPow (matrixEntryForm R 1 1) 3 +
        formPow (matrixEntryForm R 2 2) 3 := by
  have hRR : ∀ i j : Fin 3, i ≠ j → matrixEntryForm (formWedge R R) i j = 0 := by
    intro i j hij
    rw [matrixEntryForm_of_diag R R hR hR, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  have hpow3_mat : formPow R 3 = formWedge (formWedge R R) R := by
    change formWedge (formPow R 2) R = _
    rw [formPow_two, castForm_rfl]
  have hpow3_real : ∀ φ : SmoothForm I M ℝ 2, formPow φ 3 = formWedge (formWedge φ φ) φ :=
    fun φ ↦ by
      change formWedge (formPow φ 2) φ = _
      rw [formPow_two, castForm_rfl]
  rw [trForm_matrix_eq_sum_diag, Fin.sum_univ_three, hpow3_mat,
    hpow3_real (matrixEntryForm R 0 0), hpow3_real (matrixEntryForm R 1 1),
    hpow3_real (matrixEntryForm R 2 2)]
  rw [matrixEntryForm_of_diag (formWedge R R) R hRR hR,
    matrixEntryForm_of_diag (formWedge R R) R hRR hR,
    matrixEntryForm_of_diag (formWedge R R) R hRR hR]
  simp only [↓reduceIte]
  rw [matrixEntryForm_of_diag R R hR hR,
    matrixEntryForm_of_diag R R hR hR,
    matrixEntryForm_of_diag R R hR hR]
  simp only [↓reduceIte]

/-- Smooth non-abelian, metric-incompatible `Matrix (Fin 3) (Fin 3) ℝ` connection `1`-form on
`6`-dimensional `DarbouxSpace 3`, combining the Liouville `1`-form on entry `(0, 0)` with
coordinate `1`-forms on entries `(1, 2)` and `(2, 1)`. -/
def genericAffineConn6 :
    SmoothForm 𝓘(ℝ, DarbouxSpace 3) (DarbouxSpace 3) (Matrix (Fin 3) (Fin 3) ℝ) 1 :=
  SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 3) 0) (liouvilleForm 3) +
    SmoothForm.mapCoeff (matrixSingleCLM (1 : Fin 3) 2) (darbouxOneForm 3 (0, 0)) +
    SmoothForm.mapCoeff (matrixSingleCLM (2 : Fin 3) 1) (darbouxOneForm 3 (0, 1))

theorem genericAffineConn6_def :
    genericAffineConn6 =
      SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 3) 0) (liouvilleForm 3) +
        SmoothForm.mapCoeff (matrixSingleCLM (1 : Fin 3) 2) (darbouxOneForm 3 (0, 0)) +
        SmoothForm.mapCoeff (matrixSingleCLM (2 : Fin 3) 1) (darbouxOneForm 3 (0, 1)) := by
  rfl

private theorem matrixEntryForm_genericAffineConn6 (i j : Fin 3) :
    matrixEntryForm genericAffineConn6 i j =
      if i = 0 ∧ j = 0 then liouvilleForm 3
      else if i = 1 ∧ j = 2 then darbouxOneForm 3 (0, 0)
      else if i = 2 ∧ j = 1 then darbouxOneForm 3 (0, 1)
      else 0 := by
  rw [genericAffineConn6_def, matrixEntryForm_add, matrixEntryForm_add,
    matrixEntryForm_single, matrixEntryForm_single, matrixEntryForm_single]
  fin_cases i <;> fin_cases j <;> simp

private theorem matrixEntryForm_wedge_genericAffineConn6 (i j : Fin 3) :
    matrixEntryForm (formWedge genericAffineConn6 genericAffineConn6) i j =
      if i = 1 ∧ j = 1 then formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1))
      else if i = 2 ∧ j = 2 then
        -formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1))
      else 0 := by
  rw [matrixEntryForm_formWedge, Fin.sum_univ_three]
  simp only [matrixEntryForm_genericAffineConn6]
  fin_cases i <;> fin_cases j <;>
    simp [formWedge_oneForm_self,
      formWedge_real_oneForm_comm (darbouxOneForm 3 (0, 1)) (darbouxOneForm 3 (0, 0))]

private theorem matrixEntryForm_curvature_genericAffineConn6 (i j : Fin 3) :
    matrixEntryForm (curvatureForm genericAffineConn6) i j =
      if i = 0 ∧ j = 0 then symplecticTwoForm 3
      else if i = 1 ∧ j = 1 then formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1))
      else if i = 2 ∧ j = 2 then
        -formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1))
      else 0 := by
  rw [curvatureForm_def, matrixEntryForm_add, matrixEntryForm_mextDerivₗ,
    matrixEntryForm_wedge_genericAffineConn6, matrixEntryForm_genericAffineConn6]
  fin_cases i <;> fin_cases j <;> simp

private theorem dx0_wedge_dy0_ne_zero :
    formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1)) ≠ 0 := by
  intro h0
  let z0 : DarbouxSpace 3 := 0
  let e0 : TangentSpace 𝓘(ℝ, DarbouxSpace 3) z0 := Pi.single ((0 : Fin 3), (0 : Fin 2)) 1
  let e1 : TangentSpace 𝓘(ℝ, DarbouxSpace 3) z0 := Pi.single ((0 : Fin 3), (1 : Fin 2)) 1
  have heval := congrArg
    (fun φ : SmoothForm 𝓘(ℝ, DarbouxSpace 3) (DarbouxSpace 3) ℝ 2 ↦ φ.1 z0 ![e0, e1]) h0
  rw [formWedge_def, SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply', darbouxOneForm_apply_single, darbouxOneForm_apply_single,
    darbouxOneForm_apply_single, darbouxOneForm_apply_single] at heval
  have h00 : e0 (0, 0) = 1 := Pi.single_eq_same _ _
  have h11 : e1 (0, 1) = 1 := Pi.single_eq_same _ _
  have h01 : e0 (0, 1) = 0 := Pi.single_eq_of_ne (by simp) _
  have h10 : e1 (0, 0) = 0 := Pi.single_eq_of_ne (by simp) _
  have hrhs :
      (0 : SmoothForm 𝓘(ℝ, DarbouxSpace 3) (DarbouxSpace 3) ℝ 2).1 z0 ![e0, e1] = 0 :=
    rfl
  rw [h00, h11, h01, h10, hrhs] at heval
  norm_num at heval

/-- The smooth manifold `DarbouxSpace 3` has real dimension `6`. -/
theorem finrank_darbouxSpace_three :
    Module.finrank ℝ (DarbouxSpace 3) = 6 := by
  rw [finrank_darbouxSpace]

/-- The connection `genericAffineConn6` is genuinely non-abelian: `ω ∧ ω ≠ 0`. -/
theorem formWedge_genericAffineConn6_ne_zero :
    formWedge genericAffineConn6 genericAffineConn6 ≠ 0 := by
  intro h0
  have h11 := congrArg (fun Φ ↦ matrixEntryForm Φ 1 1) h0
  rw [matrixEntryForm_wedge_genericAffineConn6, matrixEntryForm_zero] at h11
  simp only [and_self, ↓reduceIte] at h11
  exact dx0_wedge_dy0_ne_zero h11

/-- Entrywise formulation of curvature non-skew-symmetry for `genericAffineConn6`: it is not the
case that `R^{ba} = -R^{ab}` for all `a, b : Fin 3`. -/
theorem curvatureForm_genericAffineConn6_not_entry_skew :
    ¬ ∀ a b : Fin 3,
      matrixEntryForm (curvatureForm genericAffineConn6) b a =
        -matrixEntryForm (curvatureForm genericAffineConn6) a b := by
  intro hskew
  have h00 := hskew 0 0
  rw [matrixEntryForm_curvature_genericAffineConn6] at h00
  simp only [and_self, ↓reduceIte] at h00
  have h2 : (2 : ℝ) • symplecticTwoForm 3 = 0 := by
    rw [two_smul]
    nth_rw 2 [h00]
    exact add_neg_cancel _
  have hsymp0 : symplecticTwoForm 3 = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hpow0 : formPow (symplecticTwoForm 3) 3 = 0 := by
    change formWedge (formPow (symplecticTwoForm 3) 2) (symplecticTwoForm 3) = 0
    rw [hsymp0, formWedge_zero_right]
  exact formPow_symplecticTwoForm_ne_zero 3 hpow0

/-- The curvature `2`-form of `genericAffineConn6` is not skew-symmetric under matrix transpose
(`Rᵀ ≠ (-1) • R`), modeling a metric-incompatible affine connection. -/
theorem curvatureForm_genericAffineConn6_transpose_ne_neg :
    SmoothForm.mapCoeff (matrixTransposeCLM (Fin 3)) (curvatureForm genericAffineConn6) ≠
      (-1 : ℝ) • curvatureForm genericAffineConn6 := by
  intro hskew
  apply curvatureForm_genericAffineConn6_not_entry_skew
  intro a b
  have hab := congrArg (fun Φ ↦ matrixEntryForm Φ a b) hskew
  have hL :
      matrixEntryForm
          (SmoothForm.mapCoeff (matrixTransposeCLM (Fin 3))
            (curvatureForm genericAffineConn6)) a b =
        matrixEntryForm (curvatureForm genericAffineConn6) b a := by
    ext x v
    rw [matrixEntryForm_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      matrixTransposeCLM_apply, Matrix.transpose_apply, matrixEntryForm_apply]
  rw [hL, matrixEntryForm_smul, neg_one_smul] at hab
  exact hab

/-- Exact formula for the `D = 6` Pontryagin density of `genericAffineConn6`:
`\mathcal{P}_6(genericAffineConn6) = (symplecticTwoForm 3)^{∧ 3}`. -/
theorem pontryaginDensity_genericAffineConn6_eq :
    pontryaginDensity (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 =
      formPow (symplecticTwoForm 3) 3 := by
  have hR_diag :
      ∀ i j : Fin 3, i ≠ j → matrixEntryForm (curvatureForm genericAffineConn6) i j = 0 := by
    intro i j hij
    rw [matrixEntryForm_curvature_genericAffineConn6]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [pontryaginDensity_def, trForm_formPow_three_of_diag _ hR_diag]
  have h00 : matrixEntryForm (curvatureForm genericAffineConn6) 0 0 = symplecticTwoForm 3 := by
    rw [matrixEntryForm_curvature_genericAffineConn6]; simp
  have h11 :
      matrixEntryForm (curvatureForm genericAffineConn6) 1 1 =
        formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1)) := by
    rw [matrixEntryForm_curvature_genericAffineConn6]; simp
  have h22 :
      matrixEntryForm (curvatureForm genericAffineConn6) 2 2 =
        -formWedge (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1)) := by
    rw [matrixEntryForm_curvature_genericAffineConn6]; simp
  have hcube0 : ∀ (β : SmoothForm 𝓘(ℝ, DarbouxSpace 3) (DarbouxSpace 3) ℝ 2),
      formWedge β β = 0 → formPow β 3 = 0 ∧ formPow (-β) 3 = 0 := by
    intro β hβ
    have hp3 : ∀ (γ : SmoothForm 𝓘(ℝ, DarbouxSpace 3) (DarbouxSpace 3) ℝ 2),
        formPow γ 3 = formWedge (formWedge γ γ) γ := fun γ ↦ by
      change formWedge (formPow γ 2) γ = _
      rw [formPow_two, castForm_rfl]
    refine ⟨?_, ?_⟩
    · rw [hp3, hβ, formWedge_zero_left]
    · simp only [hp3, formWedge_neg_left, formWedge_neg_right, hβ, neg_zero, formWedge_zero_left]
  obtain ⟨hc1, hc2⟩ := hcube0 _
    (formWedge_two_oneForms_sq_eq_zero (darbouxOneForm 3 (0, 0)) (darbouxOneForm 3 (0, 1)))
  rw [h00, h11, h22, hc1, hc2, add_zero, add_zero]

/-- The `D = 6` (`n = 3`, odd `n`) Pontryagin density of `genericAffineConn6` is non-zero. -/
theorem pontryaginDensity_genericAffineConn6_ne_zero :
    pontryaginDensity (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 ≠ 0 := by
  rw [pontryaginDensity_genericAffineConn6_eq]
  exact formPow_symplecticTwoForm_ne_zero 3

/-- Exterior derivative of the `5`-form Chern-Simons potential of `genericAffineConn6` equals its
`6`-form Pontryagin density. -/
theorem mextDerivₗ_csTransgressionForm_genericAffineConn6 :
    mextDerivₗ 𝓘(ℝ, DarbouxSpace 3) 5
        (csTransgressionForm (matrixCyclicTrace (Fin 3)) genericAffineConn6 3) =
      pontryaginDensity (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 := by
  have h := mextDerivₗ_csTransgressionForm (matrixCyclicTrace (Fin 3)) genericAffineConn6
    (show 1 ≤ 3 by omega)
  exact h.trans (castForm_rfl _)

/-- The `5`-form Chern-Simons potential `csTransgressionForm` of `genericAffineConn6` is
non-zero. -/
theorem csTransgressionForm_genericAffineConn6_ne_zero :
    csTransgressionForm (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 ≠ 0 := by
  intro h0
  have hd := mextDerivₗ_csTransgressionForm_genericAffineConn6
  rw [h0, map_zero] at hd
  exact pontryaginDensity_genericAffineConn6_ne_zero hd.symm

/-- **Intended-domain `D = 6` joint non-vacuity theorem**: the single smooth `3 × 3` real
matrix-valued connection `genericAffineConn6` on `6`-dimensional `DarbouxSpace 3` simultaneously
satisfies:
1. `Module.finrank ℝ (DarbouxSpace 3) = 6`,
2. `ω ∧ ω ≠ 0` (non-abelian connection),
3. `Rᵀ ≠ (-1) • R` and `¬ ∀ a b, R^{ba} = -R^{ab}` (metric-incompatible non-skew-symmetric
   curvature),
4. `\mathcal{P}_6(\omega) ≠ 0` (non-vanishing odd-`n` Pontryagin density), and
5. `\mathcal{K}_5(\omega) ≠ 0` with `d\mathcal{K}_5(\omega) = \mathcal{P}_6(\omega)`. -/
theorem genericAffineConn6_joint_nonvacuity :
    Module.finrank ℝ (DarbouxSpace 3) = 6 ∧
      formWedge genericAffineConn6 genericAffineConn6 ≠ 0 ∧
      SmoothForm.mapCoeff (matrixTransposeCLM (Fin 3)) (curvatureForm genericAffineConn6) ≠
        (-1 : ℝ) • curvatureForm genericAffineConn6 ∧
      (¬ ∀ a b : Fin 3,
        matrixEntryForm (curvatureForm genericAffineConn6) b a =
          -matrixEntryForm (curvatureForm genericAffineConn6) a b) ∧
      pontryaginDensity (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 ≠ 0 ∧
      csTransgressionForm (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 ≠ 0 ∧
      mextDerivₗ 𝓘(ℝ, DarbouxSpace 3) 5
          (csTransgressionForm (matrixCyclicTrace (Fin 3)) genericAffineConn6 3) =
        pontryaginDensity (matrixCyclicTrace (Fin 3)) genericAffineConn6 3 :=
  ⟨finrank_darbouxSpace_three,
    formWedge_genericAffineConn6_ne_zero,
    curvatureForm_genericAffineConn6_transpose_ne_neg,
    curvatureForm_genericAffineConn6_not_entry_skew,
    pontryaginDensity_genericAffineConn6_ne_zero,
    csTransgressionForm_genericAffineConn6_ne_zero,
    mextDerivₗ_csTransgressionForm_genericAffineConn6⟩

/-! ### 3. Genuine-Carrier `D = 4` Counterexamples to Unnormalized Transgression -/

/-- Smooth `Matrix (Fin 2) (Fin 2) ℝ` connection `1`-form on `4`-dimensional `DarbouxSpace 2`
carrying `liouvilleForm 2` in entry `(0, 0)`. -/
def erratumConn4Real :
    SmoothForm 𝓘(ℝ, DarbouxSpace 2) (DarbouxSpace 2) (Matrix (Fin 2) (Fin 2) ℝ) 1 :=
  SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 2) 0) (liouvilleForm 2)

theorem erratumConn4Real_def :
    erratumConn4Real = SmoothForm.mapCoeff (matrixSingleCLM (0 : Fin 2) 0) (liouvilleForm 2) := by
  rfl

private theorem matrixEntryForm_curvature_erratumConn4Real (i j : Fin 2) :
    matrixEntryForm (curvatureForm erratumConn4Real) i j =
      if i = 0 ∧ j = 0 then symplecticTwoForm 2 else 0 := by
  rw [curvatureForm_def, erratumConn4Real_def, matrixEntryForm_add, matrixEntryForm_mextDerivₗ,
    matrixEntryForm_formWedge, Fin.sum_univ_two]
  simp only [matrixEntryForm_single]
  fin_cases i <;> fin_cases j <;>
    simp [formWedge_oneForm_self]

/-- The `D = 4` Pontryagin density of `erratumConn4Real` equals `(symplecticTwoForm 2)^{∧ 2}` and
is therefore non-zero. -/
theorem pontryaginDensity_erratumConn4Real_ne_zero :
    pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2 ≠ 0 := by
  generalize hR_eq : curvatureForm erratumConn4Real = R
  have hR_diag : ∀ i j : Fin 2, i ≠ j → matrixEntryForm R i j = 0 := by
    intro i j hij
    rw [← hR_eq, matrixEntryForm_curvature_erratumConn4Real]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hpow2 : formPow R 2 = formWedge R R := by
    rw [formPow_two, castForm_rfl]
  have hpont :
      pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2 =
        formPow (symplecticTwoForm 2) 2 := by
    rw [pontryaginDensity_def, hR_eq, trForm_matrix_eq_sum_diag, Fin.sum_univ_two]
    change matrixEntryForm (formPow R 2) 0 0 + matrixEntryForm (formPow R 2) 1 1 =
      formPow (symplecticTwoForm 2) 2
    rw [hpow2, matrixEntryForm_of_diag R R hR_diag hR_diag,
      matrixEntryForm_of_diag R R hR_diag hR_diag]
    simp only [↓reduceIte]
    have h00 : matrixEntryForm R 0 0 = symplecticTwoForm 2 := by
      rw [← hR_eq, matrixEntryForm_curvature_erratumConn4Real]; simp
    have h11 : matrixEntryForm R 1 1 = 0 := by
      rw [← hR_eq, matrixEntryForm_curvature_erratumConn4Real]; simp
    have hsymp2 :
        formWedge (symplecticTwoForm 2) (symplecticTwoForm 2) =
          formPow (symplecticTwoForm 2) 2 := by
      rw [formPow_two, castForm_rfl]
    rw [h00, h11, hsymp2, formWedge_zero_left, add_zero]
  rw [hpont]
  exact formPow_symplecticTwoForm_ne_zero 2

/-- **Real `4`-manifold counterexample**: on `4`-dimensional `DarbouxSpace 2`, the smooth
`Matrix (Fin 2) (Fin 2) ℝ` connection `erratumConn4Real` satisfies
`chernCharacterTwoReal (R) ≠ d(csPotential3 (ω))` because of the missing factor
`-(1 / (8 * π^2))`. -/
theorem erratum_eq_1_7_real_counterexample :
    Module.finrank ℝ (DarbouxSpace 2) = 4 ∧
      chernCharacterTwoReal (matrixCyclicTrace (Fin 2)) (curvatureForm erratumConn4Real) ≠
        mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
          (csPotential3 (matrixCyclicTrace (Fin 2)) erratumConn4Real) := by
  refine ⟨by rw [finrank_darbouxSpace], fun heq ↦ ?_⟩
  rw [chernCharacterTwoReal_eq_csPotential3, mextDerivₗ_csPotential3] at heq
  have hsub :
      ((-(1 / (8 * Real.pi ^ 2)) - 1 : ℝ)) •
          pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2 = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  have hcoeff_ne : (-(1 / (8 * Real.pi ^ 2)) - 1 : ℝ) ≠ 0 := by
    have hpos : 0 < 1 / (8 * Real.pi ^ 2) := by positivity
    linarith
  exact pontryaginDensity_erratumConn4Real_ne_zero
    ((smul_eq_zero.mp hsub).resolve_left hcoeff_ne)

/-- Complex-valued `3`-form Chern-Simons potential
`\mathrm{Tr}(A \wedge dA + \frac{2}{3} A^{\wedge 3})` for a smooth connection `1`-form `A` with
values in a normed `ℂ`-algebra `B`. -/
def complexCsPotential3 {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) : SmoothForm I M ℂ 3 :=
  complexTrForm τℂ (formWedge conn (mextDerivₗ I 1 conn) + ((2 / 3 : ℝ)) • formPow conn 3)

theorem complexCsPotential3_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) :
    complexCsPotential3 τℂ conn =
      complexTrForm τℂ
        (formWedge conn (mextDerivₗ I 1 conn) + ((2 / 3 : ℝ)) • formPow conn 3) := by
  rfl

private def realPartCyclicTrace {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) : CyclicTrace B where
  tr := Complex.reCLM.comp (τℂ.tr.restrictScalars ℝ)
  tr_mul_comm a b := congrArg Complex.re (τℂ.tr_mul_comm a b)

private def imagPartCyclicTrace {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) : CyclicTrace B where
  tr := Complex.imCLM.comp (τℂ.tr.restrictScalars ℝ)
  tr_mul_comm a b := congrArg Complex.im (τℂ.tr_mul_comm a b)

private theorem complexTrForm_eq_mapCoeff_local {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k : ℕ} (α : SmoothForm I M B k) :
    complexTrForm τℂ α = SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ) α :=
  rfl

private theorem csPotential3_eq_trForm_local {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential3 τ conn =
      trForm τ (formWedge conn (mextDerivₗ I 1 conn) + ((2 / 3 : ℝ)) • formPow conn 3) :=
  rfl

/-- Exterior derivative of `complexCsPotential3 τℂ conn` equals `\mathrm{Tr}(F \wedge F)` where
`F = curvatureForm conn`. -/
theorem mextDerivₗ_complexCsPotential3 {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) :
    mextDerivₗ I 3 (complexCsPotential3 τℂ conn) =
      complexTrForm τℂ (formWedge (curvatureForm conn) (curvatureForm conn)) := by
  have hpow2 :
      formPow (curvatureForm conn) 2 = formWedge (curvatureForm conn) (curvatureForm conn) := by
    rw [formPow_two, castForm_rfl]
  have hre :
      SmoothForm.mapCoeff Complex.reCLM (mextDerivₗ I 3 (complexCsPotential3 τℂ conn)) =
        SmoothForm.mapCoeff Complex.reCLM
          (complexTrForm τℂ (formPow (curvatureForm conn) 2)) := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, complexCsPotential3_def,
      complexTrForm_eq_mapCoeff_local, complexTrForm_eq_mapCoeff_local]
    have hcomp1 :
        SmoothForm.mapCoeff Complex.reCLM
            (SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ)
              (formWedge conn (mextDerivₗ I 1 conn) + ((2 / 3 : ℝ)) • formPow conn 3)) =
          csPotential3 (realPartCyclicTrace τℂ) conn := by
      rw [csPotential3_eq_trForm_local, trForm_def]
      ext x v
      simp [realPartCyclicTrace]
    have hcomp2 :
        SmoothForm.mapCoeff Complex.reCLM
            (SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ) (formPow (curvatureForm conn) 2)) =
          pontryaginDensity (realPartCyclicTrace τℂ) conn 2 := by
      rw [pontryaginDensity_def, trForm_def]
      ext x v
      simp [realPartCyclicTrace]
    rw [hcomp1, hcomp2, mextDerivₗ_csPotential3]
  have him :
      SmoothForm.mapCoeff Complex.imCLM (mextDerivₗ I 3 (complexCsPotential3 τℂ conn)) =
        SmoothForm.mapCoeff Complex.imCLM
          (complexTrForm τℂ (formPow (curvatureForm conn) 2)) := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, complexCsPotential3_def,
      complexTrForm_eq_mapCoeff_local, complexTrForm_eq_mapCoeff_local]
    have hcomp1 :
        SmoothForm.mapCoeff Complex.imCLM
            (SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ)
              (formWedge conn (mextDerivₗ I 1 conn) + ((2 / 3 : ℝ)) • formPow conn 3)) =
          csPotential3 (imagPartCyclicTrace τℂ) conn := by
      rw [csPotential3_eq_trForm_local, trForm_def]
      ext x v
      simp [imagPartCyclicTrace]
    have hcomp2 :
        SmoothForm.mapCoeff Complex.imCLM
            (SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ) (formPow (curvatureForm conn) 2)) =
          pontryaginDensity (imagPartCyclicTrace τℂ) conn 2 := by
      rw [pontryaginDensity_def, trForm_def]
      ext x v
      simp [imagPartCyclicTrace]
    rw [hcomp1, hcomp2, mextDerivₗ_csPotential3]
  rw [← hpow2]
  ext x v
  apply Complex.ext
  · have hre_xv := congrArg (fun φ : SmoothForm I M ℝ 4 ↦ φ.1 x v) hre
    simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply] using
      hre_xv
  · have him_xv := congrArg (fun φ : SmoothForm I M ℝ 4 ↦ φ.1 x v) him
    simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.imCLM_apply] using
      him_xv

/-- Exact normalized relation between the complex second Chern character and
`complexCsPotential3`:
`\mathrm{ch}_2(F) = -(1 / (8\pi^2)) \, d(\mathrm{complexCsPotential3}(A))`. -/
theorem chernCharacter_two_eq_complexCsPotential3 {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) :
    chernCharacter τℂ (curvatureForm conn) 2 =
      (-(1 / (8 * (Real.pi : ℂ) ^ 2))) • mextDerivₗ I 3 (complexCsPotential3 τℂ conn) := by
  rw [chernCharacter_two_eq, mextDerivₗ_complexCsPotential3]

/-- Continuous `ℝ`-linear algebra inclusion of `Matrix ι ι ℝ` into `Matrix ι ι ℂ` with respect to
the Frobenius norm topologies. -/
def matrixRealToComplexCLM (ι : Type*) [Fintype ι] :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ)
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toAddCommGroup.toAddCommMonoid
      (Matrix ι ι ℂ)
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℂ)).toAddCommGroup.toAddCommMonoid
      (inferInstance : NormedSpace ℝ (Matrix ι ι ℝ)).toModule
      (inferInstance : NormedSpace ℝ (Matrix ι ι ℂ)).toModule :=
  toNormedCLM₂ (F₁ := Matrix ι ι ℝ) (F₂ := Matrix ι ι ℂ)
    { toFun := fun A ↦ A.map Complex.ofReal
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun c A ↦ by ext i j; simp }

/-- Applying `matrixRealToComplexCLM ι` maps matrix entries by `Complex.ofReal`. -/
@[simp]
theorem matrixRealToComplexCLM_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    matrixRealToComplexCLM ι A = A.map Complex.ofReal :=
  toNormedCLM₂_apply (F₁ := Matrix ι ι ℝ) (F₂ := Matrix ι ι ℂ) _ A

/-- Smooth `Matrix (Fin 2) (Fin 2) ℂ` connection `1`-form on `4`-dimensional `DarbouxSpace 2`,
obtained by embedding `erratumConn4Real` into complex `2 × 2` matrices. -/
def erratumConn4Complex :
    SmoothForm 𝓘(ℝ, DarbouxSpace 2) (DarbouxSpace 2) (Matrix (Fin 2) (Fin 2) ℂ) 1 :=
  SmoothForm.mapCoeff (matrixRealToComplexCLM (Fin 2)) erratumConn4Real

theorem erratumConn4Complex_def :
    erratumConn4Complex =
      SmoothForm.mapCoeff (matrixRealToComplexCLM (Fin 2)) erratumConn4Real := by
  rfl

private theorem realPart_complexMatrixTrace_eq :
    SmoothForm.mapCoeff Complex.reCLM
        (mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
          (complexCsPotential3 (complexMatrixCyclicTrace (Fin 2)) erratumConn4Complex)) =
      pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2 := by
  have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      matrixRealToComplexCLM (Fin 2) (A * B) =
        matrixRealToComplexCLM (Fin 2) A * matrixRealToComplexCLM (Fin 2) B := by
    intro A B
    ext i j
    simp [Matrix.mul_apply]
  have hcurv :
      curvatureForm erratumConn4Complex =
        SmoothForm.mapCoeff (matrixRealToComplexCLM (Fin 2))
          (curvatureForm erratumConn4Real) := by
    rw [curvatureForm_def, curvatureForm_def, erratumConn4Complex_def, map_add,
      SmoothForm.mextDerivₗ_mapCoeff]
    congr 1
    rw [formWedge_def, formWedge_def]
    exact (SmoothForm.mapCoeff_wedgeWith
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      (matrixRealToComplexCLM (Fin 2)) (matrixRealToComplexCLM (Fin 2))
      (matrixRealToComplexCLM (Fin 2)) hmul erratumConn4Real erratumConn4Real).symm
  have hsq :
      formWedge (curvatureForm erratumConn4Complex) (curvatureForm erratumConn4Complex) =
        SmoothForm.mapCoeff (matrixRealToComplexCLM (Fin 2))
          (formWedge (curvatureForm erratumConn4Real) (curvatureForm erratumConn4Real)) := by
    rw [hcurv, formWedge_def, formWedge_def]
    exact (SmoothForm.mapCoeff_wedgeWith
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      (matrixRealToComplexCLM (Fin 2)) (matrixRealToComplexCLM (Fin 2))
      (matrixRealToComplexCLM (Fin 2)) hmul
      (curvatureForm erratumConn4Real) (curvatureForm erratumConn4Real)).symm
  have hpow2 :
      formPow (curvatureForm erratumConn4Real) 2 =
        formWedge (curvatureForm erratumConn4Real) (curvatureForm erratumConn4Real) := by
    rw [formPow_two, castForm_rfl]
  rw [mextDerivₗ_complexCsPotential3, hsq, complexTrForm_eq_mapCoeff_local,
    pontryaginDensity_def, hpow2, trForm_def]
  ext x v
  simp [Matrix.trace]

/-- **Complex `4`-manifold counterexample**: on `4`-dimensional `DarbouxSpace 2`, the smooth
`Matrix (Fin 2) (Fin 2) ℂ` connection `erratumConn4Complex` satisfies both
`chernCharacter (F) 2 ≠ d(complexCsPotential3 (A))` and
`chernCharacter (F) 2 ≠ Complex.ofRealCLM (d(csPotential3 (A_ℝ)))`. -/
theorem erratum_eq_1_7_complex_counterexample :
    Module.finrank ℝ (DarbouxSpace 2) = 4 ∧
      chernCharacter (complexMatrixCyclicTrace (Fin 2)) (curvatureForm erratumConn4Complex) 2 ≠
        mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
          (complexCsPotential3 (complexMatrixCyclicTrace (Fin 2)) erratumConn4Complex) ∧
      chernCharacter (complexMatrixCyclicTrace (Fin 2)) (curvatureForm erratumConn4Complex) 2 ≠
        SmoothForm.mapCoeff Complex.ofRealCLM
          (mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
            (csPotential3 (matrixCyclicTrace (Fin 2)) erratumConn4Real)) := by
  have hdim : Module.finrank ℝ (DarbouxSpace 2) = 4 := by rw [finrank_darbouxSpace]
  have hne1 :
      chernCharacter (complexMatrixCyclicTrace (Fin 2)) (curvatureForm erratumConn4Complex) 2 ≠
        mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
          (complexCsPotential3 (complexMatrixCyclicTrace (Fin 2)) erratumConn4Complex) := by
    intro heq
    rw [chernCharacter_two_eq_complexCsPotential3] at heq
    have hsub :
        ((-(1 / (8 * (Real.pi : ℂ) ^ 2)) - 1 : ℂ)) •
            mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
              (complexCsPotential3 (complexMatrixCyclicTrace (Fin 2))
                erratumConn4Complex) = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    have hcoeff_ne : (-(1 / (8 * (Real.pi : ℂ) ^ 2)) - 1 : ℂ) ≠ 0 := by
      intro hc
      have hre := congrArg Complex.re hc
      norm_cast at hre
      have hpos : 0 < 1 / (8 * Real.pi ^ 2) := by positivity
      linarith
    have hd0 := (smul_eq_zero.mp hsub).resolve_left hcoeff_ne
    have hre0 := congrArg (SmoothForm.mapCoeff Complex.reCLM) hd0
    rw [realPart_complexMatrixTrace_eq, map_zero] at hre0
    exact pontryaginDensity_erratumConn4Real_ne_zero hre0
  have hne2 :
      chernCharacter (complexMatrixCyclicTrace (Fin 2)) (curvatureForm erratumConn4Complex) 2 ≠
        SmoothForm.mapCoeff Complex.ofRealCLM
          (mextDerivₗ 𝓘(ℝ, DarbouxSpace 2) 3
            (csPotential3 (matrixCyclicTrace (Fin 2)) erratumConn4Real)) := by
    intro heq
    rw [chernCharacter_two_eq_complexCsPotential3] at heq
    have hre := congrArg (SmoothForm.mapCoeff Complex.reCLM) heq
    have hcast_coeff : (-(1 / (8 * (Real.pi : ℂ) ^ 2))) =
        ((-(1 / (8 * Real.pi ^ 2)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast_coeff, Complex.coe_smul, map_smul, realPart_complexMatrixTrace_eq,
      mextDerivₗ_csPotential3] at hre
    have hrhs :
        SmoothForm.mapCoeff Complex.reCLM
            (SmoothForm.mapCoeff Complex.ofRealCLM
              (pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2)) =
          pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2 := by
      ext x v
      simp
    rw [hrhs] at hre
    have hsub :
        ((-(1 / (8 * Real.pi ^ 2)) - 1 : ℝ)) •
            pontryaginDensity (matrixCyclicTrace (Fin 2)) erratumConn4Real 2 = 0 := by
      rw [sub_smul, one_smul, hre, sub_self]
    have hcoeff_ne : (-(1 / (8 * Real.pi ^ 2)) - 1 : ℝ) ≠ 0 := by
      have hpos : 0 < 1 / (8 * Real.pi ^ 2) := by positivity
      linarith
    exact pontryaginDensity_erratumConn4Real_ne_zero
      ((smul_eq_zero.mp hsub).resolve_left hcoeff_ne)
  exact ⟨hdim, hne1, hne2⟩

end Papers.arxiv_2505_07461
