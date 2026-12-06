module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_16949.FiniteRecovery

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Finite-Time Recovery Examples and Counterexamples

Formalization of the concrete examples in Subsection 3.3 of Ruchi and Lalit
Kumar Vashisht, *Frames for source recovery from non-uniform dynamical samples*
(`arXiv:2501.16949v1`), together with the compiling counterexample for the proper-subspace erratum
in Theorem 3.14:

1. **Theorem 3.14 erratum witness**:
   `errata_th312_proper_subspace_counterexample`, showing that for a proper closed subspace
   `W = ℂ ∙ e₀ ⊂neq ℓ²(Λ)`, `{g_j}` can stably recover `W` in finitely many iterations without
   being a frame for `ℓ²(Λ)`.
2. **Example 3.15 (`main.tex:930–959`)**: Concrete diagonal self-adjoint operator on `ℓ²(Λ)` with
   standard orthonormal basis measurements and explicit two-row reconstruction operators on the
   three 2-point index sets `{0, r/N}`, `{r/N, 2}`, and `{-2 + r/N, -4}` satisfying
   `‖R T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2`.
3. **Example 3.17 (`main.tex:1038–1253`)**: Counterexample showing the converse of Theorem 3.16
   fails on `ℓ²(Λ)` with a one-dimensional source space `W = ℂ ∙ w`, distinct
   eigenvalues `λ_i ∈ (0, 1)`, and a single nonzero measurement vector `g = (I - A) w`, using
   Vandermonde invertibility on `[2K]`.

## Main declarations

- Theorem 3.14 proper-subspace counterexample (`README.md#formalization-notes`):
  `th312ErrataSubmodule`, `instCompleteSpaceTh312ErrataSubmodule`, `th312ErrataSample`,
  `errata_th312_proper_subspace_counterexample`.
- Diagonal self-adjoint example (Example 3.15): `ex313Eig`, `ex313Eig_def`, `ex313Op`,
  `ex313Op_apply`, `isSelfAdjoint_ex313Op`, `ex313_isStablyRecoverableFinite`, `ex313PairOne`,
  `ex313PairTwo`, `ex313PairThree`, `ex313PairOneRecCLM`, `ex313PairTwoRecCLM`,
  `ex313PairThreeRecCLM`, `ex313PairOneRecCLM_norm_sq_le`, `ex313PairTwoRecCLM_norm_sq_le`,
  `ex313PairThreeRecCLM_norm_sq_le`, `ex313PairOneRecCLM_recovers`,
  `ex313PairTwoRecCLM_recovers`, `ex313PairThreeRecCLM_recovers`.
- Non-sufficiency counterexample (Example 3.17): `ex315SourceVec`, `ex315SourceVec_ne_zero`,
  `ex315Submodule`, `instCompleteSpaceEx315Submodule`, `ex315Eig`, `ex315Op`, `ex315Op_apply`,
  `one_notin_spectrum_ex315Op`, `ex315Sample`, `ex315Sample_isBesselFamily`,
  `ex315_projected_isHilbertFrame`, `ex315_exists_zero_finiteDataCLM`,
  `ex315_not_isStablyRecoverableFinite`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Subsection 3.3):

- Theorem 3.14 (ll. 663–666): `errata_th312_proper_subspace_counterexample`.
- Example 3.15 (unlabelled, ll. 930–959): `ex313Op`, `isSelfAdjoint_ex313Op`,
  `ex313_isStablyRecoverableFinite`, `ex313PairOneRecCLM_norm_sq_le`,
  `ex313PairOneRecCLM_recovers`, `ex313PairTwoRecCLM_recovers`, `ex313PairThreeRecCLM_recovers`.
- Example 3.17 (unlabelled, ll. 1038–1253): `ex315SourceVec`, `ex315Submodule`, `ex315Op`,
  `one_notin_spectrum_ex315Op`, `ex315Sample`, `ex315_projected_isHilbertFrame`,
  `ex315_exists_zero_finiteDataCLM`, `ex315_not_isStablyRecoverableFinite`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 3.14 (`w ∈ W` vs unconstrained `w ∈ H`).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2501_16949

/-! ### 1. Theorem 3.14 proper-subspace counterexample
(`README.md#formalization-notes`) -/

section Theorem312Erratum

/-- Proper closed one-dimensional subspace `W = ℂ ∙ e₀` of `ℓ²(Λ)` spanned by `e₀`. -/
@[nolint defsWithUnderscore]
def th312ErrataSubmodule (N r : ℕ) : Submodule ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :=
  ℂ ∙ lp.single 2 (evenPt N r 0) (1 : ℂ)

/-- Completeness of the one-dimensional subspace `th312ErrataSubmodule N r`. -/
scoped instance instCompleteSpaceTh312ErrataSubmodule (N r : ℕ) :
    CompleteSpace ↥(th312ErrataSubmodule N r) :=
  have : FiniteDimensional ℂ ↥(th312ErrataSubmodule N r) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  FiniteDimensional.completeSpace ℂ _

/-- Measurement sequence `{g_j}` supported only at `j = evenPt N r 0`, with `g₀ = e₀`. -/
@[nolint defsWithUnderscore]
def th312ErrataSample (N r : ℕ) (j : NonuniformIdx N r) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := by
  classical exact if j = evenPt N r 0 then lp.single 2 (evenPt N r 0) (1 : ℂ) else 0

/-- `th312ErrataSample N r` is a `1`-Bessel family in `ℓ²(Λ)`. -/
theorem th312ErrataSample_isBesselFamily (N r : ℕ) :
    IsBesselFamily ℂ (th312ErrataSample N r) 1 := by
  classical
  refine isBesselFamily_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
  have hsupp : ∀ j : NonuniformIdx N r, j ∉ ({evenPt N r 0} : Finset (NonuniformIdx N r)) →
      ‖⟪th312ErrataSample N r j, x⟫_ℂ‖ ^ 2 = 0 := fun j hj ↦ by
    have hne : j ≠ evenPt N r 0 := by simpa using hj
    simp [th312ErrataSample, hne]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  have h0 : th312ErrataSample N r (evenPt N r 0) = lp.single 2 (evenPt N r 0) (1 : ℂ) := by
    simp [th312ErrataSample]
  rw [h0, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x _) 2

/-- **Proper-subspace counterexample to unconstrained frame necessity in finite-time recovery**:
for `H = ℓ²(Λ)`, `W = ℂ ∙ e₀`, `A = 0`, and `g₀ = e₀` (`g_j = 0` for `j ≠ 0`), `W` is stably
recoverable from `finiteDataCLM h 0 hg 1`, yet `{g_j}` is not a Hilbert frame for `H`. -/
theorem errata_th312_proper_subspace_counterexample {N r : ℕ} (h : IsNonuniformParam N r) :
    IsStablyRecoverableFinite h (0 : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
      (th312ErrataSubmodule N r) (th312ErrataSample_isBesselFamily N r) 1 ∧
      ¬ ∃ α β : ℝ, IsHilbertFrame ℂ (th312ErrataSample N r) α β := by
  classical
  constructor
  · let lShift0 : finWindow N r 1 := ⟨shiftedPt N r 0, shiftedPt_zero_mem_finWindow le_rfl⟩
    let eval0 : FiniteRowSpace (NonuniformIdx N r) (finWindow N r 1) →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : NonuniformIdx N r ↦ ℂ) 2 (evenPt N r 0)).comp
        (finiteRowProjCLM lShift0)
    let R : FiniteRowSpace (NonuniformIdx N r) (finWindow N r 1) →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
      eval0.smulRight (lp.single 2 (evenPt N r 0) (1 : ℂ))
    refine ⟨R, fun x0 xNeg2 w ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.2
    have hstep : nonuniformState (0 : _ →L[ℂ] _) x0 xNeg2 w.1 (shiftedPt N r 0) = w.1 := by
      rw [nonuniformState_evenPt_step h 0 x0 xNeg2 w.1 0, zero_apply, zero_add]
    have hcoeff : finiteDataCLM h (0 : _ →L[ℂ] _) (th312ErrataSample_isBesselFamily N r) 1
        (x0, xNeg2, w.1) lShift0 (evenPt N r 0) = c := by
      rw [finiteDataCLM_apply_entry, hstep]
      have h0 : th312ErrataSample N r (evenPt N r 0) = lp.single 2 (evenPt N r 0) (1 : ℂ) := by
        simp [th312ErrataSample]
      rw [h0, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, ← hc, lp.coeFn_smul,
        Pi.smul_apply, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    dsimp only [R, eval0]
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      finiteRowProjCLM_apply]
    dsimp only [lp.evalCLM]
    rw [LinearMap.mkContinuous_apply]
    change (finiteDataCLM h (0 : _ →L[ℂ] _) (th312ErrataSample_isBesselFamily N r) 1
        (x0, xNeg2, w.1) lShift0 (evenPt N r 0)) •
      lp.single 2 (evenPt N r 0) (1 : ℂ) = w.1
    rw [hcoeff, hc]
  · rintro ⟨α, β, hf⟩
    let v : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := lp.single 2 (shiftedPt N r 0) (1 : ℂ)
    have hv_zero : v = 0 := hf.eq_zero_of_forall_inner_eq_zero fun j ↦ by
      by_cases hj : j = evenPt N r 0
      · subst hj
        have h0 : th312ErrataSample N r (evenPt N r 0) = lp.single 2 (evenPt N r 0) (1 : ℂ) := by
          simp [th312ErrataSample]
        rw [h0, lp.inner_single_left, lp.single_apply,
          Pi.single_eq_of_ne (evenPt_ne_shiftedPt h 0 0)]
        simp
      · have hzero : th312ErrataSample N r j = 0 := by simp [th312ErrataSample, hj]
        rw [hzero, inner_zero_left]
    have h1 := congrArg (fun u : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 ↦ u (shiftedPt N r 0)) hv_zero
    simp [v, lp.single_apply] at h1

end Theorem312Erratum

/-! ### 2. Diagonal self-adjoint operator on `ℓ²(Λ)` and two-row reconstruction -/

section Example313

/-- Diagonal eigenvalue sequence on `NonuniformIdx N r` equal to `2^{-|k|}` at `evenPt N r k` and
`0` on `2ℤ + r/N`. -/
@[expose, nolint defsWithUnderscore] def ex313Eig (N r : ℕ) (j : NonuniformIdx N r) : ℂ :=
  let _ := Classical.propDecidable
  if hk : ∃ k : ℤ, evenPt N r k = j then
    if 0 ≤ Classical.choose hk then
      ((2 : ℂ) ^ (Classical.choose hk).toNat)⁻¹
    else
      ((2 : ℂ) ^ (-(Classical.choose hk)).toNat)⁻¹
  else 0

/-- Definitional formula for `ex313Eig`. -/
theorem ex313Eig_def (N r : ℕ) (j : NonuniformIdx N r) :
    ex313Eig N r j =
      let _ := Classical.propDecidable
      if hk : ∃ k : ℤ, evenPt N r k = j then
        if 0 ≤ Classical.choose hk then
          ((2 : ℂ) ^ (Classical.choose hk).toNat)⁻¹
        else
          ((2 : ℂ) ^ (-(Classical.choose hk)).toNat)⁻¹
      else 0 := rfl

/-- Evaluation of `ex313Eig` on nonnegative even points `2 * m` (`m : ℕ`). -/
@[simp, grind =] theorem ex313Eig_evenPt_natCast (N r m : ℕ) :
    ex313Eig N r (evenPt N r m) = ((2 : ℂ) ^ m)⁻¹ := by
  classical
  have hex : ∃ k : ℤ, evenPt N r k = evenPt N r m := ⟨m, rfl⟩
  rw [ex313Eig_def, dite_eq_left hex]
  have hch : Classical.choose hex = (m : ℤ) := evenPt_injective N r (Classical.choose_spec hex)
  rw [hch, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]

/-- Evaluation of `ex313Eig` on negative even points `2 * k` (`k < 0`). -/
@[simp, grind =] theorem ex313Eig_evenPt_neg (N r : ℕ) {k : ℤ} (hk : k < 0) :
    ex313Eig N r (evenPt N r k) = ((2 : ℂ) ^ (-k).toNat)⁻¹ := by
  classical
  have hex : ∃ m : ℤ, evenPt N r m = evenPt N r k := ⟨k, rfl⟩
  rw [ex313Eig_def, dite_eq_left hex]
  have hch : Classical.choose hex = k := evenPt_injective N r (Classical.choose_spec hex)
  rw [hch, ite_eq_right (not_le.mpr hk)]

/-- Evaluation of `ex313Eig` on shifted points `2 * k + r / N`. -/
@[grind =] theorem ex313Eig_shiftedPt {N r : ℕ} (h : IsNonuniformParam N r) (k : ℤ) :
    ex313Eig N r (shiftedPt N r k) = 0 := by
  classical
  have hnot' : ¬ ∃ m : ℤ, evenPt N r m = shiftedPt N r k := fun ⟨m, hm⟩ ↦
    evenPt_ne_shiftedPt h m k hm
  rw [ex313Eig_def, dite_eq_right hnot']

private lemma norm_ex313Eig_le_one (N r : ℕ) (j : NonuniformIdx N r) : ‖ex313Eig N r j‖ ≤ 1 := by
  classical
  rw [ex313Eig_def]
  split_ifs with hex hk
  · rw [norm_inv, norm_pow, RCLike.norm_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · rw [norm_inv, norm_pow, RCLike.norm_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · simp

/-- Bounded diagonal operator on `ℓ²(Λ)` with eigenvalue sequence `ex313Eig N r`. -/
@[nolint defsWithUnderscore]
def ex313Op (N r : ℕ) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  diagL2Op (ex313Eig N r) zero_le_one (norm_ex313Eig_le_one N r)

/-- Coordinatewise evaluation of `ex313Op N r`. -/
@[simp, grind =] theorem ex313Op_apply (N r : ℕ) (x : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
    (j : NonuniformIdx N r) : ex313Op N r x j = ex313Eig N r j * x j :=
  diagL2Op_apply _ _ _ x j

/-- Operator norm bound `‖ex313Op N r‖ ≤ 1`. -/
theorem norm_ex313Op_le (N r : ℕ) : ‖ex313Op N r‖ ≤ 1 :=
  norm_diagL2Op_le _ zero_le_one _

private lemma star_ex313Eig (N r : ℕ) (j : NonuniformIdx N r) :
    star (ex313Eig N r j) = ex313Eig N r j := by
  classical rw [ex313Eig_def]; split_ifs <;> simp

/-- `ex313Op N r` is self-adjoint (`A = A^*`). -/
theorem isSelfAdjoint_ex313Op (N r : ℕ) : IsSelfAdjoint (ex313Op N r) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ex313Op, diagL2Op_adjoint]
  ext x j; simp [star_ex313Eig]

/-- Unconstrained sources in `ℓ²(Λ)` evolved by `ex313Op N r` are stably recoverable from
`finiteDataCLM` whenever `1 ≤ (finWindow N r K).card` under the standard orthonormal basis. -/
theorem ex313_isStablyRecoverableFinite {N r : ℕ} (h : IsNonuniformParam N r)
    {K : ℕ} (hK : 1 ≤ (finWindow N r K).card) :
    IsStablyRecoverableFinite h (ex313Op N r) ⊤ stdBasis_isBesselFamily K :=
  (isStablyRecoverableFinite_iff_exists_isHilbertFrame h (ex313Op N r)
    stdBasis_isBesselFamily hK).mpr ⟨1, 1, isParsevalFrame_iff.mp stdBasis_isParsevalFrame⟩

private lemma analysisCLM_stdBasis_eq_self {ι : Type*} [DecidableEq ι]
    (x : lp (fun _ : ι ↦ ℂ) 2) :
    (stdBasis_isBesselFamily (ι := ι)).analysisCLM x = x := by
  ext j; simp [IsBesselFamily.analysisCLM_apply, lp.inner_single_left]

/-- Two-point non-uniform sampling window `{0, r/N}` (`{evenPt N r 0, shiftedPt N r 0}`). -/
@[nolint defsWithUnderscore]
def ex313PairOne (N r : ℕ) : Finset (NonuniformIdx N r) := by
  classical exact {evenPt N r 0, shiftedPt N r 0}

/-- Two-point non-uniform sampling window `{r/N, 2}` (`{shiftedPt N r 0, evenPt N r 1}`). -/
@[nolint defsWithUnderscore]
def ex313PairTwo (N r : ℕ) : Finset (NonuniformIdx N r) := by
  classical exact {shiftedPt N r 0, evenPt N r 1}

/-- Two-point non-uniform sampling window `{-2 + r/N, -4}`
(`{shiftedPt N r (-1), evenPt N r (-2)}`). -/
@[nolint defsWithUnderscore]
def ex313PairThree (N r : ℕ) : Finset (NonuniformIdx N r) := by
  classical exact {shiftedPt N r (-1), evenPt N r (-2)}

private def ex313TwoPtRecCLM {N r : ℕ} {S : Finset (NonuniformIdx N r)}
    {p₁ p₂ : NonuniformIdx N r} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    FiniteRowSpace (NonuniformIdx N r) S →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  finiteRowProjCLM ⟨p₂, hp₂⟩ - (ex313Op N r).comp (finiteRowProjCLM ⟨p₁, hp₁⟩)

private lemma ex313TwoPtRecCLM_norm_sq_le {N r : ℕ} {S : Finset (NonuniformIdx N r)}
    {p₁ p₂ : NonuniformIdx N r} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂)
    (T : FiniteRowSpace (NonuniformIdx N r) S) :
    ‖ex313TwoPtRecCLM (N := N) (r := r) hp₁ hp₂ T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 := by
  classical
  have hnorm_op : ‖ex313Op N r‖ ≤ 1 := norm_ex313Op_le N r
  have h1 : ‖ex313TwoPtRecCLM (N := N) (r := r) hp₁ hp₂ T‖ ≤
      ‖T ⟨p₂, hp₂⟩‖ + ‖T ⟨p₁, hp₁⟩‖ := by
    dsimp only [ex313TwoPtRecCLM]
    rw [sub_apply, ContinuousLinearMap.comp_apply, finiteRowProjCLM_apply, finiteRowProjCLM_apply]
    have hA : ‖ex313Op N r (T ⟨p₁, hp₁⟩)‖ ≤ ‖T ⟨p₁, hp₁⟩‖ :=
      ((ex313Op N r).le_opNorm (T ⟨p₁, hp₁⟩)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hnorm_op)
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hA)
  have h2 : (‖T ⟨p₂, hp₂⟩‖ + ‖T ⟨p₁, hp₁⟩‖) ^ 2 ≤
      2 * (‖T ⟨p₂, hp₂⟩‖ ^ 2 + ‖T ⟨p₁, hp₁⟩‖ ^ 2) := by
    nlinarith [sq_nonneg (‖T ⟨p₂, hp₂⟩‖ - ‖T ⟨p₁, hp₁⟩‖)]
  have hne_sub : (⟨p₂, hp₂⟩ : S) ≠ ⟨p₁, hp₁⟩ := fun heq ↦
    hne (congrArg Subtype.val heq).symm
  have hsub : ({⟨p₂, hp₂⟩, ⟨p₁, hp₁⟩} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_sub : ‖T ⟨p₂, hp₂⟩‖ ^ 2 + ‖T ⟨p₁, hp₁⟩‖ ^ 2 ≤ ∑ i : S, ‖T i‖ ^ 2 := by
    calc ‖T ⟨p₂, hp₂⟩‖ ^ 2 + ‖T ⟨p₁, hp₁⟩‖ ^ 2
        = ∑ i ∈ ({⟨p₂, hp₂⟩, ⟨p₁, hp₁⟩} : Finset S), ‖T i‖ ^ 2 := by
          rw [Finset.sum_pair hne_sub]
      _ ≤ ∑ i ∈ Finset.univ, ‖T i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hsum := hsum_sub.trans (sum_norm_sq_le_finiteRowSpace_sq T)
  calc ‖ex313TwoPtRecCLM (N := N) (r := r) hp₁ hp₂ T‖ ^ 2
      ≤ (‖T ⟨p₂, hp₂⟩‖ + ‖T ⟨p₁, hp₁⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * (‖T ⟨p₂, hp₂⟩‖ ^ 2 + ‖T ⟨p₁, hp₁⟩‖ ^ 2) := h2
    _ ≤ 2 * ‖T‖ ^ 2 := by gcongr

private lemma ex313TwoPtRecCLM_recovers_step {N r : ℕ} {S : Finset (NonuniformIdx N r)}
    (x0 xNeg2 w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
    {p₁ p₂ : NonuniformIdx N r} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hstep : nonuniformState (ex313Op N r) x0 xNeg2 w p₂ =
      ex313Op N r (nonuniformState (ex313Op N r) x0 xNeg2 w p₁) + w) :
    ex313TwoPtRecCLM (N := N) (r := r) hp₁ hp₂
      (WithLp.toLp 1 fun l : S ↦
        stdBasis_isBesselFamily.analysisCLM (nonuniformState (ex313Op N r) x0 xNeg2 w l.1)) =
      w := by
  dsimp only [ex313TwoPtRecCLM]
  rw [sub_apply, ContinuousLinearMap.comp_apply, finiteRowProjCLM_apply, finiteRowProjCLM_apply]
  change stdBasis_isBesselFamily.analysisCLM (nonuniformState (ex313Op N r) x0 xNeg2 w p₂) -
    ex313Op N r
      (stdBasis_isBesselFamily.analysisCLM (nonuniformState (ex313Op N r) x0 xNeg2 w p₁)) = w
  rw [analysisCLM_stdBasis_eq_self, analysisCLM_stdBasis_eq_self, hstep]
  abel

/-- Explicit two-row reconstruction operator `T ↦ T_{r/N} - ex313Op(T_0)` on
`ex313PairOne N r`. -/
@[nolint defsWithUnderscore]
def ex313PairOneRecCLM (N r : ℕ) :
    FiniteRowSpace (NonuniformIdx N r) (ex313PairOne N r) →L[ℂ]
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  ex313TwoPtRecCLM (by classical exact Finset.mem_insert_self _ _)
    (by classical exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Explicit two-row reconstruction operator `T ↦ T_2 - ex313Op(T_{r/N})` on
`ex313PairTwo N r`. -/
@[nolint defsWithUnderscore]
def ex313PairTwoRecCLM (N r : ℕ) :
    FiniteRowSpace (NonuniformIdx N r) (ex313PairTwo N r) →L[ℂ]
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  ex313TwoPtRecCLM (by classical exact Finset.mem_insert_self _ _)
    (by classical exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Explicit two-row reconstruction operator `T ↦ T_{-4} - ex313Op(T_{-2 + r/N})` on
`ex313PairThree N r`. -/
@[nolint defsWithUnderscore]
def ex313PairThreeRecCLM (N r : ℕ) :
    FiniteRowSpace (NonuniformIdx N r) (ex313PairThree N r) →L[ℂ]
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  ex313TwoPtRecCLM (by classical exact Finset.mem_insert_self _ _)
    (by classical exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Squared norm bound `‖ex313PairOneRecCLM N r T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2` on `{0, r/N}`. -/
theorem ex313PairOneRecCLM_norm_sq_le {N r : ℕ} (h : IsNonuniformParam N r)
    (T : FiniteRowSpace (NonuniformIdx N r) (ex313PairOne N r)) :
    ‖ex313PairOneRecCLM N r T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 :=
  ex313TwoPtRecCLM_norm_sq_le _ _ (evenPt_ne_shiftedPt h 0 0) T

/-- Squared norm bound `‖ex313PairTwoRecCLM N r T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2` on `{r/N, 2}`. -/
theorem ex313PairTwoRecCLM_norm_sq_le {N r : ℕ} (h : IsNonuniformParam N r)
    (T : FiniteRowSpace (NonuniformIdx N r) (ex313PairTwo N r)) :
    ‖ex313PairTwoRecCLM N r T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 :=
  ex313TwoPtRecCLM_norm_sq_le _ _ (shiftedPt_ne_evenPt h 0 1) T

/-- Squared norm bound `‖ex313PairThreeRecCLM N r T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2` on `{-2 + r/N, -4}`. -/
theorem ex313PairThreeRecCLM_norm_sq_le {N r : ℕ} (h : IsNonuniformParam N r)
    (T : FiniteRowSpace (NonuniformIdx N r) (ex313PairThree N r)) :
    ‖ex313PairThreeRecCLM N r T‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 :=
  ex313TwoPtRecCLM_norm_sq_le _ _ (shiftedPt_ne_evenPt h (-1) (-2)) T

/-- Exact source recovery on `{0, r/N}` by `ex313PairOneRecCLM` with initial states
`x0 = e_{r/N}` and `xNeg2 = e_{-2}`. -/
theorem ex313PairOneRecCLM_recovers {N r : ℕ} (h : IsNonuniformParam N r)
    (w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :
    ex313PairOneRecCLM N r
      (WithLp.toLp 1 fun l : ex313PairOne N r ↦
        stdBasis_isBesselFamily.analysisCLM
          (nonuniformState (ex313Op N r) (lp.single 2 (shiftedPt N r 0) (1 : ℂ))
            (lp.single 2 (evenPt N r (-1)) (1 : ℂ)) w l.1)) = w :=
  ex313TwoPtRecCLM_recovers_step _ _ w _ _ (nonuniformState_evenPt_step h (ex313Op N r) _ _ w 0)

/-- Exact source recovery on `{r/N, 2}` by `ex313PairTwoRecCLM` with initial states
`x0 = e_{r/N}` and `xNeg2 = e_{-2}`. -/
theorem ex313PairTwoRecCLM_recovers {N r : ℕ} (h : IsNonuniformParam N r)
    (w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :
    ex313PairTwoRecCLM N r
      (WithLp.toLp 1 fun l : ex313PairTwo N r ↦
        stdBasis_isBesselFamily.analysisCLM
          (nonuniformState (ex313Op N r) (lp.single 2 (shiftedPt N r 0) (1 : ℂ))
            (lp.single 2 (evenPt N r (-1)) (1 : ℂ)) w l.1)) = w :=
  ex313TwoPtRecCLM_recovers_step _ _ w _ _ (by
    rw [show (1 : ℤ) = 0 + 1 by ring]
    exact nonuniformState_shiftedPt_nonneg_step h _ _ _ w le_rfl)

/-- Exact source recovery on `{-2 + r/N, -4}` by `ex313PairThreeRecCLM` with initial states
`x0 = e_{r/N}` and `xNeg2 = e_{-2}`. -/
theorem ex313PairThreeRecCLM_recovers {N r : ℕ} (h : IsNonuniformParam N r)
    (w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :
    ex313PairThreeRecCLM N r
      (WithLp.toLp 1 fun l : ex313PairThree N r ↦
        stdBasis_isBesselFamily.analysisCLM
          (nonuniformState (ex313Op N r) (lp.single 2 (shiftedPt N r 0) (1 : ℂ))
            (lp.single 2 (evenPt N r (-1)) (1 : ℂ)) w l.1)) = w :=
  ex313TwoPtRecCLM_recovers_step _ _ w _ _ (by
    rw [show (-2 : ℤ) = -1 - 1 by ring]
    exact nonuniformState_shiftedPt_neg_step h _ _ _ w (by omega))

end Example313

/-! ### 3. Counterexample to sufficiency of the projected-frame condition in finite time -/

section Example315

private def ex315SourceCoord (N r : ℕ) (l : NonuniformIdx N r) : ℂ := by
  classical
  exact if hpos : ∃ n : ℕ, posRay N r n = l then
    if Classical.choose hpos % 2 = 0 then
      (1 / 2 : ℂ) ^ (Classical.choose hpos / 2)
    else
      (1 / 3 : ℂ) ^ (Classical.choose hpos / 2 + 1)
  else if hneg : ∃ n : ℕ, negRay N r n = l then
    if Classical.choose hneg % 2 = 0 then
      -((1 / 2 : ℂ) ^ (Classical.choose hneg / 2 + 1))
    else
      -((1 / 3 : ℂ) ^ (Classical.choose hneg / 2 + 1))
  else 0

private lemma ex315SourceCoord_posRay {N r : ℕ} (h : IsNonuniformParam N r) (n : ℕ) :
    ex315SourceCoord N r (posRay N r n) =
      if n % 2 = 0 then (1 / 2 : ℂ) ^ (n / 2) else (1 / 3 : ℂ) ^ (n / 2 + 1) := by
  classical
  have hpos : ∃ m : ℕ, posRay N r m = posRay N r n := ⟨n, rfl⟩
  rw [ex315SourceCoord, dite_eq_left hpos, posRay_injective h (Classical.choose_spec hpos)]

private lemma ex315SourceCoord_negRay {N r : ℕ} (h : IsNonuniformParam N r) (n : ℕ) :
    ex315SourceCoord N r (negRay N r n) =
      if n % 2 = 0 then -((1 / 2 : ℂ) ^ (n / 2 + 1)) else -((1 / 3 : ℂ) ^ (n / 2 + 1)) := by
  classical
  have hnot : ¬ ∃ m : ℕ, posRay N r m = negRay N r n := fun ⟨m, hm⟩ ↦ posRay_ne_negRay h m n hm
  have hneg : ∃ m : ℕ, negRay N r m = negRay N r n := ⟨n, rfl⟩
  rw [ex315SourceCoord, dite_eq_right hnot, dite_eq_left hneg,
    negRay_injective h (Classical.choose_spec hneg)]

private lemma ex315SourceCoord_ne_zero {N r : ℕ} (h : IsNonuniformParam N r)
    (l : NonuniformIdx N r) : ex315SourceCoord N r l ≠ 0 := by
  rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [ex315SourceCoord_posRay h]
    split_ifs <;> exact pow_ne_zero _ (by norm_num)
  · rw [ex315SourceCoord_negRay h]
    split_ifs <;> exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))

private lemma norm_ex315SourceCoord_sq_posRay {N r : ℕ} (h : IsNonuniformParam N r) (n : ℕ) :
    ‖ex315SourceCoord N r (posRay N r n)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ (n / 2) := by
  rw [ex315SourceCoord_posRay h]
  split_ifs
  · rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [norm_pow, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    have hpow1 : (1 / 3 : ℝ) ^ (n / 2 + 1) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
      calc (1 / 3 : ℝ) ^ (n / 2 + 1) ≤ (1 / 3 : ℝ) ^ (n / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        _ ≤ (1 / 2 : ℝ) ^ (n / 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc ((1 / 3 : ℝ) ^ (n / 2 + 1)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow1 2
      _ = (1 / 4 : ℝ) ^ (n / 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma norm_ex315SourceCoord_sq_negRay {N r : ℕ} (h : IsNonuniformParam N r) (n : ℕ) :
    ‖ex315SourceCoord N r (negRay N r n)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ (n / 2) := by
  rw [ex315SourceCoord_negRay h]
  split_ifs
  · rw [norm_neg, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hpow1 : (1 / 2 : ℝ) ^ (n / 2 + 1) ≤ (1 / 2 : ℝ) ^ (n / 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    calc ((1 / 2 : ℝ) ^ (n / 2 + 1)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow1 2
      _ = (1 / 4 : ℝ) ^ (n / 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · rw [norm_neg, norm_pow, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    have hpow1 : (1 / 3 : ℝ) ^ (n / 2 + 1) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
      calc (1 / 3 : ℝ) ^ (n / 2 + 1) ≤ (1 / 3 : ℝ) ^ (n / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        _ ≤ (1 / 2 : ℝ) ^ (n / 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc ((1 / 3 : ℝ) ^ (n / 2 + 1)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow1 2
      _ = (1 / 4 : ℝ) ^ (n / 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma summable_half_div_two : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n / 2)) := by
  let f : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ (n / 2)
  have hgeom : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heven : Summable (fun m : ℕ ↦ f (2 * m)) := by
    simpa [f, Nat.mul_div_right _ (by omega : 0 < 2)] using hgeom
  have hodd : Summable (fun m : ℕ ↦ f (2 * m + 1)) := by
    simpa [f, show ∀ m, (2 * m + 1) / 2 = m by intro m; omega] using hgeom
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    Equiv.ofBijective (Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1))
      ⟨fun a b hab ↦ by
        rcases a with m | m <;> rcases b with k | k <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
        · congr 1; omega
        · omega
        · omega
        · congr 1; omega,
      fun n ↦ by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · exact ⟨Sum.inl m, rfl⟩
        · exact ⟨Sum.inr m, rfl⟩⟩
  rw [← e.summable_iff]
  exact Summable.sum _ heven hodd

private lemma ex315SourceCoord_memℓp {N r : ℕ} (h : IsNonuniformParam N r) :
    Memℓp (ex315SourceCoord N r) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]
  simp_rw [Real.rpow_two]
  let e : ℕ ⊕ ℕ ≃ NonuniformIdx N r :=
    Equiv.ofBijective (Sum.elim (posRay N r) (negRay N r))
      ⟨fun a b hab ↦ by
        rcases a with n₁ | n₁ <;> rcases b with n₂ | n₂
        · exact congrArg Sum.inl (posRay_injective h hab)
        · exact (posRay_ne_negRay h n₁ n₂ hab).elim
        · exact (posRay_ne_negRay h n₂ n₁ hab.symm).elim
        · exact congrArg Sum.inr (negRay_injective h hab),
      fun l ↦ by
        rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact ⟨Sum.inl n, rfl⟩
        · exact ⟨Sum.inr n, rfl⟩⟩
  rw [← e.summable_iff]
  exact Summable.sum _
    (summable_half_div_two.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun n ↦ norm_ex315SourceCoord_sq_posRay h n))
    (summable_half_div_two.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun n ↦ norm_ex315SourceCoord_sq_negRay h n))

/-- Nonvanishing geometric-decay source vector in `ℓ²(Λ)` with coordinates `(1/2)^m`,
`(1/3)^{m+1}`, `-(1/2)^{m+1}`, and `-(1/3)^{m+1}` along the positive and negative rays. -/
@[nolint defsWithUnderscore]
def ex315SourceVec {N r : ℕ} (h : IsNonuniformParam N r) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  ⟨ex315SourceCoord N r, ex315SourceCoord_memℓp h⟩

/-- Coordinate formula for `ex315SourceVec` at `0`. -/
@[simp, grind =] theorem ex315SourceVec_evenPt_zero {N r : ℕ} (h : IsNonuniformParam N r) :
    ex315SourceVec h (evenPt N r 0) = 1 := by
  have h0 : evenPt N r 0 = posRay N r 0 := by simpa using (posRay_two_mul N r 0).symm
  change ex315SourceCoord N r (evenPt N r 0) = 1
  rw [h0, ex315SourceCoord_posRay h]; simp

/-- Every coordinate of `ex315SourceVec h` is nonzero. -/
theorem ex315SourceVec_apply_ne_zero {N r : ℕ} (h : IsNonuniformParam N r)
    (l : NonuniformIdx N r) : ex315SourceVec h l ≠ 0 :=
  ex315SourceCoord_ne_zero h l

/-- `ex315SourceVec h ≠ 0`. -/
theorem ex315SourceVec_ne_zero {N r : ℕ} (h : IsNonuniformParam N r) : ex315SourceVec h ≠ 0 := by
  intro hz
  have h0 := congrArg (fun v : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 ↦ v (evenPt N r 0)) hz
  rw [ex315SourceVec_evenPt_zero] at h0
  exact one_ne_zero h0

/-- One-dimensional closed subspace `ℂ ∙ ex315SourceVec h` of `ℓ²(Λ)`. -/
@[nolint defsWithUnderscore]
def ex315Submodule {N r : ℕ} (h : IsNonuniformParam N r) :
    Submodule ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :=
  ℂ ∙ ex315SourceVec h

/-- Completeness of the one-dimensional subspace `ex315Submodule h`. -/
scoped instance instCompleteSpaceEx315Submodule {N r : ℕ} (h : IsNonuniformParam N r) :
    CompleteSpace ↥(ex315Submodule h) :=
  have : FiniteDimensional ℂ ↥(ex315Submodule h) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  FiniteDimensional.completeSpace ℂ _

/-- Pairwise distinct eigenvalues in `(0, 1/2]` equal to `(2n + 2)⁻¹` along `posRay N r n` and
`(2n + 3)⁻¹` along `negRay N r n`. -/
@[nolint defsWithUnderscore]
def ex315Eig (N r : ℕ) (l : NonuniformIdx N r) : ℂ := by
  classical
  exact if hpos : ∃ n : ℕ, posRay N r n = l then
    ((2 * Classical.choose hpos + 2 : ℕ) : ℂ)⁻¹
  else if hneg : ∃ n : ℕ, negRay N r n = l then
    ((2 * Classical.choose hneg + 3 : ℕ) : ℂ)⁻¹
  else 0

/-- Evaluation of `ex315Eig` along `posRay N r n`. -/
@[grind =] theorem ex315Eig_posRay {N r : ℕ} (h : IsNonuniformParam N r) (n : ℕ) :
    ex315Eig N r (posRay N r n) = ((2 * n + 2 : ℕ) : ℂ)⁻¹ := by
  classical
  have hpos : ∃ m : ℕ, posRay N r m = posRay N r n := ⟨n, rfl⟩
  rw [ex315Eig, dite_eq_left hpos, posRay_injective h (Classical.choose_spec hpos)]

/-- Evaluation of `ex315Eig` along `negRay N r n`. -/
@[grind =] theorem ex315Eig_negRay {N r : ℕ} (h : IsNonuniformParam N r) (n : ℕ) :
    ex315Eig N r (negRay N r n) = ((2 * n + 3 : ℕ) : ℂ)⁻¹ := by
  classical
  have hnot : ¬ ∃ m : ℕ, posRay N r m = negRay N r n := fun ⟨m, hm⟩ ↦ posRay_ne_negRay h m n hm
  have hneg : ∃ m : ℕ, negRay N r m = negRay N r n := ⟨n, rfl⟩
  rw [ex315Eig, dite_eq_right hnot, dite_eq_left hneg,
    negRay_injective h (Classical.choose_spec hneg)]

private lemma ex315Eig_injective {N r : ℕ} (h : IsNonuniformParam N r) :
    Function.Injective (ex315Eig N r) := by
  intro l₁ l₂ heq
  rcases exists_posRay_or_negRay l₁ with ⟨n₁, rfl⟩ | ⟨n₁, rfl⟩ <;>
    rcases exists_posRay_or_negRay l₂ with ⟨n₂, rfl⟩ | ⟨n₂, rfl⟩
  · simp only [ex315Eig_posRay h, inv_inj, Nat.cast_inj] at heq
    have : n₁ = n₂ := by omega
    rw [this]
  · simp only [ex315Eig_posRay h, ex315Eig_negRay h, inv_inj, Nat.cast_inj] at heq
    omega
  · simp only [ex315Eig_negRay h, ex315Eig_posRay h, inv_inj, Nat.cast_inj] at heq
    omega
  · simp only [ex315Eig_negRay h, inv_inj, Nat.cast_inj] at heq
    have : n₁ = n₂ := by omega
    rw [this]

private lemma norm_ex315Eig_le_half (N r : ℕ) (l : NonuniformIdx N r) :
    ‖ex315Eig N r l‖ ≤ 1 / 2 := by
  classical
  rw [ex315Eig]
  split_ifs with hpos hneg
  · rw [norm_inv, Complex.norm_natCast]
    have h2 : (2 : ℝ) ≤ ((2 * Classical.choose hpos + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * Classical.choose hpos + 2)
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  · rw [norm_inv, Complex.norm_natCast]
    have h2 : (2 : ℝ) ≤ ((2 * Classical.choose hneg + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * Classical.choose hneg + 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  · norm_num

/-- Bounded diagonal operator on `ℓ²(Λ)` with eigenvalues `ex315Eig N r` (`‖A‖ ≤ 1 / 2`). -/
@[nolint defsWithUnderscore]
def ex315Op (N r : ℕ) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  diagL2Op (ex315Eig N r) (by norm_num) (norm_ex315Eig_le_half N r)

/-- Coordinatewise evaluation of `ex315Op N r`. -/
@[simp, grind =] theorem ex315Op_apply (N r : ℕ) (x : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
    (l : NonuniformIdx N r) : ex315Op N r x l = ex315Eig N r l * x l :=
  diagL2Op_apply _ _ _ x l

/-- Spectral condition `(1 : ℂ) ∉ spectrum ℂ (ex315Op N r)`. -/
theorem one_notin_spectrum_ex315Op (N r : ℕ) : (1 : ℂ) ∉ spectrum ℂ (ex315Op N r) := by
  have hnorm : ‖ex315Op N r‖ ≤ 1 / 2 :=
    norm_diagL2Op_le _ (by norm_num) (norm_ex315Eig_le_half N r)
  have hρ : spectralRadius ℂ (ex315Op N r) < 1 := by
    refine (spectralRadius_le_nnNorm (ex315Op N r)).trans_lt ?_
    have hlt : (‖ex315Op N r‖₊ : ℝ) < 1 := hnorm.trans_lt (by norm_num)
    exact_mod_cast hlt
  have hmem : (1 : ℂ) ∈ resolventSet ℂ (ex315Op N r) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hρ)
  exact spectrum.notMem_iff.mpr (spectrum.mem_resolventSet_iff.mp hmem)

/-- Rank-one measurement family supported at `evenPt N r 0` with value
`(1 - ex315Op N r) (ex315SourceVec h)`, and `0` elsewhere. -/
@[nolint defsWithUnderscore]
def ex315Sample {N r : ℕ} (h : IsNonuniformParam N r) (j : NonuniformIdx N r) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  let _ := Classical.decEq (NonuniformIdx N r)
  if j = evenPt N r 0 then (1 - ex315Op N r) (ex315SourceVec h) else 0

/-- `ex315Sample h` is a Bessel family with bound `‖(1 - ex315Op N r) (ex315SourceVec h)‖ ^ 2`. -/
theorem ex315Sample_isBesselFamily {N r : ℕ} (h : IsNonuniformParam N r) :
    IsBesselFamily ℂ (ex315Sample h) (‖(1 - ex315Op N r) (ex315SourceVec h)‖ ^ 2) := by
  classical
  refine isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩
  have hsupp : ∀ j : NonuniformIdx N r, j ∉ ({evenPt N r 0} : Finset (NonuniformIdx N r)) →
      ‖⟪ex315Sample h j, x⟫_ℂ‖ ^ 2 = 0 := fun j hj ↦ by
    have hne : j ≠ evenPt N r 0 := by simpa using hj
    simp [ex315Sample, hne]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  have h0 : ex315Sample h (evenPt N r 0) = (1 - ex315Op N r) (ex315SourceVec h) := by
    simp [ex315Sample]
  rw [h0]
  calc ‖⟪(1 - ex315Op N r) (ex315SourceVec h), x⟫_ℂ‖ ^ 2
      ≤ (‖(1 - ex315Op N r) (ex315SourceVec h)‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ x) 2
    _ = ‖(1 - ex315Op N r) (ex315SourceVec h)‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

/-- The projected resolvent family `{P_W (I - A^*)⁻¹ (ex315Sample h j)}` forms a Hilbert frame for
the one-dimensional closed subspace `ex315Submodule h`. -/
theorem ex315_projected_isHilbertFrame {N r : ℕ} (h : IsNonuniformParam N r) :
    ∃ α' β' : ℝ, IsHilbertFrame ℂ
      (fun j : NonuniformIdx N r ↦
        (ex315Submodule h).orthogonalProjectionOnto
          ((spectrum.notMem_iff.mp (one_notin_spectrum_ex315Op N r)).star.unit⁻¹.1
            (ex315Sample h j)))
      α' β' := by
  classical
  let hu := spectrum.notMem_iff.mp (one_notin_spectrum_ex315Op N r)
  let hv := hu.star
  let v : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ := hv.unit
  have hadj : (ex315Op N r).adjoint = ex315Op N r := by
    rw [ex315Op, diagL2Op_adjoint]
    ext x l
    simp only [diagL2Op_apply]
    have hreal : star (ex315Eig N r l) = ex315Eig N r l := by rw [ex315Eig]; split_ifs <;> simp
    rw [hreal]
  have hstar_one_sub : star (1 - ex315Op N r) = 1 - ex315Op N r := by
    rw [star_sub, star_one, ContinuousLinearMap.star_eq_adjoint, hadj]
  have hv_apply : (v⁻¹ : _).1 ((1 - ex315Op N r) (ex315SourceVec h)) = ex315SourceVec h := by
    change ((v⁻¹ : _).1 * (1 - ex315Op N r)) (ex315SourceVec h) = ex315SourceVec h
    have hv_eq : v.1 = 1 - ex315Op N r := by
      rw [hv.unit_spec, show algebraMap ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) 1 - ex315Op N r = 1 - ex315Op N r by simp,
        hstar_one_sub]
    have hmul : (v⁻¹ : _).1 * v.1 = 1 := by simp
    rw [← hv_eq, hmul, one_apply_eq_self]
  let w0 : ↥(ex315Submodule h) := ⟨ex315SourceVec h, Submodule.mem_span_singleton_self _⟩
  have hw0_norm : 0 < ‖w0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by
    intro hz
    exact ex315SourceVec_ne_zero h (congrArg Subtype.val hz)))
  let f : NonuniformIdx N r → ↥(ex315Submodule h) := fun j ↦
    (ex315Submodule h).orthogonalProjectionOnto ((v⁻¹ : _).1 (ex315Sample h j))
  have hf0 : f (evenPt N r 0) = w0 := by
    dsimp only [f]
    have hs0 : ex315Sample h (evenPt N r 0) = (1 - ex315Op N r) (ex315SourceVec h) := by
      simp [ex315Sample]
    rw [hs0, hv_apply]
    exact (ex315Submodule h).orthogonalProjectionOnto_mem_subspace_eq_self w0
  have hf_ne : ∀ j : NonuniformIdx N r, j ≠ evenPt N r 0 → f j = 0 := fun j hj ↦ by
    simp [f, ex315Sample, hj]
  refine ⟨‖w0‖ ^ 2, ‖w0‖ ^ 2, isHilbertFrame_iff.mpr ⟨hw0_norm, le_rfl, fun x ↦ ?_⟩⟩
  have hsupp : ∀ j : NonuniformIdx N r, j ∉ ({evenPt N r 0} : Finset (NonuniformIdx N r)) →
      ‖⟪f j, x⟫_ℂ‖ ^ 2 = 0 := fun j hj ↦ by
    rw [hf_ne j (by simpa using hj), inner_zero_left, norm_zero, zero_pow two_ne_zero]
  have hx_span : x ∈ Submodule.span ℂ ({w0} : Set ↥(ex315Submodule h)) := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
  have htsum : (∑' j : NonuniformIdx N r, ‖⟪f j, c • w0⟫_ℂ‖ ^ 2) = ‖w0‖ ^ 2 * ‖c • w0‖ ^ 2 := by
    rw [tsum_eq_sum hsupp, Finset.sum_singleton, hf0, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm, norm_smul, mul_pow, mul_pow]
    ring
  exact ⟨summable_of_ne_finset_zero hsupp, htsum.ge, htsum.le⟩

private lemma ex315_solve_ray {m : ℕ} (v : Fin m → ℂ) (hv : Function.Injective v)
    (gcoef b : Fin m → ℂ) (hg : ∀ i : Fin m, gcoef i ≠ 0) :
    ∃ a : Fin m → ℂ, ∀ k : Fin m, (∑ i : Fin m, a i * (v i ^ k.1 * gcoef i)) = b k := by
  let M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.transpose (Matrix.vandermonde v) * Matrix.diagonal gcoef
  have hdet : IsUnit M.det := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    refine IsUnit.mk0 _ (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv) ?_)
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg i
  refine ⟨Matrix.mulVec M⁻¹ b, fun k ↦ ?_⟩
  have hmul : Matrix.mulVec (M * M⁻¹) b = b := by
    rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec] at hmul
  have hk := congrFun hmul k
  rw [Matrix.mulVec, dotProduct] at hk
  refine Eq.trans ?_ hk
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hMki : M k i = v i ^ k.1 * gcoef i := by
    simp [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.diagonal_apply]
  rw [hMki, mul_comm]

/-- For every `K : ℕ` and scalar `c : ℂ`, there exist initial states `x0, xNeg2 ∈ ℓ²(Λ)` such
that `finiteDataCLM h (ex315Op N r) (ex315Sample_isBesselFamily h) K (x0, xNeg2, c • w) = 0`. -/
theorem ex315_exists_zero_finiteDataCLM {N r : ℕ} (h : IsNonuniformParam N r)
    (K : ℕ) (c : ℂ) :
    ∃ x0 xNeg2 : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2,
      finiteDataCLM h (ex315Op N r) (ex315Sample_isBesselFamily h) K
        (x0, xNeg2, c • (ex315SourceVec h)) = 0 := by
  classical
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨0, 0, ?_⟩
    ext l
    exact (mem_finWindow_iff.mp l.2).elim (fun ⟨n, hn, _⟩ ↦ (by omega))
      (fun ⟨n, hn, _⟩ ↦ (by omega))
  let m : ℕ := 2 * K
  let A := ex315Op N r
  let g0 := (1 - A) (ex315SourceVec h)
  let vPos : Fin m → ℂ := fun i ↦ ex315Eig N r (posRay N r i.1)
  let vNeg : Fin m → ℂ := fun i ↦ ex315Eig N r (negRay N r i.1)
  have hvPos : Function.Injective vPos := fun i j hij ↦ Fin.ext (posRay_injective h
    (ex315Eig_injective h hij))
  have hvNeg : Function.Injective vNeg := fun i j hij ↦ Fin.ext (negRay_injective h
    (ex315Eig_injective h hij))
  have h1_sub_ne : ∀ l : NonuniformIdx N r, 1 - ex315Eig N r l ≠ 0 := fun l heq ↦ by
    have hnorm1 : ‖ex315Eig N r l‖ = 1 := by
      have : ex315Eig N r l = 1 := (sub_eq_zero.mp heq).symm
      rw [this, norm_one]
    linarith [norm_ex315Eig_le_half N r l]
  let gPos : Fin m → ℂ := fun i ↦ star (g0 (posRay N r i.1))
  let gNeg : Fin m → ℂ := fun i ↦ star (g0 (negRay N r i.1))
  have hgPos : ∀ i : Fin m, gPos i ≠ 0 := fun i ↦ by
    dsimp only [gPos, g0]
    rw [star_ne_zero, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply]
    change ex315SourceVec h (posRay N r i.1) -
      ex315Op N r (ex315SourceVec h) (posRay N r i.1) ≠ 0
    rw [ex315Op_apply]
    rw [show ex315SourceVec h (posRay N r i.1) - ex315Eig N r (posRay N r i.1) *
        ex315SourceVec h (posRay N r i.1) =
        (1 - ex315Eig N r (posRay N r i.1)) * ex315SourceVec h (posRay N r i.1) by ring]
    exact mul_ne_zero (h1_sub_ne _) (ex315SourceVec_apply_ne_zero h _)
  have hgNeg : ∀ i : Fin m, gNeg i ≠ 0 := fun i ↦ by
    dsimp only [gNeg, g0]
    rw [star_ne_zero, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply]
    change ex315SourceVec h (negRay N r i.1) -
      ex315Op N r (ex315SourceVec h) (negRay N r i.1) ≠ 0
    rw [ex315Op_apply]
    rw [show ex315SourceVec h (negRay N r i.1) - ex315Eig N r (negRay N r i.1) *
        ex315SourceVec h (negRay N r i.1) =
        (1 - ex315Eig N r (negRay N r i.1)) * ex315SourceVec h (negRay N r i.1) by ring]
    exact mul_ne_zero (h1_sub_ne _) (ex315SourceVec_apply_ne_zero h _)
  let bPos : Fin m → ℂ := fun k ↦
    -(c * ⟪g0, ∑ t ∈ Finset.range k.1, (A ^ t) (ex315SourceVec h)⟫_ℂ)
  let bNeg : Fin m → ℂ := fun k ↦
    -(c * ⟪g0, ∑ t ∈ Finset.range k.1, (A ^ t) (ex315SourceVec h)⟫_ℂ)
  obtain ⟨a, ha⟩ := ex315_solve_ray vPos hvPos gPos bPos hgPos
  obtain ⟨d, hd⟩ := ex315_solve_ray vNeg hvNeg gNeg bNeg hgNeg
  let x0 : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
    ∑ i : Fin m, a i • lp.single 2 (posRay N r i.1) (1 : ℂ)
  let xNeg2 : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
    ∑ i : Fin m, d i • lp.single 2 (negRay N r i.1) (1 : ℂ)
  refine ⟨x0, xNeg2, ?_⟩
  have hdata_zero : ∀ l : finWindow N r K,
      ⟪g0, nonuniformState A x0 xNeg2 (c • ex315SourceVec h) l.1⟫_ℂ = 0 := by
    intro l
    rcases mem_finWindow_iff.mp l.2 with ⟨k, hk, hl⟩ | ⟨k, hk, hl⟩
    · rw [← hl, nonuniformState_posRay h, affineOrbit_eq_pow_add_sum]
      have hsum_A : (∑ t ∈ Finset.range k, (A ^ t) (c • ex315SourceVec h)) =
          c • ∑ t ∈ Finset.range k, (A ^ t) (ex315SourceVec h) := by
        simp_rw [map_smul, Finset.smul_sum]
      rw [hsum_A, inner_add_right, inner_smul_right]
      have hpow_x0 : ⟪g0, (A ^ k) x0⟫_ℂ =
          ∑ i : Fin m, a i * (vPos i ^ k * gPos i) := by
        dsimp only [x0]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, inner_smul_right]
        have hsingle : (A ^ k) (lp.single 2 (posRay N r i.1) (1 : ℂ)) =
            lp.single 2 (posRay N r i.1) (vPos i ^ k) := by
          ext j
          change ((ex315Op N r ^ k) (lp.single 2 (posRay N r i.1) (1 : ℂ))) j = _
          rw [ex315Op, diagL2Op_pow]
          by_cases hj : j = posRay N r i.1
          · subst hj; simp [vPos, lp.single_apply]
          · simp [lp.single_apply, Pi.single_eq_of_ne hj]
        rw [hsingle, lp.inner_single_right, RCLike.inner_apply]
        dsimp only [gPos]; simp only [starRingEnd_apply]
      rw [hpow_x0, ha ⟨k, hk⟩]; simp [bPos]
    · rw [← hl, nonuniformState_negRay h, affineOrbit_eq_pow_add_sum]
      have hsum_A : (∑ t ∈ Finset.range k, (A ^ t) (c • ex315SourceVec h)) =
          c • ∑ t ∈ Finset.range k, (A ^ t) (ex315SourceVec h) := by
        simp_rw [map_smul, Finset.smul_sum]
      rw [hsum_A, inner_add_right, inner_smul_right]
      have hpow_xNeg2 : ⟪g0, (A ^ k) xNeg2⟫_ℂ =
          ∑ i : Fin m, d i * (vNeg i ^ k * gNeg i) := by
        dsimp only [xNeg2]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, inner_smul_right]
        have hsingle : (A ^ k) (lp.single 2 (negRay N r i.1) (1 : ℂ)) =
            lp.single 2 (negRay N r i.1) (vNeg i ^ k) := by
          ext j
          change ((ex315Op N r ^ k) (lp.single 2 (negRay N r i.1) (1 : ℂ))) j = _
          rw [ex315Op, diagL2Op_pow]
          by_cases hj : j = negRay N r i.1
          · subst hj; simp [vNeg, lp.single_apply]
          · simp [lp.single_apply, Pi.single_eq_of_ne hj]
        rw [hsingle, lp.inner_single_right, RCLike.inner_apply]
        dsimp only [gNeg]; simp only [starRingEnd_apply]
      rw [hpow_xNeg2, hd ⟨k, hk⟩]; simp [bNeg]
  ext l j
  change finiteDataCLM h (ex315Op N r) (ex315Sample_isBesselFamily h) K
      (x0, xNeg2, c • ex315SourceVec h) l j = 0
  rw [finiteDataCLM_apply_entry]
  by_cases hj : j = evenPt N r 0
  · subst hj
    have hs0 : ex315Sample h (evenPt N r 0) = g0 := by simp [ex315Sample, g0, A]
    rw [hs0, hdata_zero l]
  · simp [ex315Sample, hj]

/-- Stable finite-time recovery of `ex315Submodule h` under `ex315Op N r` and `ex315Sample h` fails
for every window size `K : ℕ`, despite `{P_W (I - A^*)⁻¹ g_j}` forming a Hilbert frame for `W`. -/
theorem ex315_not_isStablyRecoverableFinite {N r : ℕ} (h : IsNonuniformParam N r) (K : ℕ) :
    ¬ IsStablyRecoverableFinite h (ex315Op N r) (ex315Submodule h)
      (ex315Sample_isBesselFamily h) K := by
  rintro ⟨R, hR⟩
  obtain ⟨x0, xNeg2, hzero⟩ := ex315_exists_zero_finiteDataCLM h K 1
  let w0 : ↥(ex315Submodule h) := ⟨ex315SourceVec h, Submodule.mem_span_singleton_self _⟩
  have hrec := hR x0 xNeg2 w0
  rw [one_smul] at hzero
  rw [hzero, map_zero] at hrec
  exact ex315SourceVec_ne_zero h hrec.symm

end Example315

end Papers.arxiv_2501_16949
