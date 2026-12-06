module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Algebra.Order.Chebyshev

/-!
# Measurement Spaces and Bounded Diagonal Operators

Formalization of the measurement spaces `\mathcal{B}(\ell^2(\iota), \mathbb{C}^\kappa)` and
`\mathcal{B}(\ell^2(\iota), \ell^\infty(\iota))` over general index types `ι, κ : Type*`
(Definitions 3.2–3.3), together with row-wise operator norm identities (Lemma 3.6),
constant-row operators, and bounded diagonal operators `diagL2Op` on `ℓ²(ι, ℂ)`.

## Main declarations

- Finite-row space: `FiniteRowSpace`, `finiteRowSpace_norm_eq`, `norm_row_le_finiteRowSpace`,
  `sum_norm_sq_le_finiteRowSpace_sq`, `finiteRowSpace_norm_sq_le_card_mul_sum_sq`,
  `finiteRowSpaceOpEquiv`.
- Doubly infinite bounded-row space: `opMatrixEntry`, `norm_opMatrixEntry_le`,
  `memℓp_opMatrixEntry`, `opRow`, `norm_opRow_le`, `norm_opRow_eq_sqrt_tsum`,
  `hasSum_opMatrixEntry_mul`, `apply_eq_tsum_opMatrixEntry`, `norm_apply_le_opRow`,
  `opNorm_eq_iSup_norm_opRow`, `opNorm_eq_sSup_norm_opRow`, `opNorm_eq_iSup_sqrt_tsum`,
  `boundedRowOpOfRows`, `opNorm_boundedRowOpOfRows`, `constRowOp`, `norm_constRowOp`.
- Diagonal `ℓ²` operators: `diagL2Op`, `diagL2Op_def`, `diagL2Op_apply`, `norm_diagL2Op_le`,
  `diagL2Op_single`, `diagL2Op_adjoint`, `diagL2Op_pow`, `isUnit_one_sub_diagL2Op`,
  `one_sub_diagL2Op_inv_apply`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Section 3):

- Definitions 3.2–3.3 (Section 3, ll. 187–199): `FiniteRowSpace`, `finiteRowSpace_norm_eq`,
  `finiteRowSpaceOpEquiv`, `opRow`.
- Lemma 3.6 (Subsection 3.2, ll. 275–282): `opNorm_eq_iSup_norm_opRow`,
  `opNorm_eq_sSup_norm_opRow`, `opNorm_eq_iSup_sqrt_tsum`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2501_16949

/-! ### Helper lemmas for bounded linear functionals on `ℓ²(ι, ℂ)` -/

section ScalarFunctionalHelpers

variable {ι : Type*}

private lemma inner_star_eq_tsum (r x : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪star r, x⟫_ℂ = ∑' j, r j * x j := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private def clmToScalarEntry (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ) (j : ι) : ℂ := by
  classical exact φ (lp.single 2 j 1)

private lemma clmToScalarEntry_def [DecidableEq ι] (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ) (j : ι) :
    clmToScalarEntry φ j = φ (lp.single 2 j 1) := by
  rw [clmToScalarEntry]
  congr 1
  ext k
  simp [lp.single_apply, Pi.single_apply]

private lemma tsum_norm_sq_lp_local {α : Type*} (c : lp (fun _ : α ↦ ℂ) 2) :
    (∑' i : α, ‖c i‖ ^ 2) = ‖c‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at hn
  simpa [Real.rpow_two] using hn.symm

private lemma memℓp_of_forall_sum_sq_le {α : Type*} (f : α → ℂ) {C : ℝ}
    (h : ∀ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C) : Memℓp f 2 := by
  refine memℓp_gen' (C := C) fun s ↦ ?_
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  rw [h2]; simp_rw [Real.rpow_two]
  exact h s

private lemma norm_le_of_forall_sum_sq_le {α : Type*} (c : lp (fun _ : α ↦ ℂ) 2) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ s : Finset α, ∑ i ∈ s, ‖c i‖ ^ 2 ≤ C ^ 2) : ‖c‖ ≤ C := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine lp.norm_le_of_forall_sum_le (by rw [h2]; positivity) hC fun s ↦ ?_
  rw [h2]; simp_rw [Real.rpow_two]
  exact hc s

private lemma sum_sq_norm_clmToScalarEntry_le (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ)
    (s : Finset ι) : ∑ j ∈ s, ‖clmToScalarEntry φ j‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  classical
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  set S : ℝ := ∑ j ∈ s, ‖clmToScalarEntry φ j‖ ^ 2
  by_cases hS : S = 0
  · rw [hS]; exact sq_nonneg _
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
  let y : lp (fun _ : ι ↦ ℂ) 2 := ∑ j ∈ s, lp.single 2 j (star (clmToScalarEntry φ j))
  have hy_norm : ‖y‖ ^ 2 = S := by
    have hn := lp.norm_sum_single (E := fun _ : ι ↦ ℂ) (p := 2) (by rw [h2]; positivity)
      (fun j ↦ star (clmToScalarEntry φ j)) s
    rw [h2] at hn; simpa [y, S, Real.rpow_two] using hn
  have hφy : φ y = ((S : ℝ) : ℂ) := by
    have hsingle : ∀ j : ι,
        φ (lp.single 2 j (star (clmToScalarEntry φ j))) =
          ((‖clmToScalarEntry φ j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
      have hs1 : lp.single (E := fun _ : ι ↦ ℂ) 2 j (star (clmToScalarEntry φ j)) =
          star (clmToScalarEntry φ j) • lp.single 2 j 1 := by
        simpa [smul_eq_mul, mul_one] using
          lp.single_smul (E := fun _ : ι ↦ ℂ) 2 j (star (clmToScalarEntry φ j)) (1 : ℂ)
      rw [hs1, map_smul, smul_eq_mul, ← clmToScalarEntry_def, RCLike.star_def, RCLike.conj_mul]
      push_cast; rfl
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hsingle j]; simp [S]
  have hle1 : S ≤ ‖φ‖ * ‖y‖ := by
    calc S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      _ = ‖φ y‖ := by rw [hφy]
      _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
  exact le_of_mul_le_mul_left (by
    calc S * S = S ^ 2 := (sq S).symm
      _ ≤ (‖φ‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hle1 2
      _ = S * ‖φ‖ ^ 2 := by rw [mul_pow, hy_norm, mul_comm]) hS_pos

private lemma memℓp_clmToScalarEntry (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ) :
    Memℓp (clmToScalarEntry φ) 2 :=
  memℓp_of_forall_sum_sq_le _ (sum_sq_norm_clmToScalarEntry_le φ)

private def clmToScalarRow (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨clmToScalarEntry φ, memℓp_clmToScalarEntry φ⟩

private lemma norm_clmToScalarRow_le (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ) :
    ‖clmToScalarRow φ‖ ≤ ‖φ‖ :=
  norm_le_of_forall_sum_sq_le _ (norm_nonneg φ) (sum_sq_norm_clmToScalarEntry_le φ)

private lemma clmToScalar_hasSum (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ)
    (x : lp (fun _ : ι ↦ ℂ) 2) : HasSum (fun j ↦ clmToScalarEntry φ j * x j) (φ x) := by
  classical
  have hx : HasSum (fun j ↦ lp.single (E := fun _ : ι ↦ ℂ) 2 j (x j)) x :=
    lp.hasSum_single (E := fun _ : ι ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top x
  have hterm : (fun j ↦ φ (lp.single (E := fun _ : ι ↦ ℂ) 2 j (x j))) =
      fun j ↦ clmToScalarEntry φ j * x j := by
    funext j
    have hs1 : lp.single (E := fun _ : ι ↦ ℂ) 2 j (x j) = x j • lp.single 2 j 1 := by
      simpa [smul_eq_mul, mul_one] using
        lp.single_smul (E := fun _ : ι ↦ ℂ) 2 j (x j) (1 : ℂ)
    rw [hs1, map_smul, smul_eq_mul, ← clmToScalarEntry_def, mul_comm]
  simpa [hterm] using φ.hasSum hx

private lemma clmToScalar_apply_eq_inner (φ : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] ℂ)
    (x : lp (fun _ : ι ↦ ℂ) 2) : φ x = ⟪star (clmToScalarRow φ), x⟫_ℂ := by
  rw [inner_star_eq_tsum]
  exact (clmToScalar_hasSum φ x).tsum_eq.symm

end ScalarFunctionalHelpers

/-! ### Finite-row measurement space `\mathcal{B}(\ell^2(\iota), \mathbb{C}^\kappa)` -/

section FiniteRowSpace

variable (ι κ : Type*) [Fintype κ]

/-- Finite-row measurement space `\mathcal{B}(\ell^2(\iota), \mathbb{C}^\kappa)`, modeled as
the `ℓ¹` direct sum `PiLp 1 (fun _ : κ ↦ ℓ²(ι, ℂ))` so that `‖T‖ = ∑ i : κ, ‖T i‖`. -/
@[nolint defsWithUnderscore]
abbrev FiniteRowSpace := PiLp 1 (fun _ : κ ↦ lp (fun _ : ι ↦ ℂ) 2)

variable {ι κ}

/-- The norm on `FiniteRowSpace ι κ` equals the `ℓ¹` sum of the `ℓ²` norms of its rows. -/
theorem finiteRowSpace_norm_eq (T : FiniteRowSpace ι κ) : ‖T‖ = ∑ i : κ, ‖T i‖ :=
  PiLp.norm_eq_of_L1 T

/-- Each row norm `‖T i‖` is bounded by `‖T‖` in `FiniteRowSpace ι κ`. -/
theorem norm_row_le_finiteRowSpace (T : FiniteRowSpace ι κ) (i : κ) : ‖T i‖ ≤ ‖T‖ :=
  PiLp.norm_apply_le T i

/-- Sum of squared row norms is bounded by `‖T‖ ^ 2` in `FiniteRowSpace ι κ`. -/
theorem sum_norm_sq_le_finiteRowSpace_sq (T : FiniteRowSpace ι κ) :
    ∑ i : κ, ‖T i‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  rw [finiteRowSpace_norm_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- Cauchy–Schwarz upper bound `‖T‖ ^ 2 ≤ Fintype.card κ * ∑ i : κ, ‖T i‖ ^ 2`. -/
theorem finiteRowSpace_norm_sq_le_card_mul_sum_sq (T : FiniteRowSpace ι κ) :
    ‖T‖ ^ 2 ≤ Fintype.card κ * ∑ i : κ, ‖T i‖ ^ 2 := by
  rw [finiteRowSpace_norm_eq]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : κ ↦ ‖T i‖)

private def finiteRowToOp (T : FiniteRowSpace ι κ) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] (κ → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x i ↦ ⟪star (T i), x⟫_ℂ
      map_add' := fun x y ↦ by ext i; exact inner_add_right _ x y
      map_smul' := fun c x ↦ by ext i; simp [inner_smul_right] }
    ‖T‖
    (fun x ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mpr fun i ↦
      (norm_inner_le_norm (star (T i)) x).trans (by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_right (norm_row_le_finiteRowSpace T i) (norm_nonneg x)))

private def finiteRowToOpLinearEquiv :
    FiniteRowSpace ι κ ≃ₗ[ℂ] (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] (κ → ℂ)) where
  toFun := finiteRowToOp
  map_add' T₁ T₂ := by
    ext x i
    change ⟪star (T₁ i + T₂ i), x⟫_ℂ = ⟪star (T₁ i), x⟫_ℂ + ⟪star (T₂ i), x⟫_ℂ
    rw [star_add, inner_add_left]
  map_smul' c T := by
    ext x i
    change ⟪star (c • T i), x⟫_ℂ = c * ⟪star (T i), x⟫_ℂ
    simp [star_smul, inner_smul_left]
  invFun L := WithLp.toLp 1 fun i ↦ clmToScalarRow ((ContinuousLinearMap.proj (R := ℂ) i).comp L)
  left_inv T := by
    ext i j
    change clmToScalarEntry
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (finiteRowToOp T)) j = T i j
    classical
    rw [clmToScalarEntry_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    change ⟪star (T i), lp.single 2 j 1⟫_ℂ = T i j
    simp [lp.inner_single_right, RCLike.inner_apply]
  right_inv L := by
    ext x i
    change ⟪star (clmToScalarRow ((ContinuousLinearMap.proj (R := ℂ) i).comp L)), x⟫_ℂ = L x i
    rw [← clmToScalar_apply_eq_inner]; rfl

variable (ι κ) in
/-- Topological linear isomorphism between the finite-row measurement space `FiniteRowSpace ι κ`
and bounded linear operators `ℓ²(ι, ℂ) →L[ℂ] (κ → ℂ)`. -/
@[nolint defsWithUnderscore]
def finiteRowSpaceOpEquiv : FiniteRowSpace ι κ ≃L[ℂ] (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] (κ → ℂ)) :=
  finiteRowToOpLinearEquiv.toContinuousLinearEquivOfBounds 1 (Fintype.card κ)
    (fun T ↦ by
      change ‖finiteRowToOp T‖ ≤ 1 * ‖T‖
      rw [one_mul]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _)
    (fun L ↦ by
      change ‖WithLp.toLp 1 fun i ↦
          clmToScalarRow ((ContinuousLinearMap.proj (R := ℂ) i).comp L)‖ ≤
        (Fintype.card κ : ℝ) * ‖L‖
      rw [PiLp.norm_eq_of_L1]
      calc ∑ i : κ, ‖clmToScalarRow ((ContinuousLinearMap.proj (R := ℂ) i).comp L)‖
          ≤ ∑ i : κ, ‖(ContinuousLinearMap.proj (R := ℂ) i).comp L‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_clmToScalarRow_le _
        _ ≤ ∑ _i : κ, ‖L‖ := Finset.sum_le_sum fun i _ ↦
            opNorm_le_bound _ (norm_nonneg L) fun x ↦ by
              simpa using (norm_le_pi_norm (L x) i).trans (L.le_opNorm x)
        _ = (Fintype.card κ : ℝ) * ‖L‖ := by simp)

/-- Definitional characterization of `finiteRowSpaceOpEquiv`. -/
theorem finiteRowSpaceOpEquiv_def (T : FiniteRowSpace ι κ) (x : lp (fun _ : ι ↦ ℂ) 2) (i : κ) :
    finiteRowSpaceOpEquiv ι κ T x i = ⟪star (T i), x⟫_ℂ := by rfl

/-- Coordinatewise series expansion of `finiteRowSpaceOpEquiv`. -/
@[simp, grind =] theorem finiteRowSpaceOpEquiv_apply (T : FiniteRowSpace ι κ)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : κ) :
    finiteRowSpaceOpEquiv ι κ T x i = ∑' j, T i j * x j := inner_star_eq_tsum (T i) x

/-- Coordinatewise evaluation of the inverse of `finiteRowSpaceOpEquiv`. -/
@[simp, grind =] theorem finiteRowSpaceOpEquiv_symm_apply [DecidableEq ι]
    (L : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] (κ → ℂ)) (i : κ) (j : ι) :
    (finiteRowSpaceOpEquiv ι κ).symm L i j = L (lp.single 2 j 1) i := by
  change clmToScalarEntry ((ContinuousLinearMap.proj (R := ℂ) i).comp L) j = _
  rw [clmToScalarEntry_def]; rfl

end FiniteRowSpace

/-! ### Doubly infinite bounded-row space `\mathcal{B}(\ell^2(\iota), \ell^\infty(\iota))` -/

section BoundedRowSpace

variable {ι : Type*}

/-- Matrix entry `a_{ij} := (T e_j)_i` of a bounded linear operator `T : ℓ²(ι, ℂ) →L[ℂ] ℓ^∞(ι, ℂ)`.
-/
@[nolint defsWithUnderscore]
def opMatrixEntry (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) : ℂ :=
  clmToScalarEntry ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T) j

/-- Definitional formula `opMatrixEntry T i j = (T (lp.single 2 j 1)) i`. -/
theorem opMatrixEntry_def [DecidableEq ι]
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    opMatrixEntry T i j = (T (lp.single 2 j 1)) i := by
  change clmToScalarEntry ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T) j = _
  rw [clmToScalarEntry_def]
  rfl

@[simp, grind =] theorem opMatrixEntry_add
    (T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    opMatrixEntry (T + S) i j = opMatrixEntry T i j + opMatrixEntry S i j := by
  simp [opMatrixEntry, clmToScalarEntry]

@[simp, grind =] theorem opMatrixEntry_smul (c : ℂ)
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    opMatrixEntry (c • T) i j = c * opMatrixEntry T i j := by simp [opMatrixEntry, clmToScalarEntry]

@[simp, grind =] theorem opMatrixEntry_zero (i j : ι) :
    opMatrixEntry (0 : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) i j = 0 := by
  simp [opMatrixEntry, clmToScalarEntry]

@[simp, grind =] theorem opMatrixEntry_neg
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    opMatrixEntry (-T) i j = -opMatrixEntry T i j := by simp [opMatrixEntry, clmToScalarEntry]

@[simp, grind =] theorem opMatrixEntry_sub
    (T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    opMatrixEntry (T - S) i j = opMatrixEntry T i j - opMatrixEntry S i j := by
  simp [opMatrixEntry, clmToScalarEntry]

/-- Entrywise norm bound `‖opMatrixEntry T i j‖ ≤ ‖T‖`. -/
theorem norm_opMatrixEntry_le (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    ‖opMatrixEntry T i j‖ ≤ ‖T‖ := by
  classical
  rw [opMatrixEntry_def]
  calc ‖(T (lp.single 2 j (1 : ℂ))) i‖
      ≤ ‖T (lp.single 2 j (1 : ℂ))‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ i
    _ ≤ ‖T‖ * ‖lp.single (E := fun _ : ι ↦ ℂ) 2 j (1 : ℂ)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp [lp.norm_single]

/-- Each matrix row `j ↦ opMatrixEntry T i j` belongs to `ℓ²(ι, ℂ)`. -/
theorem memℓp_opMatrixEntry (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    Memℓp (opMatrixEntry T i) 2 :=
  memℓp_clmToScalarEntry ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T)

/-- The `i`-th row of `T : ℓ²(ι, ℂ) →L[ℂ] ℓ^∞(ι, ℂ)` as an element of `ℓ²(ι, ℂ)`. -/
@[nolint defsWithUnderscore]
def opRow (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨opMatrixEntry T i, memℓp_opMatrixEntry T i⟩

/-- Definitional coercion of `opRow T i` to `ι → ℂ`. -/
theorem opRow_def (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    (opRow T i : ι → ℂ) = opMatrixEntry T i := by rfl

@[simp, grind =] theorem opRow_apply
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i j : ι) :
    opRow T i j = opMatrixEntry T i j := by rfl

@[simp, grind =] theorem opRow_add (T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)
    (i : ι) : opRow (T + S) i = opRow T i + opRow S i := by ext j; simp

@[simp, grind =] theorem opRow_smul (c : ℂ)
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    opRow (c • T) i = c • opRow T i := by ext j; simp

@[simp, grind =] theorem opRow_zero (i : ι) :
    opRow (0 : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) i = 0 := by ext j; simp

@[simp, grind =] theorem opRow_neg
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    opRow (-T) i = -opRow T i := by ext j; simp

@[simp, grind =] theorem opRow_sub (T S : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)
    (i : ι) : opRow (T - S) i = opRow T i - opRow S i := by ext j; simp

/-- Every row `opRow T i` has `ℓ²` norm at most `‖T‖`. -/
theorem norm_opRow_le (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    ‖opRow T i‖ ≤ ‖T‖ := by
  have hle : ‖clmToScalarRow ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T)‖ ≤
      ‖(lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T‖ :=
    norm_clmToScalarRow_le _
  have hcomp : ‖(lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T‖ ≤ ‖T‖ :=
    opNorm_le_bound _ (norm_nonneg T) fun x ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (T x) i).trans (T.le_opNorm x)
  exact hle.trans hcomp

/-- Rowwise `ℓ²`-norm formula `‖opRow T i‖ = √(∑' j, ‖opMatrixEntry T i j‖ ^ 2)`. -/
theorem norm_opRow_eq_sqrt_tsum (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    ‖opRow T i‖ = √(∑' j, ‖opMatrixEntry T i j‖ ^ 2) := by
  have h := tsum_norm_sq_lp_local (opRow T i)
  simp_rw [opRow_apply] at h
  rw [h, Real.sqrt_sq (norm_nonneg _)]

/-- Unconditional `HasSum` expansion `∑' j, opMatrixEntry T i j * x j = (T x) i`. -/
theorem hasSum_opMatrixEntry_mul (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : HasSum (fun j ↦ opMatrixEntry T i j * x j) ((T x) i) :=
  clmToScalar_hasSum ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T) x

/-- Unconditional series expansion `(T x) i = ∑' j, opMatrixEntry T i j * x j`. -/
theorem apply_eq_tsum_opMatrixEntry (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : (T x) i = ∑' j, opMatrixEntry T i j * x j :=
  (hasSum_opMatrixEntry_mul T x i).tsum_eq.symm

/-- Rowwise Cauchy–Schwarz bound `‖(T x) i‖ ≤ ‖opRow T i‖ * ‖x‖`. -/
theorem norm_apply_le_opRow (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : ‖(T x) i‖ ≤ ‖opRow T i‖ * ‖x‖ := by
  have hinner : (T x) i = ⟪star (opRow T i), x⟫_ℂ :=
    clmToScalar_apply_eq_inner ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) ⊤ i).comp T) x
  rw [hinner]
  simpa [norm_star] using norm_inner_le_norm (star (opRow T i)) x

/-- Operator norm identity `‖T‖ = ⨆ i : ι, ‖opRow T i‖`. -/
theorem opNorm_eq_iSup_norm_opRow
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) : ‖T‖ = ⨆ i : ι, ‖opRow T i‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hT : T = 0 := by ext x i; exact (IsEmpty.false i).elim
    simp [hT]
  · have hbdd : BddAbove (Set.range fun i : ι ↦ ‖opRow T i‖) :=
      ⟨‖T‖, by rintro _ ⟨i, rfl⟩; exact norm_opRow_le T i⟩
    refine le_antisymm ?_ (ciSup_le (norm_opRow_le T))
    refine opNorm_le_bound _ (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
    refine lp.norm_le_of_forall_le (mul_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (norm_nonneg x)) fun i ↦ ?_
    exact (norm_apply_le_opRow T x i).trans
      (mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (norm_nonneg x))

/-- Operator norm formula `‖T‖ = ⨆ i : ι, √(∑' j, ‖opMatrixEntry T i j‖ ^ 2)`. -/
theorem opNorm_eq_iSup_sqrt_tsum
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) :
    ‖T‖ = ⨆ i : ι, √(∑' j, ‖opMatrixEntry T i j‖ ^ 2) := by
  simp_rw [← norm_opRow_eq_sqrt_tsum T]
  exact opNorm_eq_iSup_norm_opRow T

/-- Operator norm identity `‖T‖ = sSup (Set.range fun i : ι ↦ ‖opRow T i‖)` for arbitrary `ι`. -/
theorem opNorm_eq_sSup_norm_opRow (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) :
    ‖T‖ = sSup (Set.range fun i : ι ↦ ‖opRow T i‖) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hT : T = 0 := by ext x i; exact (IsEmpty.false i).elim
    simp [hT, Set.range_eq_empty]
  · exact opNorm_eq_iSup_norm_opRow T

private lemma sSup_norm_range_nonneg (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) : 0 ≤ sSup (Set.range fun i ↦ ‖r i‖) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne; exact (norm_nonneg (r i₀)).trans (le_csSup hbdd ⟨i₀, rfl⟩)
  · rw [not_nonempty_iff] at hne; simp [Set.range_eq_empty]

/-- Bounded operator `ℓ²(ι, ℂ) →L[ℂ] ℓ^∞(ι, ℂ)` constructed from a norm-bounded family of `ℓ²`
rows `r : ι → ℓ²(ι, ℂ)`. -/
@[nolint defsWithUnderscore]
def boundedRowOpOfRows (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ ⟪star (r i), x⟫_ℂ, memℓp_infty <|
        ⟨sSup (Set.range fun i ↦ ‖r i‖) * ‖x‖, by
          rintro _ ⟨i, rfl⟩
          exact (norm_inner_le_norm (star (r i)) x).trans (by
            rw [norm_star]
            exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨i, rfl⟩) (norm_nonneg x))⟩⟩
      map_add' := fun x y ↦ by ext i; exact inner_add_right _ x y
      map_smul' := fun c x ↦ by ext i; simp [inner_smul_right] }
    (sSup (Set.range fun i ↦ ‖r i‖))
    (fun x ↦ lp.norm_le_of_forall_le (mul_nonneg (sSup_norm_range_nonneg r hbdd) (norm_nonneg x))
      fun i ↦ (norm_inner_le_norm (star (r i)) x).trans (by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨i, rfl⟩) (norm_nonneg x)))

/-- Definitional formula for `boundedRowOpOfRows`. -/
theorem boundedRowOpOfRows_def (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (boundedRowOpOfRows r hbdd x) i = ⟪star (r i), x⟫_ℂ := by rfl

@[simp, grind =] theorem boundedRowOpOfRows_apply (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (boundedRowOpOfRows r hbdd x) i = ∑' j, r i j * x j := inner_star_eq_tsum (r i) x

@[simp, grind =] theorem opMatrixEntry_boundedRowOpOfRows (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) (i j : ι) :
    opMatrixEntry (boundedRowOpOfRows r hbdd) i j = r i j := by
  classical
  rw [opMatrixEntry_def, boundedRowOpOfRows_def, lp.inner_single_right, lp.star_apply,
    RCLike.inner_apply, starRingEnd_apply, star_star, one_mul]

@[simp, grind =] theorem opRow_boundedRowOpOfRows (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) (i : ι) :
    opRow (boundedRowOpOfRows r hbdd) i = r i := by ext j; simp

/-- Operator norm of `boundedRowOpOfRows r hbdd`. -/
theorem opNorm_boundedRowOpOfRows (r : ι → lp (fun _ : ι ↦ ℂ) 2)
    (hbdd : BddAbove (Set.range fun i ↦ ‖r i‖)) :
    ‖boundedRowOpOfRows r hbdd‖ = sSup (Set.range fun i ↦ ‖r i‖) := by
  simp [opNorm_eq_sSup_norm_opRow]

/-- Operator `ℓ²(ι, ℂ) →L[ℂ] ℓ^∞(ι, ℂ)` all of whose rows equal a fixed vector `z : ℓ²(ι, ℂ)`. -/
@[nolint defsWithUnderscore]
def constRowOp (z : lp (fun _ : ι ↦ ℂ) 2) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤ :=
  boundedRowOpOfRows (fun _ ↦ z) (bddAbove_singleton.mono Set.range_const_subset)

/-- Definitional formula for `constRowOp`. -/
theorem constRowOp_def (z : lp (fun _ : ι ↦ ℂ) 2) :
    constRowOp z =
      boundedRowOpOfRows (fun _ ↦ z) (bddAbove_singleton.mono Set.range_const_subset) := by rfl

@[simp, grind =] theorem constRowOp_apply (z : lp (fun _ : ι ↦ ℂ) 2)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : (constRowOp z x) i = ∑' j, z j * x j :=
  boundedRowOpOfRows_apply _ _ x i

@[simp, grind =] theorem opMatrixEntry_constRowOp (z : lp (fun _ : ι ↦ ℂ) 2) (i j : ι) :
    opMatrixEntry (constRowOp z) i j = z j := opMatrixEntry_boundedRowOpOfRows _ _ i j

@[simp, grind =] theorem opRow_constRowOp (z : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    opRow (constRowOp z) i = z := opRow_boundedRowOpOfRows _ _ i

/-- Operator norm identity `‖constRowOp z‖ = ‖z‖`. -/
theorem norm_constRowOp (z : lp (fun _ : ι ↦ ℂ) 2) : ‖constRowOp z‖ = ‖z‖ := by
  rw [constRowOp_def, opNorm_boundedRowOpOfRows]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [lp.eq_zero' z, Set.range_eq_empty]
  · simp [Set.range_const]

end BoundedRowSpace

/-! ### Bounded diagonal operators on `ℓ²(ι, ℂ)` -/

section DiagonalL2

variable {ι : Type*}

private lemma diagL2_memℓp (μ : ι → ℂ) {M : ℝ} (hμ : ∀ i, ‖μ i‖ ≤ M)
    (x : lp (fun _ : ι ↦ ℂ) 2) : Memℓp (fun i ↦ μ i * x i) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hx : Summable (fun i : ι ↦ ‖x i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  refine memℓp_gen ?_
  rw [h2]
  simp_rw [Real.rpow_two, norm_mul]
  have hle : ∀ i : ι, (‖μ i‖ * ‖x i‖) ^ 2 ≤ M ^ 2 * ‖x i‖ ^ 2 := fun i ↦ by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hμ i) 2) (sq_nonneg _)
  exact (hx.mul_left (M ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle

/-- Bounded diagonal linear operator `x ↦ (i ↦ μ i * x i)` on `ℓ²(ι, ℂ)` when `∀ i, ‖μ i‖ ≤ M`.
-/
@[nolint defsWithUnderscore]
def diagL2Op (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ μ i * x i, diagL2_memℓp μ hμ x⟩
      map_add' := fun x y ↦ by
        ext i
        change μ i * (x + y) i = (⟨fun j ↦ μ j * x j, diagL2_memℓp μ hμ x⟩ +
          ⟨fun j ↦ μ j * y j, diagL2_memℓp μ hμ y⟩ : lp (fun _ : ι ↦ ℂ) 2) i
        rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
        dsimp only
        ring
      map_smul' := fun c x ↦ by
        ext i
        change μ i * (c • x) i = (c • (⟨fun j ↦ μ j * x j, diagL2_memℓp μ hμ x⟩ :
          lp (fun _ : ι ↦ ℂ) 2)) i
        rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        dsimp only
        ring }
    M
    (fun x ↦ by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine lp.norm_le_of_tsum_le (by rw [h2]; positivity) (mul_nonneg hM (norm_nonneg x)) ?_
      rw [h2]
      simp_rw [Real.rpow_two]
      have hxsum : Summable (fun i : ι ↦ ‖x i‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
      have hxtsum : (∑' i : ι, ‖x i‖ ^ 2) = ‖x‖ ^ 2 := by
        have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
        rw [h2] at hn
        simpa [Real.rpow_two] using hn.symm
      have hle : ∀ i : ι, ‖μ i * x i‖ ^ 2 ≤ M ^ 2 * ‖x i‖ ^ 2 := fun i ↦ by
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hμ i) 2) (sq_nonneg _)
      have hmusum : Summable (fun i : ι ↦ ‖μ i * x i‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (diagL2_memℓp μ hμ x).summable (by rw [h2]; positivity)
      have hmul := hmusum.tsum_le_tsum hle (hxsum.mul_left (M ^ 2))
      simpa [tsum_mul_left, hxtsum, mul_pow] using hmul)

/-- Definitional coordinate formula for `diagL2Op`. -/
theorem diagL2Op_def (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    diagL2Op μ hM hμ x i = μ i * x i := by rfl

/-- Coordinatewise evaluation of `diagL2Op`. -/
@[simp, grind =] theorem diagL2Op_apply (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M)
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    diagL2Op μ hM hμ x i = μ i * x i := by rfl

/-- Operator norm bound `‖diagL2Op μ hM hμ‖ ≤ M`. -/
theorem norm_diagL2Op_le (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M) :
    ‖diagL2Op μ hM hμ‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- Action of `diagL2Op` on a standard basis vector `lp.single 2 i c`. -/
@[simp, grind =] theorem diagL2Op_single [DecidableEq ι] (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ i, ‖μ i‖ ≤ M) (i : ι) (c : ℂ) :
    diagL2Op μ hM hμ (lp.single 2 i c) = lp.single 2 i (μ i * c) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [lp.single_apply]
  · simp [lp.single_apply, Pi.single_eq_of_ne hji]

/-- Adjoint of `diagL2Op μ hM hμ` is `diagL2Op` with conjugated eigenvalues `star (μ i)`. -/
theorem diagL2Op_adjoint (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M) :
    (diagL2Op μ hM hμ).adjoint =
      diagL2Op (fun i ↦ star (μ i)) hM (fun i ↦ by simpa [norm_star] using hμ i) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  simp [RCLike.inner_apply]
  ring

/-- Coordinatewise formula for powers `(diagL2Op μ hM hμ ^ n) x i = μ i ^ n * x i`. -/
@[simp, grind =] theorem diagL2Op_pow (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M)
    (n : ℕ) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    ((diagL2Op μ hM hμ ^ n) x) i = (μ i) ^ n * x i := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, diagL2Op_apply, ih, pow_succ', mul_assoc]

/-- Invertibility of `1 - diagL2Op μ hM hμ` when `1 - μ i ≠ 0` and `(1 - μ i)⁻¹` are uniformly
bounded. -/
theorem isUnit_one_sub_diagL2Op (μ : ι → ℂ) {M C : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M)
    (hC : 0 ≤ C) (hne : ∀ i, 1 - μ i ≠ 0) (hinv : ∀ i, ‖(1 - μ i)⁻¹‖ ≤ C) :
    IsUnit (1 - diagL2Op μ hM hμ) := by
  let S := diagL2Op (fun i ↦ (1 - μ i)⁻¹) hC hinv
  have hright : (1 - diagL2Op μ hM hμ) * S = 1 := by
    ext x i
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
      diagL2Op_apply, diagL2Op_apply, one_apply_eq_self]
    have h1 : 1 - μ i ≠ 0 := hne i
    calc (1 - μ i)⁻¹ * x i - μ i * ((1 - μ i)⁻¹ * x i)
        = ((1 - μ i) * (1 - μ i)⁻¹) * x i := by ring
      _ = 1 * x i := by rw [mul_inv_cancel₀ h1]
      _ = x i := one_mul _
  have hleft : S * (1 - diagL2Op μ hM hμ) = 1 := by
    ext x i
    rw [mul_apply_eq_comp, diagL2Op_apply, sub_apply, one_apply_eq_self, lp.coeFn_sub,
      Pi.sub_apply, diagL2Op_apply]
    have h1 : 1 - μ i ≠ 0 := hne i
    calc (1 - μ i)⁻¹ * (x i - μ i * x i)
        = ((1 - μ i)⁻¹ * (1 - μ i)) * x i := by ring
      _ = 1 * x i := by rw [inv_mul_cancel₀ h1]
      _ = x i := one_mul _
  exact ⟨⟨1 - diagL2Op μ hM hμ, S, hright, hleft⟩, rfl⟩

/-- Coordinate formula for the inverse of `1 - diagL2Op μ hM hμ`. -/
theorem one_sub_diagL2Op_inv_apply (μ : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, ‖μ i‖ ≤ M)
    (hne : ∀ i, 1 - μ i ≠ 0) (hu : IsUnit (1 - diagL2Op μ hM hμ))
    (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    ((hu.unit⁻¹ : (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)ˣ).1 x) i =
      (1 - μ i)⁻¹ * x i := by
  let y := (hu.unit⁻¹ : (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)ˣ).1 x
  have hmul : (1 - diagL2Op μ hM hμ) y = x := by
    change ((1 - diagL2Op μ hM hμ) * (hu.unit⁻¹ :
      (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)ˣ).1) x = x
    have h1 : (1 - diagL2Op μ hM hμ) * (hu.unit⁻¹ :
        (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)ˣ).1 = 1 := by simp
    rw [h1, one_apply_eq_self]
  have hyi : (1 - μ i) * y i = x i := by
    have hi := congrArg (fun v : lp (fun _ : ι ↦ ℂ) 2 ↦ v i) hmul
    rw [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, diagL2Op_apply] at hi
    calc (1 - μ i) * y i = y i - μ i * y i := by ring
      _ = x i := hi
  calc y i = ((1 - μ i)⁻¹ * (1 - μ i)) * y i := by rw [inv_mul_cancel₀ (hne i), one_mul]
    _ = (1 - μ i)⁻¹ * ((1 - μ i) * y i) := by ring
    _ = (1 - μ i)⁻¹ * x i := by rw [hyi]

end DiagonalL2

end Papers.arxiv_2501_16949
