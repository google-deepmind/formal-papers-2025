module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.ErrorBounds

/-!
# Normal-Step Perturbation Formulas and Variational Estimates (`arxiv-2502.11302`)

Formalizes the continuous normal-step perturbation formula `epsVFormula` and the per-step
variational bound `norm_vBar_sub_v_le_of_bounds` covering all four zero/nonzero combinations of
`J_k^T c_k` and `J̄_k^T c̄_k` (`Lemma 4.5`, `body.tex:506-511`).

## Main declarations

- `epsVFormula`, `epsVFormula_def`, `epsVFormula_nonneg`, `epsVFormula_pos`.
- `norm_vBar_sub_v_le_of_bounds`.

## Source correspondence

* `body.tex`, `Lemma 4.5` (`(30)`,
  `body.tex:506-511`, `body.tex:409-513`).

## Formalization notes

* `body.tex:423-511` divides by `‖J_k^T c_k‖` and `‖J̄_k^T c̄_k‖` without guarding zero gradients;
  `epsVFormula` takes `max` with `ω * (JSup * epsC + (cISup + sSup + epsC) * epsJ)`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Matrix & Variational Helpers for Normal-Step Perturbation -/

section Helpers

private lemma l2_opNorm_transpose_eq {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma toEuclideanLin_sub_apply {m p : Type*} [Fintype p] [DecidableEq p]
    (A B : Matrix m p ℝ) (x : EuclideanSpace ℝ p) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i; change ((A - B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i - (B *ᵥ x.ofLp) i
  rw [Matrix.sub_mulVec, Pi.sub_apply]

private lemma toEuclideanLin_mul_apply {m k p : Type*} [Fintype k] [DecidableEq k]
    [Fintype p] [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; change ((1 : Matrix m m ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [Matrix.one_mulVec]

private lemma cfcSqrt_mul_transpose_isSymm {m : ℕ} {col : Type*} [Fintype col]
    (A : Matrix (Fin m) col ℝ) : (CFC.sqrt (A * Aᵀ))ᵀ = CFC.sqrt (A * Aᵀ) := by
  classical
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq

private lemma l2_opNorm_cfcSqrt_mul_transpose {m : ℕ} {col : Type*} [Fintype col]
    [DecidableEq col] (A : Matrix (Fin m) col ℝ) : ‖CFC.sqrt (A * Aᵀ)‖ = ‖A‖ := by
  have hPSD : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hR_sq : ‖CFC.sqrt (A * Aᵀ)‖ ^ 2 = ‖A * Aᵀ‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt (A * Aᵀ))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_mul_transpose_isSymm A,
      CFC.sqrt_mul_sqrt_self _ hPSD.nonneg] at h
    rw [sq, ← h]
  have hA_sq : ‖A‖ ^ 2 = ‖A * Aᵀ‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      l2_opNorm_transpose_eq] at h
    rw [sq, ← h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hR_sq.trans hA_sq.symm)

private lemma norm_cfcSqrt_mul_transpose_toEuclideanLin {m : ℕ} {col : Type*} [Fintype col]
    (A : Matrix (Fin m) col ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    ‖(CFC.sqrt (A * Aᵀ)).toEuclideanLin t‖ = ‖Aᵀ.toEuclideanLin t‖ := by
  classical
  let R := CFC.sqrt (A * Aᵀ)
  have hPSD : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h_lhs : ‖R.toEuclideanLin t‖ ^ 2 = ⟪t, (A * Aᵀ).toEuclideanLin t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have hadj : Rᵀ.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← LinearMap.adjoint_inner_right, ← hadj, cfcSqrt_mul_transpose_isSymm A,
      ← toEuclideanLin_mul_apply R R t, CFC.sqrt_mul_sqrt_self _ hPSD.nonneg]
  have h_rhs : ‖Aᵀ.toEuclideanLin t‖ ^ 2 = ⟪t, (A * Aᵀ).toEuclideanLin t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have hadj : A.toEuclideanLin = LinearMap.adjoint Aᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [← LinearMap.adjoint_inner_right, ← hadj, ← toEuclideanLin_mul_apply A Aᵀ t]
  exact h_lhs.trans h_rhs.symm

private lemma inner_toEuclideanLin_transpose_left {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ p) : ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma isNormalTRStep_variational {n q : ℕ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v w : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hv : IsNormalTRStep J c ω v) (hw_mem : w ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (hw_norm : ‖w‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖) :
    0 ≤ ⟪c + J.toEuclideanLin v, J.toEuclideanLin (w - v)⟫_ℝ := by
  have hθ_ineq : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ 2 * ⟪c + J.toEuclideanLin v, J.toEuclideanLin (w - v)⟫_ℝ +
        θ * ‖J.toEuclideanLin (w - v)‖ ^ 2 := by
    intro θ hθ; let u := (1 - θ) • v + θ • w; have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    have hu_norm : ‖u‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ := by
      calc ‖u‖ ≤ ‖(1 - θ) • v‖ + ‖θ • w‖ := norm_add_le _ _
        _ = (1 - θ) * ‖v‖ + θ * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hθ.1.le]
        _ ≤ (1 - θ) * (ω * ‖Jᵀ.toEuclideanLin c‖) + θ * (ω * ‖Jᵀ.toEuclideanLin c‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hv.norm_le h1)
              (mul_le_mul_of_nonneg_left hw_norm hθ.1.le)
        _ = ω * ‖Jᵀ.toEuclideanLin c‖ := by ring
    have hobj := hv.obj_le
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hv.mem_range) (Submodule.smul_mem _ _ hw_mem))
      hu_norm
    have hexp : c + J.toEuclideanLin u =
        (c + J.toEuclideanLin v) + θ • J.toEuclideanLin (w - v) := by
      rw [show u = v + θ • (w - v) by simp only [u, sub_smul, one_smul, smul_sub]; abel,
        map_add, map_smul]; abel
    rw [hexp, norm_add_sq_real (c + J.toEuclideanLin v) (θ • J.toEuclideanLin (w - v)),
      inner_smul_right, norm_smul, Real.norm_of_nonneg hθ.1.le, mul_pow] at hobj
    exact nonneg_of_mul_nonneg_right (by linarith only [hobj] :
      0 ≤ θ * (2 * ⟪c + J.toEuclideanLin v, J.toEuclideanLin (w - v)⟫_ℝ +
        θ * ‖J.toEuclideanLin (w - v)‖ ^ 2)) hθ.1
  by_contra hlt; push Not at hlt
  let a := ⟪c + J.toEuclideanLin v, J.toEuclideanLin (w - v)⟫_ℝ
  let b := ‖J.toEuclideanLin (w - v)‖ ^ 2; have hb_nn : 0 ≤ b := sq_nonneg _
  let θ := min (1 : ℝ) ((-a) / (b + 1))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith only [hb_nn]))
  have hbound := hθ_ineq θ ⟨hθ_pos, min_le_left _ _⟩
  have hθb : θ * b ≤ (-a) * (b / (b + 1)) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb_nn).trans_eq (by ring)
  have hprod : (-a) * (b / (b + 1)) < -a := by
    nlinarith only [hlt, (div_lt_one (by linarith only [hb_nn])).mpr (lt_add_one b)]
  change 0 ≤ 2 * a + θ * b at hbound; linarith only [hbound, hθb, hprod, hlt]

private lemma norm_sub_div_mul_norm_le {E : Type*} [NormedAddCommGroup E] (x y : E) (hy : 0 < ‖y‖) :
    |1 - ‖x‖ / ‖y‖| * ‖y‖ ≤ ‖y - x‖ := by
  have hid : |1 - ‖x‖ / ‖y‖| * ‖y‖ = |‖y‖ - ‖x‖| := by
    calc |1 - ‖x‖ / ‖y‖| * ‖y‖ = |(‖y‖ - ‖x‖) / ‖y‖| * ‖y‖ := by congr 2; field_simp
      _ = |‖y‖ - ‖x‖| / ‖y‖ * ‖y‖ := by rw [abs_div, abs_of_pos hy]
      _ = |‖y‖ - ‖x‖| := div_mul_cancel₀ _ hy.ne'
  rw [hid]; exact abs_norm_sub_norm_le y x

end Helpers

/-! ### 2. `epsVFormula` and Uniform Normal-Step Perturbation (`Lemma 4.5`) -/

section NormalStepPerturbation

variable {n q : ℕ}

/-- Explicit continuous upper bound on `‖v̄_k - v_k‖` taking `max` with
`ω * (JSup * epsC + (cISup + sSup + epsC) * epsJ)` to cover zero-gradient cases continuously
without division by zero. -/
def epsVFormula (ω cISup sSup JSup σBarJ σJ epsC epsJ : ℝ) : ℝ :=
  let cBarSup := cISup + sSup; let gramErr := epsJ * (epsJ + 2 * JSup)
  let gErr := JSup * epsC + (cBarSup + epsC) * epsJ
  let epsT1 := σJ ^ 2 * (JSup + epsJ) *
    (ω * (JSup + epsJ) * (cBarSup + epsC) * gramErr +
      2 * JSup * epsC + (cBarSup + epsC) * epsJ + (cBarSup + epsC) * Real.sqrt gramErr)
  let epsT2 := ω * Real.sqrt σBarJ *
    (gErr + (JSup * cBarSup + gErr) * Real.sqrt σJ * Real.sqrt gramErr)
  max (epsJ * ω * Real.sqrt σBarJ * (JSup * cBarSup) + (JSup + epsJ) * (epsT1 + epsT2))
    (ω * gErr)

theorem epsVFormula_def (ω cISup sSup JSup σBarJ σJ epsC epsJ : ℝ) :
    epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ =
      let cBarSup := cISup + sSup; let gramErr := epsJ * (epsJ + 2 * JSup)
      let gErr := JSup * epsC + (cBarSup + epsC) * epsJ
      let epsT1 := σJ ^ 2 * (JSup + epsJ) *
        (ω * (JSup + epsJ) * (cBarSup + epsC) * gramErr +
          2 * JSup * epsC + (cBarSup + epsC) * epsJ + (cBarSup + epsC) * Real.sqrt gramErr)
      let epsT2 := ω * Real.sqrt σBarJ *
        (gErr + (JSup * cBarSup + gErr) * Real.sqrt σJ * Real.sqrt gramErr)
      max (epsJ * ω * Real.sqrt σBarJ * (JSup * cBarSup) + (JSup + epsJ) * (epsT1 + epsT2))
        (ω * gErr) := by rfl

/-- Nonnegativity of `epsVFormula` when all parameters are nonnegative. -/
theorem epsVFormula_nonneg {ω cISup sSup JSup σBarJ σJ epsC epsJ : ℝ}
    (hω : 0 ≤ ω) (hc : 0 ≤ cISup) (hs : 0 ≤ sSup) (hJ : 0 ≤ JSup)
    (hC : 0 ≤ epsC) (hE : 0 ≤ epsJ) :
    0 ≤ epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ := by
  rw [epsVFormula_def]
  exact le_max_of_le_right (mul_nonneg hω
    (add_nonneg (mul_nonneg hJ hC) (mul_nonneg (add_nonneg (add_nonneg hc hs) hC) hE)))

/-- Strict positivity of `epsVFormula` under positive parameters. -/
theorem epsVFormula_pos {ω cISup sSup JSup σBarJ σJ epsC epsJ : ℝ}
    (hω : 0 < ω) (hc : 0 ≤ cISup) (hs : 0 ≤ sSup) (hJ : 0 < JSup)
    (hC : 0 < epsC) (hE : 0 ≤ epsJ) :
    0 < epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ := by
  rw [epsVFormula_def]
  exact lt_max_of_lt_right (mul_pos hω (add_pos_of_pos_of_nonneg (mul_pos hJ hC)
    (mul_nonneg (add_nonneg (add_nonneg hc hs) hC.le) hE)))

private lemma variational_tHat_inner_le {q n : ℕ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {c cBar : EuclideanSpace ℝ (Fin q)}
    {ω : ℝ} {v vBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hv : IsNormalTRStep J c ω v) (hvBar : IsNormalTRStep JBar cBar ω vBar)
    (hG_pd : (J * Jᵀ).PosDef) (hGBar_pd : (JBar * JBarᵀ).PosDef)
    {tStar tBarStar : EuclideanSpace ℝ (Fin q)}
    (htStar : Jᵀ.toEuclideanLin tStar = v) (htBarStar : JBarᵀ.toEuclideanLin tBarStar = vBar)
    (hg_ne : Jᵀ.toEuclideanLin c ≠ 0) (hgBar_ne : JBarᵀ.toEuclideanLin cBar ≠ 0) :
    let G := J * Jᵀ; let GBar := JBar * JBarᵀ
    let R := CFC.sqrt G; let RBar := CFC.sqrt GBar
    let κ := ‖Jᵀ.toEuclideanLin c‖ / ‖JBarᵀ.toEuclideanLin cBar‖
    let tHatStar := κ • (R⁻¹ * RBar).toEuclideanLin tBarStar
    let dR := R.toEuclideanLin (tHatStar - tStar)
    let errVec := (G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar) +
      (1 - κ) • RBar.toEuclideanLin cBar + RBar.toEuclideanLin (c - cBar) +
      (R - RBar).toEuclideanLin c
    ‖Jᵀ.toEuclideanLin tHatStar‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ ∧
      ‖G.toEuclideanLin (tHatStar - tStar)‖ ^ 2 ≤ ⟪errVec, dR⟫_ℝ := by
  let g := Jᵀ.toEuclideanLin c; let gBar := JBarᵀ.toEuclideanLin cBar
  let κ : ℝ := ‖g‖ / ‖gBar‖
  have hκ_pos : 0 < κ := div_pos (norm_pos_iff.mpr hg_ne) (norm_pos_iff.mpr hgBar_ne)
  let G := J * Jᵀ; let GBar := JBar * JBarᵀ; let R := CFC.sqrt G; let RBar := CFC.sqrt GBar
  have hR_pd := posDef_cfcSqrt_of_posDef hG_pd; have hRBar_pd := posDef_cfcSqrt_of_posDef hGBar_pd
  have hR_symm : Rᵀ = R := cfcSqrt_mul_transpose_isSymm J
  have hRBar_symm : RBarᵀ = RBar := cfcSqrt_mul_transpose_isSymm JBar
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG_pd.posSemidef.nonneg
  have hRBarRBar : RBar * RBar = GBar := CFC.sqrt_mul_sqrt_self GBar hGBar_pd.posSemidef.nonneg
  have hR_mi : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit)
  have hRBar_mi : RBar * RBar⁻¹ = 1 :=
    Matrix.mul_nonsing_inv RBar ((Matrix.isUnit_iff_isUnit_det RBar).mp hRBar_pd.isUnit)
  have hRBar_im : RBar⁻¹ * RBar = 1 :=
    Matrix.nonsing_inv_mul RBar ((Matrix.isUnit_iff_isUnit_det RBar).mp hRBar_pd.isUnit)
  let tHatStar : EuclideanSpace ℝ (Fin q) := κ • (R⁻¹ * RBar).toEuclideanLin tBarStar
  have hw_norm : ‖Jᵀ.toEuclideanLin tHatStar‖ ≤ ω * ‖g‖ := by
    rw [← norm_cfcSqrt_mul_transpose_toEuclideanLin J tHatStar]
    have hRt : R.toEuclideanLin tHatStar = κ • RBar.toEuclideanLin tBarStar := by
      rw [show R.toEuclideanLin tHatStar = κ • (R * (R⁻¹ * RBar)).toEuclideanLin tBarStar by
        simp only [tHatStar, map_smul, toEuclideanLin_mul_apply], ← Matrix.mul_assoc, hR_mi,
        Matrix.one_mul]
    rw [hRt, norm_smul, Real.norm_of_nonneg hκ_pos.le,
      norm_cfcSqrt_mul_transpose_toEuclideanLin JBar tBarStar, htBarStar]
    exact (mul_le_mul_of_nonneg_left hvBar.norm_le hκ_pos.le).trans_eq (by
      rw [show JBarᵀ.toEuclideanLin cBar = gBar from rfl, show κ * (ω * ‖gBar‖) =
        ω * (‖g‖ / ‖gBar‖ * ‖gBar‖) by simp only [κ]; ring,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hgBar_ne)])
  have hvar1 : 0 ≤ ⟪R.toEuclideanLin c + (G * R).toEuclideanLin tStar,
      R.toEuclideanLin (tHatStar - tStar)⟫_ℝ := by
    have h0 := isNormalTRStep_variational hv ⟨tHatStar, rfl⟩ hw_norm
    have hcv : c + J.toEuclideanLin v = c + (R * R).toEuclideanLin tStar := by
      rw [← htStar, ← toEuclideanLin_mul_apply J Jᵀ tStar, show J * Jᵀ = G from rfl, ← hRR]
    have hGd : J.toEuclideanLin (Jᵀ.toEuclideanLin tHatStar - v) =
        R.toEuclideanLin (R.toEuclideanLin (tHatStar - tStar)) := by
      rw [← htStar, ← map_sub, ← toEuclideanLin_mul_apply J Jᵀ, show J * Jᵀ = G from rfl,
        ← hRR, toEuclideanLin_mul_apply R R]
    rw [hcv, hGd, ← inner_toEuclideanLin_transpose_left, hR_symm, map_add,
      ← toEuclideanLin_mul_apply R (R * R), hRR, show R * G = G * R by rw [← hRR, Matrix.mul_assoc]]
      at h0
    exact h0
  let tBar : EuclideanSpace ℝ (Fin q) := κ⁻¹ • (RBar⁻¹ * R).toEuclideanLin tStar
  have hwBar_norm : ‖JBarᵀ.toEuclideanLin tBar‖ ≤ ω * ‖gBar‖ := by
    rw [← norm_cfcSqrt_mul_transpose_toEuclideanLin JBar tBar]
    have hRt : RBar.toEuclideanLin tBar = κ⁻¹ • R.toEuclideanLin tStar := by
      rw [show RBar.toEuclideanLin tBar = κ⁻¹ • (RBar * (RBar⁻¹ * R)).toEuclideanLin tStar by
        simp only [tBar, map_smul, toEuclideanLin_mul_apply], ← Matrix.mul_assoc, hRBar_mi,
        Matrix.one_mul]
    rw [hRt, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le),
      norm_cfcSqrt_mul_transpose_toEuclideanLin J tStar, htStar]
    exact (mul_le_mul_of_nonneg_left hv.norm_le (inv_nonneg.mpr hκ_pos.le)).trans_eq (by
      rw [show Jᵀ.toEuclideanLin c = g from rfl, show κ⁻¹ * (ω * ‖g‖) =
        ω * (‖gBar‖ / ‖g‖ * ‖g‖) by simp only [κ, inv_div]; ring,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg_ne)])
  have htBarStar_eq : tBarStar = κ⁻¹ • (RBar⁻¹ * R).toEuclideanLin tHatStar := by
    simp only [tHatStar, map_smul, smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul]
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, Matrix.mul_assoc RBar⁻¹ R R⁻¹,
      hR_mi, Matrix.mul_one, hRBar_im, toEuclideanLin_one_apply]
  have hvar2 : ⟪κ • RBar.toEuclideanLin cBar + (GBar * R).toEuclideanLin tHatStar,
      R.toEuclideanLin (tHatStar - tStar)⟫_ℝ ≤ 0 := by
    have h0 := isNormalTRStep_variational hvBar ⟨tBar, rfl⟩ hwBar_norm
    have hdiff_t : tBar - tBarStar = κ⁻¹ • (RBar⁻¹ * R).toEuclideanLin (tStar - tHatStar) := by
      rw [htBarStar_eq, map_sub, smul_sub]
    have hGBar_eq : JBar.toEuclideanLin (JBarᵀ.toEuclideanLin tBar - vBar) =
        (-(κ⁻¹)) • (RBar * R).toEuclideanLin (tHatStar - tStar) := by
      rw [← htBarStar, ← map_sub, ← toEuclideanLin_mul_apply JBar JBarᵀ, hdiff_t, map_smul,
        ← toEuclideanLin_mul_apply, show JBar * JBarᵀ = GBar from rfl, ← hRBarRBar,
        Matrix.mul_assoc RBar RBar (RBar⁻¹ * R), ← Matrix.mul_assoc RBar RBar⁻¹ R, hRBar_mi,
        Matrix.one_mul, show tStar - tHatStar = -(tHatStar - tStar) by abel, map_neg, smul_neg,
        neg_smul]
    have hcBar_eq : cBar + JBar.toEuclideanLin vBar =
        cBar + κ⁻¹ • (RBar * R).toEuclideanLin tHatStar := by
      rw [← htBarStar, ← toEuclideanLin_mul_apply JBar JBarᵀ, htBarStar_eq, map_smul,
        ← toEuclideanLin_mul_apply, show JBar * JBarᵀ = GBar from rfl, ← hRBarRBar,
        Matrix.mul_assoc RBar RBar (RBar⁻¹ * R), ← Matrix.mul_assoc RBar RBar⁻¹ R, hRBar_mi,
        Matrix.one_mul]
    rw [hGBar_eq, hcBar_eq, inner_smul_right] at h0
    have hinner_neg : ⟪cBar + κ⁻¹ • (RBar * R).toEuclideanLin tHatStar,
        (RBar * R).toEuclideanLin (tHatStar - tStar)⟫_ℝ ≤ 0 := by
      by_contra hgt; push Not at hgt
      linarith only [h0, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hκ_pos)) hgt]
    have halg : κ * ⟪cBar + κ⁻¹ • (RBar * R).toEuclideanLin tHatStar,
        (RBar * R).toEuclideanLin (tHatStar - tStar)⟫_ℝ =
        ⟪κ • RBar.toEuclideanLin cBar + (GBar * R).toEuclideanLin tHatStar,
          R.toEuclideanLin (tHatStar - tStar)⟫_ℝ := by
      rw [← real_inner_smul_left, smul_add, smul_smul, mul_inv_cancel₀ hκ_pos.ne', one_smul,
        toEuclideanLin_mul_apply RBar R, toEuclideanLin_mul_apply RBar R,
        ← inner_toEuclideanLin_transpose_left, hRBar_symm, map_add, map_smul,
        ← toEuclideanLin_mul_apply RBar RBar, hRBarRBar, ← toEuclideanLin_mul_apply GBar R]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hκ_pos.le hinner_neg, halg]
  let dR := R.toEuclideanLin (tHatStar - tStar)
  let errVec := (G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar) +
    (1 - κ) • RBar.toEuclideanLin cBar + RBar.toEuclideanLin (c - cBar) +
    (R - RBar).toEuclideanLin c
  refine ⟨hw_norm, ?_⟩
  have hdR_sq : ‖G.toEuclideanLin (tHatStar - tStar)‖ ^ 2 = ⟪G.toEuclideanLin dR, dR⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← hRR, toEuclideanLin_mul_apply R R,
      ← inner_toEuclideanLin_transpose_left, hR_symm, ← toEuclideanLin_mul_apply R R, hRR]
  have hsub : ⟪(κ • RBar.toEuclideanLin cBar + (GBar * R).toEuclideanLin tHatStar) -
      (R.toEuclideanLin c + (G * R).toEuclideanLin tStar), dR⟫_ℝ ≤ 0 := by
    rw [inner_sub_left]; linarith only [hvar1, hvar2]
  have hid : (κ • RBar.toEuclideanLin cBar + (GBar * R).toEuclideanLin tHatStar) -
      (R.toEuclideanLin c + (G * R).toEuclideanLin tStar) = G.toEuclideanLin dR - errVec := by
    have hG_dR : G.toEuclideanLin dR =
        (G * R).toEuclideanLin tHatStar - (G * R).toEuclideanLin tStar := by
      simp only [dR, map_sub, toEuclideanLin_mul_apply G R]
    have hG_diff : (G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar) =
        (G * R).toEuclideanLin tHatStar - (GBar * R).toEuclideanLin tHatStar := by
      rw [toEuclideanLin_sub_apply, toEuclideanLin_mul_apply G R, toEuclideanLin_mul_apply GBar R]
    rw [show errVec = (G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar) +
        (1 - κ) • RBar.toEuclideanLin cBar + RBar.toEuclideanLin (c - cBar) +
        (R - RBar).toEuclideanLin c from rfl, hG_dR, hG_diff, sub_smul, one_smul, map_sub,
      toEuclideanLin_sub_apply R RBar c]; abel
  rw [hid, inner_sub_left, ← hdR_sq] at hsub; linarith only [hsub]

private lemma norm_tHat_sub_tStar_le {q n : ℕ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {c cBar : EuclideanSpace ℝ (Fin q)}
    {ω : ℝ} (hω : 0 < ω) {v vBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hv : IsNormalTRStep J c ω v) (hvBar : IsNormalTRStep JBar cBar ω vBar)
    {cBarSup JSup σJ epsC epsJ : ℝ} (hcBar : ‖cBar‖ ≤ cBarSup) (hJBar : ‖JBar‖ ≤ JSup)
    (hG_pd : (J * Jᵀ).PosDef) (hGBar_pd : (JBar * JBarᵀ).PosDef)
    (hG_inv : ‖(J * Jᵀ)⁻¹‖ ≤ σJ) (hc_err : ‖cBar - c‖ ≤ epsC) (hJ_err : ‖JBar - J‖ ≤ epsJ)
    (hG_err : ‖J * Jᵀ - JBar * JBarᵀ‖ ≤ epsJ * (epsJ + 2 * JSup))
    (hR_err : ‖CFC.sqrt (J * Jᵀ) - CFC.sqrt (JBar * JBarᵀ)‖ ≤
      Real.sqrt (epsJ * (epsJ + 2 * JSup)))
    (hg_err : ‖JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c‖ ≤
      JSup * epsC + (cBarSup + epsC) * epsJ)
    {tStar tBarStar : EuclideanSpace ℝ (Fin q)}
    (htStar : Jᵀ.toEuclideanLin tStar = v) (htBarStar : JBarᵀ.toEuclideanLin tBarStar = vBar)
    (hg_ne : Jᵀ.toEuclideanLin c ≠ 0) (hgBar_ne : JBarᵀ.toEuclideanLin cBar ≠ 0) :
    let R := CFC.sqrt (J * Jᵀ); let RBar := CFC.sqrt (JBar * JBarᵀ)
    let tHatStar := (‖Jᵀ.toEuclideanLin c‖ / ‖JBarᵀ.toEuclideanLin cBar‖) •
      (R⁻¹ * RBar).toEuclideanLin tBarStar
    ‖tHatStar - tStar‖ ≤ σJ ^ 2 * (JSup + epsJ) *
      (ω * (JSup + epsJ) * (cBarSup + epsC) * (epsJ * (epsJ + 2 * JSup)) +
        2 * JSup * epsC + (cBarSup + epsC) * epsJ +
        (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup))) := by
  let g := Jᵀ.toEuclideanLin c; let gBar := JBarᵀ.toEuclideanLin cBar
  have hgBar_pos : 0 < ‖gBar‖ := norm_pos_iff.mpr hgBar_ne
  let G := J * Jᵀ; let GBar := JBar * JBarᵀ; let R := CFC.sqrt G; let RBar := CFC.sqrt GBar
  let κ : ℝ := ‖g‖ / ‖gBar‖
  let tHatStar : EuclideanSpace ℝ (Fin q) := κ • (R⁻¹ * RBar).toEuclideanLin tBarStar
  let dR := R.toEuclideanLin (tHatStar - tStar)
  let errVec := (G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar) +
    (1 - κ) • RBar.toEuclideanLin cBar + RBar.toEuclideanLin (c - cBar) +
    (R - RBar).toEuclideanLin c
  obtain ⟨hw_norm, hmain_inner⟩ := variational_tHat_inner_le hv hvBar hG_pd hGBar_pd
    htStar htBarStar hg_ne hgBar_ne
  have hG_im : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG_pd.isUnit)
  have hJ_le : ‖J‖ ≤ JSup + epsJ := by
    have h := norm_le_norm_sub_add J JBar; rw [norm_sub_rev] at h; linarith only [h, hJBar, hJ_err]
  have hc_le : ‖c‖ ≤ cBarSup + epsC := by
    have h := norm_le_norm_sub_add c cBar; rw [norm_sub_rev] at h; linarith only [h, hcBar, hc_err]
  have hepsC : 0 ≤ epsC := (norm_nonneg _).trans hc_err
  have hepsJ : 0 ≤ epsJ := (norm_nonneg _).trans hJ_err
  have hJ_nn : 0 ≤ JSup + epsJ := (norm_nonneg J).trans hJ_le
  have hJSup_nn : 0 ≤ JSup := (norm_nonneg JBar).trans hJBar
  have hgram_nn : 0 ≤ epsJ * (epsJ + 2 * JSup) :=
    mul_nonneg hepsJ (add_nonneg hepsJ (mul_nonneg zero_le_two hJSup_nn))
  have herrVec_le : ‖errVec‖ ≤ ω * (JSup + epsJ) * (cBarSup + epsC) * (epsJ * (epsJ + 2 * JSup)) +
      2 * JSup * epsC + (cBarSup + epsC) * epsJ +
      (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup)) := by
    have hR_tHat : ‖R.toEuclideanLin tHatStar‖ ≤ ω * (JSup + epsJ) * (cBarSup + epsC) := by
      rw [norm_cfcSqrt_mul_transpose_toEuclideanLin J tHatStar]
      have hgc : ‖g‖ ≤ (JSup + epsJ) * (cBarSup + epsC) :=
        (Matrix.l2_opNorm_mulVec Jᵀ c).trans (by
          rw [l2_opNorm_transpose_eq]; exact mul_le_mul hJ_le hc_le (norm_nonneg _) hJ_nn)
      exact hw_norm.trans ((mul_le_mul_of_nonneg_left hgc hω.le).trans_eq (by ring))
    have ht1 : ‖(G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar)‖ ≤
        ω * (JSup + epsJ) * (cBarSup + epsC) * (epsJ * (epsJ + 2 * JSup)) :=
      (Matrix.l2_opNorm_mulVec (G - GBar) (R.toEuclideanLin tHatStar)).trans
        ((mul_le_mul hG_err hR_tHat (norm_nonneg _) hgram_nn).trans_eq (by ring :
          epsJ * (epsJ + 2 * JSup) * (ω * (JSup + epsJ) * (cBarSup + epsC)) =
            ω * (JSup + epsJ) * (cBarSup + epsC) * (epsJ * (epsJ + 2 * JSup))))
    have ht2 : ‖(1 - κ) • RBar.toEuclideanLin cBar‖ ≤ JSup * epsC + (cBarSup + epsC) * epsJ := by
      rw [norm_smul, Real.norm_eq_abs, norm_cfcSqrt_mul_transpose_toEuclideanLin JBar cBar]
      exact (norm_sub_div_mul_norm_le g gBar hgBar_pos).trans hg_err
    have ht3 : ‖RBar.toEuclideanLin (c - cBar)‖ ≤ JSup * epsC :=
      (Matrix.l2_opNorm_mulVec RBar (c - cBar)).trans (by
        rw [l2_opNorm_cfcSqrt_mul_transpose, norm_sub_rev]
        exact mul_le_mul hJBar hc_err (norm_nonneg _) hJSup_nn)
    have ht4 : ‖(R - RBar).toEuclideanLin c‖ ≤
        (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup)) :=
      (Matrix.l2_opNorm_mulVec (R - RBar) c).trans ((mul_le_mul hR_err hc_le
        (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring :
          Real.sqrt (epsJ * (epsJ + 2 * JSup)) * (cBarSup + epsC) =
            (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup))))
    have htri : ‖errVec‖ ≤ ‖(G - GBar).toEuclideanLin (R.toEuclideanLin tHatStar)‖ +
        ‖(1 - κ) • RBar.toEuclideanLin cBar‖ + ‖RBar.toEuclideanLin (c - cBar)‖ +
        ‖(R - RBar).toEuclideanLin c‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) le_rfl)) le_rfl)
    linarith only [htri, ht1, ht2, ht3, ht4]
  have hdR_le : ‖dR‖ ≤ (JSup + epsJ) * ‖tHatStar - tStar‖ :=
    (Matrix.l2_opNorm_mulVec R (tHatStar - tStar)).trans (by
      rw [l2_opNorm_cfcSqrt_mul_transpose]; exact mul_le_mul_of_nonneg_right hJ_le (norm_nonneg _))
  have ht_diff_le : ‖tHatStar - tStar‖ ≤ σJ * ‖G.toEuclideanLin (tHatStar - tStar)‖ := by
    have heq : tHatStar - tStar = G⁻¹.toEuclideanLin (G.toEuclideanLin (tHatStar - tStar)) := by
      rw [← toEuclideanLin_mul_apply G⁻¹ G, hG_im, toEuclideanLin_one_apply]
    conv_lhs => rw [heq]
    exact (Matrix.l2_opNorm_mulVec G⁻¹ (G.toEuclideanLin (tHatStar - tStar))).trans
      (mul_le_mul_of_nonneg_right hG_inv (norm_nonneg _))
  have hσJ_nn : 0 ≤ σJ := (norm_nonneg _).trans hG_inv
  have hcBarSup_nn : 0 ≤ cBarSup := (norm_nonneg _).trans hcBar
  have hbound_nn : 0 ≤ ω * (JSup + epsJ) * (cBarSup + epsC) * (epsJ * (epsJ + 2 * JSup)) +
      2 * JSup * epsC + (cBarSup + epsC) * epsJ +
      (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup)) := by positivity
  have hsq : ‖tHatStar - tStar‖ ^ 2 ≤
      (σJ ^ 2 * (JSup + epsJ) * (ω * (JSup + epsJ) * (cBarSup + epsC) *
        (epsJ * (epsJ + 2 * JSup)) + 2 * JSup * epsC + (cBarSup + epsC) * epsJ +
        (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup)))) * ‖tHatStar - tStar‖ := by
    calc ‖tHatStar - tStar‖ ^ 2 ≤ (σJ * ‖G.toEuclideanLin (tHatStar - tStar)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ht_diff_le 2
      _ = σJ ^ 2 * ‖G.toEuclideanLin (tHatStar - tStar)‖ ^ 2 := by ring
      _ ≤ σJ ^ 2 * ⟪errVec, dR⟫_ℝ := mul_le_mul_of_nonneg_left hmain_inner (sq_nonneg _)
      _ ≤ σJ ^ 2 * (‖errVec‖ * ‖dR‖) := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_real_inner_le_norm errVec dR)) (sq_nonneg _)
      _ ≤ σJ ^ 2 * ((ω * (JSup + epsJ) * (cBarSup + epsC) * (epsJ * (epsJ + 2 * JSup)) +
            2 * JSup * epsC + (cBarSup + epsC) * epsJ +
            (cBarSup + epsC) * Real.sqrt (epsJ * (epsJ + 2 * JSup))) *
            ((JSup + epsJ) * ‖tHatStar - tStar‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul herrVec_le hdR_le (norm_nonneg _) hbound_nn) (sq_nonneg _)
      _ = _ := by ring
  change ‖tHatStar - tStar‖ ≤ _
  by_cases h0 : tHatStar - tStar = 0
  · rw [h0, norm_zero]; positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) (norm_pos_iff.mpr h0)

private lemma norm_tBar_sub_tHat_le {q n : ℕ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {c cBar : EuclideanSpace ℝ (Fin q)}
    {ω : ℝ} (hω : 0 < ω) {vBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hvBar : IsNormalTRStep JBar cBar ω vBar)
    {cBarSup JSup σBarJ σJ epsC epsJ : ℝ} (hcBar : ‖cBar‖ ≤ cBarSup) (hJBar : ‖JBar‖ ≤ JSup)
    (hG_pd : (J * Jᵀ).PosDef) (hGBar_pd : (JBar * JBarᵀ).PosDef)
    (hG_inv : ‖(J * Jᵀ)⁻¹‖ ≤ σJ) (hGBar_inv : ‖(JBar * JBarᵀ)⁻¹‖ ≤ σBarJ)
    (hR_err : ‖CFC.sqrt (J * Jᵀ) - CFC.sqrt (JBar * JBarᵀ)‖ ≤
      Real.sqrt (epsJ * (epsJ + 2 * JSup)))
    (hg_err : ‖JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c‖ ≤
      JSup * epsC + (cBarSup + epsC) * epsJ)
    {tBarStar : EuclideanSpace ℝ (Fin q)} (htBarStar : JBarᵀ.toEuclideanLin tBarStar = vBar)
    (hgBar_ne : JBarᵀ.toEuclideanLin cBar ≠ 0) :
    let R := CFC.sqrt (J * Jᵀ); let RBar := CFC.sqrt (JBar * JBarᵀ)
    let tHatStar := (‖Jᵀ.toEuclideanLin c‖ / ‖JBarᵀ.toEuclideanLin cBar‖) •
      (R⁻¹ * RBar).toEuclideanLin tBarStar
    ‖tBarStar - tHatStar‖ ≤
      ω * Real.sqrt σBarJ * ((JSup * epsC + (cBarSup + epsC) * epsJ) +
        (JSup * cBarSup + (JSup * epsC + (cBarSup + epsC) * epsJ)) *
          Real.sqrt σJ * Real.sqrt (epsJ * (epsJ + 2 * JSup))) := by
  let g := Jᵀ.toEuclideanLin c; let gBar := JBarᵀ.toEuclideanLin cBar
  have hgBar_pos : 0 < ‖gBar‖ := norm_pos_iff.mpr hgBar_ne
  let R := CFC.sqrt (J * Jᵀ); let RBar := CFC.sqrt (JBar * JBarᵀ)
  have hR_pd := posDef_cfcSqrt_of_posDef hG_pd; have hRBar_pd := posDef_cfcSqrt_of_posDef hGBar_pd
  have hR_mi : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit)
  have hRBar_im : RBar⁻¹ * RBar = 1 :=
    Matrix.nonsing_inv_mul RBar ((Matrix.isUnit_iff_isUnit_det RBar).mp hRBar_pd.isUnit)
  have hR_inv : ‖R⁻¹‖ ≤ Real.sqrt σJ := by
    rw [l2_opNorm_inv_cfcSqrt_eq_sqrt hG_pd]; exact Real.sqrt_le_sqrt hG_inv
  have hRBar_inv : ‖RBar⁻¹‖ ≤ Real.sqrt σBarJ := by
    rw [l2_opNorm_inv_cfcSqrt_eq_sqrt hGBar_pd]; exact Real.sqrt_le_sqrt hGBar_inv
  have hgBar_le : ‖gBar‖ ≤ JSup * cBarSup :=
    (Matrix.l2_opNorm_mulVec JBarᵀ cBar).trans (by
      rw [l2_opNorm_transpose_eq]
      exact mul_le_mul hJBar hcBar (norm_nonneg _) ((norm_nonneg JBar).trans hJBar))
  have hg_le : ‖g‖ ≤ JSup * cBarSup + (JSup * epsC + (cBarSup + epsC) * epsJ) := by
    have h := norm_le_norm_sub_add g gBar; rw [norm_sub_rev] at h
    linarith only [h, hg_err, hgBar_le]
  let κ : ℝ := ‖g‖ / ‖gBar‖; have hκ_nn : 0 ≤ κ := div_nonneg (norm_nonneg _) hgBar_pos.le
  let y := RBar.toEuclideanLin tBarStar
  have hy_le : ‖y‖ ≤ ω * ‖gBar‖ := by
    rw [show y = RBar.toEuclideanLin tBarStar from rfl,
      norm_cfcSqrt_mul_transpose_toEuclideanLin JBar tBarStar, htBarStar]; exact hvBar.norm_le
  have hsplit_t : tBarStar - κ • (R⁻¹ * RBar).toEuclideanLin tBarStar =
      RBar⁻¹.toEuclideanLin ((1 - κ) • y +
        κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)) := by
    have htB : tBarStar = RBar⁻¹.toEuclideanLin y := by
      rw [show y = RBar.toEuclideanLin tBarStar from rfl, ← toEuclideanLin_mul_apply RBar⁻¹ RBar,
        hRBar_im, toEuclideanLin_one_apply]
    have htH : κ • (R⁻¹ * RBar).toEuclideanLin tBarStar = κ • R⁻¹.toEuclideanLin y := by
      simp only [y, toEuclideanLin_mul_apply R⁻¹ RBar]
    have hmid : RBar⁻¹.toEuclideanLin ((R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)) =
        RBar⁻¹.toEuclideanLin y - R⁻¹.toEuclideanLin y := by
      rw [toEuclideanLin_sub_apply, map_sub,
        ← toEuclideanLin_mul_apply RBar⁻¹ R (R⁻¹.toEuclideanLin y),
        ← toEuclideanLin_mul_apply (RBar⁻¹ * R) R⁻¹ y, Matrix.mul_assoc, hR_mi, Matrix.mul_one,
        ← toEuclideanLin_mul_apply RBar⁻¹ RBar (R⁻¹.toEuclideanLin y), hRBar_im,
        toEuclideanLin_one_apply]
    calc tBarStar - κ • (R⁻¹ * RBar).toEuclideanLin tBarStar
        = RBar⁻¹.toEuclideanLin y - κ • R⁻¹.toEuclideanLin y := by rw [htH, htB]
      _ = (1 - κ) • RBar⁻¹.toEuclideanLin y +
            κ • (RBar⁻¹.toEuclideanLin y - R⁻¹.toEuclideanLin y) := by
          rw [sub_smul, one_smul, smul_sub]; abel
      _ = RBar⁻¹.toEuclideanLin ((1 - κ) • y +
            κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)) := by
          rw [map_add, map_smul, map_smul, hmid]
  have h1ky : ‖(1 - κ) • y‖ ≤ ω * (JSup * epsC + (cBarSup + epsC) * epsJ) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |1 - κ| * ‖y‖ ≤ |1 - κ| * (ω * ‖gBar‖) := mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
      _ = ω * (|1 - κ| * ‖gBar‖) := by ring
      _ ≤ ω * ‖gBar - g‖ :=
          mul_le_mul_of_nonneg_left (norm_sub_div_mul_norm_le g gBar hgBar_pos) hω.le
      _ ≤ ω * (JSup * epsC + (cBarSup + epsC) * epsJ) := mul_le_mul_of_nonneg_left hg_err hω.le
  have hdiff_y : ‖κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)‖ ≤
      ω * ((JSup * cBarSup + (JSup * epsC + (cBarSup + epsC) * epsJ)) *
        Real.sqrt σJ * Real.sqrt (epsJ * (epsJ + 2 * JSup))) := by
    rw [norm_smul, Real.norm_of_nonneg hκ_nn]
    have hκy : κ * ‖y‖ ≤ ω * (JSup * cBarSup + (JSup * epsC + (cBarSup + epsC) * epsJ)) :=
      ((mul_le_mul_of_nonneg_left hy_le hκ_nn).trans_eq (by simp only [κ]; field_simp)).trans
        (mul_le_mul_of_nonneg_left hg_le hω.le)
    calc κ * ‖(R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)‖
        ≤ κ * (‖R - RBar‖ * ‖R⁻¹.toEuclideanLin y‖) :=
          mul_le_mul_of_nonneg_left
            (Matrix.l2_opNorm_mulVec (R - RBar) (R⁻¹.toEuclideanLin y)) hκ_nn
      _ ≤ κ * (Real.sqrt (epsJ * (epsJ + 2 * JSup)) * (‖R⁻¹‖ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hR_err (Matrix.l2_opNorm_mulVec R⁻¹ y)
            (norm_nonneg _) (Real.sqrt_nonneg _)) hκ_nn
      _ ≤ κ * (Real.sqrt (epsJ * (epsJ + 2 * JSup)) * (Real.sqrt σJ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hR_inv (norm_nonneg _)) (Real.sqrt_nonneg _)) hκ_nn
      _ = (κ * ‖y‖) * Real.sqrt σJ * Real.sqrt (epsJ * (epsJ + 2 * JSup)) := by ring
      _ ≤ (ω * (JSup * cBarSup + (JSup * epsC + (cBarSup + epsC) * epsJ))) *
            Real.sqrt σJ * Real.sqrt (epsJ * (epsJ + 2 * JSup)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hκy (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  change ‖tBarStar - κ • (R⁻¹ * RBar).toEuclideanLin tBarStar‖ ≤ _
  rw [hsplit_t]
  calc ‖RBar⁻¹.toEuclideanLin ((1 - κ) • y +
        κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y))‖
      ≤ ‖RBar⁻¹‖ * ‖(1 - κ) • y + κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)‖ :=
        Matrix.l2_opNorm_mulVec RBar⁻¹
          ((1 - κ) • y + κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y))
    _ ≤ Real.sqrt σBarJ * (‖(1 - κ) • y‖ +
          ‖κ • (R - RBar).toEuclideanLin (R⁻¹.toEuclideanLin y)‖) :=
        mul_le_mul hRBar_inv (norm_add_le _ _) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt σBarJ * (ω * (JSup * epsC + (cBarSup + epsC) * epsJ) +
          ω * ((JSup * cBarSup + (JSup * epsC + (cBarSup + epsC) * epsJ)) *
            Real.sqrt σJ * Real.sqrt (epsJ * (epsJ + 2 * JSup)))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1ky hdiff_y) (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma norm_vBar_sub_v_le_nonzero {q n : ℕ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {c cBar : EuclideanSpace ℝ (Fin q)}
    {ω : ℝ} (hω : 0 < ω) {v vBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hv : IsNormalTRStep J c ω v) (hvBar : IsNormalTRStep JBar cBar ω vBar)
    {cBarSup JSup σBarJ σJ epsC epsJ : ℝ} (hcBar : ‖cBar‖ ≤ cBarSup) (hJBar : ‖JBar‖ ≤ JSup)
    (hG_pd : (J * Jᵀ).PosDef) (hGBar_pd : (JBar * JBarᵀ).PosDef)
    (hG_inv : ‖(J * Jᵀ)⁻¹‖ ≤ σJ) (hGBar_inv : ‖(JBar * JBarᵀ)⁻¹‖ ≤ σBarJ)
    (hc_err : ‖cBar - c‖ ≤ epsC) (hJ_err : ‖JBar - J‖ ≤ epsJ)
    (hG_err : ‖J * Jᵀ - JBar * JBarᵀ‖ ≤ epsJ * (epsJ + 2 * JSup))
    (hR_err : ‖CFC.sqrt (J * Jᵀ) - CFC.sqrt (JBar * JBarᵀ)‖ ≤
      Real.sqrt (epsJ * (epsJ + 2 * JSup)))
    (hg_err : ‖JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c‖ ≤
      JSup * epsC + (cBarSup + epsC) * epsJ)
    (hg_ne : Jᵀ.toEuclideanLin c ≠ 0) (hgBar_ne : JBarᵀ.toEuclideanLin cBar ≠ 0) :
    ‖vBar - v‖ ≤
      let gramErr := epsJ * (epsJ + 2 * JSup); let gErr := JSup * epsC + (cBarSup + epsC) * epsJ
      let epsT1 := σJ ^ 2 * (JSup + epsJ) * (ω * (JSup + epsJ) * (cBarSup + epsC) * gramErr +
        2 * JSup * epsC + (cBarSup + epsC) * epsJ + (cBarSup + epsC) * Real.sqrt gramErr)
      let epsT2 := ω * Real.sqrt σBarJ *
        (gErr + (JSup * cBarSup + gErr) * Real.sqrt σJ * Real.sqrt gramErr)
      epsJ * ω * Real.sqrt σBarJ * (JSup * cBarSup) + (JSup + epsJ) * (epsT1 + epsT2) := by
  obtain ⟨tStar, htStar⟩ := hv.mem_range; obtain ⟨tBarStar, htBarStar⟩ := hvBar.mem_range
  let R := CFC.sqrt (J * Jᵀ); let RBar := CFC.sqrt (JBar * JBarᵀ)
  let tHatStar := (‖Jᵀ.toEuclideanLin c‖ / ‖JBarᵀ.toEuclideanLin cBar‖) •
    (R⁻¹ * RBar).toEuclideanLin tBarStar
  have ht_total := (norm_sub_le_norm_sub_add_norm_sub tBarStar tHatStar tStar).trans
    (add_le_add (norm_tBar_sub_tHat_le hω hvBar hcBar hJBar hG_pd hGBar_pd hG_inv hGBar_inv
        hR_err hg_err htBarStar hgBar_ne)
      (norm_tHat_sub_tStar_le hω hv hvBar hcBar hJBar hG_pd hGBar_pd hG_inv hc_err hJ_err
        hG_err hR_err hg_err htStar htBarStar hg_ne hgBar_ne))
  have hRBar_pd := posDef_cfcSqrt_of_posDef hGBar_pd
  have hRBar_im : RBar⁻¹ * RBar = 1 :=
    Matrix.nonsing_inv_mul RBar ((Matrix.isUnit_iff_isUnit_det RBar).mp hRBar_pd.isUnit)
  have hRBar_inv : ‖RBar⁻¹‖ ≤ Real.sqrt σBarJ := by
    rw [l2_opNorm_inv_cfcSqrt_eq_sqrt hGBar_pd]; exact Real.sqrt_le_sqrt hGBar_inv
  have hJ_le : ‖J‖ ≤ JSup + epsJ := by
    have h := norm_le_norm_sub_add J JBar; rw [norm_sub_rev] at h; linarith only [h, hJBar, hJ_err]
  have htBar_norm : ‖tBarStar‖ ≤ ω * Real.sqrt σBarJ * (JSup * cBarSup) := by
    have htB : tBarStar = RBar⁻¹.toEuclideanLin (RBar.toEuclideanLin tBarStar) := by
      rw [← toEuclideanLin_mul_apply RBar⁻¹ RBar, hRBar_im, toEuclideanLin_one_apply]
    have hgBar_le : ‖JBarᵀ.toEuclideanLin cBar‖ ≤ JSup * cBarSup :=
      (Matrix.l2_opNorm_mulVec JBarᵀ cBar).trans (by
        rw [l2_opNorm_transpose_eq]
        exact mul_le_mul hJBar hcBar (norm_nonneg _) ((norm_nonneg JBar).trans hJBar))
    have hy_le : ‖RBar.toEuclideanLin tBarStar‖ ≤ ω * ‖JBarᵀ.toEuclideanLin cBar‖ := by
      rw [show RBar = CFC.sqrt (JBar * JBarᵀ) from rfl,
        norm_cfcSqrt_mul_transpose_toEuclideanLin JBar tBarStar, htBarStar]; exact hvBar.norm_le
    calc ‖tBarStar‖ = ‖RBar⁻¹.toEuclideanLin (RBar.toEuclideanLin tBarStar)‖ := by
          conv_lhs => rw [htB]
      _ ≤ ‖RBar⁻¹‖ * ‖RBar.toEuclideanLin tBarStar‖ :=
          Matrix.l2_opNorm_mulVec RBar⁻¹ (RBar.toEuclideanLin tBarStar)
      _ ≤ Real.sqrt σBarJ * (ω * (JSup * cBarSup)) :=
          mul_le_mul hRBar_inv (hy_le.trans (mul_le_mul_of_nonneg_left hgBar_le hω.le))
            (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ω * Real.sqrt σBarJ * (JSup * cBarSup) := by ring
  have hsplit_v : vBar - v = (JBar - J)ᵀ.toEuclideanLin tBarStar +
      Jᵀ.toEuclideanLin (tBarStar - tStar) := by
    rw [← htBarStar, ← htStar, Matrix.transpose_sub, toEuclideanLin_sub_apply, map_sub]; abel
  have hv1 : ‖(JBar - J)ᵀ.toEuclideanLin tBarStar‖ ≤
      epsJ * ω * Real.sqrt σBarJ * (JSup * cBarSup) :=
    (Matrix.l2_opNorm_mulVec (JBar - J)ᵀ tBarStar).trans (by
      rw [l2_opNorm_transpose_eq]
      exact (mul_le_mul hJ_err htBar_norm (norm_nonneg _) ((norm_nonneg _).trans hJ_err)).trans_eq
        (by ring))
  have hv2 : ‖Jᵀ.toEuclideanLin (tBarStar - tStar)‖ ≤ (JSup + epsJ) * _ :=
    (Matrix.l2_opNorm_mulVec Jᵀ (tBarStar - tStar)).trans (by
      rw [l2_opNorm_transpose_eq]
      exact mul_le_mul hJ_le (ht_total.trans_eq (add_comm _ _)) (norm_nonneg _)
        ((norm_nonneg J).trans hJ_le))
  calc ‖vBar - v‖
      = ‖(JBar - J)ᵀ.toEuclideanLin tBarStar + Jᵀ.toEuclideanLin (tBarStar - tStar)‖ := by
        rw [hsplit_v]
    _ ≤ ‖(JBar - J)ᵀ.toEuclideanLin tBarStar‖ + ‖Jᵀ.toEuclideanLin (tBarStar - tStar)‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add hv1 hv2

/-- Explicit-constant normal-step perturbation bound: holds across all four zero/nonzero
combinations of `J_k^T c_k` and `J̄_k^T c̄_k`. -/
theorem norm_vBar_sub_v_le_of_bounds {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {ω cISup sSup JSup σBarJ σJ : ℝ} (hω : 0 < ω)
    (hcI : ∀ x ∈ X, ‖P.cBarI x‖ ≤ cISup) (hs : ∀ k, ‖primalS (zSeq k)‖ ≤ sSup)
    (hJ : ∀ k, ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) {k : ℕ} (hx : primalX (zSeq k) ∈ X)
    (hv : IsNormalTRStep (O.barrierJac (zSeq k)) (O.barrierCon (zSeq k)) ω (vSeq k))
    (hvBar : IsNormalTRStep (P.trueBarrierJac (zSeq k)) (P.trueBarrierCon (zSeq k)) ω (vBarSeq k))
    (hG_pd : (O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ).PosDef)
    (hGBar_pd : (P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ).PosDef)
    (hG_inv : ‖(O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σJ)
    (hGBar_inv : ‖(P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σBarJ) :
    ‖vBarSeq k - vSeq k‖ ≤ epsVFormula ω cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ := by
  let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  let c := O.barrierCon (zSeq k); let cBar := P.trueBarrierCon (zSeq k)
  have hcBar_le : ‖cBar‖ ≤ cISup + sSup := by
    rw [show cBar = P.trueBarrierCon (zSeq k) from rfl, NlpProblem.trueBarrierCon_def]
    exact (norm_add_le _ _).trans (add_le_add (hcI _ hx) (hs k))
  have hg_diff : ‖JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c‖ ≤
      JSup * ε.epsC + (cISup + sSup + ε.epsC) * ε.epsJ :=
    norm_barrierJac_transpose_barrierCon_sub_le_of_bounds hErr hcI hs hJ hx
  have hG_err : ‖J * Jᵀ - JBar * JBarᵀ‖ ≤ ε.epsJ * (ε.epsJ + 2 * JSup) :=
    (l2_opNorm_barrierJac_mul_transpose_sub_le hErr hx).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJ k) zero_le_two))
        hErr.pos_noise.2.2.2.le)
  have hR_err : ‖CFC.sqrt (J * Jᵀ) - CFC.sqrt (JBar * JBarᵀ)‖ ≤
      Real.sqrt (ε.epsJ * (ε.epsJ + 2 * JSup)) :=
    (l2_opNorm_cfcSqrt_barrierJac_mul_transpose_sub_le hErr hx).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJ k) zero_le_two))
        hErr.pos_noise.2.2.2.le))
  by_cases hg : Jᵀ.toEuclideanLin c = 0 <;> by_cases hgBar : JBarᵀ.toEuclideanLin cBar = 0
  · rw [hv.eq_zero_of_transpose_mulVec_eq_zero hg,
      hvBar.eq_zero_of_transpose_mulVec_eq_zero hgBar, sub_self, norm_zero]
    exact epsVFormula_nonneg hω.le ((norm_nonneg _).trans (hcI _ hx))
      ((norm_nonneg _).trans (hs k)) ((norm_nonneg _).trans (hJ k))
      hErr.pos_noise.2.2.1.le hErr.pos_noise.2.2.2.le
  · rw [hv.eq_zero_of_transpose_mulVec_eq_zero hg, sub_zero]
    have h2 : ‖JBarᵀ.toEuclideanLin cBar‖ ≤ JSup * ε.epsC + (cISup + sSup + ε.epsC) * ε.epsJ := by
      simpa only [hg, sub_zero] using hg_diff
    rw [epsVFormula_def]
    exact (hvBar.norm_le.trans (mul_le_mul_of_nonneg_left h2 hω.le)).trans (le_max_right _ _)
  · rw [hvBar.eq_zero_of_transpose_mulVec_eq_zero hgBar, zero_sub, norm_neg]
    have h2 : ‖Jᵀ.toEuclideanLin c‖ ≤ JSup * ε.epsC + (cISup + sSup + ε.epsC) * ε.epsJ := by
      simpa only [hgBar, zero_sub, norm_neg] using hg_diff
    rw [epsVFormula_def]
    exact (hv.norm_le.trans (mul_le_mul_of_nonneg_left h2 hω.le)).trans (le_max_right _ _)
  · rw [epsVFormula_def]
    exact (norm_vBar_sub_v_le_nonzero hω hv hvBar hcBar_le (hJ k) hG_pd hGBar_pd hG_inv hGBar_inv
      (hErr.barrierCon_error_le hx) (hErr.barrierJac_error_le hx) hG_err hR_err hg_diff hg
      hgBar).trans (le_max_left _ _)

end NormalStepPerturbation

end

end Papers.arxiv_2502_11302
