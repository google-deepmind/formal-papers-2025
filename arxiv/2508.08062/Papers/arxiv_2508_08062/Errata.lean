module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxin Zhou, Stefano Cipolla, Phan Tu
   Vuong, "Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP", arXiv:2508.08062,
   https://arxiv.org/abs/2508.08062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.QRFiltering
public import Papers.arxiv_2508_08062.PDHGOperator

/-!
# Source Discrepancies and Concrete LP Counterexamples

Compiling Lean 4 counterexamples on genuine, well-posed, feasible, KKT-solvable linear programs
verifying three minor mathematical discrepancies in the compiled source
`INFORMS-IJOC-Template.tex` (`arXiv:2508.08062`, dated 2026-07-10),
together with references to the repaired statements proved in `PDHGOperator.lean` and
`FAAPDHG.lean`.

## Discrepancies verified

1. **Eq. (11) and Assumption 1 (`INFORMS-IJOC-Template.tex:359–381`)**:
   On the well-posed KKT-solvable LP `erratumLP` (`min x` subject to `x ≥ 0`, `K = [[1]]`,
   `‖K‖₂ = 1`), the step sizes `τ = 4, σ = 1 / 8` satisfy `σ τ ‖K‖₂² = 1 / 2 < 1`, yet the raw
   block matrix `M = [[I, τ Kᵀ], [σ K, I]]` (`erratumLP.paperMetricMatrix 4 (1 / 8)`) is neither
   symmetric (`erratumLP_paperMetricMatrix_not_isSymm`) nor positive definite
   (`erratumLP_paperMetricMatrix_not_posDef`). In addition, for any strictly positive dual
   coordinate `y > 0` in the interior of `erratumLP.dualCone`, the inverse subdifferential
   `{z | y ∈ ∂ I_Q(z)}` is empty (`erratumLP_inv_subdifferential_constraintCone_empty`), whereas
   the symmetric preconditioner `pdhgMetricOp` and monotone operator `pdhgMonotoneOp` (with
   lower-right block `N_Y(y) - q = -B̄⁻¹(-y)`) recover `pdhgOp` cleanly.
2. **Verbatim Algorithms 4–5, Lemma 7, and Theorem 3
   (`INFORMS-IJOC-Template.tex:742–775, 824–838`)**:
   - On `erratumLP` with `τ = σ = 1 / 2` (`σ τ ‖K‖₂² = 1 / 4 < 1`) from the feasible starting
     point `u⁰ = (2, 0)`, the first PDHG residual difference vanishes (`Δg⁰ = 0`) while
     `Δu⁰ = (-1/2, 0) ≠ 0` (`erratumLP_first_step_deltaG_eq_zero`), so a verbatim
     `i = 2, ..., m` angle-filtering loop leaves a zero first column with singular `R₁ = 0`.
   - On `erratumLP` with `τ = σ = 1 / 2` from the feasible starting point `u⁰ = (3/2 - δ, 0)`
     (`0 < δ < 1 / 4`), we have `Δu⁰ = (-1/2, 0)` and `Δg⁰ = (0, δ/2) ≠ 0`, so
     `‖Δu⁰‖ / ‖Δg⁰‖ = 1 / δ`. For any `κ̄ > 0`, `c_s ∈ (0, 1]`, `β ≥ 0`, and `D ≥ 2`, choosing
     `δ` small enough yields a 1-column matrix satisfying `HasSineGap` where the verbatim
     `k = m, ..., 1` length-filtering loop (`Matrix.nonemptyLengthFilterPrefix`) returns `m̄ = 1`
     violating both Lemma 7 and the uniform operator-norm bound `‖H¹‖₂ ≤ M` of Theorem 3
     (`erratumLP_verbatim_lengthFilter_violates_conditioning_and_faa_bound`).
3. **Lemma 5 (`INFORMS-IJOC-Template.tex:792–808`)**:
   The written hypothesis `cos(f_i, f_k) ≤ √(1 - c_s²)` for `k = 1, ..., i` includes the diagonal
   index `k = i`, where `cos(f_i, f_i) = 1 > √(1 - c_s²)` for every nonzero vector `f_i` and every
   `0 < c_s ≤ 1` (`self_cosine_gt_sqrt_one_sub_sq`). Restricting to `k = 1, ..., i - 1` holds
   automatically from `HasSineGap`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2508_08062

/-! ### 1. Genuine Well-Posed KKT-Solvable LP Witness for Errata 1 and 2 -/

section ErratumLP

/-- Genuine well-posed, feasible, KKT-solvable 1D linear program:
minimize `x` subject to `x ≥ 0` (`G = [[1]]`, `h = [0]`, `A, b` empty, `c = [1]`, `l = [0]`,
`u = [⊤]`), with combined primal–dual state space `PDState 1 0 1 = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def erratumLP : LPBoxProblem 1 0 1 where
  G := Matrix.of fun _ _ ↦ 1
  h := fun _ ↦ 0
  A := Matrix.of fun i _ ↦ Fin.elim0 i
  b := fun i ↦ Fin.elim0 i
  c := fun _ ↦ 1
  l := fun _ ↦ ((0 : ℝ) : EReal)
  u := fun _ ↦ ⊤

theorem erratumLP_isBoxWellPosed : erratumLP.IsBoxWellPosed := by
  rw [LPBoxProblem.isBoxWellPosed_iff]
  intro i
  fin_cases i
  exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩

/-- `(x* = 0, y* = 0, λ⁺ = 1, λ⁻ = 0)` is a genuine KKT solution of `erratumLP`. -/
theorem erratumLP_isKKTSolution :
    erratumLP.IsKKTSolution (0 : EuclideanSpace ℝ (Fin 1))
      (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)) (fun _ ↦ 1) (fun _ ↦ 0) := by
  rw [LPBoxProblem.isKKTSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [LPBoxProblem.isPrimalFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i; simp [erratumLP, Matrix.mulVec, dotProduct]
    · ext i; exact Fin.elim0 i
    · rw [LPBoxProblem.mem_primalBox_iff]
      intro i; fin_cases i
      exact ⟨le_rfl, le_top⟩
  · refine LPBoxProblem.IsDualFeasible.mk' ?_ (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (fun i hi ↦ False.elim (EReal.coe_ne_bot 0 hi)) (fun _ _ ↦ rfl) ?_
    · rw [LPBoxProblem.mem_dualCone_iff]
      intro i; fin_cases i; simp
    · ext j; fin_cases j
      simp [erratumLP]
  · intro i; fin_cases i; simp
  · intro i _; fin_cases i; simp [erratumLP]
  · intro i hi; fin_cases i; exact False.elim (hi rfl)

/-- For any positive step sizes `τ, σ > 0`, `erratumLP.pdhgOp τ σ` has a nonempty fixed-point set
(containing `(0, 0)`). -/
theorem erratumLP_fixedPoints_nonempty {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    (Function.fixedPoints (erratumLP.pdhgOp τ σ)).Nonempty := by
  refine ⟨(0 : PDState 1 0 1), ?_⟩
  rw [erratumLP.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution erratumLP_isBoxWellPosed hτ hσ]
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_⟩
  simpa [pdPrimal_zero, pdDual_zero] using erratumLP_isKKTSolution

/-- Helper: `(erratumLP.K *ᵥ x) (.inl 0) = x 0`. -/
private lemma erratumLP_K_mulVec_inl (x : Fin 1 → ℝ) :
    (erratumLP.K *ᵥ x) (.inl 0) = x 0 := by
  rw [erratumLP.K_mulVec_inl]
  simp [erratumLP, Matrix.mulVec, dotProduct]

/-- Helper: `(erratumLP.Kᵀ *ᵥ y) 0 = y (.inl 0)`. -/
private lemma erratumLP_KT_mulVec (y : Fin 1 ⊕ Fin 0 → ℝ) :
    (erratumLP.Kᵀ *ᵥ y) 0 = y (.inl 0) := by
  rw [erratumLP.K_transpose_mulVec]
  simp [erratumLP, Matrix.mulVec, dotProduct]

/-- The spectral norm of `erratumLP.K` equals `1`. -/
theorem erratumLP_K_l2_opNorm :
    open scoped Matrix.Norms.L2Operator in ‖erratumLP.K‖ = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖erratumLP.K.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
      have hcoord : (erratumLP.K.toEuclideanLin x).ofLp (.inl 0) = x.ofLp 0 :=
        erratumLP_K_mulVec_inl x.ofLp
      rw [show (erratumLP.K.toEuclideanLin x) (.inl 0) = x 0 from hcoord]
    change ‖erratumLP.K.toEuclideanLin x‖ ≤ ‖x‖
    nlinarith [norm_nonneg (erratumLP.K.toEuclideanLin x), norm_nonneg x]
  · let e : EuclideanSpace ℝ (Fin 1) := !₂[1]
    have he : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e]
    have hKe : ‖erratumLP.K.toEuclideanLin e‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
      have hcoord : (erratumLP.K.toEuclideanLin e).ofLp (.inl 0) = 1 := by
        simpa [e] using erratumLP_K_mulVec_inl e.ofLp
      rw [show (erratumLP.K.toEuclideanLin e) (.inl 0) = 1 from hcoord]
      simp
    have hle := ContinuousLinearMap.le_opNorm erratumLP.K.toEuclideanLin.toContinuousLinearMap e
    change ‖erratumLP.K.toEuclideanLin e‖ ≤
        ‖erratumLP.K.toEuclideanLin.toContinuousLinearMap‖ * ‖e‖ at hle
    rw [he, hKe, mul_one] at hle
    exact hle

/-- Helper: evaluation of `pdIndexEquiv 1 0 1` on `.inl 0` and `.inr (.inl 0)`. -/
private lemma pdIndexEquiv_101_inl : pdIndexEquiv 1 0 1 (.inl 0) = (0 : Fin 2) := by
  rw [pdIndexEquiv_def]; decide

private lemma pdIndexEquiv_101_inr : pdIndexEquiv 1 0 1 (.inr (.inl 0)) = (1 : Fin 2) := by
  rw [pdIndexEquiv_def]; decide

private lemma pdIndexEquiv_101_symm_0 :
    (pdIndexEquiv 1 0 1).symm (0 : Fin 2) = .inl 0 := by
  rw [Equiv.symm_apply_eq]; exact pdIndexEquiv_101_inl.symm

private lemma pdIndexEquiv_101_symm_1 :
    (pdIndexEquiv 1 0 1).symm (1 : Fin 2) = .inr (.inl 0) := by
  rw [Equiv.symm_apply_eq]; exact pdIndexEquiv_101_inr.symm

/-- Explicit `2 × 2` entries of `erratumLP.paperMetricMatrix τ σ`. -/
private lemma erratumLP_paperMetricMatrix_eq (τ σ : ℝ) :
    erratumLP.paperMetricMatrix τ σ = Matrix.of ![![1, τ], ![σ, 1]] := by
  ext i j
  rw [LPBoxProblem.paperMetricMatrix_def]
  fin_cases i <;> fin_cases j
  · simp only [Matrix.of_apply]
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, pdIndexEquiv_101_symm_0]
    simp
  · simp only [Matrix.of_apply]
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      pdIndexEquiv_101_symm_0, pdIndexEquiv_101_symm_1]
    simp [erratumLP]
  · simp only [Matrix.of_apply]
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      pdIndexEquiv_101_symm_0, pdIndexEquiv_101_symm_1]
    simp [erratumLP]
  · simp only [Matrix.of_apply]
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, pdIndexEquiv_101_symm_1]
    simp

/-! ### 2. Discrepancy 1: Eq. (11) and Assumption 1 (`INFORMS-IJOC-Template.tex:359–381`) -/

/-- On `erratumLP` with `τ = 4, σ = 1 / 8`, the step-size bound `σ * τ * ‖K‖₂² = 1 / 2 < 1` holds,
yet the unsymmetrized block matrix `M = [[I, τ Kᵀ], [σ K, I]]` is not symmetric. -/
theorem erratumLP_paperMetricMatrix_not_isSymm :
    (open scoped Matrix.Norms.L2Operator in (1 / 8 : ℝ) * 4 * ‖erratumLP.K‖ ^ 2 < 1) ∧
    ¬(erratumLP.paperMetricMatrix 4 (1 / 8)).IsSymm := by
  refine ⟨?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [erratumLP_K_l2_opNorm]; norm_num
  · intro hsymm
    have h01 := congrFun (congrFun hsymm 0) 1
    rw [Matrix.transpose_apply, erratumLP_paperMetricMatrix_eq] at h01
    norm_num at h01

/-- On `erratumLP` with `τ = 4, σ = 1 / 8`, the step-size bound `σ * τ * ‖K‖₂² = 1 / 2 < 1` holds,
yet the quadratic form `⟨u, M u⟩` of the unsymmetrized block matrix `M = [[I, τ Kᵀ], [σ K, I]]` is
strictly negative at `u = (1, -1)` (`⟨u, M u⟩ = -17 / 8 < 0`), refuting positive definiteness. -/
theorem erratumLP_paperMetricMatrix_not_posDef :
    (open scoped Matrix.Norms.L2Operator in (1 / 8 : ℝ) * 4 * ‖erratumLP.K‖ ^ 2 < 1) ∧
    ∃ u : PDState 1 0 1,
      u ≠ 0 ∧ ⟪u, (erratumLP.paperMetricMatrix 4 (1 / 8)).toEuclideanLin u⟫_ℝ < 0 := by
  refine ⟨?_, !₂[1, -1], ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [erratumLP_K_l2_opNorm]; norm_num
  · intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp at h
  · rw [erratumLP_paperMetricMatrix_eq]
    have hval :
        ⟪(!₂[1, -1] : PDState 1 0 1),
          (Matrix.of ![![(1 : ℝ), 4], ![1 / 8, 1]]).toEuclideanLin !₂[1, -1]⟫_ℝ = -(17 / 8) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      change (Matrix.of ![![(1 : ℝ), 4], ![1 / 8, 1]] *ᵥ ![1, -1]) 0 * 1 +
          (Matrix.of ![![(1 : ℝ), 4], ![1 / 8, 1]] *ᵥ ![1, -1]) 1 * (-1) = -(17 / 8)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hval]
    norm_num

/-- For any strictly positive dual vector `y` in the interior of `erratumLP.dualCone`
(`0 < y (.inl 0)`), the inverse subdifferential `{z | y ∈ ∂ I_Q(z)}` of the constraint-cone
indicator is empty, whereas `y ∈ erratumLP.dualCone` is feasible (matching the repaired lower-right
block `N_Y(y) - q = -(∂ I_Q)⁻¹(-y)` in `LPBoxProblem.pdhgMonotoneOp`). -/
theorem erratumLP_inv_subdifferential_constraintCone_empty
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)) (hy_pos : 0 < y (.inl 0)) :
    y ∈ erratumLP.dualCone ∧
    ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0),
      y ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)))
        (MonotoneOperator.indicatorEReal erratumLP.constraintCone) z := by
  refine ⟨erratumLP.mem_dualCone_iff.mpr fun i ↦ by fin_cases i; exact hy_pos.le, fun z hz ↦ ?_⟩
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff] at hz
  obtain ⟨hzQ, hnorm⟩ := hz
  have hz0 : 0 ≤ z (.inl 0) := by
    simpa [erratumLP] using (erratumLP.mem_constraintCone_iff.mp hzQ).1 0
  let w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ z (.inl 0) + 1) Fin.elim0)
  have hwQ : w ∈ erratumLP.constraintCone := by
    rw [erratumLP.mem_constraintCone_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ Fin.elim0 i⟩
    fin_cases i
    change (0 : ℝ) ≤ z (.inl 0) + 1
    linarith
  have hineq := hnorm w hwQ
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.sum_univ_one] at hineq
  have hw0 : w (.inl 0) = z (.inl 0) + 1 := rfl
  rw [hw0] at hineq
  linarith

/-! ### 3. Discrepancy 2: Verbatim Algorithms 4–5, Lemma 7, and Theorem 3
(`INFORMS-IJOC-Template.tex:742–775, 824–838`) -/

/-- Exact closed form for one PDHG step on `erratumLP` with `τ = σ = 1 / 2` when `x ≥ 1 / 2`
and `y = 0`. -/
private lemma erratumLP_pdhgOp_half (a : ℝ) (ha : (1 / 2 : ℝ) ≤ a) :
    erratumLP.pdhgOp (1 / 2) (1 / 2) !₂[a, 0] =
      !₂[a - 1 / 2, max (1 / 2 - a / 2) 0] := by
  have hx : pdPrimal (m₁ := 1) (m₂ := 0) (n := 1) (!₂[a, 0] : PDState 1 0 1) = !₂[a] := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [pdPrimal_apply, pdIndexEquiv_101_inl]
    rfl
  have hy : pdDual (m₁ := 1) (m₂ := 0) (n := 1) (!₂[a, 0] : PDState 1 0 1) = 0 := by
    ext j
    rcases j with i | i
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [pdDual_apply, pdIndexEquiv_101_inr]
      rfl
    · exact Fin.elim0 i
  have hxNext : erratumLP.pdhgXUpdate (1 / 2) (!₂[a]) 0 = !₂[a - 1 / 2] := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [erratumLP.pdhgXUpdate_def, erratumLP.projPrimal_def,
      BoxProjection.extendedEuclideanBoxProj_apply]
    change BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ⊤
      (a - (1 / 2 : ℝ) * (1 - (erratumLP.Kᵀ *ᵥ (0 : Fin 1 ⊕ Fin 0 → ℝ)) 0)) = a - 1 / 2
    rw [erratumLP_KT_mulVec]
    simp only [Pi.zero_apply, sub_zero, mul_one,
      BoxProjection.extendedScalarBoxProj_coe_top]
    exact max_eq_left (by linarith)
  have hyNext :
      erratumLP.pdhgYUpdate (1 / 2) (!₂[a]) (!₂[a - 1 / 2]) 0 =
        WithLp.toLp 2 (Sum.elim (fun _ ↦ max (1 / 2 - a / 2) 0) Fin.elim0) := by
    ext j
    rcases j with i | i
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [erratumLP.pdhgYUpdate_def, erratumLP.projDual_apply_inl]
      change max (0 + (1 / 2 : ℝ) * (erratumLP.q (.inl 0) -
        (erratumLP.K *ᵥ ((2 : ℝ) • (!₂[a - 1 / 2] : EuclideanSpace ℝ (Fin 1)) -
          !₂[a]).ofLp) (.inl 0))) 0 = max (1 / 2 - a / 2) 0
      rw [erratumLP_K_mulVec_inl, erratumLP.q_inl]
      have hcoord : (((2 : ℝ) • (!₂[a - 1 / 2] : EuclideanSpace ℝ (Fin 1)) - !₂[a]).ofLp) 0 =
          a - 1 := by
        change 2 * (a - 1 / 2) - a = a - 1
        ring
      rw [hcoord]
      change max (0 + 1 / 2 * (0 - (a - 1))) 0 = max (1 / 2 - a / 2) 0
      congr 1; ring
    · exact Fin.elim0 i
  refine pdState_ext ?_ ?_
  · rw [LPBoxProblem.pdPrimal_pdhgOp, hx, hy, hxNext]
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [pdPrimal_apply, pdIndexEquiv_101_inl]
    rfl
  · rw [LPBoxProblem.pdDual_pdhgOp, hx, hy, hxNext, hyNext]
    ext j
    rcases j with i | i
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [pdDual_apply, pdIndexEquiv_101_inr]
      rfl
    · exact Fin.elim0 i

/-- On `erratumLP` with `τ = σ = 1 / 2` (`σ τ ‖K‖₂² = 1 / 4 < 1`) and feasible starting point
`u⁰ = (2, 0)`, the first PDHG step yields `u¹ = (3 / 2, 0)` with nonzero iterate difference
`Δu⁰ = u¹ - u⁰ = (-1 / 2, 0)` and identically zero residual difference `Δg⁰ = g¹ - g⁰ = 0`, so an
angle-filtering loop skipping the first column leaves `f₁ = Δg⁰ = 0` unchanged with singular
`R₁ = 0`. -/
theorem erratumLP_first_step_deltaG_eq_zero :
    let τ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    let u₀ : PDState 1 0 1 := !₂[2, 0]
    let u₁ : PDState 1 0 1 := erratumLP.pdhgOp τ σ u₀
    let g₀ : PDState 1 0 1 := erratumLP.pdhgOp τ σ u₀ - u₀
    let g₁ : PDState 1 0 1 := erratumLP.pdhgOp τ σ u₁ - u₁
    (open scoped Matrix.Norms.L2Operator in σ * τ * ‖erratumLP.K‖ ^ 2 < 1) ∧
    pdPrimal u₀ ∈ erratumLP.primalBox ∧ pdDual u₀ ∈ erratumLP.dualCone ∧
    u₁ - u₀ ≠ 0 ∧ g₁ - g₀ = 0 := by
  dsimp only
  have hu₁ : erratumLP.pdhgOp (1 / 2) (1 / 2) !₂[2, 0] = !₂[3 / 2, 0] := by
    rw [erratumLP_pdhgOp_half 2 (by norm_num)]
    ext k; fin_cases k <;> norm_num
  have hu₂ : erratumLP.pdhgOp (1 / 2) (1 / 2) !₂[3 / 2, 0] = !₂[1, 0] := by
    rw [erratumLP_pdhgOp_half (3 / 2) (by norm_num)]
    ext k; fin_cases k <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [erratumLP_K_l2_opNorm]; norm_num
  · rw [erratumLP.mem_primalBox_iff]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [BoxProjection.mem_extendedScalarInterval_iff, pdPrimal_apply, pdIndexEquiv_101_inl]
    change ((0 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) ∧ ((2 : ℝ) : EReal) ≤ ⊤
    exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), le_top⟩
  · rw [erratumLP.mem_dualCone_iff]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [pdDual_apply, pdIndexEquiv_101_inr]
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · rw [hu₁]
    intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp at h; norm_num at h
  · rw [hu₁, hu₂]
    ext k; fin_cases k
    · simp; norm_num
    · simp

/-- Counterexample showing that forcing a non-empty length-filtering prefix (`m̄ ≥ 1`) violates both
the Frobenius conditioning bound `‖Ē‖_F * ‖R̄⁻¹‖_F ≤ κ̄` and the uniform QR-AA operator-norm bound
`‖H¹‖₂ ≤ M` on the well-posed LP `erratumLP` at `τ = σ = 1 / 2`: for any `c_s ∈ (0, 1]`, `κ̄ > 0`,
`β ≥ 0`, and `D ≥ 2`, there is a feasible initial point `u₀` passing the residual safeguard whose
1-column residual difference `ΔG` satisfies `Matrix.HasSineGap ΔG c_s` and admits a
positive-diagonal thin QR factorization `ΔG = Q * R`, yet
`Matrix.lengthFilterPrefix ΔU ΔG c_s kappaBar = 0` while
`Matrix.nonemptyLengthFilterPrefix ΔU ΔG c_s kappaBar = 1` gives `κ̄ < ‖Ē‖_F * ‖R̄⁻¹‖_F` and
`M < ‖Optimization.qrAAOperator ΔU ΔG Q R 1 β‖₂`. -/
theorem erratumLP_verbatim_lengthFilter_violates_conditioning_and_faa_bound
    {c_s kappaBar β D : ℝ} (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1)
    (hkappa : 0 < kappaBar) (hβ : 0 ≤ β) (hD : 2 ≤ D) :
    let τ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    let c₁ : ℝ := Real.sqrt (erratumLP.pdhgMetricLowerBound τ σ)
    let c₂ : ℝ := Real.sqrt (erratumLP.pdhgMetricUpperBound τ σ)
    let M : ℝ := β + kappaBar + (2 * c₂ / c₁) * β * kappaBar
    ∃ (u₀ : PDState 1 0 1) (Q : Matrix (Fin 2) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ),
      let u₁ := erratumLP.pdhgOp τ σ u₀
      let g₀ := u₁ - u₀
      let g₁ := erratumLP.pdhgOp τ σ u₁ - u₁
      let ΔU : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (u₁ - u₀).ofLp i
      let ΔG : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (g₁ - g₀).ofLp i
      pdPrimal u₀ ∈ erratumLP.primalBox ∧ pdDual u₀ ∈ erratumLP.dualCone ∧
      ‖g₁‖ ≤ D * ‖g₀‖ ∧
      Matrix.HasSineGap ΔG c_s ∧ Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧
      (∀ i, 0 < R i i) ∧ ΔG = Q * R ∧
      Matrix.lengthFilterPrefix ΔU ΔG c_s kappaBar = 0 ∧
      Matrix.nonemptyLengthFilterPrefix ΔU ΔG c_s kappaBar = 1 ∧
      (let hk := Matrix.nonemptyLengthFilterPrefix_le ΔU ΔG c_s kappaBar
       open scoped Matrix.Norms.Frobenius in
       kappaBar < ‖ΔU.submatrix id (Fin.castLE hk)‖ *
         ‖(R.submatrix (Fin.castLE hk) (Fin.castLE hk))⁻¹‖) ∧
      (open scoped Matrix.Norms.L2Operator in
       M < ‖Optimization.qrAAOperator ΔU ΔG Q R (1 : Matrix (Fin 2) (Fin 2) ℝ) β‖) := by
  intro τ σ c₁ c₂ M
  have hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖erratumLP.K‖ ^ 2 < 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [erratumLP_K_l2_opNorm]; norm_num [τ, σ]
  have hc₁_pos : 0 < c₁ := by
    apply Real.sqrt_pos.mpr
    rw [LPBoxProblem.pdhgMetricLowerBound_def, erratumLP_K_l2_opNorm]
    have hsq : Real.sqrt (σ * τ) = 1 / 2 := by
      dsimp only [τ, σ]
      rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    dsimp only [τ, σ]
    norm_num
  have hc₂_nn : 0 ≤ c₂ := Real.sqrt_nonneg _
  have hM_ge_kappa : kappaBar ≤ M := by
    have h1 : 0 ≤ (2 * c₂ / c₁) * β * kappaBar := by positivity
    dsimp only [M]; linarith
  have hM_nn : 0 ≤ M := le_trans hkappa.le hM_ge_kappa
  let δ : ℝ := min (1 / 4) (1 / (M + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (M + 1) := min_le_right _ _
  have hM_lt_inv : M < 1 / δ := by
    have h1 : δ * (M + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hδ_le_inv (by linarith : 0 ≤ M + 1)
      rwa [one_div_mul_cancel (by linarith)] at this
    rw [lt_div_iff₀ hδ_pos]
    nlinarith
  have hkappa_lt_inv : kappaBar < 1 / δ := lt_of_le_of_lt hM_ge_kappa hM_lt_inv
  let u₀ : PDState 1 0 1 := !₂[3 / 2 - δ, 0]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![δ / 2]]
  refine ⟨u₀, Q, R, ?_⟩
  dsimp only
  have hu₁ : erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ = !₂[1 - δ, 0] := by
    rw [erratumLP_pdhgOp_half (3 / 2 - δ) (by linarith)]
    ext k; fin_cases k
    · change 3 / 2 - δ - 1 / 2 = 1 - δ; ring
    · change max (1 / 2 - (3 / 2 - δ) / 2) 0 = 0
      exact max_eq_right (by linarith)
  have hu₂ : erratumLP.pdhgOp (1 / 2) (1 / 2) !₂[1 - δ, 0] = !₂[1 / 2 - δ, δ / 2] := by
    rw [erratumLP_pdhgOp_half (1 - δ) (by linarith)]
    ext k; fin_cases k
    · change 1 - δ - 1 / 2 = 1 / 2 - δ; ring
    · change max (1 / 2 - (1 - δ) / 2) 0 = δ / 2
      rw [show 1 / 2 - (1 - δ) / 2 = δ / 2 by ring]
      exact max_eq_left (by linarith)
  have hΔU_eq : (Matrix.of fun i (_ : Fin 1) ↦ (erratumLP.pdhgOp τ σ u₀ - u₀).ofLp i) =
      Matrix.of ![![-(1 / 2 : ℝ)], ![0]] := by
    ext i j; fin_cases j; fin_cases i
    · change (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ - u₀) 0 = -(1 / 2)
      rw [hu₁]; change (1 - δ) - (3 / 2 - δ) = -(1 / 2); ring
    · change (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ - u₀) 1 = 0
      rw [hu₁]; change (0 : ℝ) - 0 = 0; ring
  have hΔG_eq :
      (Matrix.of fun i (_ : Fin 1) ↦
        ((erratumLP.pdhgOp τ σ (erratumLP.pdhgOp τ σ u₀) - erratumLP.pdhgOp τ σ u₀) -
          (erratumLP.pdhgOp τ σ u₀ - u₀)).ofLp i) =
      Matrix.of ![![0], ![δ / 2]] := by
    ext i j; fin_cases j; fin_cases i
    · change (erratumLP.pdhgOp (1 / 2) (1 / 2) (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) -
          erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) 0 -
          (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ - u₀) 0 = 0
      rw [hu₁, hu₂]
      change ((1 / 2 - δ) - (1 - δ)) - ((1 - δ) - (3 / 2 - δ)) = 0; ring
    · change (erratumLP.pdhgOp (1 / 2) (1 / 2) (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) -
          erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) 1 -
          (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ - u₀) 1 = δ / 2
      rw [hu₁, hu₂]
      change (δ / 2 - 0) - (0 - 0) = δ / 2; ring
  have hQ_unit : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_upper : R.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i; fin_cases j; simp at hij
  have hR_pos : ∀ i : Fin 1, 0 < R i i := fun i ↦ by
    fin_cases i; change 0 < δ / 2; linarith
  have hQR : Matrix.of ![![0], ![δ / 2]] = Q * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, R, Matrix.mul_apply]
  have hf0_ne : (Matrix.of ![![0], ![δ / 2]] : Matrix (Fin 2) (Fin 1) ℝ).col 0 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [Matrix.col_apply] at h1
    linarith
  have he0_norm :
      ‖WithLp.toLp 2 ((Matrix.of ![![-(1 / 2 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ).col 0)‖ =
        1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.col_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sq_abs]
    rw [Real.sqrt_sq_eq_abs]; norm_num
  have hf0_norm :
      ‖WithLp.toLp 2 ((Matrix.of ![![0], ![δ / 2]] : Matrix (Fin 2) (Fin 1) ℝ).col 0)‖ =
        δ / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.col_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, sq_abs]
    rw [Real.sqrt_sq (by linarith)]
  have hratio : kappaBar <
      ‖WithLp.toLp 2 ((Matrix.of ![![-(1 / 2 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ).col 0)‖ /
      ‖WithLp.toLp 2 ((Matrix.of ![![0], ![δ / 2]] : Matrix (Fin 2) (Fin 1) ℝ).col 0)‖ := by
    rw [he0_norm, hf0_norm]
    have heq : (1 / 2 : ℝ) / (δ / 2) = 1 / δ := by field_simp [hδ_pos.ne']
    rw [heq]
    exact hkappa_lt_inv
  obtain ⟨hgap, hlen0, hplen1, hcond_fail⟩ :=
    Matrix.nonemptyLengthFilterPrefix_sharp_fin_two_fin_one hc_pos hc_le hf0_ne hkappa
      hQ_unit hR_upper hR_pos hQR hratio
  refine ⟨?_, ?_, ?_, ?_, hQ_unit, hR_upper, hR_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [erratumLP.mem_primalBox_iff]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [BoxProjection.mem_extendedScalarInterval_iff, pdPrimal_apply, pdIndexEquiv_101_inl]
    change ((0 : ℝ) : EReal) ≤ ((3 / 2 - δ : ℝ) : EReal) ∧ ((3 / 2 - δ : ℝ) : EReal) ≤ ⊤
    exact ⟨EReal.coe_le_coe_iff.mpr (by linarith), le_top⟩
  · rw [erratumLP.mem_dualCone_iff]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [pdDual_apply, pdIndexEquiv_101_inr]
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · have hg₀_norm : ‖erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ - u₀‖ = 1 / 2 := by
      rw [hu₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ((!₂[1 - δ, 0] : PDState 1 0 1) - u₀) 0 = -(1 / 2) := by
        change (1 - δ) - (3 / 2 - δ) = -(1 / 2); ring
      have h1 : ((!₂[1 - δ, 0] : PDState 1 0 1) - u₀) 1 = 0 := by
        change (0 : ℝ) - 0 = 0; ring
      rw [h0, h1]
      simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, sq_abs]
      rw [Real.sqrt_sq_eq_abs]; norm_num
    have hg₁_sq :
        ‖erratumLP.pdhgOp (1 / 2) (1 / 2) (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) -
            erratumLP.pdhgOp (1 / 2) (1 / 2) u₀‖ ^ 2 = 1 / 4 + (δ / 2) ^ 2 := by
      rw [hu₁, hu₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((!₂[1 / 2 - δ, δ / 2] : PDState 1 0 1) - !₂[1 - δ, 0]) 0 = -(1 / 2) := by
        change (1 / 2 - δ) - (1 - δ) = -(1 / 2); ring
      have h1 : ((!₂[1 / 2 - δ, δ / 2] : PDState 1 0 1) - !₂[1 - δ, 0]) 1 = δ / 2 := by
        change δ / 2 - 0 = δ / 2; ring
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hg₁_le_one :
        ‖erratumLP.pdhgOp (1 / 2) (1 / 2) (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) -
            erratumLP.pdhgOp (1 / 2) (1 / 2) u₀‖ ≤ 1 := by
      have hnn := norm_nonneg
        (erratumLP.pdhgOp (1 / 2) (1 / 2) (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) -
          erratumLP.pdhgOp (1 / 2) (1 / 2) u₀)
      nlinarith
    change ‖erratumLP.pdhgOp (1 / 2) (1 / 2) (erratumLP.pdhgOp (1 / 2) (1 / 2) u₀) -
        erratumLP.pdhgOp (1 / 2) (1 / 2) u₀‖ ≤ D * ‖erratumLP.pdhgOp (1 / 2) (1 / 2) u₀ - u₀‖
    rw [hg₀_norm]
    linarith
  · rw [hΔG_eq]; exact hgap
  · rw [hΔG_eq]; exact hQR
  · rw [hΔU_eq, hΔG_eq]; exact hlen0
  · rw [hΔU_eq, hΔG_eq]; exact hplen1
  · rw [hΔU_eq, hΔG_eq]; exact hcond_fail
  · open scoped Matrix.Norms.L2Operator in
    rw [hΔU_eq, hΔG_eq]
    have hRinv : R⁻¹ = Matrix.of ![![2 / δ]] := Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j
      simp only [R, Matrix.mul_apply, Fin.sum_univ_one]
      change (δ / 2) * (2 / δ) = 1
      field_simp [hδ_pos.ne']
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Optimization.qrAAOperator (Matrix.of ![![-(1 / 2 : ℝ)], ![0]])
        (Matrix.of ![![0], ![δ / 2]]) Q R (1 : Matrix (Fin 2) (Fin 2) ℝ) β
    have hH01 : H 0 1 = -(1 / δ) := by
      dsimp only [H]
      rw [Optimization.qrAAOperator_def, hRinv]
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_zero, mul_one, zero_add]
      norm_num
      field_simp [hδ_pos.ne']
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have he₁ : ‖e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
    have hHe₁_0 : (H.toEuclideanLin e₁) 0 = -(1 / δ) := by
      change (H *ᵥ e₁.ofLp) 0 = -(1 / δ)
      simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hH01]
    have h1_le_He₁ : 1 / δ ≤ ‖H.toEuclideanLin e₁‖ := by
      have habs : |(H.toEuclideanLin e₁) 0| ≤ ‖H.toEuclideanLin e₁‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (H.toEuclideanLin e₁) 0
      rw [hHe₁_0, abs_neg, abs_of_pos (by positivity)] at habs
      exact habs
    have hle_op : ‖H.toEuclideanLin e₁‖ ≤ ‖H‖ := by
      rw [Matrix.l2_opNorm_def]
      have h := ContinuousLinearMap.le_opNorm H.toEuclideanLin.toContinuousLinearMap e₁
      change ‖H.toEuclideanLin e₁‖ ≤ ‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖e₁‖ at h
      rwa [he₁, mul_one] at h
    exact lt_of_lt_of_le hM_lt_inv (le_trans h1_le_He₁ hle_op)

end ErratumLP

/-! ### 4. Discrepancy 3: Lemma 5 Upper Index `k = 1, ..., i` (`INFORMS-IJOC-Template.tex:799`) -/

section LemmaIndexErratum

/-- For every nonzero vector `f` in a real inner product space and every `0 < c_s ≤ 1`, the
self-cosine `⟪f, f⟫ / (‖f‖ * ‖f‖) = 1` strictly exceeds `√(1 - c_s²)`, showing that a cosine upper
bound `cos(f_i, f_k) ≤ √(1 - c_s²)` must be restricted to distinct earlier indices `k < i`. -/
theorem self_cosine_gt_sqrt_one_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E} (hf : f ≠ 0) {c_s : ℝ} (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) :
    Real.sqrt (1 - c_s ^ 2) < ⟪f, f⟫_ℝ / (‖f‖ * ‖f‖) := by
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hcos_one : ⟪f, f⟫_ℝ / (‖f‖ * ‖f‖) = 1 := by
    rw [real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnorm_pos.ne' hnorm_pos.ne')]
  rw [hcos_one]
  have hlt : 1 - c_s ^ 2 < 1 := by nlinarith
  have hnn : 0 ≤ 1 - c_s ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - c_s ^ 2) ^ 2 < 1 ^ 2 := by
    rw [Real.sq_sqrt hnn, one_pow]; exact hlt
  nlinarith [Real.sqrt_nonneg (1 - c_s ^ 2)]

end LemmaIndexErratum

end Papers.arxiv_2508_08062

end
