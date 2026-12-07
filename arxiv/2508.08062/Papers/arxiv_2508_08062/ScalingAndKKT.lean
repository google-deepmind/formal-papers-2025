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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Fold
public import Papers.arxiv_2508_08062.PDHGOperator

/-!
# Diagonal Preconditioning, KKT Termination Criteria, and Primal Weight Rescaling

Formalization of Section 5 remarks (lines 883–956) of Zhou–Cipolla–Vuong, *"Anderson Accelerated
Primal-Dual Hybrid Gradient for solving LP"* (`arXiv:2508.08062`, dated 2026-07-10):

## Main declarations

- **Diagonal preconditioner (Remark 5)**:
  `LPBoxProblem.dhatPrimalDiag`, `LPBoxProblem.dhatPrimalDiag_ge`,
  `LPBoxProblem.dhatPrimalDiag_pos`, `LPBoxProblem.dhatDualDiag`, `LPBoxProblem.dhatDualDiag_ge`,
  `LPBoxProblem.dhatDualDiag_pos`, `LPBoxProblem.dhatMatrix`, `LPBoxProblem.dhatMatrix_isSymm`,
  `LPBoxProblem.dhatMatrix_posDef`.
- **KKT termination criteria (Remark 6, Eqs. (22), (24), (25))**: `LPBoxProblem.projDualBoundCone`,
  `LPBoxProblem.projDualBoundCone_mem`, `LPBoxProblem.projDualBoundCone_eq_self`,
  `LPBoxProblem.projDualBoundCone_eq_hilbertProjection`, `LPBoxProblem.reducedCost`,
  `LPBoxProblem.lamPlus`, `LPBoxProblem.lamMinus`, `LPBoxProblem.relDualityGap`,
  `LPBoxProblem.relPrimalInfeas`, `LPBoxProblem.relDualInfeas`, `LPBoxProblem.kktResidual`,
  `LPBoxProblem.kktResidual_nonneg`, `LPBoxProblem.isKKTSolution_of_kktResidual_eq_zero`,
  `LPBoxProblem.IsKKTSolution.kktResidual_eq_zero`, `LPBoxProblem.kktResidual_eq_zero_iff`,
  `witnessLPProblem_kktResidual_eq_zero`.
- **Primal weight update and rescaling (Remark 7 / Algorithm 7, Remark 8)**:
  `primalWeightStep`, `primalWeightStep_pos`, `primalWeightStep_eq_geom_mean`,
  `rescaledSteps_mul_eq`, `LPBoxProblem.assumption1_rescaled_iff`,
  `LPBoxProblem.isMetricOperator_pdhgMetricOp_rescaled`, `LPBoxProblem.dhatRescaled`,
  `LPBoxProblem.dhatRescaled_eq_diagonal`, `LPBoxProblem.dhatRescaled_isSymm`,
  `LPBoxProblem.dhatRescaled_diag_pos`, `LPBoxProblem.dhatRescaled_posDef`.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2508.08062`, dated 2026-07-10), Section 5:
Remark 5 (`INFORMS-IJOC-Template.tex:883–892`), Remark 6 (`INFORMS-IJOC-Template.tex:895–908`),
Remark 7 / Algorithm 7 (`INFORMS-IJOC-Template.tex:911–930`), and Remark 8
(`INFORMS-IJOC-Template.tex:934–956`).

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2508_08062

/-! ### 1. Diagonal Preconditioning Matrix -/

section DiagonalPreconditioner

private lemma posDef_diagonal_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ k, 0 < d k) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    0 < ⟪u, (Matrix.diagonal d).toEuclideanLin u⟫_ℝ := by
  have hsum : ⟪u, (Matrix.diagonal d).toEuclideanLin u⟫_ℝ = ∑ k : ι, d k * u k ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((Matrix.diagonal d) *ᵥ u.ofLp) k * u k = d k * u k ^ 2
    rw [Matrix.mulVec_diagonal]; ring
  rw [hsum]
  have hex : ∃ k₀ : ι, u k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext k; exact h k)
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hd k).le (sq_nonneg (u k)))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hd k₀) (sq_pos_of_ne_zero hk₀)⟩

private lemma sqrt_ten_neg_ten : Real.sqrt (10 ^ (-10 : ℤ) : ℝ) = (10 ^ (-5 : ℤ) : ℝ) := by
  have hsq : (10 ^ (-10 : ℤ) : ℝ) = ((10 ^ (-5 : ℤ) : ℝ)) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

namespace LPBoxProblem

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Primal diagonal preconditioning entry `√(max(max_i |K_{ij}|, 10⁻¹⁰))` for column `j`. -/
noncomputable def dhatPrimalDiag (j : Fin n) : ℝ :=
  Real.sqrt (Finset.univ.fold max (10 ^ (-10 : ℤ) : ℝ) (fun i ↦ |P.K i j|))

theorem dhatPrimalDiag_def (j : Fin n) :
    P.dhatPrimalDiag j =
      Real.sqrt (Finset.univ.fold max (10 ^ (-10 : ℤ) : ℝ) (fun i ↦ |P.K i j|)) := by rfl

/-- Every primal diagonal scaling entry is bounded below by `10⁻⁵`. -/
theorem dhatPrimalDiag_ge (j : Fin n) : (10 ^ (-5 : ℤ) : ℝ) ≤ P.dhatPrimalDiag j := by
  rw [dhatPrimalDiag_def, ← sqrt_ten_neg_ten]
  exact Real.sqrt_le_sqrt (by rw [Finset.le_fold_max]; exact Or.inl le_rfl)

/-- Every primal diagonal scaling entry is strictly positive. -/
theorem dhatPrimalDiag_pos (j : Fin n) : 0 < P.dhatPrimalDiag j :=
  lt_of_lt_of_le (by norm_num) (P.dhatPrimalDiag_ge j)

/-- Dual diagonal preconditioning entry `√(max(max_j |K_{ij}|, 10⁻¹⁰))` for row `i`. -/
noncomputable def dhatDualDiag (i : Fin m₁ ⊕ Fin m₂) : ℝ :=
  Real.sqrt (Finset.univ.fold max (10 ^ (-10 : ℤ) : ℝ) (fun j ↦ |P.K i j|))

theorem dhatDualDiag_def (i : Fin m₁ ⊕ Fin m₂) :
    P.dhatDualDiag i =
      Real.sqrt (Finset.univ.fold max (10 ^ (-10 : ℤ) : ℝ) (fun j ↦ |P.K i j|)) := by rfl

/-- Every dual diagonal scaling entry is bounded below by `10⁻⁵`. -/
theorem dhatDualDiag_ge (i : Fin m₁ ⊕ Fin m₂) : (10 ^ (-5 : ℤ) : ℝ) ≤ P.dhatDualDiag i := by
  rw [dhatDualDiag_def, ← sqrt_ten_neg_ten]
  exact Real.sqrt_le_sqrt (by rw [Finset.le_fold_max]; exact Or.inl le_rfl)

/-- Every dual diagonal scaling entry is strictly positive. -/
theorem dhatDualDiag_pos (i : Fin m₁ ⊕ Fin m₂) : 0 < P.dhatDualDiag i :=
  lt_of_lt_of_le (by norm_num) (P.dhatDualDiag_ge i)

/-- Combined block-diagonal preconditioning matrix `diag(dhatPrimalDiag, dhatDualDiag)` on
`PDState m₁ m₂ n`. -/
noncomputable def dhatMatrix : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ :=
  Matrix.diagonal fun k ↦
    Sum.elim P.dhatPrimalDiag P.dhatDualDiag ((pdIndexEquiv m₁ m₂ n).symm k)

theorem dhatMatrix_def :
    P.dhatMatrix =
      Matrix.diagonal fun k ↦
        Sum.elim P.dhatPrimalDiag P.dhatDualDiag ((pdIndexEquiv m₁ m₂ n).symm k) := by rfl

/-- Symmetry of the diagonal preconditioning matrix `P.dhatMatrix`. -/
theorem dhatMatrix_isSymm : P.dhatMatrix.IsSymm := by
  rw [dhatMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Positive definiteness of `P.dhatMatrix` on `PDState m₁ m₂ n`. -/
theorem dhatMatrix_posDef (u : PDState m₁ m₂ n) (hu : u ≠ 0) :
    0 < ⟪u, P.dhatMatrix.toEuclideanLin u⟫_ℝ := by
  rw [dhatMatrix_def]
  refine posDef_diagonal_of_pos (fun k ↦ ?_) hu
  cases (pdIndexEquiv m₁ m₂ n).symm k with
  | inl j => exact P.dhatPrimalDiag_pos j
  | inr i => exact P.dhatDualDiag_pos i

end LPBoxProblem

end DiagonalPreconditioner

/-! ### 2. Dual Bound-Cone Projection and KKT Termination Criteria -/

section KKTTermination

namespace LPBoxProblem

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Coordinatewise Euclidean projection `P_Λ : ℝⁿ → Λ` onto `P.dualBoundCone`: `0` if
`lᵢ = -∞ ∧ uᵢ = +∞`, `min (vᵢ) 0` if `lᵢ = -∞ ∧ uᵢ ≠ +∞`, `max (vᵢ) 0` if `lᵢ ≠ -∞ ∧ uᵢ = +∞`,
and `vᵢ` otherwise. -/
noncomputable def projDualBoundCone (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    match P.l i, P.u i with
    | ⊥, ⊤ => 0
    | ⊥, _ => min (v i) 0
    | _, ⊤ => max (v i) 0
    | _, _ => v i

theorem projDualBoundCone_def (v : EuclideanSpace ℝ (Fin n)) :
    P.projDualBoundCone v =
      WithLp.toLp 2 fun i ↦
        match P.l i, P.u i with
        | ⊥, ⊤ => 0 | ⊥, _ => min (v i) 0 | _, ⊤ => max (v i) 0 | _, _ => v i := by rfl

private lemma projDualBoundCone_apply_cases (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (P.l i = ⊥ ∧ P.u i = ⊤ → P.projDualBoundCone v i = 0) ∧
    (P.l i = ⊥ ∧ P.u i ≠ ⊤ → P.projDualBoundCone v i = min (v i) 0) ∧
    (P.l i ≠ ⊥ ∧ P.u i = ⊤ → P.projDualBoundCone v i = max (v i) 0) ∧
    (P.l i ≠ ⊥ ∧ P.u i ≠ ⊤ → P.projDualBoundCone v i = v i) := by
  have h : P.projDualBoundCone v i = match P.l i, P.u i with
      | ⊥, ⊤ => 0 | ⊥, _ => min (v i) 0 | _, ⊤ => max (v i) 0 | _, _ => v i := rfl
  rw [h]
  refine ⟨fun ⟨hl, hu⟩ ↦ by rw [hl, hu]; rfl,
    fun ⟨hl, hu⟩ ↦ by rw [hl]; cases hu' : P.u i with | top => exact absurd hu' hu | _ => rfl,
    fun ⟨hl, hu⟩ ↦ by rw [hu]; cases hl' : P.l i with | bot => exact absurd hl' hl | _ => rfl,
    fun ⟨hl, hu⟩ ↦ ?_⟩
  cases hl' : P.l i with
  | bot => exact absurd hl' hl
  | _ => cases hu' : P.u i with | top => exact absurd hu' hu | _ => rfl

/-- `P.projDualBoundCone v` always lies in `P.dualBoundCone`. -/
theorem projDualBoundCone_mem (v : EuclideanSpace ℝ (Fin n)) :
    P.projDualBoundCone v ∈ P.dualBoundCone := by
  rw [P.mem_dualBoundCone_iff]; intro i; rw [mem_dualBoundInterval_iff]
  have hc := P.projDualBoundCone_apply_cases v i
  by_cases hl : P.l i = ⊥ <;> by_cases hu : P.u i = ⊤
  · rw [hc.1 ⟨hl, hu⟩]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · rw [hc.2.1 ⟨hl, hu⟩]; exact ⟨fun _ ↦ min_le_right _ _, fun h ↦ absurd h hu⟩
  · rw [hc.2.2.1 ⟨hl, hu⟩]; exact ⟨fun h ↦ absurd h hl, fun _ ↦ le_max_right _ _⟩
  · rw [hc.2.2.2 ⟨hl, hu⟩]; exact ⟨fun h ↦ absurd h hl, fun h ↦ absurd h hu⟩

/-- `P.projDualBoundCone` fixes every vector in `P.dualBoundCone`. -/
theorem projDualBoundCone_eq_self {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ P.dualBoundCone) :
    P.projDualBoundCone v = v := by
  ext i
  have hvi := mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hv i)
  have hc := P.projDualBoundCone_apply_cases v i
  by_cases hl : P.l i = ⊥ <;> by_cases hu : P.u i = ⊤
  · rw [hc.1 ⟨hl, hu⟩]; exact (le_antisymm (hvi.1 hl) (hvi.2 hu)).symm
  · rw [hc.2.1 ⟨hl, hu⟩]; exact min_eq_left (hvi.1 hl)
  · rw [hc.2.2.1 ⟨hl, hu⟩]; exact max_eq_left (hvi.2 hu)
  · rw [hc.2.2.2 ⟨hl, hu⟩]

/-- `P.projDualBoundCone` coincides with `GameTheory.hilbertProjection` onto `P.dualBoundCone`. -/
theorem projDualBoundCone_eq_hilbertProjection (v : EuclideanSpace ℝ (Fin n)) :
    P.projDualBoundCone v =
      GameTheory.hilbertProjection P.dualBoundCone P.nonempty_dualBoundCone
        P.isComplete_dualBoundCone P.convex_dualBoundCone v := by
  refine (GameTheory.eq_hilbertProjection_iff P.nonempty_dualBoundCone P.isComplete_dualBoundCone
    P.convex_dualBoundCone).mpr ⟨P.projDualBoundCone_mem v, fun w hw ↦ ?_⟩
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hwi := mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hw i)
  have hc := P.projDualBoundCone_apply_cases v i
  by_cases hl : P.l i = ⊥ <;> by_cases hu : P.u i = ⊤
  · rw [hc.1 ⟨hl, hu⟩, le_antisymm (hwi.1 hl) (hwi.2 hu), sub_self, zero_mul]
  · rw [hc.2.1 ⟨hl, hu⟩]
    rcases le_total (v i) 0 with h | h
    · rw [min_eq_left h, sub_self, mul_zero]
    · rw [min_eq_right h, sub_zero, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg (hwi.1 hl) h
  · rw [hc.2.2.1 ⟨hl, hu⟩]
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, sub_self, mul_zero]
    · rw [max_eq_right h, sub_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hwi.2 hu) h
  · rw [hc.2.2.2 ⟨hl, hu⟩, sub_self, mul_zero]

/-- Projected reduced-cost multiplier `λ(y) := P_Λ(c - Kᵀ y)` associated with a dual vector `y`. -/
noncomputable def reducedCost (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) :=
  P.projDualBoundCone (WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp))

theorem reducedCost_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.reducedCost y = P.projDualBoundCone (WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp)) := by rfl

/-- Positive part `λ⁺(y) := max (λ(y)) 0` of the projected reduced cost. -/
noncomputable def lamPlus (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : Fin n → ℝ :=
  fun i ↦ max (P.reducedCost y i) 0

theorem lamPlus_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.lamPlus y = fun i ↦ max (P.reducedCost y i) 0 := by rfl

@[simp]
theorem lamPlus_apply (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin n) :
    P.lamPlus y i = max (P.reducedCost y i) 0 := by rfl

/-- Negative part `λ⁻(y) := max (-λ(y)) 0` of the projected reduced cost. -/
noncomputable def lamMinus (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : Fin n → ℝ :=
  fun i ↦ max (-(P.reducedCost y i)) 0

theorem lamMinus_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.lamMinus y = fun i ↦ max (-(P.reducedCost y i)) 0 := by rfl

@[simp]
theorem lamMinus_apply (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin n) :
    P.lamMinus y i = max (-(P.reducedCost y i)) 0 := by rfl

/-- Signed decomposition `λ⁺(y)ᵢ - λ⁻(y)ᵢ = λ(y)ᵢ`. -/
theorem lamPlus_sub_lamMinus (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin n) :
    P.lamPlus y i - P.lamMinus y i = P.reducedCost y i := by
  rw [lamPlus_apply, lamMinus_apply]
  rcases le_total 0 (P.reducedCost y i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

private lemma lamPlus_eq_zero_of_eq_bot (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {i : Fin n}
    (hi : P.l i = ⊥) : P.lamPlus y i = 0 := by
  have hmem : P.reducedCost y ∈ P.dualBoundCone := P.projDualBoundCone_mem _
  exact max_eq_right ((mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hmem i)).1 hi)

private lemma lamMinus_eq_zero_of_eq_top (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {i : Fin n}
    (hi : P.u i = ⊤) : P.lamMinus y i = 0 := by
  have hmem : P.reducedCost y ∈ P.dualBoundCone := P.projDualBoundCone_mem _
  have hge := (mem_dualBoundInterval_iff.mp (P.mem_dualBoundCone_iff.mp hmem i)).2 hi
  exact max_eq_right (by linarith)

/-- Relative primal–dual objective gap `r_g(x, y)`. -/
noncomputable def relDualityGap (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  |P.dualObj y (P.lamPlus y) (P.lamMinus y) - P.c ⬝ᵥ x.ofLp| /
    (1 + |P.dualObj y (P.lamPlus y) (P.lamMinus y)| + |P.c ⬝ᵥ x.ofLp|)

theorem relDualityGap_def (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.relDualityGap x y =
      |P.dualObj y (P.lamPlus y) (P.lamMinus y) - P.c ⬝ᵥ x.ofLp| /
        (1 + |P.dualObj y (P.lamPlus y) (P.lamMinus y)| + |P.c ⬝ᵥ x.ofLp|) := by rfl

/-- Zero relative duality gap holds iff the dual and primal objectives coincide. -/
theorem relDualityGap_eq_zero_iff (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.relDualityGap x y = 0 ↔ P.dualObj y (P.lamPlus y) (P.lamMinus y) = P.c ⬝ᵥ x.ofLp := by
  rw [relDualityGap_def]
  have hden : 0 < 1 + |P.dualObj y (P.lamPlus y) (P.lamMinus y)| + |P.c ⬝ᵥ x.ofLp| := by
    positivity
  rw [div_eq_zero_iff, or_iff_left hden.ne', abs_eq_zero, sub_eq_zero]

/-- Relative primal infeasibility `r_p(x) = ‖(b - A x, (h - G x)₊)‖₂ / (1 + ‖q‖₂)`. -/
noncomputable def relPrimalInfeas (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (‖WithLp.toLp 2 (P.b - P.A *ᵥ x.ofLp)‖ ^ 2 +
    ‖WithLp.toLp 2 (fun i ↦ max (P.h i - (P.G *ᵥ x.ofLp) i) 0)‖ ^ 2) /
    (1 + ‖WithLp.toLp 2 P.q‖)

theorem relPrimalInfeas_def (x : EuclideanSpace ℝ (Fin n)) :
    P.relPrimalInfeas x =
      Real.sqrt (‖WithLp.toLp 2 (P.b - P.A *ᵥ x.ofLp)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i ↦ max (P.h i - (P.G *ᵥ x.ofLp) i) 0)‖ ^ 2) /
        (1 + ‖WithLp.toLp 2 P.q‖) := by rfl

/-- Zero relative primal infeasibility holds iff `A x = b` and `G x ≥ h`. -/
theorem relPrimalInfeas_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.relPrimalInfeas x = 0 ↔
      P.A *ᵥ x.ofLp = P.b ∧ ∀ i : Fin m₁, P.h i ≤ (P.G *ᵥ x.ofLp) i := by
  rw [relPrimalInfeas_def]
  have hden : 0 < 1 + ‖WithLp.toLp 2 P.q‖ := by positivity
  rw [div_eq_zero_iff, or_iff_left hden.ne',
    Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero]
  constructor
  · rintro ⟨hA, hG⟩
    refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : P.b i - (P.A *ᵥ x.ofLp) i = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin m₂) ↦ v i) hA
      linarith
    · have hi : max (P.h i - (P.G *ᵥ x.ofLp) i) 0 = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin m₁) ↦ v i) hG
      linarith [le_max_left (P.h i - (P.G *ᵥ x.ofLp) i) 0]
  · rintro ⟨hA, hG⟩
    refine ⟨?_, ?_⟩
    · ext i; change P.b i - (P.A *ᵥ x.ofLp) i = 0; rw [hA, sub_self]
    · ext i; change max (P.h i - (P.G *ᵥ x.ofLp) i) 0 = 0
      exact max_eq_right (sub_nonpos.mpr (hG i))

/-- Relative dual infeasibility `r_d(y) = ‖c - Kᵀ y - P_Λ(c - Kᵀ y)‖₂ / (1 + ‖c‖₂)`. -/
noncomputable def relDualInfeas (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  ‖WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp) - P.reducedCost y‖ / (1 + ‖WithLp.toLp 2 P.c‖)

theorem relDualInfeas_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.relDualInfeas y =
      ‖WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp) - P.reducedCost y‖ / (1 + ‖WithLp.toLp 2 P.c‖) := by
  rfl

/-- Zero relative dual infeasibility holds iff `c - Kᵀ y ∈ P.dualBoundCone`. -/
theorem relDualInfeas_eq_zero_iff (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.relDualInfeas y = 0 ↔ WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp) ∈ P.dualBoundCone := by
  rw [relDualInfeas_def]
  have hden : 0 < 1 + ‖WithLp.toLp 2 P.c‖ := by positivity
  rw [div_eq_zero_iff, or_iff_left hden.ne', norm_eq_zero, sub_eq_zero, reducedCost_def]
  exact ⟨fun heq ↦ heq ▸ P.projDualBoundCone_mem _,
    fun hmem ↦ (P.projDualBoundCone_eq_self hmem).symm⟩

/-- Combined KKT termination residual `max {r_g(x, y), r_p(x), r_d(y)}`. -/
noncomputable def kktResidual (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  max (P.relDualityGap x y) (max (P.relPrimalInfeas x) (P.relDualInfeas y))

theorem kktResidual_def (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.kktResidual x y =
      max (P.relDualityGap x y) (max (P.relPrimalInfeas x) (P.relDualInfeas y)) := by rfl

/-- The combined KKT residual is always nonnegative. -/
theorem kktResidual_nonneg (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : 0 ≤ P.kktResidual x y := by
  rw [kktResidual_def]
  exact le_trans (by rw [relDualityGap_def]; positivity) (le_max_left _ _)

private lemma toReal_le_of_mem_primalBox {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalBox)
    {i : Fin n} (hl : P.l i ≠ ⊥) : (P.l i).toReal ≤ x i := by
  have hxi := P.mem_primalBox_iff.mp hx i
  have htop : P.l i ≠ ⊤ := fun h ↦ EReal.coe_ne_top (x i) (top_le_iff.mp (h ▸ hxi.1))
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hl]; exact hxi.1

private lemma le_toReal_of_mem_primalBox {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalBox)
    {i : Fin n} (hu : P.u i ≠ ⊤) : x i ≤ (P.u i).toReal := by
  have hxi := P.mem_primalBox_iff.mp hx i
  have hbot : P.u i ≠ ⊥ := fun h ↦ EReal.coe_ne_bot (x i) (le_bot_iff.mp (h ▸ hxi.2))
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hu hbot]; exact hxi.2

private lemma isDualFeasible_lamPlus_lamMinus {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hy : y ∈ P.dualCone) (hcone : WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp) ∈ P.dualBoundCone) :
    P.IsDualFeasible y (P.lamPlus y) (P.lamMinus y) := by
  have hred : P.reducedCost y = WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp) := by
    rw [reducedCost_def]; exact P.projDualBoundCone_eq_self hcone
  have hstat : P.c - P.Kᵀ *ᵥ y.ofLp = P.lamPlus y - P.lamMinus y := by
    ext i
    have hi : P.reducedCost y i = (P.c - P.Kᵀ *ᵥ y.ofLp) i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hred
    change (P.c - P.Kᵀ *ᵥ y.ofLp) i = P.lamPlus y i - P.lamMinus y i
    rw [P.lamPlus_sub_lamMinus y i, hi]
  exact IsDualFeasible.mk' hy (fun _ ↦ ⟨le_max_right _ 0, le_max_right _ 0⟩)
    (fun _ hl ↦ P.lamPlus_eq_zero_of_eq_bot y hl)
    (fun _ hu ↦ P.lamMinus_eq_zero_of_eq_top y hu) hstat

/-- If `x ∈ P.primalBox`, `y ∈ P.dualCone`, and `P.kktResidual x y = 0`, then
`(x, y, P.lamPlus y, P.lamMinus y)` is an exact KKT solution of `P`. -/
theorem isKKTSolution_of_kktResidual_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} (hx : x ∈ P.primalBox) (hy : y ∈ P.dualCone)
    (h0 : P.kktResidual x y = 0) : P.IsKKTSolution x y (P.lamPlus y) (P.lamMinus y) := by
  have hle : P.relDualityGap x y ≤ 0 ∧ P.relPrimalInfeas x ≤ 0 ∧ P.relDualInfeas y ≤ 0 := by
    have h0le : P.kktResidual x y ≤ 0 := h0.le
    rwa [kktResidual_def, max_le_iff, max_le_iff] at h0le
  have hg0 : P.relDualityGap x y = 0 :=
    le_antisymm hle.1 (by rw [relDualityGap_def]; positivity)
  have hp0 : P.relPrimalInfeas x = 0 :=
    le_antisymm hle.2.1 (by rw [relPrimalInfeas_def]; positivity)
  have hd0 : P.relDualInfeas y = 0 :=
    le_antisymm hle.2.2 (by rw [relDualInfeas_def]; positivity)
  obtain ⟨hA, hG⟩ := (P.relPrimalInfeas_eq_zero_iff x).mp hp0
  have hdual := P.isDualFeasible_lamPlus_lamMinus hy ((P.relDualInfeas_eq_zero_iff y).mp hd0)
  have hgap : P.c ⬝ᵥ x.ofLp - P.dualObj y (P.lamPlus y) (P.lamMinus y) = 0 :=
    sub_eq_zero.mpr ((P.relDualityGap_eq_zero_iff x y).mp hg0).symm
  have hdecomp := P.dualityGap_eq hA hdual.dualStationary
  have h1_nn : ∀ i : Fin m₁, 0 ≤ y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) := fun i ↦
    mul_nonneg (P.mem_dualCone_iff.mp hy i) (sub_nonneg.mpr (hG i))
  have h2_nn : ∀ i : Fin n, 0 ≤ P.lamPlus y i * (x i - (P.l i).toReal) := fun i ↦ by
    by_cases hl : P.l i = ⊥
    · rw [P.lamPlus_eq_zero_of_eq_bot y hl, zero_mul]
    · exact mul_nonneg (le_max_right _ 0) (sub_nonneg.mpr (P.toReal_le_of_mem_primalBox hx hl))
  have h3_nn : ∀ i : Fin n, 0 ≤ P.lamMinus y i * ((P.u i).toReal - x i) := fun i ↦ by
    by_cases hu : P.u i = ⊤
    · rw [P.lamMinus_eq_zero_of_eq_top y hu, zero_mul]
    · exact mul_nonneg (le_max_right _ 0) (sub_nonneg.mpr (P.le_toReal_of_mem_primalBox hx hu))
  have hsum1 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ h1_nn i
  have hsum2 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ h2_nn i
  have hsum3 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ h3_nn i
  rw [P.isKKTSolution_iff]
  refine ⟨P.isPrimalFeasible_iff.mpr ⟨hG, hA, hx⟩, hdual, ?_, ?_, ?_⟩
  · exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h1_nn j).mp
      (by linarith) i (Finset.mem_univ i)
  · exact fun i _ ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h2_nn j).mp
      (by linarith) i (Finset.mem_univ i)
  · exact fun i _ ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h3_nn j).mp
      (by linarith) i (Finset.mem_univ i)

/-- Every KKT solution has zero combined KKT residual `P.kktResidual x y = 0`. -/
theorem IsKKTSolution.kktResidual_eq_zero {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lp lm : Fin n → ℝ} (h : P.IsKKTSolution x y lp lm) : P.kktResidual x y = 0 := by
  have hp0 : P.relPrimalInfeas x = 0 :=
    (P.relPrimalInfeas_eq_zero_iff x).mpr
      ⟨h.isPrimalFeasible.A_mulVec_eq, h.isPrimalFeasible.ge_h⟩
  have hcone : WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp) ∈ P.dualBoundCone := by
    rw [h.isDualFeasible.transpose_mulVec_sub_eq]; exact h.isDualFeasible.mem_dualBoundCone
  have hd0 : P.relDualInfeas y = 0 := (P.relDualInfeas_eq_zero_iff y).mpr hcone
  have hred : P.reducedCost y = WithLp.toLp 2 (lp - lm) := by
    rw [reducedCost_def, P.projDualBoundCone_eq_self hcone,
      h.isDualFeasible.transpose_mulVec_sub_eq]
  have hdual := P.isDualFeasible_lamPlus_lamMinus h.isDualFeasible.mem_dualCone hcone
  have hKKT_can : P.IsKKTSolution x y (P.lamPlus y) (P.lamMinus y) := by
    rw [P.isKKTSolution_iff]
    refine ⟨h.isPrimalFeasible, hdual, h.compSlack_ineq, fun i hl ↦ ?_, fun i hu ↦ ?_⟩
    · have hi : P.reducedCost y i = lp i - lm i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hred
      have hlp_le : P.lamPlus y i ≤ lp i := by
        rw [lamPlus_apply, hi]
        exact max_le (by linarith [h.isDualFeasible.lamMinus_nonneg i])
          (h.isDualFeasible.lamPlus_nonneg i)
      have hlp_nn : 0 ≤ P.lamPlus y i := le_max_right _ 0
      have hx_nn : 0 ≤ x i - (P.l i).toReal :=
        sub_nonneg.mpr (P.toReal_le_of_mem_primalBox h.isPrimalFeasible.mem_primalBox hl)
      nlinarith [h.compSlack_lower hl]
    · have hi : P.reducedCost y i = lp i - lm i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hred
      have hlm_le : P.lamMinus y i ≤ lm i := by
        rw [lamMinus_apply, hi]
        exact max_le (by linarith [h.isDualFeasible.lamPlus_nonneg i])
          (h.isDualFeasible.lamMinus_nonneg i)
      have hlm_nn : 0 ≤ P.lamMinus y i := le_max_right _ 0
      have hx_nn : 0 ≤ (P.u i).toReal - x i :=
        sub_nonneg.mpr (P.le_toReal_of_mem_primalBox h.isPrimalFeasible.mem_primalBox hu)
      nlinarith [h.compSlack_upper hu]
  have hg0 : P.relDualityGap x y = 0 :=
    (P.relDualityGap_eq_zero_iff x y).mpr hKKT_can.dualityGap_eq_zero.symm
  rw [kktResidual_def, hg0, hp0, hd0, max_self, max_self]

/-- Exact zero-residual KKT characterization: for `x ∈ P.primalBox` and `y ∈ P.dualCone`,
`P.kktResidual x y = 0` iff `(x, y)` extends to a KKT solution of `P`. -/
theorem kktResidual_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} (hx : x ∈ P.primalBox) (hy : y ∈ P.dualCone) :
    P.kktResidual x y = 0 ↔ ∃ lp lm, P.IsKKTSolution x y lp lm :=
  ⟨fun h0 ↦ ⟨P.lamPlus y, P.lamMinus y, P.isKKTSolution_of_kktResidual_eq_zero hx hy h0⟩,
    fun ⟨_, _, h⟩ ↦ h.kktResidual_eq_zero⟩

end LPBoxProblem

/-- Non-vacuity check: the KKT residual vanishes at `(witnessPrimalX, witnessDualY)` on
`witnessLPProblem`. -/
theorem witnessLPProblem_kktResidual_eq_zero :
    witnessLPProblem.kktResidual witnessPrimalX witnessDualY = 0 :=
  witnessLPProblem_isKKTSolution.kktResidual_eq_zero

end KKTTermination

/-! ### 3. Primal Weight Update and Stepsize / Preconditioner Rescaling -/

section PrimalWeightAndRescaling

/-- Log-domain exponential moving-average primal weight update: returns
`exp(θ log(Δy / Δx) + (1 - θ) log ωPrev)` when `εZero < Δx` and `εZero < Δy`, else `ωPrev`. -/
noncomputable def primalWeightStep (θ εZero ωPrev Δx Δy : ℝ) : ℝ :=
  if εZero < Δx ∧ εZero < Δy then
    Real.exp (θ * Real.log (Δy / Δx) + (1 - θ) * Real.log ωPrev)
  else ωPrev

theorem primalWeightStep_def (θ εZero ωPrev Δx Δy : ℝ) :
    primalWeightStep θ εZero ωPrev Δx Δy =
      if εZero < Δx ∧ εZero < Δy then
        Real.exp (θ * Real.log (Δy / Δx) + (1 - θ) * Real.log ωPrev)
      else ωPrev := by rfl

/-- Positivity preservation of `primalWeightStep` whenever `0 < ωPrev`. -/
theorem primalWeightStep_pos {θ εZero ωPrev Δx Δy : ℝ} (hω : 0 < ωPrev) :
    0 < primalWeightStep θ εZero ωPrev Δx Δy := by
  rw [primalWeightStep_def]; split_ifs
  · exact Real.exp_pos _
  · exact hω

/-- Weighted geometric-mean identity for `primalWeightStep` when `0 < ωPrev`, `0 < Δx`, `0 < Δy`,
`εZero < Δx`, and `εZero < Δy`. -/
theorem primalWeightStep_eq_geom_mean {θ εZero ωPrev Δx Δy : ℝ} (hω : 0 < ωPrev)
    (hΔxPos : 0 < Δx) (hΔyPos : 0 < Δy) (hΔx : εZero < Δx) (hΔy : εZero < Δy) :
    primalWeightStep θ εZero ωPrev Δx Δy = (Δy / Δx) ^ θ * ωPrev ^ (1 - θ) := by
  rw [primalWeightStep_def]; split_ifs with h
  · rw [Real.exp_add, Real.rpow_def_of_pos (div_pos hΔyPos hΔxPos), Real.rpow_def_of_pos hω,
      mul_comm θ, mul_comm (1 - θ)]
  · exact absurd ⟨hΔx, hΔy⟩ h

/-- Stepsize product invariance under primal weight rescaling `τ = γ / ω`, `σ = γ * ω`:
`(γ * ω) * (γ / ω) = γ ^ 2` for any `ω ≠ 0`. -/
theorem rescaledSteps_mul_eq {γ ω : ℝ} (hω : ω ≠ 0) : (γ * ω) * (γ / ω) = γ ^ 2 := by
  field_simp [hω]

namespace LPBoxProblem

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Invariance of the PDHG stepsize condition `σ τ ‖K‖₂² < 1` under primal weight rescaling
`τ = γ / ω`, `σ = γ * ω` for any nonzero `ω`. -/
theorem assumption1_rescaled_iff {γ ω : ℝ} (hω : ω ≠ 0) :
    (open scoped Matrix.Norms.L2Operator in (γ * ω) * (γ / ω) * ‖P.K‖ ^ 2 < 1) ↔
      (open scoped Matrix.Norms.L2Operator in γ ^ 2 * ‖P.K‖ ^ 2 < 1) := by
  rw [rescaledSteps_mul_eq hω]

/-- For any `γ > 0`, `ω > 0`, and `γ² ‖K‖₂² < 1`, the rescaled PDHG metric operator
`P.pdhgMetricOp (γ / ω) (γ * ω)` remains a symmetric positive-definite metric operator. -/
theorem isMetricOperator_pdhgMetricOp_rescaled {γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω)
    (hstep : open scoped Matrix.Norms.L2Operator in γ ^ 2 * ‖P.K‖ ^ 2 < 1) :
    MonotoneOperator.IsMetricOperator (P.pdhgMetricOp (γ / ω) (γ * ω))
      (P.pdhgMetricLowerBound (γ / ω) (γ * ω)) (P.pdhgMetricUpperBound (γ / ω) (γ * ω)) :=
  P.isMetricOperator_pdhgMetricOp (div_pos hγ hω) (mul_pos hγ hω)
    ((P.assumption1_rescaled_iff hω.ne').mpr hstep)

/-- Updated diagonal preconditioner `(1 - α) D₁ + α R` where `D₁ = diag(ω⁻¹ I_n, ω I_m)` and
`R = diag(D̂₁ / ω, D̂₂ ω)`. -/
noncomputable def dhatRescaled (ω α : ℝ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ :=
  (1 - α) • Matrix.diagonal (fun k ↦
      Sum.elim (fun _ ↦ 1 / ω) (fun _ ↦ ω) ((pdIndexEquiv m₁ m₂ n).symm k)) +
    α • Matrix.diagonal fun k ↦
      Sum.elim (fun j ↦ P.dhatPrimalDiag j / ω) (fun i ↦ P.dhatDualDiag i * ω)
        ((pdIndexEquiv m₁ m₂ n).symm k)

theorem dhatRescaled_def (ω α : ℝ) :
    P.dhatRescaled ω α =
      (1 - α) • Matrix.diagonal (fun k ↦
          Sum.elim (fun _ ↦ 1 / ω) (fun _ ↦ ω) ((pdIndexEquiv m₁ m₂ n).symm k)) +
        α • Matrix.diagonal fun k ↦
          Sum.elim (fun j ↦ P.dhatPrimalDiag j / ω) (fun i ↦ P.dhatDualDiag i * ω)
            ((pdIndexEquiv m₁ m₂ n).symm k) := by rfl

/-- Explicit diagonal representation of `P.dhatRescaled ω α`. -/
theorem dhatRescaled_eq_diagonal (ω α : ℝ) :
    P.dhatRescaled ω α =
      Matrix.diagonal fun k ↦
        Sum.elim (fun j ↦ ((1 - α) + α * P.dhatPrimalDiag j) / ω)
          (fun i ↦ ((1 - α) + α * P.dhatDualDiag i) * ω)
          ((pdIndexEquiv m₁ m₂ n).symm k) := by
  rw [dhatRescaled_def]
  ext r c
  by_cases hrc : r = c
  · subst hrc
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    cases (pdIndexEquiv m₁ m₂ n).symm r with
    | inl j => simp only [Sum.elim_inl]; ring
    | inr i => simp only [Sum.elim_inr]; ring
  · simp [Matrix.diagonal_apply_ne _ hrc]

/-- Symmetry of the updated diagonal preconditioner `P.dhatRescaled ω α`. -/
theorem dhatRescaled_isSymm (ω α : ℝ) : (P.dhatRescaled ω α).IsSymm := by
  rw [dhatRescaled_eq_diagonal]; exact Matrix.isSymm_diagonal _

private lemma convex_blend_pos {α d : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hd : (10 ^ (-5 : ℤ) : ℝ) ≤ d) : 0 < (1 - α) + α * d := by
  have hc : (10 ^ (-5 : ℤ) : ℝ) ≤ 1 := by norm_num
  have h1 : (1 - α) * (10 ^ (-5 : ℤ) : ℝ) ≤ 1 - α := by nlinarith
  have h2 : α * (10 ^ (-5 : ℤ) : ℝ) ≤ α * d := mul_le_mul_of_nonneg_left hd hα0
  have hpos : (0 : ℝ) < (10 ^ (-5 : ℤ) : ℝ) := by norm_num
  linarith

/-- Strict positivity of every diagonal entry of `P.dhatRescaled ω α` when `0 < ω` and
`0 ≤ α ≤ 1`. -/
theorem dhatRescaled_diag_pos {ω α : ℝ} (hω : 0 < ω) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k : Fin (n + (m₁ + m₂))) : 0 < P.dhatRescaled ω α k k := by
  rw [dhatRescaled_eq_diagonal, Matrix.diagonal_apply_eq]
  cases (pdIndexEquiv m₁ m₂ n).symm k with
  | inl j => exact div_pos (convex_blend_pos hα0 hα1 (P.dhatPrimalDiag_ge j)) hω
  | inr i => exact mul_pos (convex_blend_pos hα0 hα1 (P.dhatDualDiag_ge i)) hω

/-- Positive definiteness of `P.dhatRescaled ω α` on `PDState m₁ m₂ n` whenever `0 < ω` and
`0 ≤ α ≤ 1`. -/
theorem dhatRescaled_posDef {ω α : ℝ} (hω : 0 < ω) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u : PDState m₁ m₂ n) (hu : u ≠ 0) :
    0 < ⟪u, (P.dhatRescaled ω α).toEuclideanLin u⟫_ℝ := by
  rw [dhatRescaled_eq_diagonal]
  refine posDef_diagonal_of_pos (fun k ↦ ?_) hu
  have hk := P.dhatRescaled_diag_pos hω hα0 hα1 k
  rwa [dhatRescaled_eq_diagonal, Matrix.diagonal_apply_eq] at hk

end LPBoxProblem

end PrimalWeightAndRescaling

end Papers.arxiv_2508_08062

end
