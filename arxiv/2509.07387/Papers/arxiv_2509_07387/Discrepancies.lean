module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.LdrReformulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source-Statement Discrepancy Counterexamples (`arXiv:2509.07387`)

Formalized Lean 4 counterexamples on genuine `NetworkSpec` and `DemandMatrix` carriers witnessing
four discrepancies in the compiled LaTeX source of `arXiv:2509.07387`
(`Nurse_transshipment_problem_2.tex`, before document end):

1. **Uncertainty set lower-bound omission (`uncertaintySet_neg_discrepancy`)**: Section 4.1
   (L1056–1062) rewrites `\mathcal{U}_N^n = {ζ ∈ Ξ | ‖ζ - ξ^n‖_∞ ≤ ε_N}` as the interval
   `ξ_t^{i,n} - ε_N ≤ ζ_t^i ≤ ξ_t^{i,n} + ε_N` without enforcing `ζ ∈ Ξ` (`0 ≤ ζ`), while
   Appendix B.1 (L2490) swaps the `\bar ζ` and `\underline{ζ}` bound labels.
2. **Proposition 2 objective sign inversion (`prop2_neg_shortage_sign_discrepancy`)**: Proposition 2
   (L1325) and Appendix B.2 (L2569, L2724) write `- s_t^i y_t^{0,i}` instead of
   `+ s_t^i y_t^{0,i}`, driving the literal LP objective arbitrarily negative for `y^{0} → +∞`.
3. **Proposition 2 un-absorbed `ζ_t^i` and spurious `ζ` slope factors
   (`prop2_unabsorbed_demand_and_spurious_zeta_discrepancy`)**: L1349 retains an un-dualized
   `+ ζ_t^i` while L1351–1352 omits `+ 1_{k=t, l=i}` from `ν^{sho} - ψ^{sho}`, and L1342, L1351,
   L1361, L1370, L1372, L1374 (and Appendix B.2 L2737–2771) multiply slope RHS entries by spurious
   `ζ` factors.
4. **Proposition 2 omitted `(ν^{nnx}, ψ^{nnx}) ≥ 0` declaration
   (`prop2_missing_nnx_nonnegativity_discrepancy`)**: L1375 (and Appendix B.2 L2762) omits
   `ν^{nnx}, ψ^{nnx} ∈ ℝ₊`, permitting negative multipliers `ν^{nnx} = ψ^{nnx} = -1` to certify
   infeasible `x = -1 < 0`.

## Main declarations

- `Papers.arxiv_2509_07387.uncertaintySet_neg_discrepancy`.
- `Papers.arxiv_2509_07387.prop2_neg_shortage_sign_discrepancy`.
- `Papers.arxiv_2509_07387.prop2_unabsorbed_demand_and_spurious_zeta_discrepancy`.
- `Papers.arxiv_2509_07387.prop2_missing_nnx_nonnegativity_discrepancy`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section Discrepancies

private def oneByOneShortageDuals : SroLdrDualVars 1 1 :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0,
    fun k l t i ↦ if k = t ∧ l = i then 1 else 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0,
    fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0,
    fun _ _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

private lemma oneByOne_constY_isLdrLpFeasible {K s₀ ξ₀ y₀ : ℝ} (hK : 0 ≤ K)
    (hsho : ξ₀ - K ≤ y₀) (hy₀ : 0 ≤ y₀) :
    let spec : NetworkSpec 1 1 :=
      ⟨![K], fun _ _ ↦ 1, 1, fun _ _ ↦ 1, fun _ ↦ 1.6, 0.05, fun _ _ ↦ s₀⟩
    let ξ : Fin 1 → DemandMatrix 1 1 := fun _ _ _ ↦ ξ₀
    let zeroT : LdrTensor 1 1 := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let yP : LdrScalar 1 1 := ⟨fun _ _ ↦ y₀, fun _ _ _ _ ↦ 0⟩
    IsLdrLpFeasible spec ξ 0 0 zeroT zeroT yP oneByOneShortageDuals := by
  intro spec ξ zeroT yP
  rw [isLdrLpFeasible_def]
  refine ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun k l t i ↦ ⟨by dsimp [oneByOneShortageDuals]; split_ifs <;> norm_num, le_rfl⟩,
    fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    zeroPlanned_isPlannedFeasible spec (fun i ↦ by fin_cases i; exact hK),
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
    fun k l ↦ ?_, fun n t i ↦ ?_, fun k l t i ↦ ?_,
    fun n t i ↦ ?_, fun k l t i ↦ ?_,
    fun n t i j ↦ ?_, fun k l t i j ↦ ?_,
    fun n t i j ↦ ?_, fun k l t i j ↦ ?_,
    fun n t i j ↦ ?_, fun k l t i j ↦ ?_,
    fun n t i ↦ ?_, fun k l t i ↦ ?_⟩
  · simp [oneByOneShortageDuals, ldrEpigraphSlope_def, zeroT, yP]
  · simp [oneByOneShortageDuals, zeroT, spec, hK]
  · simp [oneByOneShortageDuals, zeroT]
  · fin_cases n; fin_cases t; fin_cases i
    simp [oneByOneShortageDuals, zeroT, yP, spec, ξ, boxUpper_def]
    linarith
  · fin_cases k; fin_cases l; fin_cases t; fin_cases i
    simp [oneByOneShortageDuals, zeroT, yP]
  · simp [oneByOneShortageDuals, zeroT]
  · simp [oneByOneShortageDuals, zeroT]
  · simp [oneByOneShortageDuals, zeroT]
  · simp [oneByOneShortageDuals, zeroT]
  · simp [oneByOneShortageDuals, zeroT]
  · simp [oneByOneShortageDuals, zeroT]
  · simp [oneByOneShortageDuals, yP, hy₀]
  · simp [oneByOneShortageDuals, yP]

/-- **Section 4.1 (Eq. (17), L1056–1062; L2490) discrepancy witness**:
when `ξ₀ 0 0 = 1` and `ε = 2`, the unconstrained interval `[ξ₀ - ε, ξ₀ + ε]` contains `-1`,
violating `ζ ∈ Ξ` (`IsNonnegDemand ζ`); the exact nonnegative lower bound is
`boxLower ξ₀ ε 0 0 = 0`, whereas `ξ₀ 0 0 - ε = -1`. -/
theorem uncertaintySet_neg_discrepancy :
    let ξ₀ : DemandMatrix 1 1 := fun _ _ ↦ 1
    let ε : ℝ := 2
    let ζBad : DemandMatrix 1 1 := fun _ _ ↦ -1
    (∀ t i, ξ₀ t i - ε ≤ ζBad t i ∧ ζBad t i ≤ ξ₀ t i + ε) ∧
      ζBad ∉ sroUncertaintySet ξ₀ ε ∧
      boxLower ξ₀ ε 0 0 = 0 := by
  intro ξ₀ ε ζBad
  refine ⟨fun t i ↦ ?_, fun hmem ↦ ?_, ?_⟩
  · dsimp [ξ₀, ε, ζBad]; norm_num
  · have h0 := hmem.1 0 0
    dsimp [ζBad] at h0
    norm_num at h0
  · rw [boxLower_def]
    dsimp [ξ₀, ε]
    norm_num

/-- **Proposition 2 (L1325, L2569, L2724)
discrepancy witness**: with positive shortage penalty `s = 15`, negating the intercept term
(`- s_t^i y_t^{0,i}` instead of `+ s_t^i y_t^{0,i}`) allows `y^{0} = C + 1` to stay LP-feasible
while driving the literal objective below `-C`, whereas the repaired `ldrLpObj` is nonnegative. -/
theorem prop2_neg_shortage_sign_discrepancy (C : ℝ) (hC : 0 ≤ C) :
    let spec : NetworkSpec 1 1 :=
      ⟨![5], fun _ _ ↦ 1, 1, fun _ _ ↦ 1, fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let ξ : Fin 1 → DemandMatrix 1 1 := fun _ _ _ ↦ 5
    let zeroT : LdrTensor 1 1 := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let yP : LdrScalar 1 1 := ⟨fun _ _ ↦ C + 1, fun _ _ _ _ ↦ 0⟩
    let duals : SroLdrDualVars 1 1 :=
      ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0,
        fun k l t i ↦ if k = t ∧ l = i then 1 else 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0,
        fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0,
        fun _ _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩
    let literalObj : ℝ :=
      plannedCost spec 0 + (1 : ℝ)⁻¹ * ∑ n : Fin 1,
        (∑ k : Fin 1, ∑ l : Fin 1,
          (duals.nuEpi k l * boxUpper (ξ n) 0 k l - duals.psiEpi k l * boxLower (ξ n) 0 k l) +
         ∑ t : Fin 1, ∑ i : Fin 1,
          ((∑ j : Fin 1,
            (emergencyUnitCost spec t i j * zeroT.const t i j +
              cancelAdjUnitCost spec t i j * (zeroT.const t i j - zeroT.const t i j + 0))) -
            spec.shortageCost t i * yP.const t i))
    IsLdrLpFeasible spec ξ 0 0 zeroT zeroT yP duals ∧
      literalObj < -C ∧
      0 ≤ ldrLpObj spec ξ 0 0 zeroT zeroT yP duals := by
  intro spec ξ zeroT yP duals literalObj
  have hfeas := oneByOne_constY_isLdrLpFeasible (K := 5) (s₀ := 15) (ξ₀ := 5) (y₀ := C + 1)
    (by norm_num) (by linarith) (by linarith)
  refine ⟨hfeas, ?_, ?_⟩
  · dsimp [literalObj]
    simp [plannedCost_def, dailyPlannedCost_def, duals, zeroT, yP, spec]
    linarith
  · simp [ldrLpObj_def, plannedCost_def, dailyPlannedCost_def, ldrEpigraphConst_def, duals,
      zeroT, yP, spec]
    linarith

/-- **Proposition 2 (L1349, L1351–1352, L1342, L1361, L1370, L1372, L1374; L2737–2771) discrepancy
witness**: on `ξ = 10, K = 5, ε = 0`, absorbing `ζ_t^i` into `ν^{sho} = 1` makes `(bP = 0, yP = 5)`
feasible under repaired `IsLdrLpFeasible`, whereas leaving `ν^{sho} - ψ^{sho} = 0` (omitting
`+ 1_{k=t, l=i}`) violates the un-absorbed L1349 inequality on `y⁰ = 0` at `ζ = 10`, and on `ε = 1`
(`ζ ∈ [9, 11]`) evaluates `ζ_t^i` at `10` rather than worst-case `11` (`11 - 5 ≤ 5` false);
additionally, no constant dual `(ν, ψ)` matches a non-constant `ζ`-dependent RHS (`0.5 * ζ` on
`ζ ∈ [7, 9]`). -/
theorem prop2_unabsorbed_demand_and_spurious_zeta_discrepancy :
    let spec : NetworkSpec 1 1 :=
      ⟨![5], fun _ _ ↦ 1, 1, fun _ _ ↦ 1, fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let ξ : Fin 1 → DemandMatrix 1 1 := fun _ _ _ ↦ 10
    let zeroT : LdrTensor 1 1 := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let yP : LdrScalar 1 1 := ⟨fun _ _ ↦ 5, fun _ _ _ _ ↦ 0⟩
    let duals : SroLdrDualVars 1 1 :=
      ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0,
        fun k l t i ↦ if k = t ∧ l = i then 1 else 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0,
        fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0,
        fun _ _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩
    IsLdrLpFeasible spec ξ 0 0 zeroT zeroT yP duals ∧
      ¬ ((0 : ℝ) * 10 - (0 : ℝ) * 10 + 10 - 5 ≤ 0) ∧
      (((0 : ℝ) * 11 - (0 : ℝ) * 9 + 10 - 5 ≤ 5) ∧ ¬ ((11 : ℝ) - 5 ≤ 5)) ∧
      ¬ ∃ (ν ψ : ℝ), ∀ ζ ∈ Set.Icc (7 : ℝ) 9, ν - ψ = (0.5 : ℝ) * ζ := by
  refine ⟨oneByOne_constY_isLdrLpFeasible (K := 5) (s₀ := 15) (ξ₀ := 10) (y₀ := 5)
    (by norm_num) (by norm_num) (by norm_num), by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨ν, ψ, h⟩
  have h7 := h 7 (by norm_num)
  have h9 := h 9 (by norm_num)
  linarith

/-- **Proposition 2 (L1375, L2762) discrepancy
witness**: omitting the nonnegativity declaration `ν^{nnx}, ψ^{nnx} ∈ ℝ₊` allows negative
multipliers `ν^{nnx} = ψ^{nnx} = -1` to satisfy the `nnx` dual inequality and balance equation for
`x⁰ = -1 < 0` on `ε = 1, ξ₀ = 2` (`(-1)*3 - (-1)*1 = -2 ≤ -1`), even though `x = -1` violates
`IsPointEpigraphFeasible`; with `0 ≤ ν^{nnx}, ψ^{nnx}` enforced in repaired `IsLdrLpFeasible`,
no dual certifies `x⁰ = -1`. -/
theorem prop2_missing_nnx_nonnegativity_discrepancy :
    let spec : NetworkSpec 1 1 :=
      ⟨![5], fun _ _ ↦ 1, 1, fun _ _ ↦ 1, fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let ξ : Fin 1 → DemandMatrix 1 1 := fun _ _ _ ↦ 2
    let zeroT : LdrTensor 1 1 := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let xBad : LdrTensor 1 1 := ⟨fun _ _ _ ↦ -1, fun _ _ _ _ _ ↦ 0⟩
    let yP : LdrScalar 1 1 := ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩
    let nuNnxNeg : Fin 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ _ ↦ -1
    let psiNnxNeg : Fin 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ _ ↦ -1
    (∀ n t i j,
      ∑ k : Fin 1, ∑ l : Fin 1,
        (nuNnxNeg k l t i j * boxUpper (ξ n) 1 k l -
          psiNnxNeg k l t i j * boxLower (ξ n) 1 k l) ≤ xBad.const t i j) ∧
    (∀ k l t i j, nuNnxNeg k l t i j - psiNnxNeg k l t i j =
      if k ≤ t then -xBad.slope t k l i j else 0) ∧
    (∀ duals : SroLdrDualVars 1 1, ¬ IsLdrLpFeasible spec ξ 1 0 zeroT xBad yP duals) ∧
    ¬ IsPointEpigraphFeasible spec 0 (evalLdrTensor zeroT (ξ 0)) (evalLdrTensor xBad (ξ 0))
      (evalLdrScalar yP (ξ 0)) (ξ 0) := by
  intro spec ξ zeroT xBad yP nuNnxNeg psiNnxNeg
  refine ⟨fun n t i j ↦ ?_, fun k l t i j ↦ ?_, fun duals hfeas ↦ ?_, fun hpt ↦ ?_⟩
  · simp [nuNnxNeg, psiNnxNeg, boxUpper_def, boxLower_def, ξ, xBad]
  · simp [nuNnxNeg, psiNnxNeg, xBad]
  · rw [isLdrLpFeasible_def] at hfeas
    have hnn := hfeas.2.2.2.2.2.1 0 0 0 0 0
    have hsum := hfeas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0 0
    have heq := hfeas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0 0 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, boxUpper_def,
      boxLower_def, ξ, xBad] at hsum heq
    have hsub : duals.nuNnx 0 0 0 0 0 - duals.psiNnx 0 0 0 0 0 = 0 := by simpa using heq
    norm_num at hsum
    linarith [hnn.1, hnn.2]
  · have hx0 := hpt.2.2.1 0 0 0
    simp [evalLdrTensor_def, xBad] at hx0
    norm_num at hx0

end Discrepancies

end Papers.arxiv_2509_07387
