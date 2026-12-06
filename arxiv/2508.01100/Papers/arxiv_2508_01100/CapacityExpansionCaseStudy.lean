module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Brahmbhatt, David L. Cole, Victor M.
   Zavala, Styliani Avraamidou, "Benders Decomposition using Graph Modeling and Multi-Parametric
   Programming", arXiv:2508.01100, https://arxiv.org/abs/2508.01100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01100.CapacityExpansion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.Style

/-!
# Capacity-Expansion Base Case, Recourse Discrepancy & Non-Vacuity (`arXiv:2508.01100`, §3.3)

Formalization of the base-case parameterization from Tables 1–3 and Figure 3 (`baseCapacityModel`),
the compiling counterexample to the source recourse sign and purchase/sale bound discrepancies
(`erratum_caseStudy_signAndBoundsMismatch`), and a concrete joint non-vacuity witness for the Cut
Equivalence Theorem (`nonVacuity_cutEquivalence_caseStudy`).

## Source correspondence

- `main.tex` (`arXiv:2508.01100`), Section 3.1 (Eq. (17)), Section 3.2 (Eq. (19)), and
  Section 3.3 (Tables 1–3, Figure 3).

## Formalization Notes

3. `main.tex:589-604`, `662-682`, `764-825`: Eq. (17a) includes an outer minus sign opposite to
   Eq. (19) (reversing `γ`/`φ` signs relative to Table 1), and Eq. (17c) / Eq. (19c) swap `s_j`
   and `b_j` (and Nomenclature price roles `γ` vs `φ`) relative to the material balance and Tables
   1 & 3, collapsing the literal Table 1–3 recourse feasible set to `(0, 0, 0)`
   (`erratum_caseStudy_signAndBoundsMismatch`).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2508_01100

/-! ### Tables 1–3 Base Case, Recourse Discrepancies, and Non-Vacuity Witnesses -/

section BaseCaseAndNonVacuity

/-- Mean parameter values from Tables 1–3 (`main.tex:744-826`, `P = Fin 3, J = Fin 3, T = 4`)
for a deterministic mean scenario `K = Fin 1`. -/
@[expose] def baseCapacityModel : CapacityExpansionModel (Fin 3) (Fin 3) (Fin 1) 4 where
  alpha p t := match p, t with
    | 0, 0 => 1.38 | 0, 1 => 1.67 | 0, 2 => 2.22 | 0, 3 => 3.58
    | 1, 0 => 2.72 | 1, 1 => 3.291 | 1, 2 => 4.381 | 1, 3 => 7.055
    | 2, 0 => 1.76 | 2, 1 => 2.13 | 2, 2 => 2.834 | 2, 3 => 4.565
  beta p t := match p, t with
    | 0, 0 => 85 | 0, 1 => 102.85 | 0, 2 => 136.89 | 0, 3 => 220.46
    | 1, 0 => 73 | 1, 1 => 88.33 | 1, 2 => 117.56 | 1, 3 => 189.34
    | 2, 0 => 110 | 2, 1 => 133.10 | 2, 2 => 177.15 | 2, 3 => 285.31
  eL p _ := match p with | 0 => 1 | 1 => 10 | 2 => 10
  eU p _ := match p with | 0 => 6 | 1 => 30 | 2 => 30
  qU _ _ := 100
  q0 _ := 0
  sigma p t := match p, t with
    | 0, 0 => 0.40 | 0, 1 => 0.48 | 0, 2 => 0.64 | 0, 3 => 1.03
    | 1, 0 => 0.60 | 1, 1 => 0.72 | 1, 2 => 0.96 | 1, 3 => 1.55
    | 2, 0 => 0.50 | 2, 1 => 0.60 | 2, 2 => 0.80 | 2, 3 => 1.29
  mu j p := match j, p with
    | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0
  eta j p := match j, p with
    | 0, 0 => 1.11 | 1, 1 => 1.22 | 1, 2 => 1.05 | _, _ => 0
  pi _ := 1
  A _ j t := match j, t with
    | 0, 0 => 6.00 | 0, 1 => 7.26 | 0, 2 => 9.66 | 0, 3 => 15.56
    | 1, 0 => 20.00 | 1, 1 => 24.20 | 1, 2 => 32.21 | 1, 3 => 51.87
    | 2, _ => 0
  D _ j t := match j, t with
    | 0, _ => 0 | 1, _ => 0
    | 2, 0 => 30.00 | 2, 1 => 36.30 | 2, 2 => 48.31 | 2, 3 => 77.81
  gamma _ j t := match j, t with
    | 0, _ => 0 | 1, _ => 0
    | 2, 0 => 26.20 | 2, 1 => 31.70 | 2, 2 => 42.19 | 2, 3 => 67.95
  phi _ j t := match j, t with
    | 0, 0 => 4.00 | 0, 1 => 4.84 | 0, 2 => 6.44 | 0, 3 => 10.37
    | 1, 0 => 9.60 | 1, 1 => 11.61 | 1, 2 => 15.46 | 1, 3 => 24.90
    | 2, _ => 0

/-- Literal printed period `(k, t)` bounds (Eq. (19c), `main.tex:672-674`): swaps `b` and `s`
(`s_j ≤ A_{jt}^k`, `b_j ≤ D_{jt}^k`). -/
@[expose] def printedRecourseFeasible {P J K : Type*} {T : ℕ} [Fintype P]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : Prop :=
  (∀ p, 0 ≤ pVar p ∧ pVar p ≤ qt p) ∧
  (∀ j, 0 ≤ s j ∧ s j ≤ M.A k j t) ∧
  (∀ j, 0 ≤ b j ∧ b j ≤ M.D k j t) ∧
  (∀ j, ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j = 0)

/-- Literal printed full-horizon period term Eq. (17a) (`main.tex:589-594`, outer minus). -/
@[expose] def printedVDefPeriodTerm {P J K : Type*} {T : ℕ} [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : ℝ :=
  -(-∑ p : P, M.sigma p t * pVar p + ∑ j : J, M.gamma k j t * b j -
      ∑ j : J, M.phi k j t * s j)

/-- Literal printed single-period recourse objective Eq. (19) (`main.tex:664-666`). -/
@[expose] def printedSubproblemKtObj {P J K : Type*} {T : ℕ} [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : ℝ :=
  -∑ p : P, M.sigma p t * pVar p + ∑ j : J, M.gamma k j t * b j -
    ∑ j : J, M.phi k j t * s j

/-- **Source sign and bounds discrepancy counterexample (`main.tex:589-604, 662-682, 764-825`)**:
1. Under the literal printed bounds `printedRecourseFeasible` and Tables 1 & 3, every feasible
   recourse flow at `t = 0` collapses to `(p, b, s) = (0, 0, 0)` for any capacity `qt`.
2. Literal Eq. (17a) and literal Eq. (19) are exact negatives of one another.
3. Under the consistent `baseCapacityModel` formulation (`b ≤ A`, `s ≤ D`, objective `∑ σ p +
   ∑ φ b - ∑ γ s`), there exists a master-feasible expansion plan `(x, y, q)` and recourse flow
   achieving strictly negative recourse cost (`-180 < -112`), outperforming zero capacity (`0`). -/
theorem erratum_caseStudy_signAndBoundsMismatch :
    (∀ qt pVar b s, printedRecourseFeasible baseCapacityModel qt 0 0 pVar b s →
      pVar = 0 ∧ b = 0 ∧ s = 0) ∧
    (∀ (k : Fin 1) (t : Fin 4) pVar b s,
      printedVDefPeriodTerm baseCapacityModel k t pVar b s =
        -(printedSubproblemKtObj baseCapacityModel k t pVar b s)) ∧
    (∃ (x y q : Fin 3 → Fin 4 → ℝ) (pVar : Fin 3 → ℝ) (b s : Fin 3 → ℝ),
      baseCapacityModel.IsMasterFeasible x y q ∧
      baseCapacityModel.IsPeriodRecourseFeasible (fun p ↦ q p 0) 0 0 pVar b s ∧
      baseCapacityModel.periodRecourseObj 0 0 pVar b s < -112 ∧
      baseCapacityModel.periodRecourseVal 0 0 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro qt pVar b s ⟨hp, hs, hb, hbal⟩
    have hb0_0 : b 0 = 0 :=
      le_antisymm (by simpa [baseCapacityModel] using (hb 0).right) (hb 0).left
    have hb0_1 : b 1 = 0 :=
      le_antisymm (by simpa [baseCapacityModel] using (hb 1).right) (hb 1).left
    have hs0_2 : s 2 = 0 :=
      le_antisymm (by simpa [baseCapacityModel] using (hs 2).right) (hs 2).left
    have hbal0 := hbal 0
    have hbal1 := hbal 1
    have hbal2 := hbal 2
    simp only [Fin.sum_univ_three, baseCapacityModel] at hbal0 hbal1 hbal2
    have hp0_0 : pVar 0 = 0 := by linarith [(hp 0).left, (hs 0).left]
    have hs0_0 : s 0 = 0 := by linarith [(hp 0).left, (hs 0).left]
    have hp0_1 : pVar 1 = 0 := by linarith [(hp 1).left, (hp 2).left, (hs 1).left]
    have hp0_2 : pVar 2 = 0 := by linarith [(hp 1).left, (hp 2).left, (hs 1).left]
    have hs0_1 : s 1 = 0 := by linarith [(hp 1).left, (hp 2).left, (hs 1).left]
    have hb0_2 : b 2 = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> assumption
    · ext i; fin_cases i <;> assumption
    · ext i; fin_cases i <;> assumption
  · intro k t pVar b s
    simp [printedVDefPeriodTerm, printedSubproblemKtObj]
  · let x : Fin 3 → Fin 4 → ℝ :=
      fun p t ↦ if t = 0 then match p with | 0 => 6 | 1 => 0 | 2 => 10 else 0
    let y : Fin 3 → Fin 4 → ℝ :=
      fun p t ↦ if t = 0 then match p with | 0 => 1 | 1 => 0 | 2 => 1 else 0
    let q : Fin 3 → Fin 4 → ℝ := fun p _ ↦ match p with | 0 => 6 | 1 => 0 | 2 => 10
    let pVar : Fin 3 → ℝ := fun p ↦ match p with | 0 => 5 | 1 => 0 | 2 => 10
    let b : Fin 3 → ℝ := fun j ↦ match j with | 0 => 5.55 | 1 => 5.5 | 2 => 0
    let s : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 10
    refine ⟨x, y, q, pVar, b, s, ?_, ?_, ?_, ?_⟩
    · intro p t
      fin_cases p <;> fin_cases t <;>
        simp [x, y, q, baseCapacityModel, prevCumCap_apply] <;> norm_num
    · refine ⟨fun p ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · (fin_cases p <;> simp [pVar, q]); norm_num
      · fin_cases j <;> simp [b, baseCapacityModel] <;> norm_num
      · (fin_cases j <;> simp [s, baseCapacityModel]); norm_num
      · fin_cases j <;> simp [Fin.sum_univ_three, pVar, b, s, baseCapacityModel] <;> norm_num
    · simp only [CapacityExpansionModel.periodRecourseObj_apply, Fin.sum_univ_three, pVar, b, s,
        baseCapacityModel]
      norm_num
    · rw [CapacityExpansionModel.periodRecourseVal_def]
      refine le_antisymm ?_ ?_
      · exact csInf_le baseCapacityModel.bddBelow_periodRecourse
          ⟨(0, 0, 0), baseCapacityModel.zero_isPeriodRecourseFeasible
            (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel])
            (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel]),
            by simp [CapacityExpansionModel.periodRecourseObj_apply]⟩
      · refine le_csInf ⟨0, (0, 0, 0), baseCapacityModel.zero_isPeriodRecourseFeasible
            (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel])
            (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel]),
            by simp [CapacityExpansionModel.periodRecourseObj_apply]⟩ ?_
        rintro _ ⟨⟨p', b', s'⟩, ⟨hp, hb, hs, hbal⟩, rfl⟩
        simp only [CapacityExpansionModel.periodRecourseObj_apply, Fin.sum_univ_three,
          baseCapacityModel]
        have hp0 : p' 0 = 0 := le_antisymm (by simpa using (hp 0).right) (hp 0).left
        have hp1 : p' 1 = 0 := le_antisymm (by simpa using (hp 1).right) (hp 1).left
        have hp2 : p' 2 = 0 := le_antisymm (by simpa using (hp 2).right) (hp 2).left
        have hb2 : b' 2 = 0 :=
          le_antisymm (by simpa [baseCapacityModel] using (hb 2).right) (hb 2).left
        have hbal2 := hbal 2
        simp only [Fin.sum_univ_three, baseCapacityModel, hp0, hp1, hp2, hb2] at hbal2
        have hs2 : s' 2 = 0 := by linarith
        have hb0 : 0 ≤ b' 0 := (hb 0).left
        have hb1 : 0 ≤ b' 1 := (hb 1).left
        linarith

private lemma sum_coe_K3_sub {α : Type*} [DecidableEq α] {k1 k2 k3 : α}
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (g : {i : α // i ∈ ({k1, k2, k3} : Finset α)} → ℝ) :
    (∑ i : {i : α // i ∈ ({k1, k2, k3} : Finset α)}, g i) =
      g ⟨k1, by simp⟩ + g ⟨k2, by simp⟩ + g ⟨k3, by simp⟩ := by
  let K : Finset α := {k1, k2, k3}
  let f : α → ℝ := fun a ↦ if ha : a ∈ K then g ⟨a, ha⟩ else 0
  have hf : ∀ i : {a // a ∈ K}, g i = f i.val := fun i ↦ by simp [f, i.property]
  simp_rw [hf]
  rw [Finset.sum_coe_sort K f]
  have hk1 : k1 ∈ K := by simp [K]
  have hk2 : k2 ∈ K := by simp [K]
  have hk3 : k3 ∈ K := by simp [K]
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  simp only [f, hk1, hk2, hk3, ↓reduceDIte]
  ring

private lemma sum_primal_1_1_1 (g : (Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1 → ℝ) :
    (∑ row : (Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1, g row) =
      g (.inl (.inr (.inl 0))) + g (.inl (.inr (.inr (.inl 0)))) +
        g (.inl (.inr (.inr (.inr 0)))) + g (.inr 0) := by
  simp [Fintype.sum_sum_type, add_assoc]

/-- **Joint non-vacuity witness for the Cut Equivalence Theorem**: on a non-degenerate 1-process,
1-chemical capacity-expansion subproblem (`μ = 1, η = 0, σ = 2, φ = 25, γ = 20, A = 10, D = 10`)
around `q_t = 4`, explicitly exhibits a two-sided inverse `A_AS_inv` of the 4×4 active-set basis
and proves all hypotheses of `cutEquivalence_classical_eq_mpSurrogate`, `isBendersCut_mpSurrogate`,
and `hasFDerivAt_activeSetSurrogateObj` hold jointly with strictly positive multipliers and nonzero
optimal value `-72`. -/
theorem nonVacuity_cutEquivalence_caseStudy :
    let M : CapacityExpansionModel (Fin 1) (Fin 1) (Fin 1) 1 :=
      { alpha := fun _ _ ↦ 1
        beta := fun _ _ ↦ 1
        eL := fun _ _ ↦ 1
        eU := fun _ _ ↦ 10
        qU := fun _ _ ↦ 10
        q0 := 0
        sigma := fun _ _ ↦ 2
        mu := fun _ _ ↦ 1
        eta := fun _ _ ↦ 0
        pi := fun _ ↦ 1
        A := fun _ _ _ ↦ 10
        D := fun _ _ _ ↦ 10
        gamma := fun _ _ _ ↦ 20
        phi := fun _ _ _ ↦ 25 }
    let S := M.toPeriodScenarioSubproblem
    let K : Finset
        (CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1))) :=
      {.inl (.buyNonneg 0), .inl (.balGe 0), .inr (.inr (.cap 0))}
    let k1 :
        CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
      .inl (.buyNonneg 0)
    let k3 :
        CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
      .inr (.inr (.cap 0))
    let A_AS_inv : Matrix ((Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1)
        ({i // i ∈ K} ⊕ Fin 1) ℝ :=
      Matrix.of fun row col ↦
        match row with
        | .inl (.inl e) => Empty.elim e
        | .inl (.inr (.inl _)) =>
          match col with
          | .inl i => if i.val = k3 then 1 else 0
          | .inr _ => 1
        | .inl (.inr (.inr (.inl _))) =>
          match col with
          | .inl i => if i.val = k1 then -1 else 0
          | .inr _ => 0
        | .inl (.inr (.inr (.inr _))) =>
          match col with
          | .inl i => if i.val = k1 then -1 else 1
          | .inr _ => 1
        | .inr _ =>
          match col with
          | .inl _ => 0
          | .inr _ => 1
    let qt : Fin 1 → ℝ := fun _ ↦ 4
    let cwk := M.periodCostParam 0 0
    let qwk := M.periodRhsParam 0 0
    let θBar := Sum.elim qt (Sum.elim cwk qwk)
    let phiBar := S.toMPLPProblem.obj θBar
      (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
        activeSetAffineConst S.toMPLPProblem K A_AS_inv)
    A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1 ∧
      activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1 ∧
      θBar ∈ S.toMPLPProblem.paramSet ∧
      (∀ i, i ∉ K →
        (S.toMPLPProblem.A *ᵥ
          (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
            activeSetAffineConst S.toMPLPProblem K A_AS_inv)) i ≤
          S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ θBar) i) ∧
      (∀ i : {i // i ∈ K}, 0 < activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inl i)) ∧
      phiBar = -72 ∧
      mpSurrogateSlope S K A_AS_inv θBar 0 = -18 ∧
      PaperLib.Optimization.IsBendersCut {q : Fin 1 → ℝ | ∀ p, 0 ≤ q p}
        (S.toPolyhedralSubproblem cwk qwk).valueFun
        (mpSurrogateCut S K A_AS_inv θBar phiBar qt) := by
  intro M S K k1 k3 A_AS_inv qt cwk qwk θBar phiBar
  let k2 :
      CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
        (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
    .inl (.balGe 0)
  have hk12 : k1 ≠ k2 := by simp [k1, k2]
  have hk13 : k1 ≠ k3 := by simp [k1, k3]
  have hk23 : k2 ≠ k3 := by simp [k2, k3]
  have hL : A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1 := by
    ext row col
    · rcases row with (e | p | j | j) | p <;>
        [exact Empty.elim e; fin_cases p; fin_cases j; fin_cases j; fin_cases p]
      all_goals
        rcases col with (e' | p' | j' | j') | p' <;>
          [exact Empty.elim e'; fin_cases p'; fin_cases j'; fin_cases j'; fin_cases p']
      all_goals
        rw [Matrix.mul_apply, Fintype.sum_sum_type, sum_coe_K3_sub hk12 hk13 hk23,
          Fin.sum_univ_one]
        simp only [activeSetMatrix_inl, activeSetMatrix_inr, k1, k2, k3,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr,
          ScenarioSubproblem.toMPLPProblem_Aeq_inl,
          ScenarioSubproblem.toMPLPProblem_Aeq_inr]
        simp [S, A_AS_inv, k1, k3, M, Matrix.one_apply]
  have hR : activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1 := by
    ext row col
    rcases row with ⟨r, hr⟩ | p <;> rcases col with ⟨c, hc⟩ | q
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr hc
      rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr]
        simp [S, M, A_AS_inv, k1, k2, k3, hk12, hk12.symm, hk13, hk13.symm, hk23, hk23.symm]
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr
      fin_cases q
      rcases hr with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr]
        simp [S, M, A_AS_inv, k1, k3]
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc
      fin_cases p
      rcases hc with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inr, ScenarioSubproblem.toMPLPProblem_Aeq_inl,
          ScenarioSubproblem.toMPLPProblem_Aeq_inr]
        simp [A_AS_inv, k1, k3]
    · fin_cases p; fin_cases q
      rw [Matrix.mul_apply, sum_primal_1_1_1]
      simp only [activeSetMatrix_inr, ScenarioSubproblem.toMPLPProblem_Aeq_inl,
        ScenarioSubproblem.toMPLPProblem_Aeq_inr]
      simp [A_AS_inv, Matrix.one_apply]
  have hθ : θBar ∈ S.toMPLPProblem.paramSet :=
    M.periodParam_mem_paramSet qt 0 0 (fun _ ↦ by norm_num [M, qt])
  let xStar := activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
    activeSetAffineConst S.toMPLPProblem K A_AS_inv
  have hxStar_b : activeSetAffineConst S.toMPLPProblem K A_AS_inv = 0 := by
    ext row
    rw [activeSetAffineConst_def]
    rcases row with (e | p | j | j) | p
    · exact Empty.elim e
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.zero_apply]
      rw [sum_coe_K3_sub hk12 hk13 hk23]
      simp only [activeSetRhsB_inl, activeSetRhsB_inr, k1, k2, k3,
        ScenarioSubproblem.toMPLPProblem_b_inl,
        ScenarioSubproblem.toMPLPProblem_b_inr_inr,
        ScenarioSubproblem.toMPLPProblem_beq_apply]
      simp [S]
  have hFθ : S.toMPLPProblem.F *ᵥ θBar =
      Sum.elim (0 : CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) → ℝ)
        (Sum.elim (0 : Empty → ℝ) qwk) :=
    S.toMPLPProblem_F_mulVec qt cwk qwk
  have hFeqθ : S.toMPLPProblem.Feq *ᵥ θBar = qt :=
    S.toMPLPProblem_Feq_mulVec qt cwk qwk
  have hRhsFθ : ∀ col, (activeSetRhsF S.toMPLPProblem K *ᵥ θBar) col =
      match col with
      | .inl _ => 0
      | .inr _ => 4 := by
    rintro (⟨i, hi⟩ | j)
    · rw [activeSetRhsF_mulVec_inl, hFθ]
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [qwk]
    · rw [activeSetRhsF_mulVec_inr, hFeqθ]
  have hFmul : ∀ row, (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar) row =
      match row with
      | .inl (.inl e) => Empty.elim e
      | .inl (.inr (.inl _)) => 4
      | .inl (.inr (.inr (.inl _))) => 0
      | .inl (.inr (.inr (.inr _))) => 4
      | .inr _ => 4 := by
    intro row
    rw [activeSetAffineMatrix_def, ← Matrix.mulVec_mulVec, funext hRhsFθ]
    rcases row with (e | p | j | j) | p
    · exact Empty.elim e
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      rw [sum_coe_K3_sub hk12 hk13 hk23]
      simp [A_AS_inv]
  have hxStar : ∀ row, xStar row = match row with
      | .inl (.inl e) => Empty.elim e
      | .inl (.inr (.inl _)) => 4
      | .inl (.inr (.inr (.inl _))) => 0
      | .inl (.inr (.inr (.inr _))) => 4
      | .inr _ => 4 := by
    intro row
    dsimp [xStar]
    rw [hxStar_b, Pi.zero_apply, add_zero, hFmul row]
  have hbF : S.toMPLPProblem.b + S.toMPLPProblem.F *ᵥ θBar =
      Sum.elim S.bw (Sum.elim S.qwf qwk) :=
    S.toMPLPProblem_b_add_F_mulVec qt cwk qwk
  have hInact : ∀ i, i ∉ K →
      (S.toMPLPProblem.A *ᵥ xStar) i ≤
        S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ θBar) i := by
    intro i hi
    rw [← Pi.add_apply, hbF]
    rcases i with (p | b | s | bal1 | bal2) | (e | p | b | s)
    · fin_cases p
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr]
      simp [S, hxStar]
    · exfalso; apply hi; fin_cases b; simp [K]
    · fin_cases s
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr]
      simp [S, hxStar]
    · fin_cases bal1
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr]
      simp [S, hxStar, M]
    · exfalso; apply hi; fin_cases bal2; simp [K]
    · exact Empty.elim e
    · exfalso; apply hi; fin_cases p; simp [K]
    · fin_cases b
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inr_inl,
        ScenarioSubproblem.toMPLPProblem_A_inr_inr]
      simp [S, hxStar, qwk, M]
    · fin_cases s
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inr_inl,
        ScenarioSubproblem.toMPLPProblem_A_inr_inr]
      simp [S, hxStar, qwk, M]
      norm_num
  have hcH : S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ θBar =
      Sum.elim (Sum.elim S.cwf cwk) (0 : Fin 1 → ℝ) :=
    S.toMPLPProblem_c_add_H_mulVec qt cwk qwk
  have hlam : ∀ c, activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar c =
      match c with
      | .inl i => if i.val = k1 then 5 else if i.val = k2 then 20 else 18
      | .inr _ => 18 := by
    intro c
    rw [activeSetMultiplier_apply, hcH]
    rcases c with ⟨x, hx⟩ | q
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k3, hk13, cwk, M]
        norm_num
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k2, k3, hk12.symm, hk23, cwk, M]
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k2, k3, hk13.symm, hk23.symm, cwk, M]
        norm_num
    · fin_cases q
      rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp [A_AS_inv, cwk, M]
      norm_num
  have hDualPos : ∀ i : {i // i ∈ K},
      0 < activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inl i) := by
    rintro ⟨x, hx⟩
    rw [hlam (.inl ⟨x, hx⟩)]
    dsimp only
    split_ifs <;> norm_num
  have hPhi : phiBar = -72 := by
    dsimp [phiBar]
    change S.toMPLPProblem.obj θBar xStar = -72
    rw [MPLPProblem.obj_eq_dotProduct, hcH, dotProduct, sum_primal_1_1_1]
    simp [hxStar, cwk, M]
    norm_num
  have hSlope : mpSurrogateSlope S K A_AS_inv θBar 0 = -18 := by
    rw [← activeSet_dual_eq_mpGradient S K A_AS_inv θBar, Pi.neg_apply, hlam (.inr 0)]
  have hCut : PaperLib.Optimization.IsBendersCut {q : Fin 1 → ℝ | ∀ p, 0 ≤ q p}
      (S.toPolyhedralSubproblem cwk qwk).valueFun
      (mpSurrogateCut S K A_AS_inv θBar phiBar qt) := by
    refine isBendersCut_mpSurrogate S K A_AS_inv hL hR qt cwk qwk hθ hInact
      (fun i ↦ (hDualPos i).le) ?_
    intro q hq
    refine ⟨Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim 0 (Sum.elim 0 0)), q, ?_⟩
    exact (M.toPeriodScenarioSubproblem_isPrimalFeasible_iff q 0 0 0 0 0 q).mpr
      ⟨M.zero_isPeriodRecourseFeasible hq (fun _ ↦ by norm_num [M]) (fun _ ↦ by norm_num [M]),
        rfl⟩
  exact ⟨hL, hR, hθ, hInact, hDualPos, hPhi, hSlope, hCut⟩

/-- **Case-study batch multi-cut Algorithm 2 step (`main.tex:525-534, 615-654, 840`)**:
at any master-feasible iterate `(xBar, yBar, qBar)` where every `(k, t)` subproblem lies in an
optimal active-set critical region `(Kset k t, A_AS_inv k t)` of the shared mp-LP template
`M.toPeriodScenarioSubproblem`, appending all `|K| × T` weighted mp-surrogate cuts simultaneously to
a `MultiCutBendersIterate` equals the classical multi-cut Algorithm 1 step, evaluates the exact
two-stage objective, and yields valid per-`(k, t)` cuts over `MasterFeas`. -/
theorem CapacityExpansionModel.caseStudy_mpMultiCutBendersStep
    {P J K : Type*} {T : ℕ} [Fintype P] [Fintype J] [Fintype K]
    [DecidableEq P] [DecidableEq J]
    (M : CapacityExpansionModel P J K T)
    (hPi : ∀ k : K, 0 ≤ M.pi k)
    (hA : ∀ k : K, ∀ j : J, ∀ t : Fin T, 0 ≤ M.A k j t)
    (hD : ∀ k : K, ∀ j : J, ∀ t : Fin T, 0 ≤ M.D k j t)
    (s : MultiCutBendersIterate
      ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) (K × Fin T))
    (xBar yBar qBar : P → Fin T → ℝ)
    (hMaster : M.IsMasterFeasible xBar yBar qBar)
    (Kset : K → Fin T → Finset
      (CapacityExpansionModel.PeriodAwRow P J ⊕
        (Empty ⊕ CapacityExpansionModel.PeriodLinkRow P J)))
    (A_AS_inv : ∀ k t, Matrix ((Empty ⊕ (P ⊕ J ⊕ J)) ⊕ P)
      ({i : CapacityExpansionModel.PeriodAwRow P J ⊕
        (Empty ⊕ CapacityExpansionModel.PeriodLinkRow P J) // i ∈ Kset k t} ⊕ P) ℝ)
    (hL : ∀ k t,
      A_AS_inv k t * activeSetMatrix M.toPeriodScenarioSubproblem.toMPLPProblem (Kset k t) = 1)
    (hR : ∀ k t,
      activeSetMatrix M.toPeriodScenarioSubproblem.toMPLPProblem (Kset k t) * A_AS_inv k t = 1)
    (hInactive : ∀ k t, ∀ i, i ∉ Kset k t →
      (M.toPeriodScenarioSubproblem.toMPLPProblem.A *ᵥ
        (activeSetAffineMatrix M.toPeriodScenarioSubproblem.toMPLPProblem (Kset k t)
            (A_AS_inv k t) *ᵥ
            Sum.elim (fun p ↦ qBar p t)
              (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t)) +
          activeSetAffineConst M.toPeriodScenarioSubproblem.toMPLPProblem (Kset k t)
            (A_AS_inv k t))) i ≤
        M.toPeriodScenarioSubproblem.toMPLPProblem.b i +
          (M.toPeriodScenarioSubproblem.toMPLPProblem.F *ᵥ
            Sum.elim (fun p ↦ qBar p t)
              (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t))) i)
    (hDualPos : ∀ k t, ∀ i : {i // i ∈ Kset k t},
      0 ≤ activeSetMultiplier M.toPeriodScenarioSubproblem.toMPLPProblem (Kset k t) (A_AS_inv k t)
        (Sum.elim (fun p ↦ qBar p t) (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t)))
        (.inl i)) :
    let S := M.toPeriodScenarioSubproblem
    let MasterFeas : Set ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) :=
      {d | M.IsMasterFeasible d.fst d.snd.fst d.snd.snd}
    let qt : Fin T → P → ℝ := fun t p ↦ qBar p t
    let θBar : K → Fin T → CapacityExpansionModel.PeriodParamIdx P J → ℝ :=
      fun k t ↦ Sum.elim (qt t) (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t))
    let phiBar : K → Fin T → ℝ := fun k t ↦
      S.toMPLPProblem.obj (θBar k t)
        (activeSetAffineMatrix S.toMPLPProblem (Kset k t) (A_AS_inv k t) *ᵥ θBar k t +
          activeSetAffineConst S.toMPLPProblem (Kset k t) (A_AS_inv k t))
    let lamBenders : K → Fin T → P → ℝ := fun k t j ↦
      -activeSetMultiplier S.toMPLPProblem (Kset k t) (A_AS_inv k t) (θBar k t) (.inr j)
    let mpCuts : K × Fin T →
        ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) → ℝ :=
      fun kt d ↦ M.pi kt.fst *
        mpSurrogateCut S (Kset kt.fst kt.snd) (A_AS_inv kt.fst kt.snd) (θBar kt.fst kt.snd)
          (phiBar kt.fst kt.snd) (qt kt.snd) (fun p ↦ d.snd.snd p kt.snd)
    let classCuts : K × Fin T →
        ((P → Fin T → ℝ) × (P → Fin T → ℝ) × (P → Fin T → ℝ)) → ℝ :=
      fun kt d ↦ M.pi kt.fst *
        (phiBar kt.fst kt.snd +
          lamBenders kt.fst kt.snd ⬝ᵥ ((fun p ↦ d.snd.snd p kt.snd) - qt kt.snd))
    let candObj := M.firstStageCost xBar yBar +
      ∑ kt : K × Fin T, M.pi kt.fst * phiBar kt.fst kt.snd
    s.step mpCuts candObj = s.step classCuts candObj ∧
      candObj = M.twoStageObj xBar yBar qBar (fun k q ↦ M.fullRecourseVal q k) ∧
      ∀ kt : K × Fin T,
        PaperLib.Optimization.IsBendersCut MasterFeas
          (fun d ↦ M.pi kt.fst * M.periodRecourseVal (fun p ↦ d.snd.snd p kt.snd) kt.fst kt.snd)
          (mpCuts kt) := by
  intro S MasterFeas qt θBar phiBar lamBenders mpCuts classCuts candObj
  have hkt : ∀ k t,
      phiBar k t = M.periodRecourseVal (qt t) k t ∧
      lamBenders k t = mpSurrogateSlope S (Kset k t) (A_AS_inv k t) (θBar k t) ∧
      (∀ q : P → ℝ,
        phiBar k t + lamBenders k t ⬝ᵥ (q - qt t) =
          mpSurrogateCut S (Kset k t) (A_AS_inv k t) (θBar k t) (phiBar k t) (qt t) q) ∧
      PaperLib.Optimization.IsBendersCut {q : P → ℝ | ∀ p, 0 ≤ q p}
        (fun q ↦ M.periodRecourseVal q k t)
        (mpSurrogateCut S (Kset k t) (A_AS_inv k t) (θBar k t) (phiBar k t) (qt t)) := by
    intro k t
    exact M.caseStudy_mpCut_equivalence k t (hA k · t) (hD k · t) (Kset k t) (A_AS_inv k t)
      (hL k t) (hR k t) (qt t)
      (fun p ↦ ⟨(hMaster p t).right.right.right.left,
        (hMaster p t).right.right.right.right.left⟩)
      (hInactive k t) (hDualPos k t)
  have hStep : s.step mpCuts candObj = s.step classCuts candObj := by
    have hCutEq : mpCuts = classCuts := by
      ext kt d
      dsimp only [mpCuts, classCuts]
      rw [(hkt kt.fst kt.snd).right.right.left (fun p ↦ d.snd.snd p kt.snd)]
    rw [hCutEq]
  have hCand : candObj = M.twoStageObj xBar yBar qBar (fun k q ↦ M.fullRecourseVal q k) := by
    dsimp only [candObj]
    rw [CapacityExpansionModel.twoStageObj_apply]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, M.fullRecourseVal_eq_sum_periodRecourseVal qBar k
      (fun p t ↦ (hMaster p t).right.right.right.left) (fun j t ↦ hA k j t) (fun j t ↦ hD k j t)]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ (hkt k t).left
  have hValid : ∀ kt : K × Fin T,
      PaperLib.Optimization.IsBendersCut MasterFeas
        (fun d ↦ M.pi kt.fst * M.periodRecourseVal (fun p ↦ d.snd.snd p kt.snd) kt.fst kt.snd)
        (mpCuts kt) := by
    rintro ⟨k, t⟩ d hd
    have hq : ∀ p, 0 ≤ d.snd.snd p t := fun p ↦ (hd p t).right.right.right.left
    exact mul_le_mul_of_nonneg_left ((hkt k t).right.right.right (fun p ↦ d.snd.snd p t) hq) (hPi k)
  exact ⟨hStep, hCand, hValid⟩

/-- **Joint non-vacuity witness for batch multi-cut Algorithm 2 (`caseStudy_mpMultiCutBendersStep`,
`MultiCutBendersIterate`)**: on a non-degenerate 2-scenario, 2-period capacity-expansion model
(`P = Fin 1, J = Fin 1, K = Fin 2, T = 2`, non-uniform probabilities `π = (1/4, 3/4)`, expansion
at `t = 0` retained at `t = 1`), all hypotheses of `caseStudy_mpMultiCutBendersStep` hold
jointly with strictly positive active-set multipliers, `candObj = -139`, batch step identity
`s0.step mpCuts candObj = s0.step classCuts candObj`, and updated `MultiCutBendersIterate` state
`(nIters = 1, ub = -139)`. -/
theorem nonVacuity_caseStudy_mpMultiCutBendersStep :
    let M : CapacityExpansionModel (Fin 1) (Fin 1) (Fin 2) 2 :=
      { alpha := fun _ _ ↦ 1
        beta := fun _ _ ↦ 1
        eL := fun _ _ ↦ 1
        eU := fun _ _ ↦ 10
        qU := fun _ _ ↦ 10
        q0 := 0
        sigma := fun _ _ ↦ 2
        mu := fun _ _ ↦ 1
        eta := fun _ _ ↦ 0
        pi := fun k ↦ if k = 0 then (1 / 4 : ℝ) else 3 / 4
        A := fun _ _ _ ↦ 10
        D := fun _ _ _ ↦ 10
        gamma := fun _ _ _ ↦ 20
        phi := fun _ _ _ ↦ 25 }
    let xBar : Fin 1 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 4 else 0
    let yBar : Fin 1 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 1 else 0
    let qBar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 4
    let S := M.toPeriodScenarioSubproblem
    let K : Finset
        (CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1))) :=
      {.inl (.buyNonneg 0), .inl (.balGe 0), .inr (.inr (.cap 0))}
    let k1 :
        CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
      .inl (.buyNonneg 0)
    let k3 :
        CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
      .inr (.inr (.cap 0))
    let A_AS_inv : Matrix ((Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1)
        ({i // i ∈ K} ⊕ Fin 1) ℝ :=
      Matrix.of fun row col ↦
        match row with
        | .inl (.inl e) => Empty.elim e
        | .inl (.inr (.inl _)) =>
          match col with
          | .inl i => if i.val = k3 then 1 else 0
          | .inr _ => 1
        | .inl (.inr (.inr (.inl _))) =>
          match col with
          | .inl i => if i.val = k1 then -1 else 0
          | .inr _ => 0
        | .inl (.inr (.inr (.inr _))) =>
          match col with
          | .inl i => if i.val = k1 then -1 else 1
          | .inr _ => 1
        | .inr _ =>
          match col with
          | .inl _ => 0
          | .inr _ => 1
    let Kset : Fin 2 → Fin 2 → Finset
        (CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1))) := fun _ _ ↦ K
    let A_AS_inv_fn : ∀ k t, Matrix ((Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1)
        ({i // i ∈ Kset k t} ⊕ Fin 1) ℝ := fun _ _ ↦ A_AS_inv
    let s0 : MultiCutBendersIterate
        ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ)) (Fin 2 × Fin 2) :=
      { nIters := 0, cuts := fun _ i ↦ Fin.elim0 i, ub := 1000 }
    let MasterFeas : Set ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ)) :=
      {d | M.IsMasterFeasible d.fst d.snd.fst d.snd.snd}
    let qt : Fin 2 → Fin 1 → ℝ := fun t p ↦ qBar p t
    let θBar : Fin 2 → Fin 2 → CapacityExpansionModel.PeriodParamIdx (Fin 1) (Fin 1) → ℝ :=
      fun k t ↦ Sum.elim (qt t) (Sum.elim (M.periodCostParam k t) (M.periodRhsParam k t))
    let phiBar : Fin 2 → Fin 2 → ℝ := fun k t ↦
      S.toMPLPProblem.obj (θBar k t)
        (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar k t +
          activeSetAffineConst S.toMPLPProblem K A_AS_inv)
    let lamBenders : Fin 2 → Fin 2 → Fin 1 → ℝ := fun k t j ↦
      -activeSetMultiplier S.toMPLPProblem K A_AS_inv (θBar k t) (.inr j)
    let mpCuts : Fin 2 × Fin 2 →
        ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ)) → ℝ :=
      fun kt d ↦ M.pi kt.fst *
        mpSurrogateCut S (Kset kt.fst kt.snd) (A_AS_inv_fn kt.fst kt.snd) (θBar kt.fst kt.snd)
          (phiBar kt.fst kt.snd) (qt kt.snd) (fun p ↦ d.snd.snd p kt.snd)
    let classCuts : Fin 2 × Fin 2 →
        ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ)) → ℝ :=
      fun kt d ↦ M.pi kt.fst *
        (phiBar kt.fst kt.snd +
          lamBenders kt.fst kt.snd ⬝ᵥ ((fun p ↦ d.snd.snd p kt.snd) - qt kt.snd))
    let candObj := M.firstStageCost xBar yBar +
      ∑ kt : Fin 2 × Fin 2, M.pi kt.fst * phiBar kt.fst kt.snd
    (∀ k : Fin 2, 0 ≤ M.pi k) ∧
      M.IsMasterFeasible xBar yBar qBar ∧
      (∀ k t, θBar k t ∈ S.toMPLPProblem.paramSet) ∧
      (∀ k t, ∀ i : {i // i ∈ Kset k t},
        0 < activeSetMultiplier S.toMPLPProblem (Kset k t) (A_AS_inv_fn k t)
          (θBar k t) (.inl i)) ∧
      s0.step mpCuts candObj = s0.step classCuts candObj ∧
      candObj = M.twoStageObj xBar yBar qBar (fun k q ↦ M.fullRecourseVal q k) ∧
      candObj = -139 ∧
      (s0.step mpCuts candObj).nIters = 1 ∧
      (s0.step mpCuts candObj).ub = -139 ∧
      (∀ kt : Fin 2 × Fin 2,
        PaperLib.Optimization.IsBendersCut MasterFeas
          (fun d ↦ M.pi kt.fst *
            M.periodRecourseVal (fun p ↦ d.snd.snd p kt.snd) kt.fst kt.snd)
          (mpCuts kt)) := by
  intro M xBar yBar qBar S K k1 k3 A_AS_inv Kset A_AS_inv_fn s0 MasterFeas
    qt θBar phiBar lamBenders mpCuts classCuts candObj
  let k2 :
      CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
        (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
    .inl (.balGe 0)
  have hk12 : k1 ≠ k2 := by simp [k1, k2]
  have hk13 : k1 ≠ k3 := by simp [k1, k3]
  have hk23 : k2 ≠ k3 := by simp [k2, k3]
  have hPi : ∀ k : Fin 2, 0 ≤ M.pi k := by intro k; fin_cases k <;> norm_num [M]
  have hA : ∀ (k : Fin 2) (j : Fin 1) (t : Fin 2), 0 ≤ M.A k j t := by
    intro _ _ _; norm_num [M]
  have hD : ∀ (k : Fin 2) (j : Fin 1) (t : Fin 2), 0 ≤ M.D k j t := by
    intro _ _ _; norm_num [M]
  have hMaster : M.IsMasterFeasible xBar yBar qBar := by
    intro p t
    fin_cases p
    fin_cases t <;>
      simp [xBar, yBar, qBar, M, prevCumCap_apply] <;> norm_num
  have hL1 : A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1 := by
    ext row col
    · rcases row with (e | p | j | j) | p <;>
        [exact Empty.elim e; fin_cases p; fin_cases j; fin_cases j; fin_cases p]
      all_goals
        rcases col with (e' | p' | j' | j') | p' <;>
          [exact Empty.elim e'; fin_cases p'; fin_cases j'; fin_cases j'; fin_cases p']
      all_goals
        rw [Matrix.mul_apply, Fintype.sum_sum_type, sum_coe_K3_sub hk12 hk13 hk23,
          Fin.sum_univ_one]
        simp only [activeSetMatrix_inl, activeSetMatrix_inr, k1, k2, k3,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr,
          ScenarioSubproblem.toMPLPProblem_Aeq_inl,
          ScenarioSubproblem.toMPLPProblem_Aeq_inr]
        simp [S, A_AS_inv, k1, k3, M, Matrix.one_apply]
  have hR1 : activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1 := by
    ext row col
    rcases row with ⟨r, hr⟩ | p <;> rcases col with ⟨c, hc⟩ | q
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr hc
      rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr]
        simp [S, M, A_AS_inv, k1, k2, k3, hk12, hk12.symm, hk13, hk13.symm, hk23, hk23.symm]
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr
      fin_cases q
      rcases hr with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr]
        simp [S, M, A_AS_inv, k1, k3]
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc
      fin_cases p
      rcases hc with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inr, ScenarioSubproblem.toMPLPProblem_Aeq_inl,
          ScenarioSubproblem.toMPLPProblem_Aeq_inr]
        simp [A_AS_inv, k1, k3]
    · fin_cases p; fin_cases q
      rw [Matrix.mul_apply, sum_primal_1_1_1]
      simp only [activeSetMatrix_inr, ScenarioSubproblem.toMPLPProblem_Aeq_inl,
        ScenarioSubproblem.toMPLPProblem_Aeq_inr]
      simp [A_AS_inv, Matrix.one_apply]
  have hθ : ∀ k t, θBar k t ∈ S.toMPLPProblem.paramSet := fun k t ↦
    M.periodParam_mem_paramSet (qt t) k t (fun p ↦ by simp [qt, qBar, M]; norm_num)
  have hxStar_b : activeSetAffineConst S.toMPLPProblem K A_AS_inv = 0 := by
    ext row
    rw [activeSetAffineConst_def]
    rcases row with (e | p | j | j) | p
    · exact Empty.elim e
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.zero_apply]
      rw [sum_coe_K3_sub hk12 hk13 hk23]
      simp only [activeSetRhsB_inl, activeSetRhsB_inr, k1, k2, k3,
        ScenarioSubproblem.toMPLPProblem_b_inl,
        ScenarioSubproblem.toMPLPProblem_b_inr_inr,
        ScenarioSubproblem.toMPLPProblem_beq_apply]
      simp [S]
  have hqt : ∀ t, qt t = fun _ ↦ 4 := fun t ↦ by ext p; simp [qt, qBar]
  have hFmul : ∀ k t row,
      (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar k t) row =
        match row with
        | .inl (.inl e) => Empty.elim e
        | .inl (.inr (.inl _)) => 4
        | .inl (.inr (.inr (.inl _))) => 0
        | .inl (.inr (.inr (.inr _))) => 4
        | .inr _ => 4 := by
    intro k t row
    have hFθ := S.toMPLPProblem_F_mulVec (qt t) (M.periodCostParam k t) (M.periodRhsParam k t)
    have hFeqθ := S.toMPLPProblem_Feq_mulVec (qt t) (M.periodCostParam k t) (M.periodRhsParam k t)
    have hRhsFθ : ∀ col, (activeSetRhsF S.toMPLPProblem K *ᵥ θBar k t) col =
        match col with
        | .inl _ => 0
        | .inr _ => 4 := by
      rintro (⟨i, hi⟩ | j)
      · rw [activeSetRhsF_mulVec_inl, hFθ]
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;>
          simp
      · rw [activeSetRhsF_mulVec_inr, hFeqθ, hqt t]
    rw [activeSetAffineMatrix_def, ← Matrix.mulVec_mulVec, funext hRhsFθ]
    rcases row with (e | p | j | j) | p
    · exact Empty.elim e
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      rw [sum_coe_K3_sub hk12 hk13 hk23]
      simp [A_AS_inv]
  have hxStar : ∀ k t row,
      (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar k t +
        activeSetAffineConst S.toMPLPProblem K A_AS_inv) row =
        match row with
        | .inl (.inl e) => Empty.elim e
        | .inl (.inr (.inl _)) => 4
        | .inl (.inr (.inr (.inl _))) => 0
        | .inl (.inr (.inr (.inr _))) => 4
        | .inr _ => 4 := by
    intro k t row
    rw [Pi.add_apply, hxStar_b, Pi.zero_apply, add_zero, hFmul k t row]
  have hInact : ∀ k t i, i ∉ Kset k t →
      (S.toMPLPProblem.A *ᵥ
        (activeSetAffineMatrix S.toMPLPProblem (Kset k t) (A_AS_inv_fn k t) *ᵥ θBar k t +
          activeSetAffineConst S.toMPLPProblem (Kset k t) (A_AS_inv_fn k t))) i ≤
        S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ θBar k t) i := by
    intro k t i hi
    dsimp only [Kset, A_AS_inv_fn] at hi ⊢
    have hbF :=
      S.toMPLPProblem_b_add_F_mulVec (qt t) (M.periodCostParam k t) (M.periodRhsParam k t)
    change _ ≤ (S.toMPLPProblem.b + S.toMPLPProblem.F *ᵥ θBar k t) i
    rw [hbF]
    rcases i with (p | b | s | bal1 | bal2) | (e | p | b | s)
    · fin_cases p
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr, Pi.add_apply, hxStar_b, Pi.zero_apply,
        add_zero, hFmul]
      simp [S]
    · exfalso; apply hi; fin_cases b; simp [K]
    · fin_cases s
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr, Pi.add_apply, hxStar_b, Pi.zero_apply,
        add_zero, hFmul]
      simp [S]
    · fin_cases bal1
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr, Pi.add_apply, hxStar_b, Pi.zero_apply,
        add_zero, hFmul]
      simp [S, M]
    · exfalso; apply hi; fin_cases bal2; simp [K]
    · exact Empty.elim e
    · exfalso; apply hi; fin_cases p; simp [K]
    · fin_cases b
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inr_inl,
        ScenarioSubproblem.toMPLPProblem_A_inr_inr, Pi.add_apply, hxStar_b, Pi.zero_apply,
        add_zero, hFmul]
      simp [S, M]
    · fin_cases s
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inr_inl,
        ScenarioSubproblem.toMPLPProblem_A_inr_inr, Pi.add_apply, hxStar_b, Pi.zero_apply,
        add_zero, hFmul]
      simp [S, M]
      norm_num
  have hlam : ∀ k t c, activeSetMultiplier S.toMPLPProblem K A_AS_inv (θBar k t) c =
      match c with
      | .inl i => if i.val = k1 then 5 else if i.val = k2 then 20 else 18
      | .inr _ => 18 := by
    intro k t c
    have hcH :=
      S.toMPLPProblem_c_add_H_mulVec (qt t) (M.periodCostParam k t) (M.periodRhsParam k t)
    rw [activeSetMultiplier_apply, hcH]
    rcases c with ⟨x, hx⟩ | q
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k3, hk13, M]
        norm_num
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k2, k3, hk12.symm, hk23, M]
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k2, k3, hk13.symm, hk23.symm, M]
        norm_num
    · fin_cases q
      rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp [A_AS_inv, M]
      norm_num
  have hDualStrictPos : ∀ k t, ∀ i : {i // i ∈ Kset k t},
      0 < activeSetMultiplier S.toMPLPProblem (Kset k t) (A_AS_inv_fn k t)
        (θBar k t) (.inl i) := by
    intro k t ⟨x, hx⟩
    rw [hlam k t (.inl ⟨x, hx⟩)]
    dsimp only
    split_ifs <;> norm_num
  have hPhi : ∀ k t, phiBar k t = -72 := by
    intro k t
    have hcH :=
      S.toMPLPProblem_c_add_H_mulVec (qt t) (M.periodCostParam k t) (M.periodRhsParam k t)
    change S.toMPLPProblem.obj (θBar k t)
      (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar k t +
        activeSetAffineConst S.toMPLPProblem K A_AS_inv) = -72
    rw [MPLPProblem.obj_eq_dotProduct, hcH, dotProduct, sum_primal_1_1_1]
    simp [hxStar, M]
    norm_num
  have hMain := M.caseStudy_mpMultiCutBendersStep hPi hA hD s0 xBar yBar qBar hMaster
    Kset A_AS_inv_fn (fun _ _ ↦ hL1) (fun _ _ ↦ hR1) hInact
    (fun k t i ↦ (hDualStrictPos k t i).le)
  have hCandVal : candObj = -139 := by
    dsimp only [candObj]
    have hFirst : M.firstStageCost xBar yBar = 5 := by
      simp [CapacityExpansionModel.firstStageCost_apply, Fin.sum_univ_two, xBar, yBar, M]
      norm_num
    have hSumRec : ∑ kt : Fin 2 × Fin 2, M.pi kt.fst * phiBar kt.fst kt.snd = -144 := by
      rw [Fintype.sum_prod_type]
      simp only [hPhi, Fin.sum_univ_two, M]
      norm_num
    linarith
  refine ⟨hPi, hMaster, hθ, hDualStrictPos, hMain.1, hMain.2.1, hCandVal, ?_, ?_, hMain.2.2⟩
  · rfl
  · simp [MultiCutBendersIterate.step_ub, PaperLib.Optimization.bendersUpperBoundUpdate_apply,
      s0, hCandVal]
    norm_num

attribute [nolint defsWithUnderscore]
  baseCapacityModel printedRecourseFeasible printedVDefPeriodTerm printedSubproblemKtObj

end BaseCaseAndNonVacuity

end Papers.arxiv_2508_01100
