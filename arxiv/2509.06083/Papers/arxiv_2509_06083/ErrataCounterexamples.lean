module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Piu, Giuseppe Visconti, Gabriella
   Puppo, "Second-order multilane traffic flow models: from the microscopic to the macroscopic
   scale", arXiv:2509.06083 (v2), https://arxiv.org/abs/2509.06083, DOI:
   https://doi.org/10.1051/m2an/2026055. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06083.Derivations
public import Papers.arxiv_2509_06083.Eigenstructure
public import Papers.arxiv_2509_06083.EquilibriaAndNumerics

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Compilable counterexamples and sharp repairs on genuine mathematical objects documenting the
compiled statement discrepancies observed in `arXiv:2509.06083v2`
(`arxiv.tex`), proved under standard Lean axioms:

1. **Conservative ARZ relaxation sign (`arxiv.tex:185`)**:
   Equation `\eqref{eq:arz_cons}` writes $\alpha \rho (V(\rho) - y / \rho - P(\rho))$ on the
   right-hand side, whereas $v = y / \rho - P(\rho)$ makes $V(\rho) - v = V(\rho) - y / \rho +
   P(\rho)$ (as used in `\label{finalemod2}` at `arxiv.tex:575` and `arxiv.tex:754`).
2. **Tie-breaking rules at interior lanes (`arxiv.tex:620-624`)**:
   Rule 2 writes $\tilde\pi^{j \to j+1} = 0$ instead of $\tilde\pi^{j+1 \to j} = 0$ when
   $\tilde\pi^{j-1 \to j} = \tilde\pi^{j+1 \to j}$, and Rule 3 swaps outgoing and incoming
   symbols in its inline formulas. Moreover, even under the prose priority order
   (`laneEventProb`), two adjacent interior lanes for $J \ge 4$ can assign incompatible priorities
   and break total mass conservation $\sum_j S_j = 0$ unless globally synchronized
   (`syncLaneChangeProb`).
3. **Model 1 diagonalizability and pressure derivative in Proposition 1 (`arxiv.tex:731-736`)**:
   Proposition 1 deduces hyperbolicity from $\lambda_1, \lambda_2 \in \mathbb{R}$ and writes
   $P'(r) > 0$ on $[0, \rho^{\max}]$. For ARZ with $\gamma > 1$, $P'(0) = 0$; and at $C_j = 1$
   (attained under `laneEventProb` when an adjacent lane is empty) with $\rho_j > 0$, $A(U_j)$
   is a non-diagonalizable $2 \times 2$ Jordan block. On $\rho_k \in (0, \rho^{\max}]$ with
   $\mu \le \rho^{\max}/2$ and $g(\rho) = 1 - 2 \rho / \rho^{\max}$, $C_j < 1$ holds and
   restores `Matrix.IsDiagonalizable`.
4. **Sign in prose sketch of MARZ pressure (`arxiv.tex:178` vs `\label{defP}` `arxiv.tex:471`)**:
   `arxiv.tex:178` writes $(1/\rho + 1/\rho^{\max})^{-\gamma}$, whereas `\label{defP}` gives
   $(1/\rho - 1/\rho^{\max})^{-\gamma}$, which diverges as $\rho \to (\rho^{\max})^-$.
-/

public section

namespace Papers.arxiv_2509_06083

open Matrix Set

/-! ### 1. Sign discrepancy in single-lane conservative ARZ relaxation (`arxiv.tex:185`) -/

/-- Counterexample showing that $\alpha \rho (V(\rho) - y / \rho - P(\rho))$ (`arxiv.tex:185`)
does not equal $\alpha \rho (V(\rho) - v)$ at a genuine positive-density state with $P(\rho) > 0$,
whereas the `+ P(\rho)` form (`arxiv.tex:575, 754`) holds identically. -/
theorem arz_cons_minus_pressure_counterexample :
    ∃ (α β l ds γ ρ v : ℝ) (V : ℝ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < l + ds ∧ 0 < γ ∧ 0 < ρ ∧ 0 < v ∧
      let P := arzPressure β l ds γ
      let y := macroGenMomentum P ρ v
      α * ρ * (V ρ - y / ρ - P ρ) ≠ α * ρ * (V ρ - v) ∧
      α * ρ * (V ρ - y / ρ + P ρ) = α * ρ * (V ρ - v) := by
  refine ⟨1, 1, 1, 0, 1, 1 / 2, 1 / 2, fun r ↦ 1 - r,
    one_pos, one_pos, by norm_num, one_pos, by norm_num, by norm_num, ?_⟩
  dsimp only
  rw [macroGenMomentum_apply, arzPressure_apply]
  have hneq : (1 : ℝ) * (1 / 2) * ((1 - 1 / 2) -
      (1 / 2 * (1 / 2 + 1 / (1 * (1 + 0) ^ (1 : ℝ)) * (1 / 2) ^ (1 : ℝ))) / (1 / 2) -
      1 / (1 * (1 + 0) ^ (1 : ℝ)) * (1 / 2) ^ (1 : ℝ)) ≠
      1 * (1 / 2) * ((1 - 1 / 2) - 1 / 2) := by
    norm_num
  exact ⟨hneq, by
    rw [← arzPressure_apply, ← macroGenMomentum_apply]
    exact macroGenMomentum_relaxation_eq 1 (fun r ↦ 1 - r) (arzPressure 1 1 0 1) (by norm_num) _⟩

/-! ### 2. Tie-breaking formula discrepancy (`arxiv.tex:620-624`) -/

/-- Counterexample at $J = 4$, lane $j = 1$, where raw incoming probabilities from right
($0 \to 1$) and left ($2 \to 1$) tie positively: literally applying `arxiv.tex:622`
($\tilde\pi^{1 \to 2} = 0$, leaving both $\tilde\pi^{0 \to 1}$ and $\tilde\pi^{2 \to 1}$ nonzero)
produces $C_1 > 1$, whereas `laneEventProb` (prioritizing $0 \to 1$ over $2 \to 1$) preserves
$C_1 \le 1$. -/
theorem tie_breaking_incoming_rule_counterexample :
    ∃ (ρ v : Fin 4 → ℝ),
      (∀ k, 0 < ρ k ∧ ρ k < 1 / 2) ∧ (∀ k, 0 < v k) ∧
      let g := linearTransferFraction 1
      let r := rawLaneChangeProb g (1 / 10) (1 / 2) ρ v
      r 0 1 = r 2 1 ∧ 1 / 2 < r 0 1 ∧
      1 < r 0 1 + r 2 1 ∧
      convectiveCoupling (laneEventProb g (1 / 10) (1 / 2) ρ v 1) 1 ≤ 1 := by
  let ρ : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 8, 1 / 8]
  let v : Fin 4 → ℝ := ![1 / 5, 4 / 5, 1 / 5, 1 / 5]
  refine ⟨ρ, v, fun k ↦ by fin_cases k <;> norm_num [ρ],
    fun k ↦ by fin_cases k <;> norm_num [v], ?_⟩
  dsimp only
  have hr01 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 1 = 3 / 4 := by
    rw [rawLaneChangeProb_apply, ite_eq_left (by simp [mem_interactingLanes_iff])]
    rw [laneChangeIndicator_eq_ite]
    split_ifs with hc
    · norm_num [linearTransferFraction_apply, ρ]
    · exfalso; apply hc; constructor <;> norm_num [ρ, v]
  have hr21 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 1 = 3 / 4 := by
    rw [rawLaneChangeProb_apply, ite_eq_left (by simp [mem_interactingLanes_iff])]
    rw [laneChangeIndicator_eq_ite]
    split_ifs with hc
    · norm_num [linearTransferFraction_apply, ρ]
    · exfalso; apply hc; constructor <;> norm_num [ρ, v]
  have hg0 : ∀ k : Fin 4, 0 ≤ linearTransferFraction 1 (ρ k) := fun k ↦ by
    fin_cases k <;> norm_num [linearTransferFraction_apply, ρ]
  have hg1 : ∀ k : Fin 4, linearTransferFraction 1 (ρ k) ≤ 1 := fun k ↦ by
    fin_cases k <;> norm_num [linearTransferFraction_apply, ρ]
  refine ⟨by rw [hr01, hr21], by rw [hr01]; norm_num, by rw [hr01, hr21]; norm_num,
    (convectiveCoupling_laneEventProb_mem_Icc (1 / 10) (1 / 2) v
      (fun k _ ↦ hg0 k) (fun k _ ↦ hg1 k) 1).2⟩

/-- Counterexample showing that for $J = 4$, independent per-lane `laneEventProb` assigns
incompatible prioritized values to shared transition $(1 \to 2)$ seen from lanes $1$ and $2$ and
violates total mass conservation $\sum_j S_j = 0$, whereas `syncLaneChangeProb` restores both
$\sum_j S_j = 0$ and $C_j \in [0, 1]$. -/
theorem per_lane_priority_mismatch_fin_four :
    ∃ (ρ v : Fin 4 → ℝ),
      (∀ k, 0 < ρ k ∧ ρ k < 1 / 2) ∧ (∀ k, 0 < v k) ∧
      let g := linearTransferFraction 1
      let A := densityAmplification (insertionWeight 1)
      laneEventProb g (1 / 10) (1 / 2) ρ v 1 1 2 ≠
        laneEventProb g (1 / 10) (1 / 2) ρ v 2 1 2 ∧
      (∑ j : Fin 4, massSource (laneEventProb g (1 / 10) (1 / 2) ρ v j) A ρ j ≠ 0) ∧
      ((∀ j, convectiveCoupling (syncLaneChangeProb g (1 / 10) (1 / 2) ρ v) j ∈ Icc 0 1) ∧
        ∑ j : Fin 4,
          massSource (syncLaneChangeProb g (1 / 10) (1 / 2) ρ v) A ρ j = 0) := by
  let ρ : Fin 4 → ℝ := ![1 / 8, 1 / 4, 1 / 4, 1 / 8]
  let v : Fin 4 → ℝ := ![1 / 5, 1 / 5, 1 / 2, 1]
  refine ⟨ρ, v, fun k ↦ by fin_cases k <;> norm_num [ρ],
    fun k ↦ by fin_cases k <;> norm_num [v], ?_⟩
  dsimp only
  have h10 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 0 = 0 := by
    rw [rawLaneChangeProb_apply]; split_ifs
    · rw [laneChangeIndicator_eq_ite]; split_ifs with hc
      · exfalso; norm_num [v] at hc
      · exact mul_zero _
    · rfl
  have h01 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 1 = 0 := by
    rw [rawLaneChangeProb_apply]; split_ifs
    · rw [laneChangeIndicator_eq_ite]; split_ifs with hc
      · exfalso; norm_num [v] at hc
      · exact mul_zero _
    · rfl
  have h21 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 1 = 0 := by
    rw [rawLaneChangeProb_apply]; split_ifs
    · rw [laneChangeIndicator_eq_ite]; split_ifs with hc
      · exfalso; norm_num [v] at hc
      · exact mul_zero _
    · rfl
  have h32 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 2 = 0 := by
    rw [rawLaneChangeProb_apply]; split_ifs
    · rw [laneChangeIndicator_eq_ite]; split_ifs with hc
      · exfalso; norm_num [v] at hc
      · exact mul_zero _
    · rfl
  have h12 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 2 = 1 / 2 := by
    rw [rawLaneChangeProb_apply, ite_eq_left (by simp [mem_interactingLanes_iff])]
    rw [laneChangeIndicator_eq_ite]; split_ifs with hc
    · norm_num [linearTransferFraction_apply, ρ]
    · exfalso; apply hc; constructor <;> norm_num [ρ, v]
  have h23 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 3 = 3 / 4 := by
    rw [rawLaneChangeProb_apply, ite_eq_left (by simp [mem_interactingLanes_iff])]
    rw [laneChangeIndicator_eq_ite]; split_ifs with hc
    · norm_num [linearTransferFraction_apply, ρ]
    · exfalso; apply hc; constructor <;> norm_num [ρ, v]
  have hOL0 : rawOutLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
    rw [rawOutLeft_apply, dite_eq_left (by decide)]; exact h01
  have hOR0 : rawOutRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
    rw [rawOutRight_apply, dite_eq_right (by decide)]
  have hIR0 : rawInRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
    rw [rawInRight_apply, dite_eq_right (by decide)]
  have hIL0 : rawInLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
    rw [rawInLeft_apply, dite_eq_left (by decide)]; exact h10
  have hOL1 : rawOutLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 = 1 / 2 := by
    rw [rawOutLeft_apply, dite_eq_left (by decide)]; exact h12
  have hOR1 : rawOutRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 = 0 := by
    rw [rawOutRight_apply, dite_eq_left (by decide)]; exact h10
  have hIR1 : rawInRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 = 0 := by
    rw [rawInRight_apply, dite_eq_left (by decide)]; exact h01
  have hIL1 : rawInLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 = 0 := by
    rw [rawInLeft_apply, dite_eq_left (by decide)]; exact h21
  have hOL2 : rawOutLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 = 3 / 4 := by
    rw [rawOutLeft_apply, dite_eq_left (by decide)]; exact h23
  have hOR2 : rawOutRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 = 0 := by
    rw [rawOutRight_apply, dite_eq_left (by decide)]; exact h21
  have hIR2 : rawInRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 = 1 / 2 := by
    rw [rawInRight_apply, dite_eq_left (by decide)]; exact h12
  have hIL2 : rawInLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 = 0 := by
    rw [rawInLeft_apply, dite_eq_left (by decide)]; exact h32
  have hOL3 : rawOutLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 = 0 := by
    rw [rawOutLeft_apply, dite_eq_right (by decide)]
  have hOR3 : rawOutRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 = 0 := by
    rw [rawOutRight_apply, dite_eq_left (by decide)]; exact h32
  have hIR3 : rawInRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 = 3 / 4 := by
    rw [rawInRight_apply, dite_eq_left (by decide)]; exact h23
  have hIL3 : rawInLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 = 0 := by
    rw [rawInLeft_apply, dite_eq_right (by decide)]
  have hp1 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 1 2 = 1 / 2 := by
    rw [laneEventProb_apply]; dsimp only; rw [maxLaneEventProb_apply, hOL1, hOR1, hIR1, hIL1]
    norm_num
  have hp2 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 1 2 = 0 := by
    rw [laneEventProb_apply]; dsimp only; rw [maxLaneEventProb_apply, hOL2, hOR2, hIR2, hIL2]
    norm_num
  have hprob01 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 0 1 = 0 ∧
      laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 1 0 = 0 := by
    constructor <;>
      (rw [laneEventProb_apply]; dsimp only
       rw [maxLaneEventProb_apply, hOL0, hOR0, hIR0, hIL0]; norm_num)
  have hprob1 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 0 1 = 0 ∧
      laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 1 0 = 0 ∧
      laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [laneEventProb_apply]; dsimp only
       rw [maxLaneEventProb_apply, hOL1, hOR1, hIR1, hIL1]; norm_num)
  have hprob2 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 2 1 = 0 ∧
      laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 2 3 = 3 / 4 ∧
      laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [laneEventProb_apply]; dsimp only
       rw [maxLaneEventProb_apply, hOL2, hOR2, hIR2, hIL2]; norm_num)
  have hprob3 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 2 3 = 3 / 4 ∧
      laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 3 3 2 = 0 := by
    constructor <;>
      (rw [laneEventProb_apply]; dsimp only
       rw [maxLaneEventProb_apply, hOL3, hOR3, hIR3, hIL3]; norm_num)
  have hS_ne : ∑ j : Fin 4, massSource (laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2)
      ρ v j) (densityAmplification (insertionWeight 1)) ρ j ≠ 0 := by
    have hT0 : interactingLanes (0 : Fin 4) = {1} := by
      ext k; fin_cases k <;> simp [mem_interactingLanes_iff]
    have hT1 : interactingLanes (1 : Fin 4) = {0, 2} := by
      ext k; fin_cases k <;> simp [mem_interactingLanes_iff]
    have hT2 : interactingLanes (2 : Fin 4) = {1, 3} := by
      ext k; fin_cases k <;> simp [mem_interactingLanes_iff]
    have hT3 : interactingLanes (3 : Fin 4) = {2} := by
      ext k; fin_cases k <;> simp [mem_interactingLanes_iff]
    rw [Fin.sum_univ_four]
    simp only [massSource_apply, hT0, hT1, hT2, hT3]
    rw [Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_singleton, hprob01.1, hprob01.2, hprob1.1, hprob1.2.1, hp1, hprob1.2.2, hp2,
      hprob2.1, hprob2.2.1, hprob2.2.2, hprob3.1, hprob3.2]
    norm_num [densityAmplification_apply, insertionWeight_apply, ρ]
  have hg0 : ∀ k : Fin 4, 0 ≤ linearTransferFraction 1 (ρ k) := fun k ↦ by
    fin_cases k <;> norm_num [linearTransferFraction_apply, ρ]
  have hg1 : ∀ k : Fin 4, linearTransferFraction 1 (ρ k) ≤ 1 := fun k ↦ by
    fin_cases k <;> norm_num [linearTransferFraction_apply, ρ]
  refine ⟨by rw [hp1, hp2]; norm_num, hS_ne,
    syncLaneChangeProb_mem_Icc_and_mass_conserved (1 / 10) (1 / 2) v
      (fun k _ ↦ hg0 k) (fun k _ ↦ hg1 k) (densityAmplification (insertionWeight 1))⟩

/-! ### 3. Model 1 Jordan defect at $C_j = 1$ and $P'(0) = 0$ (`arxiv.tex:731-736`) -/

/-- Counterexample showing that `model1BlockMatrix` fails to be real-diagonalizable at $C_j = 1$
whenever $\rho_j > 0$ (achieved under `laneEventProb` when an adjacent lane has $\rho_{j'} = 0$
and $v_{j'} > (1 + \eta) v_j$), and that `arzPressureDeriv` vanishes at $\rho = 0$ for
$\gamma = 2$, whereas `C_j < 1` and $P'(\rho_j) > 0$ restore `Matrix.IsDiagonalizable`. -/
theorem model1_jordan_defect_at_C_eq_one_counterexample :
    ∃ (ρ v : Fin 2 → ℝ),
      (∀ k, ρ k ∈ Icc (0 : ℝ) 1) ∧ 0 < ρ 0 ∧ (∀ k, 0 < v k) ∧
      let C0 :=
        convectiveCoupling (laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0) 0
      C0 = 1 ∧
      arzPressureDeriv 1 1 0 2 0 = 0 ∧
      ¬ (model1BlockMatrix (ρ 0) (v 0) (arzPressureDeriv 1 1 0 2 (ρ 0)) C0).IsDiagonalizable ∧
      (model1BlockMatrix (ρ 0) (v 0)
        (arzPressureDeriv 1 1 0 2 (ρ 0)) (1 / 2)).IsDiagonalizable := by
  let ρ : Fin 2 → ℝ := ![1 / 2, 0]
  let v : Fin 2 → ℝ := ![1 / 2, 1]
  refine ⟨ρ, v, fun k ↦ by fin_cases k <;> norm_num [ρ], by norm_num [ρ],
    fun k ↦ by fin_cases k <;> norm_num [v], ?_⟩
  dsimp only
  have hr01 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 1 = 1 := by
    rw [rawLaneChangeProb_apply, ite_eq_left (by simp [mem_interactingLanes_iff])]
    rw [laneChangeIndicator_eq_ite]
    split_ifs with hc
    · norm_num [linearTransferFraction_apply, ρ]
    · exfalso; apply hc; constructor <;> norm_num [ρ, v]
  have hr10 : rawLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 1 0 = 0 := by
    rw [rawLaneChangeProb_apply]; split_ifs
    · rw [laneChangeIndicator_eq_ite]; split_ifs with hc
      · exfalso; norm_num [ρ, v] at hc
      · exact mul_zero _
    · rfl
  have hC0 : convectiveCoupling
      (laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0) 0 = 1 := by
    have hT0 : interactingLanes (0 : Fin 2) = {1} := by
      ext k; fin_cases k <;> simp [mem_interactingLanes_iff]
    have hOL : rawOutLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 1 := by
      rw [rawOutLeft_apply, dite_eq_left (by decide)]; exact hr01
    have hOR : rawOutRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
      rw [rawOutRight_apply, dite_eq_right (by decide)]
    have hIR : rawInRight (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
      rw [rawInRight_apply, dite_eq_right (by decide)]
    have hIL : rawInLeft (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 = 0 := by
      rw [rawInLeft_apply, dite_eq_left (by decide)]; exact hr10
    have hp01 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 0 1 = 1 := by
      rw [laneEventProb_apply]; dsimp only
      rw [maxLaneEventProb_apply, hOL, hOR, hIR, hIL]; norm_num
    have hp10 : laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0 1 0 = 0 := by
      rw [laneEventProb_apply]; dsimp only
      rw [maxLaneEventProb_apply, hOL, hOR, hIR, hIL]; norm_num
    rw [convectiveCoupling_apply, hT0, Finset.sum_singleton, hp10, hp01, zero_add]
  have hP0 : arzPressureDeriv 1 1 0 2 0 = 0 := by norm_num [arzPressureDeriv_apply]
  refine ⟨hC0, hP0, ?_, ?_⟩
  · rw [hC0]
    exact not_isDiagonalizable_model1BlockMatrix_one _ _ (by norm_num [ρ])
  · rw [isDiagonalizable_model1BlockMatrix_iff]
    right; constructor <;> norm_num [arzPressureDeriv_apply, ρ]

/-! ### 4. Sign in prose MARZ pressure sketch (`arxiv.tex:178` vs `\label{defP}` `arxiv.tex:471`) -/

/-- Counterexample showing that the prose sketch `(1 / ρ + 1 / ρmax) ^ (-γ)` (`arxiv.tex:178`)
differs from the actual MARZ pressure `marzPressure` (`arxiv.tex:471`, `(1 / ρ - 1 / ρmax) ^ (-γ)`)
on $(0, \rho^{\max})$. -/
theorem marzPressure_plus_sign_counterexample :
    ∃ (β l ds γ ρmax ρ : ℝ), 0 < β ∧ 0 < l + ds ∧ 0 < γ ∧ 0 < ρ ∧ ρ < ρmax ∧
      (β / (γ * (l + ds) ^ γ)) * (1 / ρ + 1 / ρmax) ^ (-γ) ≠
        marzPressure β l ds γ ρmax ρ := by
  refine ⟨1, 1, 0, 1, 1, 1 / 2, one_pos, by norm_num, one_pos, by norm_num, by norm_num, ?_⟩
  rw [marzPressure_apply]
  norm_num

end Papers.arxiv_2509_06083
