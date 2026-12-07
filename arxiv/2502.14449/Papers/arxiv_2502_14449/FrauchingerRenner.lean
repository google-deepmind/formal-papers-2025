module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Helling, "Bohmian Mechanics fails
   to compute multi-time correlations", arXiv:2502.14449 (v2), https://arxiv.org/abs/2502.14449v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import Papers.arxiv_2502_14449.StageAndQubitGHZ
public import Papers.arxiv_2502_14449.BoxSystem
public import Papers.arxiv_2502_14449.BoxObservables
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Frauchinger–Renner States, Two-Box Spatial Analog, and Classical Realizability

Appendix (`GHZbohm.tex`, L669–798) of R. C. Helling, *Bohmian Mechanics fails to compute
multi-time correlations*, `arXiv:2502.14449v2`, proved under standard Lean axioms.

## Main declarations

* `TwoQubitFR`, `frUp`, `frDown`, `frLeftPaper`, `frLeftFixed`, `frRight`, `frCCW`, `frCW`,
  `frQubitState`, `frQubitState_four_forms_eq`, `erratum_2_frLeftPaper_discrepancies`: two-qubit
  Frauchinger–Renner state and reconciliation of its four algebraic representations.
* `prob_frRight_frRight_frQubitState`, `union_bound_four_events`, `qubitFR_no_joint_probability`,
  `qubitFR_quantum_vs_classical_no_go`: Hardy/Frauchinger–Renner probabilities `(0, 0, 0, 1/12)`
  and classical no-go theorem.
* `TwoBoxTensor`, `twoBoxFubini`, `twoBoxOp`, `frBoxF`, `frBoxB`, `frBoxState`, `halfProjPosWith`,
  `halfProjNegWith`, `coeFn_twoBoxFubini_frBoxState`: two-box spatial FR state and half-interval
  projectors.
* `inner_frBoxState_eight_sigma_expectations`, `inner_frBoxState_p1`, `inner_frBoxState_p2`,
  `inner_frBoxState_p3`, `inner_frBoxState_p4`, `erratum_1_appendix_m_half_pi_div_three`,
  `erratum_3_spatial_fr_initial_right_half_ne_one_twelfth`: exact spatial expectations and disproofs
  of literal `(m = 1/2, t = π/3)` and `1/12` claims.
* `spatialFR_union_margin_eq`, `spatialFR_union_bound_holds`, `frClassicalMeasure`,
  `frClassicalMeasure_reproduces_probs`, `frClassicalMeasure_reproduces_expectations`: spatial
  union-bound threshold `1/2 - (7/12) c^2` and explicit 16-point classical probability model at
  `c = 8/(3π)`.

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, Appendix, L669–798): `\leftarrow/\rightarrow`,
  `\circlearrowleft/\circlearrowright`, `\Psi_{FR}`, `f(x)/b(x)`, `P^\pm_t`, `L737, L753, L763`,
  and `L770–797`.

## Formalization Notes

* Erratum #1 (`L737, L753, L763`): Appendix evaluates at `t = π/3` (matching `m = 1`, `ΔE = 3/2`)
  instead of `t = π/6` (`m = 1/2`, `ΔE = 3` from `L329`).
* Erratum #2 (`L676–677`): literal `← = (↓ - ↑)/√2` disagrees with `L684, L687, L690, L693`, which
  require `← = (↑ - ↓)/√2`.
* Erratum #3 (`L773`): claims initial spatial right-half probability `1/12`, whereas the exact
  value is `1/4 - 8/(9π) + 32/(27π²)`.
* Erratum #5 (`L770–778, L795–797`): spatial FR probabilities satisfy `p₄ < p₁ + p₂ + p₃` at
  `c = 8/(3π)` (threshold `c² > 6/7`) and are realized by `frClassicalMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open MeasureTheory QuantumInformation HilbertTensor
open scoped InnerProductSpace ENNReal

/-! ### 1. Qubit Frauchinger–Renner Basis, State Reconciliation, and Erratum #2 -/

/-- Two-qubit Hilbert space `QubitSpace 1 ⊗̂ QubitSpace 1` for the Frauchinger–Renner system. -/
abbrev TwoQubitFR : Type := HilbertTensor ℂ (QubitSpace 1) (QubitSpace 1)

/-- Single-qubit spin-up basis state `|↑⟩` in `QubitSpace 1` (`L676`). -/
def frUp : QubitSpace 1 := ket (fun _ : Fin 1 ↦ false)

/-- Definitional expansion of `frUp`. -/
theorem frUp_def : frUp = ket (fun _ : Fin 1 ↦ false) := by rfl

/-- Single-qubit spin-down basis state `|↓⟩` in `QubitSpace 1` (`L676`). -/
def frDown : QubitSpace 1 := ket (fun _ : Fin 1 ↦ true)

/-- Definitional expansion of `frDown`. -/
theorem frDown_def : frDown = ket (fun _ : Fin 1 ↦ true) := by rfl

/-- Literal paper horizontal state `←_paper = (↓ - ↑) / √2` (`L676–677`). -/
def frLeftPaper : QubitSpace 1 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frDown - frUp)

/-- Definitional expansion of `frLeftPaper`. -/
theorem frLeftPaper_def : frLeftPaper = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frDown - frUp) := by rfl

/-- Repaired horizontal state `← = (↑ - ↓) / √2` reconciling `L684, L687, L690, L693`. -/
def frLeftFixed : QubitSpace 1 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frUp - frDown)

/-- Definitional expansion of `frLeftFixed`. -/
theorem frLeftFixed_def : frLeftFixed = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frUp - frDown) := by rfl

/-- Horizontal state `→ = (↓ + ↑) / √2` (`L677–678`). -/
def frRight : QubitSpace 1 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frDown + frUp)

/-- Definitional expansion of `frRight`. -/
theorem frRight_def : frRight = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frDown + frUp) := by rfl

/-- Circular state `↺ = (↑ + i ↓) / √2` (`L678–679`). -/
def frCCW : QubitSpace 1 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frUp + Complex.I • frDown)

/-- Definitional expansion of `frCCW`. -/
theorem frCCW_def : frCCW = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frUp + Complex.I • frDown) := by rfl

/-- Circular state `↻ = (↑ - i ↓) / √2` (`L679–680`). -/
def frCW : QubitSpace 1 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frUp - Complex.I • frDown)

/-- Definitional expansion of `frCW`. -/
theorem frCW_def : frCW = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (frUp - Complex.I • frDown) := by rfl

private lemma frUp_ne_frDown_idx : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) :=
  fun h ↦ absurd (congrFun h 0) (by decide)

private lemma inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1
  rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]

private lemma inv_sqrt_three_mul_self :
    ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1
  rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]

private lemma inv_sqrt_twelve_eq :
    ((1 / Real.sqrt 12 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [← Complex.ofReal_mul, h12]; congr 1; ring

private lemma norm_eq_one_of_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : E} (hx : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hx]; simp

private lemma qubit1_ext {u v : QubitSpace 1}
    (hf : u.ofLp (fun _ ↦ false) = v.ofLp (fun _ ↦ false))
    (ht : u.ofLp (fun _ ↦ true) = v.ofLp (fun _ ↦ true)) : u = v := by
  ext x
  have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
    cases h : x 0 <;> [left; right] <;> ext i <;> rw [Subsingleton.elim i 0, h]
  rcases hx with rfl | rfl <;> assumption

/-- `frLeftPaper` is the negation `-frLeftFixed`. -/
theorem frLeftPaper_eq_neg_frLeftFixed : frLeftPaper = -frLeftFixed := by
  rw [frLeftPaper_def, frLeftFixed_def, ← smul_neg, neg_sub]

/-- `frUp` has unit norm. -/
@[simp] theorem norm_frUp : ‖frUp‖ = 1 := norm_ket _
/-- `frDown` has unit norm. -/
@[simp] theorem norm_frDown : ‖frDown‖ = 1 := norm_ket _
/-- `frUp` and `frDown` are orthogonal. -/
@[simp] theorem inner_frUp_frDown : ⟪frUp, frDown⟫_ℂ = 0 := inner_ket_of_ne frUp_ne_frDown_idx
/-- `frDown` and `frUp` are orthogonal. -/
@[simp] theorem inner_frDown_frUp : ⟪frDown, frUp⟫_ℂ = 0 := inner_ket_of_ne frUp_ne_frDown_idx.symm
/-- `⟪frUp, frUp⟫_ℂ = 1`. -/
theorem inner_frUp_self : ⟪frUp, frUp⟫_ℂ = 1 := inner_ket_self _
/-- `⟪frDown, frDown⟫_ℂ = 1`. -/
theorem inner_frDown_self : ⟪frDown, frDown⟫_ℂ = 1 := inner_ket_self _

/-- Orthonormality of the computational basis `(frUp, frDown)`. -/
theorem orthonormal_frUpDown : Orthonormal ℂ (fun b : Bool ↦ if b then frDown else frUp) := by
  rw [orthonormal_iff_ite]; intro a b; cases a <;> cases b <;> simp

/-- `⟪frLeftFixed, frLeftFixed⟫_ℂ = 1`. -/
theorem inner_frLeftFixed_self : ⟪frLeftFixed, frLeftFixed⟫_ℂ = 1 := by
  rw [frLeftFixed_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_two_mul_self]
  simp only [inner_sub_left, inner_sub_right, inner_frUp_self, inner_frDown_self,
    inner_frUp_frDown, inner_frDown_frUp]; norm_num

/-- `⟪frRight, frRight⟫_ℂ = 1`. -/
theorem inner_frRight_self : ⟪frRight, frRight⟫_ℂ = 1 := by
  rw [frRight_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_two_mul_self]
  simp only [inner_add_left, inner_add_right, inner_frUp_self, inner_frDown_self,
    inner_frUp_frDown, inner_frDown_frUp]; norm_num

/-- `frLeftFixed` and `frRight` are orthogonal. -/
@[simp] theorem inner_frLeftFixed_frRight : ⟪frLeftFixed, frRight⟫_ℂ = 0 := by
  rw [frLeftFixed_def, frRight_def, inner_smul_left, inner_smul_right]
  simp only [inner_sub_left, inner_add_right, inner_frUp_self, inner_frDown_self,
    inner_frUp_frDown, inner_frDown_frUp]; norm_num

/-- `frRight` and `frLeftFixed` are orthogonal. -/
@[simp] theorem inner_frRight_frLeftFixed : ⟪frRight, frLeftFixed⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_frLeftFixed_frRight, map_zero]

/-- `frLeftFixed` has unit norm. -/
@[simp] theorem norm_frLeftFixed : ‖frLeftFixed‖ = 1 :=
  norm_eq_one_of_inner_self inner_frLeftFixed_self

/-- `frRight` has unit norm. -/
@[simp] theorem norm_frRight : ‖frRight‖ = 1 := norm_eq_one_of_inner_self inner_frRight_self

/-- `frLeftPaper` has unit norm. -/
@[simp] theorem norm_frLeftPaper : ‖frLeftPaper‖ = 1 := by
  rw [frLeftPaper_eq_neg_frLeftFixed, norm_neg, norm_frLeftFixed]

/-- `frLeftPaper` and `frRight` are orthogonal. -/
@[simp] theorem inner_frLeftPaper_frRight : ⟪frLeftPaper, frRight⟫_ℂ = 0 := by
  rw [frLeftPaper_eq_neg_frLeftFixed, inner_neg_left, inner_frLeftFixed_frRight, neg_zero]

/-- `frRight` and `frLeftPaper` are orthogonal. -/
@[simp] theorem inner_frRight_frLeftPaper : ⟪frRight, frLeftPaper⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_frLeftPaper_frRight, map_zero]

/-- `⟪frLeftFixed, frLeftPaper⟫_ℂ = -1`. -/
@[simp] theorem inner_frLeftFixed_frLeftPaper : ⟪frLeftFixed, frLeftPaper⟫_ℂ = -1 := by
  rw [frLeftPaper_eq_neg_frLeftFixed, inner_neg_right, inner_frLeftFixed_self]

/-- Orthonormality of the repaired horizontal basis `(frLeftFixed, frRight)`. -/
theorem orthonormal_frHoriz :
    Orthonormal ℂ (fun b : Bool ↦ if b then frRight else frLeftFixed) := by
  rw [orthonormal_iff_ite]; intro a b; cases a <;> cases b <;> simp

/-- `⟪frCCW, frCCW⟫_ℂ = 1`. -/
theorem inner_frCCW_self : ⟪frCCW, frCCW⟫_ℂ = 1 := by
  rw [frCCW_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_two_mul_self]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_frUp_self, inner_frDown_self, inner_frUp_frDown, inner_frDown_frUp]
  ring_nf; norm_num [Complex.I_sq]

/-- `⟪frCW, frCW⟫_ℂ = 1`. -/
theorem inner_frCW_self : ⟪frCW, frCW⟫_ℂ = 1 := by
  rw [frCW_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_two_mul_self]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_frUp_self, inner_frDown_self, inner_frUp_frDown, inner_frDown_frUp]
  ring_nf; norm_num [Complex.I_sq]

/-- `frCCW` and `frCW` are orthogonal. -/
@[simp] theorem inner_frCCW_frCW : ⟪frCCW, frCW⟫_ℂ = 0 := by
  rw [frCCW_def, frCW_def, inner_smul_left, inner_smul_right]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_frUp_self, inner_frDown_self, inner_frUp_frDown, inner_frDown_frUp]
  ring_nf; norm_num [Complex.I_sq]

/-- `frCW` and `frCCW` are orthogonal. -/
@[simp] theorem inner_frCW_frCCW : ⟪frCW, frCCW⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_frCCW_frCW, map_zero]

/-- `frCCW` has unit norm. -/
@[simp] theorem norm_frCCW : ‖frCCW‖ = 1 := norm_eq_one_of_inner_self inner_frCCW_self
/-- `frCW` has unit norm. -/
@[simp] theorem norm_frCW : ‖frCW‖ = 1 := norm_eq_one_of_inner_self inner_frCW_self

/-- Orthonormality of the circular basis `(frCCW, frCW)`. -/
theorem orthonormal_frCirc : Orthonormal ℂ (fun b : Bool ↦ if b then frCW else frCCW) := by
  rw [orthonormal_iff_ite]; intro a b; cases a <;> cases b <;> simp

/-- First algebraic line for `Ψ_FR` (`L684`) parameterized by `leftVec`. -/
def frQubitStateLine1 (leftVec : QubitSpace 1) : TwoQubitFR :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) • (tmul ℂ frCW frCCW + (1 + Complex.I) • tmul ℂ frCCW leftVec)

/-- Definitional expansion of `frQubitStateLine1`. -/
theorem frQubitStateLine1_def (leftVec : QubitSpace 1) :
    frQubitStateLine1 leftVec =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        (tmul ℂ frCW frCCW + (1 + Complex.I) • tmul ℂ frCCW leftVec) := by rfl

/-- Second algebraic line for `Ψ_FR` (`L687`), independent of `←`. -/
def frQubitStateLine2 : TwoQubitFR :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (tmul ℂ frCCW frCW + tmul ℂ frCW frCCW + Complex.I • tmul ℂ frCCW frCCW)

/-- Definitional expansion of `frQubitStateLine2`. -/
theorem frQubitStateLine2_def :
    frQubitStateLine2 = ((1 / Real.sqrt 3 : ℝ) : ℂ) •
      (tmul ℂ frCCW frCW + tmul ℂ frCW frCCW + Complex.I • tmul ℂ frCCW frCCW) := by rfl

/-- Third algebraic line for `Ψ_FR` (`L690`) parameterized by `leftVec`. -/
def frQubitStateLine3 (leftVec : QubitSpace 1) : TwoQubitFR :=
  ((1 / Real.sqrt 12 : ℝ) : ℂ) •
    ((1 - Complex.I) • tmul ℂ leftVec frCW + (1 + Complex.I) • tmul ℂ frRight frCW +
      ((2 : ℂ) * (1 + Complex.I)) • tmul ℂ leftVec frCCW)

/-- Definitional expansion of `frQubitStateLine3`. -/
theorem frQubitStateLine3_def (leftVec : QubitSpace 1) :
    frQubitStateLine3 leftVec = ((1 / Real.sqrt 12 : ℝ) : ℂ) •
      ((1 - Complex.I) • tmul ℂ leftVec frCW + (1 + Complex.I) • tmul ℂ frRight frCW +
        ((2 : ℂ) * (1 + Complex.I)) • tmul ℂ leftVec frCCW) := by rfl

/-- Fourth algebraic line for `Ψ_FR` (`L693`) parameterized by `leftVec`. -/
def frQubitStateLine4 (leftVec : QubitSpace 1) : TwoQubitFR :=
  ((1 / Real.sqrt 12 : ℝ) : ℂ) •
    ((3 : ℂ) • tmul ℂ leftVec leftVec + Complex.I • tmul ℂ frRight leftVec +
      Complex.I • tmul ℂ leftVec frRight + tmul ℂ frRight frRight)

/-- Definitional expansion of `frQubitStateLine4`. -/
theorem frQubitStateLine4_def (leftVec : QubitSpace 1) :
    frQubitStateLine4 leftVec = ((1 / Real.sqrt 12 : ℝ) : ℂ) •
      ((3 : ℂ) • tmul ℂ leftVec leftVec + Complex.I • tmul ℂ frRight leftVec +
        Complex.I • tmul ℂ leftVec frRight + tmul ℂ frRight frRight) := by rfl

/-- Canonical two-qubit Frauchinger–Renner state `Ψ_FR` (`L687`). -/
def frQubitState : TwoQubitFR := frQubitStateLine2

/-- Definitional expansion of `frQubitState`. -/
theorem frQubitState_def : frQubitState = frQubitStateLine2 := by rfl

private lemma frLeftFixed_mul_add_I :
    (1 + Complex.I) • frLeftFixed = frCW + Complex.I • frCCW := by
  apply qubit1_ext
  · simp only [frLeftFixed_def, frCW_def, frCCW_def, frUp_def, frDown_def, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, frUp_ne_frDown_idx, ↓reduceIte]
    ring
  · simp only [frLeftFixed_def, frCW_def, frCCW_def, frUp_def, frDown_def, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, frUp_ne_frDown_idx.symm, ↓reduceIte]
    ring_nf; rw [Complex.I_sq]; ring

private lemma frCCW_eq_horiz :
    frCCW = (1 / 2 : ℂ) • ((1 + Complex.I) • frRight + (1 - Complex.I) • frLeftFixed) := by
  apply qubit1_ext <;>
    · simp only [frCCW_def, frRight_def, frLeftFixed_def, frUp_def, frDown_def, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, frUp_ne_frDown_idx,
        frUp_ne_frDown_idx.symm, ↓reduceIte]
      ring

private lemma frCW_eq_horiz :
    frCW = (1 / 2 : ℂ) • ((1 - Complex.I) • frRight + (1 + Complex.I) • frLeftFixed) := by
  apply qubit1_ext <;>
    · simp only [frCW_def, frRight_def, frLeftFixed_def, frUp_def, frDown_def, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, frUp_ne_frDown_idx,
        frUp_ne_frDown_idx.symm, ↓reduceIte]
      ring

/-- Repaired reconciliation (`L684 = L687 = L690 = L693`): with `frLeftFixed = (↑ - ↓) / √2`,
all four algebraic lines of `Ψ_FR` represent the exact same vector `frQubitState`. -/
theorem frQubitState_four_forms_eq :
    frQubitStateLine1 frLeftFixed = frQubitState ∧
      frQubitStateLine3 frLeftFixed = frQubitState ∧
      frQubitStateLine4 frLeftFixed = frQubitState := by
  have h12 : frQubitStateLine1 frLeftFixed = frQubitState := by
    rw [frQubitState_def, frQubitStateLine1_def, frQubitStateLine2_def,
      ← tmul_smul, frLeftFixed_mul_add_I, tmul_add, tmul_smul]
    congr 1; abel_nf
  have h32 : frQubitStateLine3 frLeftFixed = frQubitState := by
    rw [frQubitState_def, frQubitStateLine3_def, frQubitStateLine2_def, inv_sqrt_twelve_eq,
      mul_comm ((1 / 2 : ℝ) : ℂ), ← smul_smul]
    congr 1
    have hrhs : tmul ℂ frCCW frCW + tmul ℂ frCW frCCW + Complex.I • tmul ℂ frCCW frCCW =
        tmul ℂ frCCW frCW + tmul ℂ (frCW + Complex.I • frCCW) frCCW := by
      rw [add_tmul, smul_tmul', add_assoc]
    rw [hrhs, ← frLeftFixed_mul_add_I, frCCW_eq_horiz]
    simp only [smul_tmul', add_tmul, smul_add, smul_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    module
  have h43 : frQubitStateLine4 frLeftFixed = frQubitStateLine3 frLeftFixed := by
    rw [frQubitStateLine4_def, frQubitStateLine3_def]
    congr 1
    rw [frCW_eq_horiz, frCCW_eq_horiz]
    simp only [tmul_add, tmul_smul, smul_add, smul_smul]
    have h1 : (1 - Complex.I) * ((1 / 2 : ℂ) * (1 - Complex.I)) = -Complex.I := by
      ring_nf; simp only [Complex.I_sq]; ring
    have h2 : (1 - Complex.I) * ((1 / 2 : ℂ) * (1 + Complex.I)) = 1 := by
      ring_nf; simp only [Complex.I_sq]; ring
    have h3 : (1 + Complex.I) * ((1 / 2 : ℂ) * (1 - Complex.I)) = 1 := by
      ring_nf; simp only [Complex.I_sq]; ring
    have h4 : (1 + Complex.I) * ((1 / 2 : ℂ) * (1 + Complex.I)) = Complex.I := by
      ring_nf; simp only [Complex.I_sq]; ring
    have h5 : (2 : ℂ) * (1 + Complex.I) * ((1 / 2 : ℂ) * (1 + Complex.I)) = 2 * Complex.I := by
      ring_nf; simp only [Complex.I_sq]; ring
    have h6 : (2 : ℂ) * (1 + Complex.I) * ((1 / 2 : ℂ) * (1 - Complex.I)) = 2 := by
      ring_nf; simp only [Complex.I_sq]; ring
    simp only [h1, h2, h3, h4, h5, h6, neg_smul, one_smul]
    module
  exact ⟨h12, h32, h43.trans h32⟩

/-- **Erratum #2 disproof**: with the literal definition `frLeftPaper = (↓ - ↑) / √2` (`L676–677`),
none of lines 1, 3, or 4 equals line 2 (`frQubitState`). -/
theorem erratum_2_frLeftPaper_discrepancies :
    frQubitStateLine1 frLeftPaper ≠ frQubitStateLine2 ∧
      frQubitStateLine3 frLeftPaper ≠ frQubitStateLine2 ∧
      frQubitStateLine4 frLeftPaper ≠ frQubitStateLine2 := by
  obtain ⟨h12, h32, h42⟩ := frQubitState_four_forms_eq
  rw [frQubitState_def] at h12 h32 h42
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs12 : (0 : ℝ) < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hin := congrArg (fun v : TwoQubitFR ↦ ⟪tmul ℂ frCCW frLeftFixed, v⟫_ℂ) heq
    rw [← h12] at hin
    simp only [frQubitStateLine1_def, inner_smul_right, inner_add_right, inner_tmul,
      inner_frCCW_frCW, inner_frCCW_self, inner_frLeftFixed_frLeftPaper, inner_frLeftFixed_self,
      zero_mul, zero_add] at hin
    have hre := congrArg Complex.re hin
    simp at hre
    linarith [one_div_pos.mpr hs3]
  · intro heq
    have hin := congrArg (fun v : TwoQubitFR ↦ ⟪tmul ℂ frLeftFixed frCCW, v⟫_ℂ) heq
    rw [← h32] at hin
    simp only [frQubitStateLine3_def, inner_smul_right, inner_add_right, inner_tmul,
      inner_frLeftFixed_frLeftPaper, inner_frLeftFixed_frRight, inner_frLeftFixed_self,
      inner_frCCW_frCW, inner_frCCW_self, mul_zero, add_zero, zero_add] at hin
    have hre := congrArg Complex.re hin
    simp at hre
    linarith [one_div_pos.mpr hs12]
  · intro heq
    have hin := congrArg (fun v : TwoQubitFR ↦ ⟪tmul ℂ frRight frLeftFixed, v⟫_ℂ) heq
    rw [← h42] at hin
    simp only [frQubitStateLine4_def, inner_smul_right, inner_add_right, inner_tmul,
      inner_frRight_frLeftFixed, inner_frRight_frLeftPaper, inner_frRight_self,
      inner_frLeftFixed_frLeftPaper, inner_frLeftFixed_frRight, inner_frLeftFixed_self, zero_mul,
      mul_zero, add_zero, zero_add] at hin
    have him := congrArg Complex.im hin
    simp at him
    linarith [one_div_pos.mpr hs12]

/-- `frQubitState` is normalized: `‖frQubitState‖ = 1`. -/
@[simp] theorem norm_frQubitState : ‖frQubitState‖ = 1 := by
  apply norm_eq_one_of_inner_self
  rw [frQubitState_def, frQubitStateLine2_def, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, inv_sqrt_three_mul_self]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_tmul, inner_frCCW_self, inner_frCW_self, inner_frCCW_frCW, inner_frCW_frCCW]
  ring_nf; norm_num [Complex.I_sq]

/-- `frQubitState` satisfies `IsNormalizedState`. -/
theorem isNormalizedState_frQubitState : IsNormalizedState frQubitState := norm_frQubitState

/-! ### 2. Qubit Frauchinger–Renner Overlaps, Union Bound, and No-Go Theorem -/

/-- `⟪→ ⊗ ↺, Ψ_FR⟫ = 0`: measuring `→` on particle 1 forces `↻` on particle 2 (`L697–699`). -/
theorem inner_frRight_frCCW_frQubitState : ⟪tmul ℂ frRight frCCW, frQubitState⟫_ℂ = 0 := by
  rw [← frQubitState_four_forms_eq.2.1, frQubitStateLine3_def, inner_smul_right]
  simp only [inner_add_right, inner_smul_right, inner_tmul, inner_frRight_frLeftFixed,
    inner_frCCW_frCW, mul_zero, zero_mul, add_zero]

/-- `⟪↻ ⊗ ↻, Ψ_FR⟫ = 0`: measuring `↻` on particle 2 forces `↺` on particle 1 (`L699–701`). -/
theorem inner_frCW_frCW_frQubitState : ⟪tmul ℂ frCW frCW, frQubitState⟫_ℂ = 0 := by
  rw [frQubitState_def, frQubitStateLine2_def, inner_smul_right]
  simp only [inner_add_right, inner_smul_right, inner_tmul, inner_frCW_frCCW, inner_frCW_self,
    zero_mul, mul_zero, add_zero]

/-- `⟪↺ ⊗ →, Ψ_FR⟫ = 0`: measuring `↺` on particle 1 forces `←` on particle 2 (`L701–703`). -/
theorem inner_frCCW_frRight_frQubitState : ⟪tmul ℂ frCCW frRight, frQubitState⟫_ℂ = 0 := by
  rw [← frQubitState_four_forms_eq.1, frQubitStateLine1_def, inner_smul_right]
  simp only [inner_add_right, inner_smul_right, inner_tmul, inner_frCCW_frCW,
    inner_frRight_frLeftFixed, zero_mul, mul_zero, add_zero]

/-- Overlap `⟪→ ⊗ →, Ψ_FR⟫ = 1 / √12` (`L708`). -/
theorem inner_frRight_frRight_frQubitState :
    ⟪tmul ℂ frRight frRight, frQubitState⟫_ℂ = ((1 / Real.sqrt 12 : ℝ) : ℂ) := by
  rw [← frQubitState_four_forms_eq.2.2, frQubitStateLine4_def, inner_smul_right]
  simp only [inner_add_right, inner_smul_right, inner_tmul, inner_frRight_frLeftFixed,
    inner_frRight_self, mul_zero, add_zero, zero_add, mul_one]

/-- Born probability `|⟪→ ⊗ →, Ψ_FR⟫|^2 = 1 / 12` (`L708`). -/
theorem prob_frRight_frRight_frQubitState :
    ‖⟪tmul ℂ frRight frRight, frQubitState⟫_ℂ‖ ^ 2 = (1 / 12 : ℝ) := by
  rw [inner_frRight_frRight_frQubitState, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- Born probability `|⟪→ ⊗ ↺, Ψ_FR⟫|^2 = 0`. -/
theorem prob_frRight_frCCW_frQubitState :
    ‖⟪tmul ℂ frRight frCCW, frQubitState⟫_ℂ‖ ^ 2 = 0 := by
  simp [inner_frRight_frCCW_frQubitState]

/-- Born probability `|⟪↻ ⊗ ↻, Ψ_FR⟫|^2 = 0`. -/
theorem prob_frCW_frCW_frQubitState : ‖⟪tmul ℂ frCW frCW, frQubitState⟫_ℂ‖ ^ 2 = 0 := by
  simp [inner_frCW_frCW_frQubitState]

/-- Born probability `|⟪↺ ⊗ →, Ψ_FR⟫|^2 = 0`. -/
theorem prob_frCCW_frRight_frQubitState :
    ‖⟪tmul ℂ frCCW frRight, frQubitState⟫_ℂ‖ ^ 2 = 0 := by
  simp [inner_frCCW_frRight_frQubitState]

/-- General four-event union bound on any measure space `(Ω, μ)`:
`μ {A0 ∧ B0} ≤ μ {A0 ∧ ¬B1} + μ {¬A1 ∧ B1} + μ {A1 ∧ B0}`. -/
theorem union_bound_four_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A0 A1 B0 B1 : Ω → Prop) :
    μ {ω | A0 ω ∧ B0 ω} ≤
      μ {ω | A0 ω ∧ ¬B1 ω} + μ {ω | ¬A1 ω ∧ B1 ω} + μ {ω | A1 ω ∧ B0 ω} := by
  have hsub : {ω | A0 ω ∧ B0 ω} ⊆
      ({ω | A0 ω ∧ ¬B1 ω} ∪ {ω | ¬A1 ω ∧ B1 ω}) ∪ {ω | A1 ω ∧ B0 ω} := by
    intro ω ⟨hA0, hB0⟩
    by_cases hB1 : B1 ω
    · by_cases hA1 : A1 ω
      · exact Or.inr ⟨hA1, hB0⟩
      · exact Or.inl (Or.inr ⟨hA1, hB1⟩)
    · exact Or.inl (Or.inl ⟨hA0, hB1⟩)
  calc μ {ω | A0 ω ∧ B0 ω}
      ≤ μ (({ω | A0 ω ∧ ¬B1 ω} ∪ {ω | ¬A1 ω ∧ B1 ω}) ∪ {ω | A1 ω ∧ B0 ω}) := measure_mono hsub
    _ ≤ μ ({ω | A0 ω ∧ ¬B1 ω} ∪ {ω | ¬A1 ω ∧ B1 ω}) + μ {ω | A1 ω ∧ B0 ω} :=
        measure_union_le _ _
    _ ≤ (μ {ω | A0 ω ∧ ¬B1 ω} + μ {ω | ¬A1 ω ∧ B1 ω}) + μ {ω | A1 ω ∧ B0 ω} :=
        add_le_add (measure_union_le _ _) le_rfl

/-- Real-valued four-event union bound on any finite measure space `(Ω, μ)`. -/
theorem union_bound_four_events_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A0 A1 B0 B1 : Ω → Prop) :
    μ.real {ω | A0 ω ∧ B0 ω} ≤
      μ.real {ω | A0 ω ∧ ¬B1 ω} + μ.real {ω | ¬A1 ω ∧ B1 ω} + μ.real {ω | A1 ω ∧ B0 ω} := by
  have h := union_bound_four_events μ A0 A1 B0 B1
  have h1 : μ {ω | A0 ω ∧ ¬B1 ω} ≠ ⊤ := measure_ne_top μ _
  have h2 : μ {ω | ¬A1 ω ∧ B1 ω} ≠ ⊤ := measure_ne_top μ _
  have h3 : μ {ω | A1 ω ∧ B0 ω} ≠ ⊤ := measure_ne_top μ _
  have h12 : μ {ω | A0 ω ∧ ¬B1 ω} + μ {ω | ¬A1 ω ∧ B1 ω} ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  have h123 := ENNReal.add_ne_top.mpr ⟨h12, h3⟩
  have hr := (ENNReal.toReal_le_toReal (measure_ne_top μ _) h123).mpr h
  rwa [ENNReal.toReal_add h12 h3, ENNReal.toReal_add h1 h2] at hr

/-- **Qubit Frauchinger–Renner no-go theorem**: no measure space can simultaneously assign
`(0, 0, 0, 1/12)` to the four Hardy/Frauchinger–Renner events. -/
theorem qubitFR_no_joint_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A0 A1 B0 B1 : Ω → Prop) (h1 : μ {ω | A0 ω ∧ ¬B1 ω} = 0)
    (h2 : μ {ω | ¬A1 ω ∧ B1 ω} = 0) (h3 : μ {ω | A1 ω ∧ B0 ω} = 0)
    (h4 : μ {ω | A0 ω ∧ B0 ω} = (1 / 12 : ℝ≥0∞)) : False := by
  have hle := union_bound_four_events μ A0 A1 B0 B1
  rw [h1, h2, h3, h4, add_zero, add_zero] at hle
  exact absurd hle (by norm_num)

/-- **Qubit Frauchinger–Renner quantum-vs-classical no-go theorem**: no finite measure (in
particular no probability space) can reproduce all four Born probabilities of `frQubitState`. -/
theorem qubitFR_quantum_vs_classical_no_go {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A0 A1 B0 B1 : Ω → Prop)
    (h1 : μ.real {ω | A0 ω ∧ ¬B1 ω} = ‖⟪tmul ℂ frRight frCCW, frQubitState⟫_ℂ‖ ^ 2)
    (h2 : μ.real {ω | ¬A1 ω ∧ B1 ω} = ‖⟪tmul ℂ frCW frCW, frQubitState⟫_ℂ‖ ^ 2)
    (h3 : μ.real {ω | A1 ω ∧ B0 ω} = ‖⟪tmul ℂ frCCW frRight, frQubitState⟫_ℂ‖ ^ 2)
    (h4 : μ.real {ω | A0 ω ∧ B0 ω} = ‖⟪tmul ℂ frRight frRight, frQubitState⟫_ℂ‖ ^ 2) : False := by
  have hle := union_bound_four_events_real μ A0 A1 B0 B1
  rw [h1, h2, h3, h4, prob_frRight_frCCW_frQubitState, prob_frCW_frCW_frQubitState,
    prob_frCCW_frRight_frQubitState, prob_frRight_frRight_frQubitState] at hle
  linarith

/-! ### 3. Two-Box Tensor Space, Box FR States, and Half-Interval Projectors -/

/-- Two-particle box Hilbert space `BoxHilbert ⊗̂ BoxHilbert`. -/
abbrev TwoBoxTensor : Type := HilbertTensor ℂ BoxHilbert BoxHilbert

/-- Product Lebesgue measure on `[-π/2, π/2] × [-π/2, π/2]`. -/
abbrev twoBoxMeasure : Measure (ℝ × ℝ) := boxMeasure.prod boxMeasure

/-- Canonical Fubini unitary `TwoBoxTensor ≃ₗᵢ[ℂ] Lp ℂ 2 twoBoxMeasure`. -/
def twoBoxFubini : TwoBoxTensor ≃ₗᵢ[ℂ] Lp ℂ 2 twoBoxMeasure :=
  HilbertTensor.fubiniIsometry ℂ boxMeasure boxMeasure

/-- Definitional expansion of `twoBoxFubini`. -/
theorem twoBoxFubini_def :
    twoBoxFubini = HilbertTensor.fubiniIsometry ℂ boxMeasure boxMeasure := by rfl

/-- Tensor product `A ⊗ B` of bounded operators on `TwoBoxTensor`. -/
def twoBoxOp (A B : BoxHilbert →L[ℂ] BoxHilbert) : TwoBoxTensor →L[ℂ] TwoBoxTensor :=
  HilbertTensor.mapL A B

/-- Definitional expansion of `twoBoxOp`. -/
theorem twoBoxOp_def (A B : BoxHilbert →L[ℂ] BoxHilbert) :
    twoBoxOp A B = HilbertTensor.mapL A B := by rfl

/-- Action of `twoBoxOp A B` on completed pure tensors. -/
@[simp] theorem twoBoxOp_tmul (A B : BoxHilbert →L[ℂ] BoxHilbert) (φ ψ : BoxHilbert) :
    twoBoxOp A B (tmul ℂ φ ψ) = tmul ℂ (A φ) (B ψ) := mapL_tmul A B φ ψ

/-- `twoBoxOp` preserves self-adjointness. -/
theorem isSelfAdjoint_twoBoxOp {A B : BoxHilbert →L[ℂ] BoxHilbert}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : IsSelfAdjoint (twoBoxOp A B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', twoBoxOp_def, adjoint_mapL,
    hA.adjoint_eq, hB.adjoint_eq]

/-- Factor operators on distinct particles commute in `TwoBoxTensor` (`L792–793`). -/
theorem twoBoxOp_commute_factors (A B : BoxHilbert →L[ℂ] BoxHilbert) :
    twoBoxOp A (.id ℂ BoxHilbert) ∘L twoBoxOp (.id ℂ BoxHilbert) B =
      twoBoxOp (.id ℂ BoxHilbert) B ∘L twoBoxOp A (.id ℂ BoxHilbert) := by
  rw [twoBoxOp_def, twoBoxOp_def, ← mapL_comp, ← mapL_comp]; simp

/-- Box state `|f⟩ = (|g⟩ + i |e⟩) / √2` (`L722`). -/
def frBoxF : BoxHilbert :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + Complex.I • excitedState)

/-- Definitional expansion of `frBoxF`. -/
theorem frBoxF_def :
    frBoxF = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + Complex.I • excitedState) := by rfl

/-- Box state `|b⟩ = (|g⟩ - i |e⟩) / √2` (`L722–723`). -/
def frBoxB : BoxHilbert :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState - Complex.I • excitedState)

/-- Definitional expansion of `frBoxB`. -/
theorem frBoxB_def :
    frBoxB = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState - Complex.I • excitedState) := by rfl

private lemma inner_groundState_self : ⟪groundState, groundState⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_groundState]; simp

private lemma inner_excitedState_self : ⟪excitedState, excitedState⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_excitedState]; simp

private lemma inner_excitedState_groundState : ⟪excitedState, groundState⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_groundState_excitedState, map_zero]

private lemma inner_frBox_pair (a b : ℂ) :
    ⟪((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + a • excitedState),
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + b • excitedState)⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * (1 + starRingEnd ℂ a * b) := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, inv_sqrt_two_mul_self]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_groundState_self, inner_excitedState_self, inner_groundState_excitedState,
    inner_excitedState_groundState]
  ring

/-- `⟪frBoxF, frBoxF⟫_ℂ = 1`. -/
theorem inner_frBoxF_self : ⟪frBoxF, frBoxF⟫_ℂ = 1 := by
  rw [frBoxF_def, inner_frBox_pair]; norm_num [Complex.I_sq]

/-- `⟪frBoxB, frBoxB⟫_ℂ = 1`. -/
theorem inner_frBoxB_self : ⟪frBoxB, frBoxB⟫_ℂ = 1 := by
  rw [frBoxB_def, sub_eq_add_neg, ← neg_smul, inner_frBox_pair]; norm_num [Complex.I_sq]

/-- `frBoxF` and `frBoxB` are orthogonal. -/
@[simp] theorem inner_frBoxF_frBoxB : ⟪frBoxF, frBoxB⟫_ℂ = 0 := by
  rw [frBoxF_def, frBoxB_def, sub_eq_add_neg, ← neg_smul, inner_frBox_pair]
  norm_num [Complex.I_sq]

/-- `frBoxB` and `frBoxF` are orthogonal. -/
@[simp] theorem inner_frBoxB_frBoxF : ⟪frBoxB, frBoxF⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_frBoxF_frBoxB, map_zero]

/-- `frBoxF` has unit norm. -/
@[simp] theorem norm_frBoxF : ‖frBoxF‖ = 1 := norm_eq_one_of_inner_self inner_frBoxF_self
/-- `frBoxB` has unit norm. -/
@[simp] theorem norm_frBoxB : ‖frBoxB‖ = 1 := norm_eq_one_of_inner_self inner_frBoxB_self

/-- Orthonormality of the box states `(frBoxF, frBoxB)`. -/
theorem orthonormal_frBox : Orthonormal ℂ (fun b : Bool ↦ if b then frBoxB else frBoxF) := by
  rw [orthonormal_iff_ite]; intro a b; cases a <;> cases b <;> simp

private lemma cexp_pos_phase (m t : ℝ) :
    Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ)) =
      (Real.cos (3 / (2 * m) * t) : ℂ) + Complex.I * (Real.sin (3 / (2 * m) * t) : ℂ) := by
  rw [show Complex.I * ((3 / (2 * m)) * t : ℂ) = ((3 / (2 * m) * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I]
  ring

private lemma cexp_neg_phase (m t : ℝ) :
    Complex.exp (-Complex.I * ((3 / (2 * m)) * t : ℂ)) =
      (Real.cos (3 / (2 * m) * t) : ℂ) - Complex.I * (Real.sin (3 / (2 * m) * t) : ℂ) := by
  rw [show -Complex.I * ((3 / (2 * m)) * t : ℂ) = ((-(3 / (2 * m) * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma inner_frBox_pair_sigmaAtWith {m : ℝ} (hm : m ≠ 0) (t : ℝ) (a b : ℂ) :
    ⟪((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + a • excitedState),
      sigmaAtWith m t (((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + b • excitedState))⟫_ℂ =
      ((8 / (3 * Real.pi) : ℝ) : ℂ) * (1 / 2 : ℂ) *
        (b * ((Real.cos (3 / (2 * m) * t) : ℂ) +
            Complex.I * (Real.sin (3 / (2 * m) * t) : ℂ)) +
         starRingEnd ℂ a * ((Real.cos (3 / (2 * m) * t) : ℂ) -
            Complex.I * (Real.sin (3 / (2 * m) * t) : ℂ))) := by
  rw [map_smul, map_add, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, inv_sqrt_two_mul_self]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_groundState_sigmaAtWith_groundState, inner_excitedState_sigmaAtWith_excitedState,
    inner_groundState_sigmaAtWith_excitedState hm,
    inner_excitedState_sigmaAtWith_groundState hm, cexp_pos_phase, cexp_neg_phase]
  push_cast; ring

/-- Diagonal matrix element `⟪f, σ_t f⟫ = -(8/(3π)) sin(3 t / (2m))`. -/
theorem inner_frBoxF_sigmaAtWith_frBoxF {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪frBoxF, sigmaAtWith m t frBoxF⟫_ℂ =
      ((-(8 / (3 * Real.pi)) * Real.sin (3 / (2 * m) * t) : ℝ) : ℂ) := by
  rw [frBoxF_def, inner_frBox_pair_sigmaAtWith hm]
  simp only [Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Diagonal matrix element `⟪b, σ_t b⟫ = (8/(3π)) sin(3 t / (2m))`. -/
theorem inner_frBoxB_sigmaAtWith_frBoxB {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪frBoxB, sigmaAtWith m t frBoxB⟫_ℂ =
      ((8 / (3 * Real.pi) * Real.sin (3 / (2 * m) * t) : ℝ) : ℂ) := by
  rw [frBoxB_def, sub_eq_add_neg, ← neg_smul, inner_frBox_pair_sigmaAtWith hm]
  simp only [map_neg, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Off-diagonal matrix element `⟪f, σ_t b⟫ = -i (8/(3π)) cos(3 t / (2m))`. -/
theorem inner_frBoxF_sigmaAtWith_frBoxB {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪frBoxF, sigmaAtWith m t frBoxB⟫_ℂ =
      -Complex.I * ((8 / (3 * Real.pi) * Real.cos (3 / (2 * m) * t) : ℝ) : ℂ) := by
  rw [frBoxF_def, frBoxB_def, sub_eq_add_neg, ← neg_smul, inner_frBox_pair_sigmaAtWith hm]
  simp only [Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Off-diagonal matrix element `⟪b, σ_t f⟫ = i (8/(3π)) cos(3 t / (2m))`. -/
theorem inner_frBoxB_sigmaAtWith_frBoxF {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪frBoxB, sigmaAtWith m t frBoxF⟫_ℂ =
      Complex.I * ((8 / (3 * Real.pi) * Real.cos (3 / (2 * m) * t) : ℝ) : ℂ) := by
  rw [frBoxB_def, frBoxF_def, sub_eq_add_neg, ← neg_smul, inner_frBox_pair_sigmaAtWith hm]
  simp only [map_neg, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Right half-interval projector `P⁺_t = (1 + σ_t) / 2` (`L729`). -/
def halfProjPosWith (m t : ℝ) : BoxHilbert →L[ℂ] BoxHilbert :=
  (1 / 2 : ℂ) • (.id ℂ BoxHilbert + sigmaAtWith m t)

/-- Definitional expansion of `halfProjPosWith`. -/
theorem halfProjPosWith_def (m t : ℝ) :
    halfProjPosWith m t = (1 / 2 : ℂ) • (.id ℂ BoxHilbert + sigmaAtWith m t) := by rfl

/-- Pointwise evaluation of `halfProjPosWith`. -/
@[simp] theorem halfProjPosWith_apply (m t : ℝ) (ψ : BoxHilbert) :
    halfProjPosWith m t ψ = (1 / 2 : ℂ) • (ψ + sigmaAtWith m t ψ) := by rfl

/-- Left half-interval projector `P⁻_t = (1 - σ_t) / 2` (`L729`). -/
def halfProjNegWith (m t : ℝ) : BoxHilbert →L[ℂ] BoxHilbert :=
  (1 / 2 : ℂ) • (.id ℂ BoxHilbert - sigmaAtWith m t)

/-- Definitional expansion of `halfProjNegWith`. -/
theorem halfProjNegWith_def (m t : ℝ) :
    halfProjNegWith m t = (1 / 2 : ℂ) • (.id ℂ BoxHilbert - sigmaAtWith m t) := by rfl

/-- Pointwise evaluation of `halfProjNegWith`. -/
@[simp] theorem halfProjNegWith_apply (m t : ℝ) (ψ : BoxHilbert) :
    halfProjNegWith m t ψ = (1 / 2 : ℂ) • (ψ - sigmaAtWith m t ψ) := by rfl

/-- `halfProjPosWith m t` is self-adjoint. -/
theorem isSelfAdjoint_halfProjPosWith (m t : ℝ) : IsSelfAdjoint (halfProjPosWith m t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  have hsym := (isSelfAdjoint_sigmaAtWith m t).isSymmetric φ ψ
  simp only [ContinuousLinearMap.coe_coe] at hsym
  change ⟪halfProjPosWith m t φ, ψ⟫_ℂ = ⟪φ, halfProjPosWith m t ψ⟫_ℂ
  simp only [halfProjPosWith_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, hsym]
  rw [map_div₀, map_one, map_ofNat]

/-- `halfProjNegWith m t` is self-adjoint. -/
theorem isSelfAdjoint_halfProjNegWith (m t : ℝ) : IsSelfAdjoint (halfProjNegWith m t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  have hsym := (isSelfAdjoint_sigmaAtWith m t).isSymmetric φ ψ
  simp only [ContinuousLinearMap.coe_coe] at hsym
  change ⟪halfProjNegWith m t φ, ψ⟫_ℂ = ⟪φ, halfProjNegWith m t ψ⟫_ℂ
  simp only [halfProjNegWith_apply, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, hsym]
  rw [map_div₀, map_one, map_ofNat]

/-- Idempotence `(P⁺_t)² = P⁺_t`. -/
@[simp] theorem halfProjPosWith_comp_self (m t : ℝ) :
    halfProjPosWith m t ∘L halfProjPosWith m t = halfProjPosWith m t := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h2 : sigmaAtWith m t (sigmaAtWith m t ψ) = ψ :=
    DFunLike.congr_fun (sigmaAtWith_comp_sigmaAtWith m t) ψ
  simp only [ContinuousLinearMap.comp_apply, halfProjPosWith_apply, map_smul, map_add, h2]
  rw [← smul_add, show (ψ + sigmaAtWith m t ψ) + (sigmaAtWith m t ψ + ψ) =
      (2 : ℂ) • (ψ + sigmaAtWith m t ψ) by rw [two_smul]; abel_nf,
    smul_smul, smul_smul]
  norm_num

/-- Idempotence `(P⁻_t)² = P⁻_t`. -/
@[simp] theorem halfProjNegWith_comp_self (m t : ℝ) :
    halfProjNegWith m t ∘L halfProjNegWith m t = halfProjNegWith m t := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h2 : sigmaAtWith m t (sigmaAtWith m t ψ) = ψ :=
    DFunLike.congr_fun (sigmaAtWith_comp_sigmaAtWith m t) ψ
  simp only [ContinuousLinearMap.comp_apply, halfProjNegWith_apply, map_smul, map_sub, h2]
  rw [← smul_sub, show (ψ - sigmaAtWith m t ψ) - (sigmaAtWith m t ψ - ψ) =
      (2 : ℂ) • (ψ - sigmaAtWith m t ψ) by rw [two_smul]; abel_nf,
    smul_smul, smul_smul]
  norm_num

/-- Mutual orthogonality `P⁺_t ∘ P⁻_t = 0`. -/
@[simp] theorem halfProjPosWith_comp_halfProjNegWith (m t : ℝ) :
    halfProjPosWith m t ∘L halfProjNegWith m t = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h2 : sigmaAtWith m t (sigmaAtWith m t ψ) = ψ :=
    DFunLike.congr_fun (sigmaAtWith_comp_sigmaAtWith m t) ψ
  simp only [ContinuousLinearMap.comp_apply, halfProjPosWith_apply, halfProjNegWith_apply,
    map_smul, map_sub, h2, zero_apply]
  module

/-- Mutual orthogonality `P⁻_t ∘ P⁺_t = 0`. -/
@[simp] theorem halfProjNegWith_comp_halfProjPosWith (m t : ℝ) :
    halfProjNegWith m t ∘L halfProjPosWith m t = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h2 : sigmaAtWith m t (sigmaAtWith m t ψ) = ψ :=
    DFunLike.congr_fun (sigmaAtWith_comp_sigmaAtWith m t) ψ
  simp only [ContinuousLinearMap.comp_apply, halfProjPosWith_apply, halfProjNegWith_apply,
    map_smul, map_add, h2, zero_apply]
  module

/-- Resolution of the identity `P⁺_t + P⁻_t = I`. -/
theorem halfProjPosWith_add_halfProjNegWith (m t : ℝ) :
    halfProjPosWith m t + halfProjNegWith m t = .id ℂ BoxHilbert := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [add_apply, halfProjPosWith_apply, halfProjNegWith_apply, ContinuousLinearMap.id_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ ψ, smul_smul]; norm_num

/-- Difference identity `P⁺_t - P⁻_t = σ_t`. -/
theorem halfProjPosWith_sub_halfProjNegWith (m t : ℝ) :
    halfProjPosWith m t - halfProjNegWith m t = sigmaAtWith m t := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [sub_apply, halfProjPosWith_apply, halfProjNegWith_apply]
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ (sigmaAtWith m t ψ), smul_smul]; norm_num

/-- Two-box Frauchinger–Renner state `Ψ_FR = (f ⊗ b + b ⊗ f + i f ⊗ f) / √3` (`L733`). -/
def frBoxState : TwoBoxTensor :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (tmul ℂ frBoxF frBoxB + tmul ℂ frBoxB frBoxF + Complex.I • tmul ℂ frBoxF frBoxF)

/-- Definitional expansion of `frBoxState`. -/
theorem frBoxState_def :
    frBoxState = ((1 / Real.sqrt 3 : ℝ) : ℂ) •
      (tmul ℂ frBoxF frBoxB + tmul ℂ frBoxB frBoxF + Complex.I • tmul ℂ frBoxF frBoxF) := by rfl

/-- `frBoxState` is normalized: `‖frBoxState‖ = 1`. -/
@[simp] theorem norm_frBoxState : ‖frBoxState‖ = 1 := by
  apply norm_eq_one_of_inner_self
  rw [frBoxState_def, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_three_mul_self]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_tmul, inner_frBoxF_self, inner_frBoxB_self, inner_frBoxF_frBoxB, inner_frBoxB_frBoxF]
  ring_nf; norm_num [Complex.I_sq]

/-- `frBoxState` satisfies `IsNormalizedState`. -/
theorem isNormalizedState_frBoxState : IsNormalizedState frBoxState := norm_frBoxState

/-- Coordinate wavefunction `f(x) = (g(x) + i e(x)) / √2` (`L722`). -/
def frBoxFWavefun (x : ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (groundWavefun x + Complex.I * excitedWavefun x)

/-- Pointwise evaluation of `frBoxFWavefun`. -/
@[simp] theorem frBoxFWavefun_apply (x : ℝ) :
    frBoxFWavefun x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (groundWavefun x + Complex.I * excitedWavefun x) := by rfl

/-- Coordinate wavefunction `b(x) = (g(x) - i e(x)) / √2` (`L722–723`). -/
def frBoxBWavefun (x : ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (groundWavefun x - Complex.I * excitedWavefun x)

/-- Pointwise evaluation of `frBoxBWavefun`. -/
@[simp] theorem frBoxBWavefun_apply (x : ℝ) :
    frBoxBWavefun x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (groundWavefun x - Complex.I * excitedWavefun x) := by rfl

/-- Two-particle coordinate wavefunction `Ψ_FR(x, y) = (f(x)b(y) + b(x)f(y) + i f(x)f(y)) / √3`
(`L733`). -/
def frBoxStateWavefun (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) *
    (frBoxFWavefun p.1 * frBoxBWavefun p.2 + frBoxBWavefun p.1 * frBoxFWavefun p.2 +
      Complex.I * (frBoxFWavefun p.1 * frBoxFWavefun p.2))

/-- Pointwise evaluation of `frBoxStateWavefun`. -/
@[simp] theorem frBoxStateWavefun_apply (p : ℝ × ℝ) :
    frBoxStateWavefun p = ((1 / Real.sqrt 3 : ℝ) : ℂ) *
      (frBoxFWavefun p.1 * frBoxBWavefun p.2 + frBoxBWavefun p.1 * frBoxFWavefun p.2 +
        Complex.I * (frBoxFWavefun p.1 * frBoxFWavefun p.2)) := by rfl

private lemma frBoxF_ae : ⇑frBoxF =ᵐ[boxMeasure] frBoxFWavefun := by
  have h1 := Lp.coeFn_smul ((1 / Real.sqrt 2 : ℝ) : ℂ) (groundState + Complex.I • excitedState)
  have h2 := Lp.coeFn_add groundState (Complex.I • excitedState)
  have h3 := Lp.coeFn_smul Complex.I excitedState
  filter_upwards [h1, h2, h3, groundState_ae, excitedState_ae] with x hx1 hx2 hx3 hxg hxe
  change ⇑(((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState + Complex.I • excitedState)) x = _
  rw [hx1, Pi.smul_apply, hx2, Pi.add_apply, hx3, Pi.smul_apply, hxg, hxe, smul_eq_mul,
    smul_eq_mul, frBoxFWavefun_apply]

private lemma frBoxB_ae : ⇑frBoxB =ᵐ[boxMeasure] frBoxBWavefun := by
  have h1 := Lp.coeFn_smul ((1 / Real.sqrt 2 : ℝ) : ℂ) (groundState - Complex.I • excitedState)
  have h2 := Lp.coeFn_sub groundState (Complex.I • excitedState)
  have h3 := Lp.coeFn_smul Complex.I excitedState
  filter_upwards [h1, h2, h3, groundState_ae, excitedState_ae] with x hx1 hx2 hx3 hxg hxe
  change ⇑(((1 / Real.sqrt 2 : ℝ) : ℂ) • (groundState - Complex.I • excitedState)) x = _
  rw [hx1, Pi.smul_apply, hx2, Pi.sub_apply, hx3, Pi.smul_apply, hxg, hxe, smul_eq_mul,
    smul_eq_mul, frBoxBWavefun_apply]

/-- The Fubini $L^2$ image of `frBoxState` coincides almost everywhere with `frBoxStateWavefun`
(`L733`). -/
theorem coeFn_twoBoxFubini_frBoxState :
    ⇑(twoBoxFubini frBoxState) =ᵐ[twoBoxMeasure] frBoxStateWavefun := by
  rw [twoBoxFubini_def, frBoxState_def, map_smul, map_add, map_add, map_smul,
    fubiniIsometry_tmul, fubiniIsometry_tmul, fubiniIsometry_tmul]
  have hs := Lp.coeFn_smul ((1 / Real.sqrt 3 : ℝ) : ℂ)
    (Lp.prodMul frBoxF frBoxB + Lp.prodMul frBoxB frBoxF + Complex.I • Lp.prodMul frBoxF frBoxF)
  have ha1 := Lp.coeFn_add (Lp.prodMul frBoxF frBoxB + Lp.prodMul frBoxB frBoxF)
    (Complex.I • Lp.prodMul frBoxF frBoxF)
  have ha2 := Lp.coeFn_add (Lp.prodMul frBoxF frBoxB) (Lp.prodMul frBoxB frBoxF)
  have hsi := Lp.coeFn_smul Complex.I (Lp.prodMul frBoxF frBoxF)
  have hf1 := TauCeti.ae_of_ae_fst (β := ℝ) (ν := boxMeasure) frBoxF_ae
  have hb1 := TauCeti.ae_of_ae_fst (β := ℝ) (ν := boxMeasure) frBoxB_ae
  have hf2 := TauCeti.ae_of_ae_snd (α := ℝ) (μ := boxMeasure) frBoxF_ae
  have hb2 := TauCeti.ae_of_ae_snd (α := ℝ) (μ := boxMeasure) frBoxB_ae
  filter_upwards [hs, ha1, ha2, hsi, Lp.coeFn_prodMul frBoxF frBoxB,
    Lp.coeFn_prodMul frBoxB frBoxF, Lp.coeFn_prodMul frBoxF frBoxF, hf1, hb1, hf2, hb2] with
    p hhs hha1 hha2 hhsi hpfb hpbf hpff hpf1 hpb1 hpf2 hpb2
  rw [hhs, Pi.smul_apply, hha1, Pi.add_apply, hha2, Pi.add_apply, hhsi, Pi.smul_apply,
    hpfb, hpbf, hpff, hpf1, hpb1, hpf2, hpb2, smul_eq_mul, smul_eq_mul, frBoxStateWavefun_apply]

/-! ### 4. Exact Box Expectations, Repaired Correlations, and Errata #1 & #3 -/

private lemma inner_frBoxState_twoBoxOp_expand (A B : BoxHilbert →L[ℂ] BoxHilbert) :
    ⟪frBoxState, twoBoxOp A B frBoxState⟫_ℂ = ((1 / 3 : ℝ) : ℂ) *
      (⟪frBoxF, A frBoxF⟫_ℂ * ⟪frBoxB, B frBoxB⟫_ℂ +
       ⟪frBoxF, A frBoxB⟫_ℂ * ⟪frBoxB, B frBoxF⟫_ℂ +
       Complex.I * ⟪frBoxF, A frBoxF⟫_ℂ * ⟪frBoxB, B frBoxF⟫_ℂ +
       ⟪frBoxB, A frBoxF⟫_ℂ * ⟪frBoxF, B frBoxB⟫_ℂ +
       ⟪frBoxB, A frBoxB⟫_ℂ * ⟪frBoxF, B frBoxF⟫_ℂ +
       Complex.I * ⟪frBoxB, A frBoxF⟫_ℂ * ⟪frBoxF, B frBoxF⟫_ℂ -
       Complex.I * ⟪frBoxF, A frBoxF⟫_ℂ * ⟪frBoxF, B frBoxB⟫_ℂ -
       Complex.I * ⟪frBoxF, A frBoxB⟫_ℂ * ⟪frBoxF, B frBoxF⟫_ℂ +
       ⟪frBoxF, A frBoxF⟫_ℂ * ⟪frBoxF, B frBoxF⟫_ℂ) := by
  rw [frBoxState_def, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, inv_sqrt_three_mul_self]
  congr 1
  simp only [map_add, map_smul, twoBoxOp_tmul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_I, inner_tmul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Exact single-particle time-`t` expectation on the first box:
`⟪Ψ_FR, (σ_t ⊗ I) Ψ_FR⟫ = -(8/(9π)) (sin(3t/(2m)) + 2 cos(3t/(2m)))`. -/
theorem inner_frBoxState_twoBoxOp_sigmaAtWith_id {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪frBoxState, twoBoxOp (sigmaAtWith m t) (.id ℂ BoxHilbert) frBoxState⟫_ℂ =
      -((8 / (3 * Real.pi) / 3 *
        (Real.sin (3 / (2 * m) * t) + 2 * Real.cos (3 / (2 * m) * t)) : ℝ) : ℂ) := by
  rw [inner_frBoxState_twoBoxOp_expand]
  simp only [ContinuousLinearMap.id_apply, inner_frBoxF_self, inner_frBoxB_self,
    inner_frBoxF_frBoxB, inner_frBoxB_frBoxF, inner_frBoxF_sigmaAtWith_frBoxF hm,
    inner_frBoxB_sigmaAtWith_frBoxB hm, inner_frBoxF_sigmaAtWith_frBoxB hm,
    inner_frBoxB_sigmaAtWith_frBoxF hm, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Exact single-particle time-`t` expectation on the second box:
`⟪Ψ_FR, (I ⊗ σ_t) Ψ_FR⟫ = -(8/(9π)) (sin(3t/(2m)) + 2 cos(3t/(2m)))`. -/
theorem inner_frBoxState_twoBoxOp_id_sigmaAtWith {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪frBoxState, twoBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m t) frBoxState⟫_ℂ =
      -((8 / (3 * Real.pi) / 3 *
        (Real.sin (3 / (2 * m) * t) + 2 * Real.cos (3 / (2 * m) * t)) : ℝ) : ℂ) := by
  rw [inner_frBoxState_twoBoxOp_expand]
  simp only [ContinuousLinearMap.id_apply, inner_frBoxF_self, inner_frBoxB_self,
    inner_frBoxF_frBoxB, inner_frBoxB_frBoxF, inner_frBoxF_sigmaAtWith_frBoxF hm,
    inner_frBoxB_sigmaAtWith_frBoxB hm, inner_frBoxF_sigmaAtWith_frBoxB hm,
    inner_frBoxB_sigmaAtWith_frBoxF hm, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Exact two-time correlation on `frBoxState` for general `(m, t₁, t₂)`. -/
theorem inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith {m : ℝ} (hm : m ≠ 0) (t₁ t₂ : ℝ) :
    ⟪frBoxState, twoBoxOp (sigmaAtWith m t₁) (sigmaAtWith m t₂) frBoxState⟫_ℂ =
      (((8 / (3 * Real.pi)) ^ 2 / 3 *
        (2 * Real.cos (3 / (2 * m) * t₁) * Real.cos (3 / (2 * m) * t₂) +
         2 * Real.sin (3 / (2 * m) * t₁) * Real.cos (3 / (2 * m) * t₂) +
         2 * Real.cos (3 / (2 * m) * t₁) * Real.sin (3 / (2 * m) * t₂) -
         Real.sin (3 / (2 * m) * t₁) * Real.sin (3 / (2 * m) * t₂)) : ℝ) : ℂ) := by
  rw [inner_frBoxState_twoBoxOp_expand]
  simp only [inner_frBoxF_sigmaAtWith_frBoxF hm, inner_frBoxB_sigmaAtWith_frBoxB hm,
    inner_frBoxF_sigmaAtWith_frBoxB hm, inner_frBoxB_sigmaAtWith_frBoxF hm, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma twoBoxOp_add_left (A₁ A₂ B : BoxHilbert →L[ℂ] BoxHilbert) :
    twoBoxOp (A₁ + A₂) B = twoBoxOp A₁ B + twoBoxOp A₂ B := mapL_add_left A₁ A₂ B

private lemma twoBoxOp_add_right (A B₁ B₂ : BoxHilbert →L[ℂ] BoxHilbert) :
    twoBoxOp A (B₁ + B₂) = twoBoxOp A B₁ + twoBoxOp A B₂ := mapL_add_right A B₁ B₂

private lemma twoBoxOp_smul_left (c : ℂ) (A B : BoxHilbert →L[ℂ] BoxHilbert) :
    twoBoxOp (c • A) B = c • twoBoxOp A B := mapL_smul_left c A B

private lemma twoBoxOp_smul_right (c : ℂ) (A B : BoxHilbert →L[ℂ] BoxHilbert) :
    twoBoxOp A (c • B) = c • twoBoxOp A B := mapL_smul_right c A B

private lemma twoBoxOp_id_id :
    twoBoxOp (.id ℂ BoxHilbert) (.id ℂ BoxHilbert) = .id ℂ TwoBoxTensor := mapL_id_id

private lemma inner_frBoxState_halfProj_pm (m t₁ t₂ : ℝ) (b₁ b₂ : Bool) :
    ⟪frBoxState, twoBoxOp (if b₁ then halfProjNegWith m t₁ else halfProjPosWith m t₁)
      (if b₂ then halfProjNegWith m t₂ else halfProjPosWith m t₂) frBoxState⟫_ℂ =
      (1 / 4 : ℂ) * (1 +
        (bitSpin b₁ : ℂ) *
          ⟪frBoxState, twoBoxOp (sigmaAtWith m t₁) (.id ℂ BoxHilbert) frBoxState⟫_ℂ +
        (bitSpin b₂ : ℂ) *
          ⟪frBoxState, twoBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m t₂) frBoxState⟫_ℂ +
        ((bitSpin b₁ * bitSpin b₂ : ℝ) : ℂ) *
          ⟪frBoxState, twoBoxOp (sigmaAtWith m t₁) (sigmaAtWith m t₂) frBoxState⟫_ℂ) := by
  have hP (t : ℝ) (b : Bool) :
      (if b then halfProjNegWith m t else halfProjPosWith m t) =
        (1 / 2 : ℂ) • (.id ℂ BoxHilbert + (bitSpin b : ℂ) • sigmaAtWith m t) := by
    cases b
    · simp [halfProjPosWith_def]
    · simp [halfProjNegWith_def, sub_eq_add_neg]
  rw [hP t₁ b₁, hP t₂ b₂]
  simp only [twoBoxOp_smul_left, twoBoxOp_smul_right, twoBoxOp_add_left, twoBoxOp_add_right,
    twoBoxOp_id_id, smul_apply, add_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    inner_add_right, inner_self_eq_norm_sq_to_K, norm_frBoxState]
  push_cast; ring

/-- All eight exact one- and two-time `σ` expectations in `frBoxState` at `t ∈ {0, π m / 3}`. -/
theorem inner_frBoxState_eight_sigma_expectations {m : ℝ} (hm : m ≠ 0) :
    let t := Real.pi * m / 3
    let c : ℝ := 8 / (3 * Real.pi)
    ⟪frBoxState, twoBoxOp (sigmaAtWith m 0) (.id ℂ BoxHilbert) frBoxState⟫_ℂ =
      ((-2 * c / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (sigmaAtWith m t) (.id ℂ BoxHilbert) frBoxState⟫_ℂ =
      ((-c / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m 0) frBoxState⟫_ℂ =
      ((-2 * c / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m t) frBoxState⟫_ℂ =
      ((-c / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (sigmaAtWith m 0) (sigmaAtWith m 0) frBoxState⟫_ℂ =
      ((2 * c ^ 2 / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (sigmaAtWith m t) (sigmaAtWith m 0) frBoxState⟫_ℂ =
      ((2 * c ^ 2 / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (sigmaAtWith m 0) (sigmaAtWith m t) frBoxState⟫_ℂ =
      ((2 * c ^ 2 / 3 : ℝ) : ℂ) ∧
    ⟪frBoxState, twoBoxOp (sigmaAtWith m t) (sigmaAtWith m t) frBoxState⟫_ℂ =
      ((-c ^ 2 / 3 : ℝ) : ℂ) := by
  have hp : 3 / (2 * m) * (Real.pi * m / 3) = Real.pi / 2 := by field_simp [hm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_frBoxState_twoBoxOp_sigmaAtWith_id hm]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_sigmaAtWith_id hm, hp]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_id_sigmaAtWith hm]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_id_sigmaAtWith hm, hp]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm, hp]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm, hp]; simp; ring
  · rw [inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm, hp]; simp; ring

/-- Repaired `L737` probability `p₁(m) = 1/4 - 2/(9π) - 32/(27π²)` at `t = π m / 3`. -/
theorem inner_frBoxState_p1 {m : ℝ} (hm : m ≠ 0) :
    ⟪frBoxState, twoBoxOp (halfProjNegWith m (Real.pi * m / 3))
      (halfProjPosWith m 0) frBoxState⟫_ℂ =
      ((1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have h := inner_frBoxState_halfProj_pm m (Real.pi * m / 3) 0 true false
  simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_true, bitSpin_false] at h
  obtain ⟨_, h1, h2, _, _, h6, _, _⟩ := inner_frBoxState_eight_sigma_expectations hm
  rw [h, h1, h2, h6]; push_cast; ring

/-- Repaired `L753` probability `p₂(m) = 1/4 - 4/(9π) - 16/(27π²)` at `t = π m / 3`. -/
theorem inner_frBoxState_p2 {m : ℝ} (hm : m ≠ 0) :
    ⟪frBoxState, twoBoxOp (halfProjPosWith m (Real.pi * m / 3))
      (halfProjPosWith m (Real.pi * m / 3)) frBoxState⟫_ℂ =
      ((1 / 4 - 4 / (9 * Real.pi) - 16 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have h := inner_frBoxState_halfProj_pm m (Real.pi * m / 3) (Real.pi * m / 3) false false
  simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false] at h
  obtain ⟨_, h1, _, h4, _, _, _, h8⟩ := inner_frBoxState_eight_sigma_expectations hm
  rw [h, h1, h4, h8]; push_cast; ring

/-- Repaired `L763` probability `p₃(m) = 1/4 - 2/(9π) - 32/(27π²)` at `t = π m / 3`. -/
theorem inner_frBoxState_p3 {m : ℝ} (hm : m ≠ 0) :
    ⟪frBoxState, twoBoxOp (halfProjPosWith m 0)
      (halfProjNegWith m (Real.pi * m / 3)) frBoxState⟫_ℂ =
      ((1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have h := inner_frBoxState_halfProj_pm m 0 (Real.pi * m / 3) false true
  simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true] at h
  obtain ⟨h0, _, _, h4, _, _, h7, _⟩ := inner_frBoxState_eight_sigma_expectations hm
  rw [h, h0, h4, h7]; push_cast; ring

/-- Exact initial right-half probability `p₄ = 1/4 - 8/(9π) + 32/(27π²)` (`L773`). -/
theorem inner_frBoxState_p4 (m : ℝ) :
    ⟪frBoxState, twoBoxOp (halfProjPosWith m 0) (halfProjPosWith m 0) frBoxState⟫_ℂ =
      ((1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have h0 : halfProjPosWith m 0 = halfProjPosWith 1 0 := by
    simp [halfProjPosWith_def, sigmaAtWith_zero]
  rw [h0]
  have h := inner_frBoxState_halfProj_pm 1 0 0 false false
  simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false] at h
  have hm1 : (1 : ℝ) ≠ 0 := one_ne_zero
  rw [h, inner_frBoxState_twoBoxOp_sigmaAtWith_id hm1, inner_frBoxState_twoBoxOp_id_sigmaAtWith hm1,
    inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm1]
  simp; ring

/-- **Erratum #1 disproof**: with `m = 1/2` (`L329`) and `t = π/3` (`L737, L753, L763`), the phase
angle is `π` rather than `π/2`, giving `1/4 - 8/(9π) + 32/(27π²)` and `1/4 + 8/(9π) + 32/(27π²)`
instead of the paper's `1/4 - 2/(9π) - 32/(27π²)` and `1/4 - 4/(9π) - 16/(27π²)`. -/
theorem erratum_1_appendix_m_half_pi_div_three :
    let v13 := ⟪frBoxState, twoBoxOp (halfProjNegWith (1 / 2) (Real.pi / 3))
      (halfProjPosWith (1 / 2) 0) frBoxState⟫_ℂ
    let v2 := ⟪frBoxState, twoBoxOp (halfProjPosWith (1 / 2) (Real.pi / 3))
      (halfProjPosWith (1 / 2) (Real.pi / 3)) frBoxState⟫_ℂ
    let v31 := ⟪frBoxState, twoBoxOp (halfProjPosWith (1 / 2) 0)
      (halfProjNegWith (1 / 2) (Real.pi / 3)) frBoxState⟫_ℂ
    v13 = ((1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ∧
    v13 ≠ ((1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ∧
    v2 = ((1 / 4 + 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ∧
    v2 ≠ ((1 / 4 - 4 / (9 * Real.pi) - 16 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ∧
    v31 = ((1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ∧
    v31 ≠ ((1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have hp : 3 / (2 * (1 / 2 : ℝ)) * (Real.pi / 3) = Real.pi := by ring
  have hm2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hv13 : ⟪frBoxState, twoBoxOp (halfProjNegWith (1 / 2) (Real.pi / 3))
      (halfProjPosWith (1 / 2) 0) frBoxState⟫_ℂ =
      ((1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
    have h := inner_frBoxState_halfProj_pm (1 / 2) (Real.pi / 3) 0 true false
    simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_true, bitSpin_false] at h
    rw [h, inner_frBoxState_twoBoxOp_sigmaAtWith_id hm2,
      inner_frBoxState_twoBoxOp_id_sigmaAtWith hm2,
      inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm2, hp]; simp; ring
  have hv2 : ⟪frBoxState, twoBoxOp (halfProjPosWith (1 / 2) (Real.pi / 3))
      (halfProjPosWith (1 / 2) (Real.pi / 3)) frBoxState⟫_ℂ =
      ((1 / 4 + 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
    have h := inner_frBoxState_halfProj_pm (1 / 2) (Real.pi / 3) (Real.pi / 3) false false
    simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false] at h
    rw [h, inner_frBoxState_twoBoxOp_sigmaAtWith_id hm2,
      inner_frBoxState_twoBoxOp_id_sigmaAtWith hm2,
      inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm2, hp]; simp; ring
  have hv31 : ⟪frBoxState, twoBoxOp (halfProjPosWith (1 / 2) 0)
      (halfProjNegWith (1 / 2) (Real.pi / 3)) frBoxState⟫_ℂ =
      ((1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
    have h := inner_frBoxState_halfProj_pm (1 / 2) 0 (Real.pi / 3) false true
    simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true] at h
    rw [h, inner_frBoxState_twoBoxOp_sigmaAtWith_id hm2,
      inner_frBoxState_twoBoxOp_id_sigmaAtWith hm2,
      inner_frBoxState_twoBoxOp_sigmaAtWith_sigmaAtWith hm2, hp]; simp; ring
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hne1 : ((1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ≠
      ((1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hr
    have hdiff : (64 - 18 * Real.pi) / (27 * Real.pi ^ 2) = 0 := by
      have hid : (1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2)) -
          (1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2)) =
          (64 - 18 * Real.pi) / (27 * Real.pi ^ 2) := by field_simp; ring
      linarith
    have hnum : 0 < (64 - 18 * Real.pi) / (27 * Real.pi ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hne2 : ((1 / 4 + 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) : ℝ) : ℂ) ≠
      ((1 / 4 - 4 / (9 * Real.pi) - 16 / (27 * Real.pi ^ 2) : ℝ) : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hr
    have : 0 < 8 / (9 * Real.pi) + 4 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2) +
        16 / (27 * Real.pi ^ 2) := by positivity
    linarith
  exact ⟨hv13, hv13 ▸ hne1, hv2, hv2 ▸ hne2, hv31, hv31 ▸ hne1⟩

/-- **Erratum #3 disproof**: the initial spatial right-half probability `p₄` equals
`1/4 - 8/(9π) + 32/(27π²)` and is strictly greater than `1/12` (`p₄.re ≠ 1/12`). -/
theorem erratum_3_spatial_fr_initial_right_half_ne_one_twelfth (m : ℝ) :
    (⟪frBoxState, twoBoxOp (halfProjPosWith m 0) (halfProjPosWith m 0) frBoxState⟫_ℂ).re ≠
      1 / 12 := by
  rw [inner_frBoxState_p4, Complex.ofReal_re]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpos : 0 < (3 * Real.pi - 8) ^ 2 / (54 * Real.pi ^ 2) :=
    div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have hid : (1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2)) - 1 / 12 =
      (3 * Real.pi - 8) ^ 2 / (54 * Real.pi ^ 2) := by field_simp; ring
  intro heq; linarith

/-! ### 5. Spatial FR Union-Bound Threshold and Explicit 16-Point Classical Model (Erratum #5) -/

/-- Algebraic union-bound margin `(p₁ + p₂ + p₃) - p₄ = 1/2 - (7/12) c^2` for any fidelity
factor `c : ℝ` (`L770–778, L795–797`). -/
theorem spatialFR_union_margin_eq (c : ℝ) :
    (1 / 4 - c / 12 - c ^ 2 / 6) + (1 / 4 - c / 6 - c ^ 2 / 12) +
      (1 / 4 - c / 12 - c ^ 2 / 6) - (1 / 4 - c / 3 + c ^ 2 / 6) =
      1 / 2 - 7 / 12 * c ^ 2 := by ring

/-- The union bound fails (`margin < 0`) if and only if `6 / 7 < c ^ 2`. -/
theorem spatialFR_union_margin_lt_zero_iff (c : ℝ) :
    1 / 2 - 7 / 12 * c ^ 2 < 0 ↔ 6 / 7 < c ^ 2 := by
  constructor <;> intro h <;> linarith

/-- In the qubit limit `c = 1`, the union-bound margin equals `-1/12 < 0`. -/
theorem spatialFR_union_margin_at_one : 1 / 2 - 7 / 12 * (1 : ℝ) ^ 2 = -(1 / 12) := by norm_num

/-- **Erratum #5 (quantum non-violation)**: for `c = 8/(3π)` and any `m ≠ 0`, `p₄ < p₁ + p₂ + p₃`,
so the spatial Frauchinger–Renner union bound is satisfied by the quantum probabilities. -/
theorem spatialFR_union_bound_holds {m : ℝ} (hm : m ≠ 0) :
    let p₁ := (⟪frBoxState, twoBoxOp (halfProjNegWith m (Real.pi * m / 3))
      (halfProjPosWith m 0) frBoxState⟫_ℂ).re
    let p₂ := (⟪frBoxState, twoBoxOp (halfProjPosWith m (Real.pi * m / 3))
      (halfProjPosWith m (Real.pi * m / 3)) frBoxState⟫_ℂ).re
    let p₃ := (⟪frBoxState, twoBoxOp (halfProjPosWith m 0)
      (halfProjNegWith m (Real.pi * m / 3)) frBoxState⟫_ℂ).re
    let p₄ := (⟪frBoxState, twoBoxOp (halfProjPosWith m 0)
      (halfProjPosWith m 0) frBoxState⟫_ℂ).re
    0 < p₁ + p₂ + p₃ - p₄ := by
  dsimp only
  rw [inner_frBoxState_p1 hm, inner_frBoxState_p2 hm, inner_frBoxState_p3 hm, inner_frBoxState_p4]
  simp only [Complex.ofReal_re]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq : 9 < Real.pi ^ 2 := by nlinarith
  have hid : (1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2)) +
      (1 / 4 - 4 / (9 * Real.pi) - 16 / (27 * Real.pi ^ 2)) +
      (1 / 4 - 2 / (9 * Real.pi) - 32 / (27 * Real.pi ^ 2)) -
      (1 / 4 - 8 / (9 * Real.pi) + 32 / (27 * Real.pi ^ 2)) =
      (27 * Real.pi ^ 2 - 224) / (54 * Real.pi ^ 2) := by field_simp; ring
  rw [hid]; exact div_pos (by linarith) (by positivity)

/-- Explicit 16-point joint probability weight on `Bool × Bool × Bool × Bool` for `c = 8/(3π)`. -/
def frClassicalWeight (x : Bool × Bool × Bool × Bool) : ℝ :=
  let c : ℝ := 8 / (3 * Real.pi)
  let a₀ : ℝ := bitSpin x.1
  let a₁ : ℝ := bitSpin x.2.1
  let b₀ : ℝ := bitSpin x.2.2.1
  let b₁ : ℝ := bitSpin x.2.2.2
  (1 / 16 : ℝ) * (1 - 2 * c / 3 * (a₀ + b₀) - c / 3 * (a₁ + b₁) +
    2 * c ^ 2 / 3 * (a₀ * b₀ + a₁ * b₀ + a₀ * b₁) - c ^ 2 / 3 * (a₁ * b₁) +
    c ^ 2 / 6 * (a₀ * a₁ + b₀ * b₁ + a₀ * a₁ * b₀ * b₁) -
    c / 3 * (a₀ * a₁ * b₀ + a₀ * b₀ * b₁))

/-- Definitional expansion of `frClassicalWeight`. -/
theorem frClassicalWeight_def (x : Bool × Bool × Bool × Bool) :
    frClassicalWeight x =
      let c : ℝ := 8 / (3 * Real.pi)
      let a₀ : ℝ := bitSpin x.1
      let a₁ : ℝ := bitSpin x.2.1
      let b₀ : ℝ := bitSpin x.2.2.1
      let b₁ : ℝ := bitSpin x.2.2.2
      (1 / 16 : ℝ) * (1 - 2 * c / 3 * (a₀ + b₀) - c / 3 * (a₁ + b₁) +
        2 * c ^ 2 / 3 * (a₀ * b₀ + a₁ * b₀ + a₀ * b₁) - c ^ 2 / 3 * (a₁ * b₁) +
        c ^ 2 / 6 * (a₀ * a₁ + b₀ * b₁ + a₀ * a₁ * b₀ * b₁) -
        c / 3 * (a₀ * a₁ * b₀ + a₀ * b₀ * b₁)) := by rfl

/-- Every point weight `frClassicalWeight x` on `Bool⁴` is strictly positive. -/
theorem frClassicalWeight_pos (x : Bool × Bool × Bool × Bool) : 0 < frClassicalWeight x := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hc_pos : 0 < 8 / (3 * Real.pi) := by positivity
  have hc_lt : 8 / (3 * Real.pi) < 8 / 9 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hc2_lt : (8 / (3 * Real.pi)) ^ 2 < 64 / 81 := by nlinarith
  have h1 : 0 < 1 - 7 / 6 * (8 / (3 * Real.pi)) ^ 2 := by nlinarith
  have h2 : 0 < 1 + 5 / 6 * (8 / (3 * Real.pi)) ^ 2 := by nlinarith
  have h3 : 0 < 1 - 4 / 3 * (8 / (3 * Real.pi)) + 5 / 6 * (8 / (3 * Real.pi)) ^ 2 := by
    nlinarith [sq_nonneg (8 / (3 * Real.pi) - 4 / 5)]
  have h4 : 0 < 1 + 4 / 3 * (8 / (3 * Real.pi)) + 5 / 6 * (8 / (3 * Real.pi)) ^ 2 := by nlinarith
  have h5 : 0 < 1 - 8 / 3 * (8 / (3 * Real.pi)) + 13 / 6 * (8 / (3 * Real.pi)) ^ 2 := by
    nlinarith [sq_nonneg (8 / (3 * Real.pi) - 8 / 13)]
  have h6 : 0 < 1 + 8 / 3 * (8 / (3 * Real.pi)) + 13 / 6 * (8 / (3 * Real.pi)) ^ 2 := by
    nlinarith
  rcases x with ⟨x₀, x₁, y₀, y₁⟩
  rw [frClassicalWeight_def]
  cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;>
    simp only [bitSpin_false, bitSpin_true] <;> nlinarith

/-- The 16 weights `frClassicalWeight x` sum to `1`. -/
theorem sum_frClassicalWeight : ∑ x : Bool × Bool × Bool × Bool, frClassicalWeight x = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, frClassicalWeight_def,
    bitSpin_false, bitSpin_true]
  ring

/-- Explicit 16-point `PMF` on `Bool × Bool × Bool × Bool` for `c = 8/(3π)`. -/
def frClassicalPMF : PMF (Bool × Bool × Bool × Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (frClassicalWeight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (frClassicalWeight_pos x).le),
      sum_frClassicalWeight, ENNReal.ofReal_one])

/-- Point evaluation of `frClassicalPMF`. -/
@[simp] theorem frClassicalPMF_apply (x : Bool × Bool × Bool × Bool) :
    frClassicalPMF x = ENNReal.ofReal (frClassicalWeight x) := by
  rw [frClassicalPMF, PMF.ofFintype_apply]

/-- Explicit classical joint probability measure on `Bool × Bool × Bool × Bool` reproducing all
spatial Frauchinger–Renner probabilities and one- and two-time expectations at `c = 8/(3π)`. -/
def frClassicalMeasure : Measure (Bool × Bool × Bool × Bool) := frClassicalPMF.toMeasure

/-- Definitional expansion of `frClassicalMeasure`. -/
theorem frClassicalMeasure_def : frClassicalMeasure = frClassicalPMF.toMeasure := by rfl

/-- `frClassicalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_frClassicalMeasure : IsProbabilityMeasure frClassicalMeasure := by
  rw [frClassicalMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure frClassicalPMF

/-- Singleton mass under `frClassicalMeasure` equals `ENNReal.ofReal (frClassicalWeight x)`. -/
theorem frClassicalMeasure_singleton (x : Bool × Bool × Bool × Bool) :
    frClassicalMeasure {x} = ENNReal.ofReal (frClassicalWeight x) := by
  rw [frClassicalMeasure_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
    frClassicalPMF_apply]

/-- Real-valued singleton mass under `frClassicalMeasure` equals `frClassicalWeight x`. -/
theorem frClassicalMeasure_real_singleton (x : Bool × Bool × Bool × Bool) :
    frClassicalMeasure.real {x} = frClassicalWeight x := by
  rw [measureReal_def, frClassicalMeasure_singleton,
    ENNReal.toReal_ofReal (frClassicalWeight_pos x).le]

private lemma frClassicalMeasure_real_pred (p : Bool × Bool × Bool × Bool → Prop)
    [DecidablePred p] :
    frClassicalMeasure.real {x | p x} =
      ∑ x : Bool × Bool × Bool × Bool, if p x then frClassicalWeight x else 0 := by
  have hprob : IsProbabilityMeasure frClassicalMeasure := isProbabilityMeasure_frClassicalMeasure
  rw [measureReal_def, frClassicalMeasure_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases hx : x ∈ {y | p y} <;> simp [hx])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x
  · simp [hx, ENNReal.toReal_ofReal (frClassicalWeight_pos x).le]
  · simp [hx]

private lemma integral_frClassicalMeasure (f : Bool × Bool × Bool × Bool → ℝ) :
    ∫ x, f x ∂frClassicalMeasure =
      ∑ x : Bool × Bool × Bool × Bool, frClassicalWeight x * f x := by
  have hprob : IsProbabilityMeasure frClassicalMeasure := isProbabilityMeasure_frClassicalMeasure
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, frClassicalMeasure_real_singleton]

/-- `frClassicalMeasure` reproduces all four spatial Frauchinger–Renner probabilities
`(p₁, p₂, p₃, p₄)` at `c = 8/(3π)`. -/
theorem frClassicalMeasure_reproduces_probs {m : ℝ} (hm : m ≠ 0) :
    frClassicalMeasure.real {ω | ω.2.1 = true ∧ ω.2.2.1 = false} =
      (⟪frBoxState, twoBoxOp (halfProjNegWith m (Real.pi * m / 3))
        (halfProjPosWith m 0) frBoxState⟫_ℂ).re ∧
    frClassicalMeasure.real {ω | ω.2.1 = false ∧ ω.2.2.2 = false} =
      (⟪frBoxState, twoBoxOp (halfProjPosWith m (Real.pi * m / 3))
        (halfProjPosWith m (Real.pi * m / 3)) frBoxState⟫_ℂ).re ∧
    frClassicalMeasure.real {ω | ω.1 = false ∧ ω.2.2.2 = true} =
      (⟪frBoxState, twoBoxOp (halfProjPosWith m 0)
        (halfProjNegWith m (Real.pi * m / 3)) frBoxState⟫_ℂ).re ∧
    frClassicalMeasure.real {ω | ω.1 = false ∧ ω.2.2.1 = false} =
      (⟪frBoxState, twoBoxOp (halfProjPosWith m 0)
        (halfProjPosWith m 0) frBoxState⟫_ℂ).re := by
  rw [inner_frBoxState_p1 hm, inner_frBoxState_p2 hm, inner_frBoxState_p3 hm, inner_frBoxState_p4]
  simp only [Complex.ofReal_re]
  rw [frClassicalMeasure_real_pred (fun ω ↦ ω.2.1 = true ∧ ω.2.2.1 = false),
    frClassicalMeasure_real_pred (fun ω ↦ ω.2.1 = false ∧ ω.2.2.2 = false),
    frClassicalMeasure_real_pred (fun ω ↦ ω.1 = false ∧ ω.2.2.2 = true),
    frClassicalMeasure_real_pred (fun ω ↦ ω.1 = false ∧ ω.2.2.1 = false)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [Fintype.sum_prod_type, frClassicalWeight_def]
      ring

/-- `frClassicalMeasure` reproduces all eight one- and two-time expectations
`⟨σ_t ⊗ I⟩`, `⟨I ⊗ σ_t⟩`, and `⟨σ_{t₁} ⊗ σ_{t₂}⟩` for `t, t₁, t₂ ∈ {0, π m / 3}`. -/
theorem frClassicalMeasure_reproduces_expectations {m : ℝ} (hm : m ≠ 0) :
    let t := Real.pi * m / 3
    (∫ ω, bitSpin ω.1 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (sigmaAtWith m 0) (.id ℂ BoxHilbert) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.2.1 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (sigmaAtWith m t) (.id ℂ BoxHilbert) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.2.2.1 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m 0) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.2.2.2 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (.id ℂ BoxHilbert) (sigmaAtWith m t) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.1 * bitSpin ω.2.2.1 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (sigmaAtWith m 0) (sigmaAtWith m 0) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.2.1 * bitSpin ω.2.2.1 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (sigmaAtWith m t) (sigmaAtWith m 0) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.1 * bitSpin ω.2.2.2 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (sigmaAtWith m 0) (sigmaAtWith m t) frBoxState⟫_ℂ).re) ∧
    (∫ ω, bitSpin ω.2.1 * bitSpin ω.2.2.2 ∂frClassicalMeasure =
      (⟪frBoxState, twoBoxOp (sigmaAtWith m t) (sigmaAtWith m t) frBoxState⟫_ℂ).re) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inner_frBoxState_eight_sigma_expectations hm
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Complex.ofReal_re, integral_frClassicalMeasure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [Fintype.sum_prod_type, frClassicalWeight_def]
      ring

end Papers.arxiv_2502_14449

end

end
