module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_20576.FirstOrderDynamics
public import Papers.arxiv_2504_20576.SecondOrderCorrection
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Second-Order Normal Form Dynamics and Relativistic Schrödinger--Wave Corrections

This module formalizes the second-order truncated Birkhoff normal-form Hamiltonian dynamics, the
gauge and slow-time reductions to the relativistic Schrödinger--Wave (SW) systems, and the `Space3`
Hermite ground-state witnesses for the untransformed `ψ` typographical discrepancy under standard
Lean axioms (`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli):

1. **Second-order normal form Hamiltonian `\widetilde{H}_{(2)} = H_0 + ε Z_1 + ε² Z_2`**:
   coefficient sequence `kgwZSeq`, order-`1` consistency `truncNormalForm_kgw_one_eq_kgwTruncHam1`,
   explicit 10-term integral representation `kgwTruncHam2_eq_explicit`, variational gradient
   `varGradAt_kgwTruncHam2`, reality `isRealSymplecticGrad_varGradAt_kgwTruncHam2`, and exact
   Poisson commutation `{\widetilde{H}_{(2)}, h} = 0`.
2. **Fast-time second-order Hamilton equations**: `IsSecondOrderKGWHamiltonEq`, explicit PDE
   expansion `isSecondOrderKGWHamiltonEq_iff_explicit`, and unperturbed flow solutions at `ε = 0`.
3. **Gauge removal `ψ = e^{-i τ} Ψ` and slow-time rescaling `T = ε τ`**: repaired slow-time system
   `IsSlowSecondOrderHamiltonSystem`, complexified `ϕ`-equation `slowSecondOrder_phi_eq_complex`,
   exact equivalence `isSecondOrderKGWHamiltonEq_iff_isSlowSecondOrderHamiltonSystem` (`ε ≠ 0`),
   and unit-normalized 3D Hermite ground-state witnesses (`laplacian_hermiteSchwartz3_zero_origin`,
   `counterexample_printed_secondOrder_phi_space3`,
   `counterexample_printed_secondOrder_phi_hermiteGroundState3`) showing that the printed mixed
   term `i(Ψ* ΔΨ - ψ ΔΨ*) / 16` has nonzero imaginary part and differs from the transformed term.
4. **Second-order wave combination to order `ε`**: exact differentiation identity
   `slowSecondOrder_phi_secondDeriv_eq` with `O(ε²)` bound `isBigO_eps_sq_mul_const`, truncated
   system `IsSecondOrderSWSystem`, and `U(1)` gauge invariance `isSecondOrderSWSystem_gauge_iff`.

## Main declarations

- `Papers.«arxiv-2504.20576».kgwZSeq`, `Papers.«arxiv-2504.20576».kgwTruncHam2`,
  `Papers.«arxiv-2504.20576».truncNormalForm_kgw_one_eq_kgwTruncHam1`,
  `Papers.«arxiv-2504.20576».kgwTruncHam2_eq_explicit`
- `Papers.«arxiv-2504.20576».hasVarGradAt_kgwTruncHam2`,
  `Papers.«arxiv-2504.20576».varGradAt_kgwTruncHam2`,
  `Papers.«arxiv-2504.20576».isRealSymplecticGrad_varGradAt_kgwTruncHam2`,
  `Papers.«arxiv-2504.20576».fieldPoissonBracket_kgwTruncHam2_kgwH`,
  `Papers.«arxiv-2504.20576».IsSecondOrderKGWHamiltonEq`,
  `Papers.«arxiv-2504.20576».isSecondOrderKGWHamiltonEq_iff_explicit`
- `Papers.«arxiv-2504.20576».IsSlowSecondOrderHamiltonSystem`,
  `Papers.«arxiv-2504.20576».slowSecondOrder_phi_eq_complex`,
  `Papers.«arxiv-2504.20576».isSecondOrderKGWHamiltonEq_iff_isSlowSecondOrderHamiltonSystem`,
  `Papers.«arxiv-2504.20576».laplacian_hermiteSchwartz3_zero_origin`,
  `Papers.«arxiv-2504.20576».counterexample_printed_secondOrder_phi_space3`,
  `Papers.«arxiv-2504.20576».counterexample_printed_secondOrder_phi_hermiteGroundState3`
- `Papers.«arxiv-2504.20576».isBigO_eps_sq_mul_const`,
  `Papers.«arxiv-2504.20576».slowSecondOrder_phi_secondDeriv_eq`,
  `Papers.«arxiv-2504.20576».IsSecondOrderSWSystem`,
  `Papers.«arxiv-2504.20576».isSecondOrderSWSystem_gauge_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`), Subsection 3.2
(`\label{sec:secondHamEq}`, lines 545--613): `\widetilde{H}_{(2)}`, fast-time Hamilton equations,
gauge/slow-time reduction (`ψ = e^{-i τ} Ψ`, `T = ε τ`), and order-`ε` wave combination.

## Formalization notes

In `arXiv:2504.20576v2`, Subsection 3.2 (`main.tex`, line 590), after substituting `ψ = e^{-i τ} Ψ`
and `T = ε τ` into `∂_τ ϕ = p_ϕ + ε² [(i / 16)(ψ* Δψ - ψ Δψ*)]`, the second term in the bracket is
printed with lowercase `ψ` as `i(Ψ* ΔΨ - ψ ΔΨ*) / 16` rather than `i(Ψ* ΔΨ - Ψ ΔΨ*) / 16`; see
`Papers.«arxiv-2504.20576».isSecondOrderKGWHamiltonEq_iff_isSlowSecondOrderHamiltonSystem`,
`Papers.«arxiv-2504.20576».counterexample_printed_secondOrder_phi_space3`, and
`Papers.«arxiv-2504.20576».counterexample_printed_secondOrder_phi_hermiteGroundState3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter Asymptotics
open scoped SchwartzMap LineDeriv Laplacian Topology

private lemma hasDerivAt_const_mul_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (a : ℝ) (hf : ∀ t, DifferentiableAt ℝ f t) (s : ℝ) :
    HasDerivAt (fun r ↦ f (a * r)) (a • deriv f (a * s)) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ a * r) a s := by simpa using (hasDerivAt_id' s).const_mul a
  simpa only [Function.comp_def] using (hf (a * s)).hasDerivAt.scomp s hlin

private lemma hasDerivAt_exp_mul_I (c τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((c : ℂ) * Complex.I * (s : ℂ)))
      ((c : ℂ) * Complex.I * Complex.exp ((c : ℂ) * Complex.I * (τ : ℂ))) τ := by
  have harg : HasDerivAt (fun s : ℝ ↦ (c : ℂ) * Complex.I * (s : ℂ)) ((c : ℂ) * Complex.I) τ := by
    simpa using ((hasDerivAt_id' τ).ofReal_comp).const_mul ((c : ℂ) * Complex.I)
  exact (((Complex.hasDerivAt_exp _).comp τ harg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma norm_exp_neg_I_mul (τ : ℝ) : ‖Complex.exp (-Complex.I * (τ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (τ : ℂ) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma ofReal_re_I_mul_star_sub (z d : ℂ) :
    ((((Complex.I * (star z * d - z * star d)) / 16).re : ℝ) : ℂ) =
      (Complex.I / 16) * (star z * d - z * star d) := by
  have hconj : (starRingEnd ℂ) ((Complex.I * (star z * d - z * star d)) / 16) =
      (Complex.I * (star z * d - z * star d)) / 16 := by
    simp only [map_div₀, map_mul, map_sub, Complex.conj_I, map_ofNat, ← Complex.star_def,
      star_star]; ring
  exact (Complex.conj_eq_iff_re.mp hconj).trans (by ring)

private lemma ofReal_re_star_add_div_four (z d : ℂ) :
    ((((star z * d + z * star d).re / 4 : ℝ)) : ℂ) = (1 / 4 : ℂ) * (star z * d + z * star d) := by
  have hconj : (starRingEnd ℂ) (star z * d + z * star d) = star z * d + z * star d := by
    simp only [map_add, map_mul, ← Complex.star_def, star_star]; ring
  rw [Complex.ofReal_div, Complex.conj_eq_iff_re.mp hconj]; push_cast; ring

private lemma unit_phase_algebra {u : ℂ} (hu : ‖u‖ = 1) (z d : ℂ) :
    ‖u * z‖ ^ 2 = ‖z‖ ^ 2 ∧
      (1 / 8 : ℂ) * (u * z) ^ 2 * star (u * z) = (1 / 8 : ℂ) * u * ((‖z‖ ^ 2 : ℝ) : ℂ) * z ∧
      star (u * z) * (u * d) - (u * z) * star (u * d) = star z * d - z * star d ∧
      star (u * z) * (u * d) + (u * z) * star (u * d) = star z * d + z * star d := by
  have huu : u * star u = 1 := by rw [Complex.star_def, Complex.mul_conj', hu]; norm_num
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; norm_cast
  refine ⟨by rw [norm_mul, hu, one_mul], ?_, ?_, ?_⟩
  · rw [star_mul']
    linear_combination (1 / 8 : ℂ) * u * z * (z * star z) * huu + (1 / 8 : ℂ) * u * z * hzz
  · rw [star_mul', star_mul']; linear_combination (star z * d - z * star d) * huu
  · rw [star_mul', star_mul']; linear_combination (star z * d + z * star d) * huu

/-! ### 1. Second-Order Truncated Normal Form Hamiltonian -/

section SecondOrderHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normal-form Hamiltonian sequence `(H_0, Z_1, Z_2, 0, …)` on `BirkhoffPhaseSpace E`. -/
def kgwZSeq : ℕ → BirkhoffPhaseSpace E → ℂ | 0 => kgwH0 | 1 => kgwZ1 | 2 => kgwZ2 | _ + 3 => 0

theorem kgwZSeq_def (j : ℕ) : kgwZSeq (E := E) j =
    match j with | 0 => kgwH0 | 1 => kgwZ1 | 2 => kgwZ2 | _ + 3 => 0 := by rfl

@[simp] theorem kgwZSeq_zero : kgwZSeq (E := E) 0 = kgwH0 := by rfl
@[simp] theorem kgwZSeq_one : kgwZSeq (E := E) 1 = kgwZ1 := by rfl
@[simp] theorem kgwZSeq_two : kgwZSeq (E := E) 2 = kgwZ2 := by rfl

/-- Vanishing of `kgwZSeq j` for all higher indices `3 ≤ j`. -/
theorem kgwZSeq_of_gt_two {j : ℕ} (hj : 3 ≤ j) : kgwZSeq (E := E) j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl

/-- Truncating `kgwZSeq` at order `1` recovers `kgwTruncHam1 ε`. -/
theorem truncNormalForm_kgw_one_eq_kgwTruncHam1 (ε : ℝ) :
    truncNormalForm (E := E) kgwH kgwK 1 kgwZSeq ε = kgwTruncHam1 ε := by
  ext w; simp [truncNormalForm_apply, kgwH0_def]

/-- Second-order truncated Birkhoff normal-form Hamiltonian `\widetilde{H}_{(2)}`. -/
def kgwTruncHam2 (ε : ℝ) : BirkhoffPhaseSpace E → ℂ := truncNormalForm kgwH kgwK 2 kgwZSeq ε

theorem kgwTruncHam2_def (ε : ℝ) :
    kgwTruncHam2 (E := E) ε = truncNormalForm kgwH kgwK 2 kgwZSeq ε := by rfl

@[simp, grind =]
theorem kgwTruncHam2_apply (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwTruncHam2 ε w = kgwH0 w + (ε : ℂ) * kgwZ1 w + ((ε ^ 2 : ℝ) : ℂ) * kgwZ2 w := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [kgwTruncHam2_def, truncNormalForm_apply, hIcc, Finset.sum_pair (by decide), pow_one,
    kgwZSeq_one, kgwZSeq_two, ← kgwH0_def, add_assoc]

/-- Decomposition `H̃_{(2)} = H̃_{(1)} + ε² Z_2`. -/
theorem kgwTruncHam2_eq_kgwTruncHam1_add (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwTruncHam2 ε w = kgwTruncHam1 ε w + ((ε ^ 2 : ℝ) : ℂ) * kgwZ2 w := by
  rw [kgwTruncHam2_apply, kgwTruncHam1_apply]

/-- At `ε = 0`, `kgwTruncHam2 0` reduces to the unperturbed Hamiltonian `kgwH0`. -/
theorem kgwTruncHam2_zero (w : BirkhoffPhaseSpace E) : kgwTruncHam2 0 w = kgwH0 w := by simp

/-- Explicit 10-term Schwartz integral formula for `kgwTruncHam2 ε = H_0 + ε Z_1 + ε² Z_2`. -/
theorem kgwTruncHam2_eq_explicit (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwTruncHam2 ε w =
      ((∫ x, w.1 x * star (w.1 x)) + (1 / 2 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.2.2 x : ℂ)) +
      (ε : ℂ) * ((1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
        (1 / 2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
        ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) +
      ((ε ^ 2 : ℝ) : ℂ) * ((-(1 / 8 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
        ((1 / 4 : ℂ) *
          ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
        ((Complex.I / 16) *
          ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
        ((1 / 16 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) ^ 2)) := by
  rw [kgwTruncHam2_eq_kgwTruncHam1_add, kgwTruncHam1_eq_explicit, kgwZ2_eq_explicit]

/-! ### 2. Variational Derivatives and Fast-Time Second-Order Hamilton Equations -/

/-- Pointwise Schwartz variational gradient of `kgwTruncHam2 ε` on `BirkhoffPhaseSpace E`. -/
theorem hasVarGradAt_kgwTruncHam2 (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (kgwTruncHam2 ε)
      ⟨conjSchwartz w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
            schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1)) +
          ((ε ^ 2 : ℝ) : ℂ) • conjSchwartz (-(1 / 8 : ℂ) • Δ (Δ w.1) +
            (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
              Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
            (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
              Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
            (1 / 2 : ℂ) • schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
              w.1 + (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)),
       w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1) +
          ((ε ^ 2 : ℝ) : ℂ) • (-(1 / 8 : ℂ) • Δ (Δ w.1) +
            (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
              Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
            (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
              Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
            (1 / 2 : ℂ) • schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
              w.1 + (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)),
       (ε : ℂ) • (-Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1)) +
          ((ε ^ 2 : ℝ) : ℂ) • ((1 / 4 : ℂ) •
              (schwartzMul (conjSchwartz w.1) (Δ w.1) + schwartzMul w.1 (Δ (conjSchwartz w.1))) -
            schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (conjSchwartz w.1))),
       ofRealSchwartz w.2.2 + ((ε ^ 2 : ℝ) : ℂ) • ((Complex.I / 16) •
          (schwartzMul (conjSchwartz w.1) (Δ w.1) -
            schwartzMul w.1 (Δ (conjSchwartz w.1))))⟩ w := by
  refine (((hasVarGradAt_kgwTruncHam1 ε w).add
    ((hasVarGradAt_kgwZ2 w).const_mul ((ε ^ 2 : ℝ) : ℂ))).congr fun u ↦
      (kgwTruncHam2_eq_kgwTruncHam1_add ε u).symm).congr_grad ?_
  ext1 <;> simp

/-- Global Schwartz variational differentiability of `kgwTruncHam2 ε`. -/
theorem hasVarGrad_kgwTruncHam2 (ε : ℝ) : HasVarGrad (kgwTruncHam2 (E := E) ε) :=
  HasVarGrad.of_forall (hasVarGradAt_kgwTruncHam2 ε)

@[simp]
theorem varGradAt_kgwTruncHam2 (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    varGradAt (kgwTruncHam2 ε) w =
      ⟨conjSchwartz w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
            schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1)) +
          ((ε ^ 2 : ℝ) : ℂ) • conjSchwartz (-(1 / 8 : ℂ) • Δ (Δ w.1) +
            (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
              Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
            (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
              Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
            (1 / 2 : ℂ) • schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
              w.1 + (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)),
       w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1) +
          ((ε ^ 2 : ℝ) : ℂ) • (-(1 / 8 : ℂ) • Δ (Δ w.1) +
            (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
              Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
            (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
              Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
            (1 / 2 : ℂ) • schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
              w.1 + (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)),
       (ε : ℂ) • (-Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1)) +
          ((ε ^ 2 : ℝ) : ℂ) • ((1 / 4 : ℂ) •
              (schwartzMul (conjSchwartz w.1) (Δ w.1) + schwartzMul w.1 (Δ (conjSchwartz w.1))) -
            schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (conjSchwartz w.1))),
       ofRealSchwartz w.2.2 + ((ε ^ 2 : ℝ) : ℂ) • ((Complex.I / 16) •
          (schwartzMul (conjSchwartz w.1) (Δ w.1) - schwartzMul w.1 (Δ (conjSchwartz w.1))))⟩ :=
  (hasVarGradAt_kgwTruncHam2 ε w).varGradAt_eq

/-- Explicit formula for `δH̃_{(2)} / δψ*` on `BirkhoffPhaseSpace E`. -/
theorem varGradAt_kgwTruncHam2_dPsiConj (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    (varGradAt (kgwTruncHam2 ε) w).dPsiConj =
      w.1 + (ε : ℂ) • (-(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1) +
        ((ε ^ 2 : ℝ) : ℂ) • (-(1 / 8 : ℂ) • Δ (Δ w.1) +
          (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
            Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
          (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
            Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
          (1 / 2 : ℂ) •
            schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1)) w.1 +
          (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)) := by simp

/-- Explicit formula for `δH̃_{(2)} / δp_ϕ` on `BirkhoffPhaseSpace E`. -/
theorem varGradAt_kgwTruncHam2_dPPhi (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    (varGradAt (kgwTruncHam2 ε) w).dPPhi =
      ofRealSchwartz w.2.2 + ((ε ^ 2 : ℝ) : ℂ) • ((Complex.I / 16) •
        (schwartzMul (conjSchwartz w.1) (Δ w.1) - schwartzMul w.1 (Δ (conjSchwartz w.1)))) := by
  simp

/-- Explicit formula for `-δH̃_{(2)} / δϕ` on `BirkhoffPhaseSpace E`. -/
theorem neg_varGradAt_kgwTruncHam2_dPhi (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    -(varGradAt (kgwTruncHam2 ε) w).dPhi =
      (ε : ℂ) • (Δ (ofRealSchwartz w.2.1) - schwartzMul w.1 (conjSchwartz w.1)) +
        ((ε ^ 2 : ℝ) : ℂ) • (-(1 / 4 : ℂ) •
            (schwartzMul (conjSchwartz w.1) (Δ w.1) + schwartzMul w.1 (Δ (conjSchwartz w.1))) +
          schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (conjSchwartz w.1))) := by
  ext x; simp [sub_eq_add_neg]; ring

/-- Reality of the variational gradient of `kgwTruncHam2 ε` on `BirkhoffPhaseSpace E`. -/
theorem isRealSymplecticGrad_varGradAt_kgwTruncHam2 (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt (kgwTruncHam2 ε) w) := by
  have h1 := isRealSymplecticGrad_varGradAt_kgwTruncHam1 ε w
  have h2 := isRealSymplecticGrad_varGradAt_kgwZ2 w
  have hsum : varGradAt (kgwTruncHam2 ε) w =
      varGradAt (kgwTruncHam1 ε) w + ((ε ^ 2 : ℝ) : ℂ) • varGradAt kgwZ2 w := by ext1 <;> simp
  rw [isRealSymplecticGrad_def] at h1 h2 ⊢
  rcases h1 with ⟨h1ψ, h1ϕ, h1p⟩; rcases h2 with ⟨h2ψ, h2ϕ, h2p⟩
  rw [hsum]; refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [VarGrad.add_dPsi, VarGrad.smul_dPsi, VarGrad.add_dPsiConj, VarGrad.smul_dPsiConj,
      conjSchwartz_add, conjSchwartz_smul, Complex.star_def, Complex.conj_ofReal, h1ψ, h2ψ]
  · simp only [VarGrad.add_dPhi, VarGrad.smul_dPhi, add_apply, smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h1ϕ x, h2ϕ x,
      mul_zero, zero_mul, add_zero]
  · simp only [VarGrad.add_dPPhi, VarGrad.smul_dPPhi, add_apply, smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h1p x, h2p x,
      mul_zero, zero_mul, add_zero]

/-- Exact Poisson commutation `{H̃_{(2)}, h} = 0` with the harmonic-oscillator action `kgwH`. -/
@[simp]
theorem fieldPoissonBracket_kgwTruncHam2_kgwH (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (kgwTruncHam2 ε) kgwH w = 0 := by
  have hfn : kgwTruncHam2 (E := E) ε = kgwTruncHam1 ε + ((ε ^ 2 : ℝ) : ℂ) • kgwZ2 :=
    funext fun u ↦ kgwTruncHam2_eq_kgwTruncHam1_add ε u
  rw [hfn, fieldPoissonBracket_add_left kgwH (hasVarGrad_kgwTruncHam1 ε) (hasVarGrad_kgwZ2.smul _)
      w, fieldPoissonBracket_kgwTruncHam1_kgwH, fieldPoissonBracket_smul_left _ kgwH
      hasVarGrad_kgwZ2 w, fieldPoissonBracket_kgwZ2_kgwH]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma coe_laplacian_schwartz (f : 𝓢(E, ℂ)) :
    ((Δ f : 𝓢(E, ℂ)) : E → ℂ) = Δ (f : E → ℂ) := funext (SchwartzMap.laplacian_apply f)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coe_ofReal_mul_schwartz (g : 𝓢(E, ℝ)) (f : 𝓢(E, ℂ)) :
    (⇑(schwartzMul (ofRealSchwartz g) f) : E → ℂ) = fun y ↦ (g y : ℂ) * f y :=
  funext fun y ↦ by simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_coe_conjSchwartz (f : 𝓢(E, ℂ)) (x : E) :
    Δ (⇑(conjSchwartz f)) x = star (Δ (f : E → ℂ) x) := by
  rw [← SchwartzMap.laplacian_apply, ← conjSchwartz_laplacian, conjSchwartz_apply,
    SchwartzMap.laplacian_apply]

/-- Second-order Birkhoff Hamilton equations associated with `kgwTruncHam2 ε`:
`i ∂_τ ψ = δH̃_{(2)}/δψ*`, `∂_τ ϕ = Re(δH̃_{(2)}/δp_ϕ)`, and `∂_τ p_ϕ = -Re(δH̃_{(2)}/δϕ)`. -/
def IsSecondOrderKGWHamiltonEq (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) : Prop :=
  (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).1 x) τ ∧
      DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧ DifferentiableAt ℝ (fun s ↦ (w s).2.2 x) τ) ∧
    (∀ τ x, Complex.I * deriv (fun s ↦ (w s).1 x) τ =
      (varGradAt (kgwTruncHam2 ε) (w τ)).dPsiConj x) ∧
    (∀ τ x, deriv (fun s ↦ (w s).2.1 x) τ = ((varGradAt (kgwTruncHam2 ε) (w τ)).dPPhi x).re) ∧
    (∀ τ x, deriv (fun s ↦ (w s).2.2 x) τ = -((varGradAt (kgwTruncHam2 ε) (w τ)).dPhi x).re)

theorem isSecondOrderKGWHamiltonEq_def (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) :
    IsSecondOrderKGWHamiltonEq ε w ↔
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.2 x) τ) ∧
        (∀ τ x, Complex.I * deriv (fun s ↦ (w s).1 x) τ =
          (varGradAt (kgwTruncHam2 ε) (w τ)).dPsiConj x) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.1 x) τ = ((varGradAt (kgwTruncHam2 ε) (w τ)).dPPhi x).re) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.2 x) τ =
          -((varGradAt (kgwTruncHam2 ε) (w τ)).dPhi x).re) := by rfl

/-- Explicit fast-time PDE characterization of `IsSecondOrderKGWHamiltonEq ε w`. -/
theorem isSecondOrderKGWHamiltonEq_iff_explicit (ε : ℝ) (w : ℝ → BirkhoffPhaseSpace E) :
    IsSecondOrderKGWHamiltonEq ε w ↔
      (∀ τ x, DifferentiableAt ℝ (fun s ↦ (w s).1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.1 x) τ ∧
          DifferentiableAt ℝ (fun s ↦ (w s).2.2 x) τ) ∧
        (∀ τ x, Complex.I * deriv (fun s ↦ (w s).1 x) τ =
          (w τ).1 x + (ε : ℂ) * (-(1 / 2 : ℂ) * Δ ((w τ).1 : E → ℂ) x +
              ((w τ).2.1 x : ℂ) * (w τ).1 x) +
            ((ε ^ 2 : ℝ) : ℂ) * (-(1 / 8 : ℂ) * Δ (Δ ((w τ).1 : E → ℂ)) x +
              (1 / 4 : ℂ) * (((w τ).2.1 x : ℂ) * Δ ((w τ).1 : E → ℂ) x +
                Δ (fun y ↦ ((w τ).2.1 y : ℂ) * (w τ).1 y) x) +
              (Complex.I / 16) * (((w τ).2.2 x : ℂ) * Δ ((w τ).1 : E → ℂ) x -
                Δ (fun y ↦ ((w τ).2.2 y : ℂ) * (w τ).1 y) x) -
              (1 / 2 : ℂ) * ((w τ).2.1 x : ℂ) ^ 2 * (w τ).1 x +
              (1 / 8 : ℂ) * (w τ).1 x ^ 2 * star ((w τ).1 x))) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.1 x) τ = (w τ).2.2 x +
          ε ^ 2 * ((Complex.I * (star ((w τ).1 x) * Δ ((w τ).1 : E → ℂ) x -
            (w τ).1 x * star (Δ ((w τ).1 : E → ℂ) x))) / 16).re) ∧
        (∀ τ x, deriv (fun s ↦ (w s).2.2 x) τ =
          ε * (Δ ((w τ).2.1 : E → ℝ) x - ‖(w τ).1 x‖ ^ 2) +
            ε ^ 2 * (-((star ((w τ).1 x) * Δ ((w τ).1 : E → ℂ) x +
              (w τ).1 x * star (Δ ((w τ).1 : E → ℂ) x)).re / 4) +
              (w τ).2.1 x * ‖(w τ).1 x‖ ^ 2)) := by
  rw [isSecondOrderKGWHamiltonEq_def]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun τ x ↦
      iff_of_eq (congrArg (Complex.I * deriv (fun s ↦ (w s).1 x) τ = ·) ?_)
    rw [varGradAt_kgwTruncHam2_dPsiConj]
    simp only [add_apply, sub_apply, smul_apply, schwartzMul_apply, ofRealSchwartz_apply,
      conjSchwartz_apply, SchwartzMap.laplacian_apply, coe_laplacian_schwartz,
      coe_ofReal_mul_schwartz, smul_eq_mul]
    ring
  · refine forall₂_congr fun τ x ↦ ?_
    have hdP : (varGradAt (kgwTruncHam2 ε) (w τ)).dPPhi x =
        (((w τ).2.2 x + ε ^ 2 * ((Complex.I * (star ((w τ).1 x) * Δ ((w τ).1 : E → ℂ) x -
          (w τ).1 x * star (Δ ((w τ).1 : E → ℂ) x))) / 16).re : ℝ) : ℂ) := by
      rw [varGradAt_kgwTruncHam2_dPPhi]
      simp only [add_apply, smul_apply, sub_apply, schwartzMul_apply, ofRealSchwartz_apply,
        conjSchwartz_apply, SchwartzMap.laplacian_apply, laplacian_coe_conjSchwartz,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, ofReal_re_I_mul_star_sub]
    rw [hdP, Complex.ofReal_re]
  · refine forall₂_congr fun τ x ↦ ?_
    have hlap : Δ (ofRealSchwartz (w τ).2.1) x = ((Δ ((w τ).2.1 : E → ℝ) x : ℝ) : ℂ) := by
      rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply, SchwartzMap.laplacian_apply]
    have hnorm : (w τ).1 x * star ((w τ).1 x) = ((‖(w τ).1 x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; norm_cast
    have hdPhi : (-(varGradAt (kgwTruncHam2 ε) (w τ)).dPhi) x =
        ((ε * (Δ ((w τ).2.1 : E → ℝ) x - ‖(w τ).1 x‖ ^ 2) +
          ε ^ 2 * (-((star ((w τ).1 x) * Δ ((w τ).1 : E → ℂ) x +
            (w τ).1 x * star (Δ ((w τ).1 : E → ℂ) x)).re / 4) +
            (w τ).2.1 x * ‖(w τ).1 x‖ ^ 2) : ℝ) : ℂ) := by
      rw [neg_varGradAt_kgwTruncHam2_dPhi]
      simp only [add_apply, sub_apply, smul_apply, schwartzMul_apply, ofRealSchwartz_apply,
        conjSchwartz_apply, hlap, SchwartzMap.laplacian_apply, laplacian_coe_conjSchwartz, hnorm,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, ofReal_re_star_add_div_four]
      ring
    rw [show -((varGradAt (kgwTruncHam2 ε) (w τ)).dPhi x).re =
        ((-(varGradAt (kgwTruncHam2 ε) (w τ)).dPhi) x).re by simp, hdPhi, Complex.ofReal_re]

/-- At `ε = 0`, every unperturbed trajectory `flowH0 · w₀` solves the second-order equations. -/
theorem isSecondOrderKGWHamiltonEq_zero_flowH0 (w₀ : BirkhoffPhaseSpace E) :
    IsSecondOrderKGWHamiltonEq 0 (fun τ ↦ flowH0 τ w₀) := by
  have h1 := (isFirstOrderKGWHamiltonEq_iff_explicit 0 (fun τ ↦ flowH0 τ w₀)).mp
    (isFirstOrderKGWHamiltonEq_zero_flowH0 w₀)
  rw [isSecondOrderKGWHamiltonEq_iff_explicit]; rcases h1 with ⟨hdiff, hdψ, _, _⟩
  refine ⟨hdiff, fun τ x ↦ ?_, fun τ x ↦ by simp, fun τ x ↦ by simp⟩
  have h0 := hdψ τ x; simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0; simpa using h0

end SecondOrderHamiltonian

/-! ### 3. Gauge Removal, Slow-Time Rescaling, and Hermite Ground-State Witnesses -/

section SlowSecondOrderModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Repaired slow-time first-order Hamiltonian PDE system from `IsSecondOrderKGWHamiltonEq`
under `ψ(τ) = e^{-i τ} Ψ(T)` and `T = ε τ`, with `Ψ* ΔΨ - Ψ ΔΨ*` in the `ϕ`-equation. -/
def IsSlowSecondOrderHamiltonSystem (ε : ℝ) (Ψ : ℝ → E → ℂ) (ϕ p_ϕ : ℝ → E → ℝ) : Prop :=
  (∀ T, ContDiff ℝ 4 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T) ∧ ContDiff ℝ 2 (p_ϕ T)) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T ∧
      DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧ DifferentiableAt ℝ (fun s ↦ p_ϕ s x) T) ∧
    (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
      (-(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) +
        (ε : ℂ) * (-(1 / 8 : ℂ) * Δ (Δ (Ψ T)) x +
          (1 / 4 : ℂ) * ((ϕ T x : ℂ) * Δ (Ψ T) x + Δ (fun y ↦ (ϕ T y : ℂ) * Ψ T y) x) +
          (Complex.I / 16) * ((p_ϕ T x : ℂ) * Δ (Ψ T) x - Δ (fun y ↦ (p_ϕ T y : ℂ) * Ψ T y) x) -
          (1 / 2 : ℂ) * (ϕ T x : ℂ) ^ 2 * Ψ T x +
          (1 / 8 : ℂ) * ((‖Ψ T x‖ ^ 2 : ℝ) : ℂ) * Ψ T x)) ∧
    (∀ T x, ε * deriv (fun s ↦ ϕ s x) T = p_ϕ T x +
      ε ^ 2 * ((Complex.I * (star (Ψ T x) * Δ (Ψ T) x - Ψ T x * star (Δ (Ψ T) x))) / 16).re) ∧
    (∀ T x, deriv (fun s ↦ p_ϕ s x) T = (Δ (ϕ T) x - ‖Ψ T x‖ ^ 2) +
      ε * (-((star (Ψ T x) * Δ (Ψ T) x + Ψ T x * star (Δ (Ψ T) x)).re / 4) +
        ϕ T x * ‖Ψ T x‖ ^ 2))

theorem isSlowSecondOrderHamiltonSystem_def (ε : ℝ) (Ψ : ℝ → E → ℂ) (ϕ p_ϕ : ℝ → E → ℝ) :
    IsSlowSecondOrderHamiltonSystem ε Ψ ϕ p_ϕ ↔
      (∀ T, ContDiff ℝ 4 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T) ∧ ContDiff ℝ 2 (p_ϕ T)) ∧
        (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T ∧
          DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧ DifferentiableAt ℝ (fun s ↦ p_ϕ s x) T) ∧
        (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
          (-(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) +
            (ε : ℂ) * (-(1 / 8 : ℂ) * Δ (Δ (Ψ T)) x +
              (1 / 4 : ℂ) * ((ϕ T x : ℂ) * Δ (Ψ T) x + Δ (fun y ↦ (ϕ T y : ℂ) * Ψ T y) x) +
              (Complex.I / 16) *
                ((p_ϕ T x : ℂ) * Δ (Ψ T) x - Δ (fun y ↦ (p_ϕ T y : ℂ) * Ψ T y) x) -
              (1 / 2 : ℂ) * (ϕ T x : ℂ) ^ 2 * Ψ T x +
              (1 / 8 : ℂ) * ((‖Ψ T x‖ ^ 2 : ℝ) : ℂ) * Ψ T x)) ∧
        (∀ T x, ε * deriv (fun s ↦ ϕ s x) T = p_ϕ T x +
          ε ^ 2 * ((Complex.I * (star (Ψ T x) * Δ (Ψ T) x - Ψ T x * star (Δ (Ψ T) x))) / 16).re) ∧
        (∀ T x, deriv (fun s ↦ p_ϕ s x) T = (Δ (ϕ T) x - ‖Ψ T x‖ ^ 2) +
          ε * (-((star (Ψ T x) * Δ (Ψ T) x + Ψ T x * star (Δ (Ψ T) x)).re / 4) +
            ϕ T x * ‖Ψ T x‖ ^ 2)) := by rfl

/-- Complexified `ϕ`-evolution equation along `IsSlowSecondOrderHamiltonSystem`. -/
theorem slowSecondOrder_phi_eq_complex {ε : ℝ} {Ψ : ℝ → E → ℂ} {ϕ p_ϕ : ℝ → E → ℝ}
    (hsys : IsSlowSecondOrderHamiltonSystem ε Ψ ϕ p_ϕ) (T : ℝ) (x : E) :
    ((ε * deriv (fun s ↦ ϕ s x) T : ℝ) : ℂ) = (p_ϕ T x : ℂ) + ((ε ^ 2 : ℝ) : ℂ) *
      (Complex.I * (star (Ψ T x) * Δ (Ψ T) x - Ψ T x * star (Δ (Ψ T) x)) / 16) := by
  rw [hsys.2.2.2.1 T x, Complex.ofReal_add, Complex.ofReal_mul, ofReal_re_I_mul_star_sub]; ring

private lemma laplacian_unit_phase_laws {Ψ : E → ℂ} {ϕ p_ϕ : E → ℝ}
    (hΨ : ContDiff ℝ 4 Ψ) (hϕ : ContDiff ℝ 2 ϕ) (hp : ContDiff ℝ 2 p_ϕ) (u : ℂ) (x : E) :
    Δ (u • Ψ) = u • Δ Ψ ∧ Δ (Δ (u • Ψ)) x = u * Δ (Δ Ψ) x ∧
      Δ (fun y ↦ (ϕ y : ℂ) * (u • Ψ) y) x = u * Δ (fun y ↦ (ϕ y : ℂ) * Ψ y) x ∧
      Δ (fun y ↦ (p_ϕ y : ℂ) * (u • Ψ) y) x = u * Δ (fun y ↦ (p_ϕ y : ℂ) * Ψ y) x := by
  have hΨ2 : ContDiff ℝ 2 Ψ := hΨ.of_le (by norm_num)
  have hlap1 : Δ (u • Ψ) = u • Δ Ψ :=
    funext fun y ↦ InnerProductSpace.laplacian_smul u hΨ2.contDiffAt
  have hlapΨ_cd : ContDiff ℝ 2 (Δ Ψ) := hΨ.laplacian (m := 2) (by norm_num)
  have hmul_ϕ_cd : ContDiff ℝ 2 (fun y ↦ (ϕ y : ℂ) * Ψ y) :=
    (Complex.ofRealCLM.contDiff.comp hϕ).mul hΨ2
  have hmul_p_cd : ContDiff ℝ 2 (fun y ↦ (p_ϕ y : ℂ) * Ψ y) :=
    (Complex.ofRealCLM.contDiff.comp hp).mul hΨ2
  have hfn_ϕ : (fun y ↦ (ϕ y : ℂ) * (u • Ψ) y) = u • fun y ↦ (ϕ y : ℂ) * Ψ y :=
    funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hfn_p : (fun y ↦ (p_ϕ y : ℂ) * (u • Ψ) y) = u • fun y ↦ (p_ϕ y : ℂ) * Ψ y :=
    funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hlap1, ?_, ?_, ?_⟩
  · rw [hlap1, InnerProductSpace.laplacian_smul u hlapΨ_cd.contDiffAt, smul_eq_mul]
  · rw [hfn_ϕ, InnerProductSpace.laplacian_smul u hmul_ϕ_cd.contDiffAt, smul_eq_mul]
  · rw [hfn_p, InnerProductSpace.laplacian_smul u hmul_p_cd.contDiffAt, smul_eq_mul]

section EquivalenceWithFastTime

variable [MeasurableSpace E] [BorelSpace E]

/-- Exact slow-time equivalence (`T = ε τ`, `ε ≠ 0`) between `IsSecondOrderKGWHamiltonEq ε w` and
`IsSlowSecondOrderHamiltonSystem ε` on `slowGaugePsi ε w`. -/
theorem isSecondOrderKGWHamiltonEq_iff_isSlowSecondOrderHamiltonSystem {ε : ℝ} (hε : ε ≠ 0)
    (w : ℝ → BirkhoffPhaseSpace E) :
    IsSecondOrderKGWHamiltonEq ε w ↔
      IsSlowSecondOrderHamiltonSystem ε (fun T x ↦ slowGaugePsi ε w T x)
        (fun T x ↦ (w (T / ε)).2.1 x) (fun T x ↦ (w (T / ε)).2.2 x) := by
  set Ψ_slow : ℝ → 𝓢(E, ℂ) := slowGaugePsi ε w
  set ϕ_slow : ℝ → 𝓢(E, ℝ) := fun T ↦ (w (T / ε)).2.1
  set p_slow : ℝ → 𝓢(E, ℝ) := fun T ↦ (w (T / ε)).2.2
  rw [isSecondOrderKGWHamiltonEq_iff_explicit, isSlowSecondOrderHamiltonSystem_def]
  constructor
  · rintro ⟨hdiff, hdψ, hdϕ, hdp⟩
    have hexp_pos : ∀ T : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((s / ε : ℝ) : ℂ)))
        (((ε⁻¹ : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * ((T / ε : ℝ) : ℂ))) T := fun T ↦
      ((hasDerivAt_exp_mul_I ε⁻¹ T).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; congr 1; push_cast; ring)).congr_deriv
        (by congr 2; push_cast; ring)
    have hw_slow : ∀ T x, HasDerivAt (fun s ↦ (w (s / ε)).1 x)
        (ε⁻¹ • deriv (fun τ ↦ (w τ).1 x) (T / ε)) T := fun T x ↦ by
      simpa only [div_eq_inv_mul] using hasDerivAt_const_mul_arg ε⁻¹ (fun τ ↦ (hdiff τ x).1) T
    have hϕ_d : ∀ T x, HasDerivAt (fun s ↦ ϕ_slow s x)
        (ε⁻¹ * deriv (fun τ ↦ (w τ).2.1 x) (T / ε)) T := fun T x ↦ by
      simpa only [ϕ_slow, div_eq_inv_mul, smul_eq_mul] using
        hasDerivAt_const_mul_arg ε⁻¹ (fun τ ↦ (hdiff τ x).2.1) T
    have hp_d : ∀ T x, HasDerivAt (fun s ↦ p_slow s x)
        (ε⁻¹ * deriv (fun τ ↦ (w τ).2.2 x) (T / ε)) T := fun T x ↦ by
      simpa only [p_slow, div_eq_inv_mul, smul_eq_mul] using
        hasDerivAt_const_mul_arg ε⁻¹ (fun τ ↦ (hdiff τ x).2.2) T
    have hΨ_d : ∀ T x, HasDerivAt (fun s ↦ Ψ_slow s x)
        (((ε⁻¹ : ℝ) : ℂ) * Complex.I * Ψ_slow T x + Complex.exp (Complex.I * ((T / ε : ℝ) : ℂ)) *
          (((ε⁻¹ : ℝ) : ℂ) * deriv (fun τ ↦ (w τ).1 x) (T / ε))) T := fun T x ↦
      (((hexp_pos T).mul (hw_slow T x)).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun s ↦ by simp only [Ψ_slow, slowGaugePsi_apply, Pi.mul_apply])).congr_deriv
        (by simp only [Ψ_slow, slowGaugePsi_apply, Complex.real_smul]; ring)
    have hw_eq : ∀ T, ((w (T / ε)).1 : E → ℂ) =
        Complex.exp (-Complex.I * ((T / ε : ℝ) : ℂ)) • (Ψ_slow T : E → ℂ) := fun T ↦
      funext fun y ↦ by
        simp only [Ψ_slow, slowGaugePsi_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Complex.exp_add]
        rw [show -Complex.I * ((T / ε : ℝ) : ℂ) + Complex.I * ((T / ε : ℝ) : ℂ) = 0 by ring,
          Complex.exp_zero, one_mul]
    have hlap1_slow : ∀ T x, Δ ((w (T / ε)).1 : E → ℂ) x =
        Complex.exp (-Complex.I * ((T / ε : ℝ) : ℂ)) * Δ (Ψ_slow T : E → ℂ) x := fun T x ↦ by
      rw [hw_eq T, InnerProductSpace.laplacian_smul _
        (((Ψ_slow T).smooth ⊤).of_le (by simp)).contDiffAt, smul_eq_mul]
    refine ⟨fun T ↦ ⟨((Ψ_slow T).smooth ⊤).of_le (by simp),
        ((ϕ_slow T).smooth ⊤).of_le (by simp), ((p_slow T).smooth ⊤).of_le (by simp)⟩,
      fun T x ↦ ⟨(hΨ_d T x).differentiableAt, (hϕ_d T x).differentiableAt,
        (hp_d T x).differentiableAt⟩, fun T x ↦ ?_, fun T x ↦ ?_, fun T x ↦ ?_⟩
    · set τ : ℝ := T / ε
      set ePos : ℂ := Complex.exp (Complex.I * (τ : ℂ))
      set eNeg : ℂ := Complex.exp (-Complex.I * (τ : ℂ))
      have he1 : ePos * eNeg = 1 := by simp [ePos, eNeg, ← Complex.exp_add]
      obtain ⟨hlap1, hlap2, hlap_ϕ, hlap_p⟩ := laplacian_unit_phase_laws
        (((Ψ_slow T).smooth ⊤).of_le (by simp)) (((ϕ_slow T).smooth ⊤).of_le (by simp))
        (((p_slow T).smooth ⊤).of_le (by simp)) eNeg x
      obtain ⟨_, hcub, _, _⟩ := unit_phase_algebra (norm_exp_neg_I_mul τ) (Ψ_slow T x) 0
      have hfast := hdψ τ x
      rw [hw_eq T, hlap2, hlap_ϕ, hlap_p, hlap1,
        show (eNeg • (Ψ_slow T : E → ℂ)) x = eNeg * Ψ_slow T x from rfl,
        show (eNeg • Δ (Ψ_slow T : E → ℂ)) x = eNeg * Δ (Ψ_slow T : E → ℂ) x from rfl,
        hcub] at hfast
      rw [(hΨ_d T x).deriv]
      have hI_lhs : Complex.I * (((ε⁻¹ : ℝ) : ℂ) * Complex.I * Ψ_slow T x +
            ePos * (((ε⁻¹ : ℝ) : ℂ) * deriv (fun s ↦ (w s).1 x) τ)) =
          ((ε⁻¹ : ℝ) : ℂ) * (-Ψ_slow T x + ePos * (Complex.I * deriv (fun s ↦ (w s).1 x) τ)) := by
        linear_combination (((ε⁻¹ : ℝ) : ℂ) * Ψ_slow T x) * Complex.I_mul_I
      have hinvC : ((ε⁻¹ : ℝ) : ℂ) * (ε : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hε, Complex.ofReal_one]
      have hsqC : ((ε⁻¹ : ℝ) : ℂ) * ((ε ^ 2 : ℝ) : ℂ) = (ε : ℂ) := by
        rw [← Complex.ofReal_mul, show ε⁻¹ * ε ^ 2 = ε by field_simp [hε]]
      let A₁ : ℂ := -(1 / 2 : ℂ) * Δ (Ψ_slow T : E → ℂ) x + ((w (T / ε)).2.1 x : ℂ) * Ψ_slow T x
      let A₂ : ℂ := -(1 / 8 : ℂ) * Δ (Δ (Ψ_slow T : E → ℂ)) x +
        (1 / 4 : ℂ) * (((w (T / ε)).2.1 x : ℂ) * Δ (Ψ_slow T : E → ℂ) x +
          Δ (fun y ↦ ((w (T / ε)).2.1 y : ℂ) * Ψ_slow T y) x) +
        (Complex.I / 16) * (((w (T / ε)).2.2 x : ℂ) * Δ (Ψ_slow T : E → ℂ) x -
          Δ (fun y ↦ ((w (T / ε)).2.2 y : ℂ) * Ψ_slow T y) x) -
        (1 / 2 : ℂ) * ((w (T / ε)).2.1 x : ℂ) ^ 2 * Ψ_slow T x +
        (1 / 8 : ℂ) * ((‖Ψ_slow T x‖ ^ 2 : ℝ) : ℂ) * Ψ_slow T x
      rw [hI_lhs, hfast]; dsimp only [ϕ_slow, p_slow, τ, A₁, A₂]
      linear_combination
        ((ε⁻¹ : ℝ) : ℂ) * (Ψ_slow T x + (ε : ℂ) * A₁ + ((ε ^ 2 : ℝ) : ℂ) * A₂) * he1 +
          A₁ * hinvC + A₂ * hsqC
    · obtain ⟨_, _, hsub, _⟩ := unit_phase_algebra (norm_exp_neg_I_mul (T / ε))
        (Ψ_slow T x) (Δ (Ψ_slow T : E → ℂ) x)
      rw [(hϕ_d T x).deriv, mul_inv_cancel_left₀ hε, hdϕ (T / ε) x, congrFun (hw_eq T) x,
        hlap1_slow T x, Pi.smul_apply, smul_eq_mul, hsub]
    · obtain ⟨hnorm, _, _, hadd⟩ := unit_phase_algebra (norm_exp_neg_I_mul (T / ε))
        (Ψ_slow T x) (Δ (Ψ_slow T : E → ℂ) x)
      rw [(hp_d T x).deriv, hdp (T / ε) x, congrFun (hw_eq T) x, hlap1_slow T x, Pi.smul_apply,
        smul_eq_mul, hadd, hnorm]
      field_simp [hε]
  · rintro ⟨hcd, hdiff_slow, heqΨ_slow, heqϕ_slow, heqp_slow⟩
    have hexp_neg : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
        (-Complex.I * Complex.exp (-Complex.I * (τ : ℂ))) τ := fun τ ↦ by
      simpa using hasDerivAt_exp_mul_I (-1) τ
    have hΨ_comp : ∀ τ x, HasDerivAt (fun s ↦ Ψ_slow (ε * s) x)
        (ε • deriv (fun T ↦ Ψ_slow T x) (ε * τ)) τ := fun τ x ↦
      hasDerivAt_const_mul_arg ε (fun T ↦ (hdiff_slow T x).1) τ
    have hϕ_comp : ∀ τ x, HasDerivAt (fun s ↦ (w s).2.1 x)
        (ε * deriv (fun T ↦ ϕ_slow T x) (ε * τ)) τ := fun τ x ↦
      ((hasDerivAt_const_mul_arg ε (fun T ↦ (hdiff_slow T x).2.1) τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [ϕ_slow]; rw [mul_div_cancel_left₀ s hε])).congr_deriv (smul_eq_mul _ _)
    have hp_comp : ∀ τ x, HasDerivAt (fun s ↦ (w s).2.2 x)
        (ε * deriv (fun T ↦ p_slow T x) (ε * τ)) τ := fun τ x ↦
      ((hasDerivAt_const_mul_arg ε (fun T ↦ (hdiff_slow T x).2.2) τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [p_slow]; rw [mul_div_cancel_left₀ s hε])).congr_deriv (smul_eq_mul _ _)
    have hw_inv : ∀ s, (w s).1 = Complex.exp (-Complex.I * (s : ℂ)) • Ψ_slow (ε * s) := fun s ↦ by
      ext x; simp only [Ψ_slow, slowGaugePsi_apply, mul_div_cancel_left₀ s hε, smul_apply,
        smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      rw [show -Complex.I * (s : ℂ) + Complex.I * (s : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
    have hψ_d : ∀ τ x, HasDerivAt (fun s ↦ (w s).1 x)
        (-Complex.I * (w τ).1 x + Complex.exp (-Complex.I * (τ : ℂ)) *
          ((ε : ℂ) * deriv (fun T ↦ Ψ_slow T x) (ε * τ))) τ := fun τ x ↦
      (((hexp_neg τ).mul (hΨ_comp τ x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by rw [Pi.mul_apply, hw_inv s]; rfl)).congr_deriv
        (by rw [hw_inv τ, smul_apply, smul_eq_mul, Complex.real_smul]; ring)
    have hlap1_fast : ∀ τ x, Δ ((w τ).1 : E → ℂ) x =
        Complex.exp (-Complex.I * (τ : ℂ)) * Δ (Ψ_slow (ε * τ) : E → ℂ) x := fun τ x ↦ by
      rw [show ((w τ).1 : E → ℂ) =
          Complex.exp (-Complex.I * (τ : ℂ)) • (Ψ_slow (ε * τ) : E → ℂ) by rw [hw_inv τ]; rfl,
        InnerProductSpace.laplacian_smul _ ((hcd (ε * τ)).1.of_le (by norm_num)).contDiffAt,
        smul_eq_mul]
    refine ⟨fun τ x ↦ ⟨(hψ_d τ x).differentiableAt, (hϕ_comp τ x).differentiableAt,
        (hp_comp τ x).differentiableAt⟩, fun τ x ↦ ?_, fun τ x ↦ ?_, fun τ x ↦ ?_⟩
    · set T : ℝ := ε * τ
      set eNeg : ℂ := Complex.exp (-Complex.I * (τ : ℂ))
      have hw_fn : ((w τ).1 : E → ℂ) = eNeg • (Ψ_slow T : E → ℂ) := by rw [hw_inv τ]; rfl
      have hϕ_eq : (w τ).2.1 = ϕ_slow T := by
        dsimp only [ϕ_slow, T]; rw [mul_div_cancel_left₀ τ hε]
      have hp_eq : (w τ).2.2 = p_slow T := by
        dsimp only [p_slow, T]; rw [mul_div_cancel_left₀ τ hε]
      obtain ⟨hlap1, hlap2, hlap_ϕ, hlap_p⟩ := laplacian_unit_phase_laws (hcd T).1 (hcd T).2.1
        (hcd T).2.2 eNeg x
      obtain ⟨_, hcub, _, _⟩ := unit_phase_algebra (norm_exp_neg_I_mul τ) (Ψ_slow T x) 0
      rw [(hψ_d τ x).deriv]
      have hI_lhs : Complex.I * (-Complex.I * (w τ).1 x +
            eNeg * ((ε : ℂ) * deriv (fun s ↦ Ψ_slow s x) T)) =
          (w τ).1 x + eNeg * (ε : ℂ) * (Complex.I * deriv (fun s ↦ Ψ_slow s x) T) := by
        linear_combination -((w τ).1 x) * Complex.I_mul_I
      rw [hI_lhs, heqΨ_slow T x, hw_fn, hϕ_eq, hp_eq, hlap2, hlap_ϕ, hlap_p, hlap1,
        show (eNeg • (Ψ_slow T : E → ℂ)) x = eNeg * Ψ_slow T x from rfl,
        show (eNeg • Δ (Ψ_slow T : E → ℂ)) x = eNeg * Δ (Ψ_slow T : E → ℂ) x from rfl, hcub]
      push_cast; ring
    · obtain ⟨_, _, hsub, _⟩ := unit_phase_algebra (norm_exp_neg_I_mul τ)
        (Ψ_slow (ε * τ) x) (Δ (Ψ_slow (ε * τ) : E → ℂ) x)
      rw [(hϕ_comp τ x).deriv, heqϕ_slow (ε * τ) x,
        show p_slow (ε * τ) x = (w τ).2.2 x by dsimp only [p_slow]; rw [mul_div_cancel_left₀ τ hε],
        show (w τ).1 x = Complex.exp (-Complex.I * (τ : ℂ)) * Ψ_slow (ε * τ) x by
          rw [hw_inv τ, smul_apply, smul_eq_mul], hlap1_fast τ x, hsub]
    · obtain ⟨hnorm, _, _, hadd⟩ := unit_phase_algebra (norm_exp_neg_I_mul τ)
        (Ψ_slow (ε * τ) x) (Δ (Ψ_slow (ε * τ) : E → ℂ) x)
      rw [(hp_comp τ x).deriv, heqp_slow (ε * τ) x,
        show (w (ε * τ / ε)).2.1 = (w τ).2.1 by rw [mul_div_cancel_left₀ τ hε],
        show (w τ).1 x = Complex.exp (-Complex.I * (τ : ℂ)) * Ψ_slow (ε * τ) x by
          rw [hw_inv τ, smul_apply, smul_eq_mul], hlap1_fast τ x, hadd, hnorm]; ring

end EquivalenceWithFastTime
end SlowSecondOrderModels

section HermiteCounterexample

/-- Pointwise positivity `0 < hermiteSchwartz3 0 0` of the 3D Hermite ground state at `0`. -/
theorem hermiteSchwartz3_zero_origin_pos : 0 < hermiteSchwartz3 0 0 := by
  rw [hermiteSchwartz3_apply]
  refine Finset.prod_pos fun _ _ ↦ ?_
  simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero]; positivity

/-- Exact Laplacian evaluation `Δ (hermiteSchwartz3 0) 0 = -3 * hermiteSchwartz3 0 0`. -/
theorem laplacian_hermiteSchwartz3_zero_origin :
    Δ (hermiteSchwartz3 0) 0 = -3 * hermiteSchwartz3 0 0 := by
  let c : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 3
  let ρ : ℝ → ℝ := fun s ↦ c * Real.exp (-(1 / 2 : ℝ) * s)
  have hfn : (hermiteSchwartz3 0 : Space3 → ℝ) = fun y ↦ ρ (‖y‖ ^ 2) := by
    ext y; rw [hermiteSchwartz3_apply]
    simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero, div_eq_mul_inv,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hnsq : ‖y‖ ^ 2 = ∑ i : Fin 3, y i ^ 2 := (EuclideanSpace.norm_sq_eq y).trans
      (Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (y i) ▸ sq_abs (y i))
    have hsum : (∑ i : Fin 3, -(y i ^ 2 * 2⁻¹)) = -(1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      rw [hnsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; dsimp only [ρ, c]; ring
  have hρ_cd : ContDiff ℝ 2 ρ :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hdρ0 : HasDerivAt ρ (-(1 / 2 : ℝ) * c) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s) (-(1 / 2 : ℝ)) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-(1 / 2 : ℝ))
    exact ((((Real.hasDerivAt_exp _).comp (0 : ℝ) hlin).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp; ring)
  rw [SchwartzMap.laplacian_apply, congrFun (congrArg (Δ ·) hfn) 0, hρ_cd.laplacian_comp_norm_sq 0,
    finrank_euclideanSpace_fin, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add,
    hdρ0.deriv, show c = hermiteSchwartz3 0 0 by simpa [ρ] using (congrFun hfn 0).symm]
  ring

/-- Strict negativity `Δ (hermiteSchwartz3 0) 0 < 0` of the 3D Hermite ground-state Laplacian. -/
theorem laplacian_hermiteSchwartz3_zero_origin_neg : Δ (hermiteSchwartz3 0) 0 < 0 := by
  rw [laplacian_hermiteSchwartz3_zero_origin]; linarith [hermiteSchwartz3_zero_origin_pos]

/-- Nonvanishing `Δ (hermiteSchwartz3 0) 0 ≠ 0` of the 3D Hermite ground-state Laplacian. -/
theorem laplacian_hermiteSchwartz3_zero_origin_ne_zero : Δ (hermiteSchwartz3 0) 0 ≠ 0 :=
  laplacian_hermiteSchwartz3_zero_origin_neg.ne

private lemma exp_neg_I_mul_pi_div_two :
    Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  norm_cast; rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma real_schwartz_pi_div_two_discrepancy (f : 𝓢(Space3, ℝ)) {x₀ : Space3}
    (hprod : f x₀ * Δ f x₀ < 0) :
    let Ψ₀ : 𝓢(Space3, ℂ) := ofRealSchwartz f
    let ψ : 𝓢(Space3, ℂ) := Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • Ψ₀
    ψ = -Complex.I • Ψ₀ ∧
      (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - Ψ₀ x₀ * star (Δ Ψ₀ x₀))) / 16 = 0 ∧
      (Complex.I * (star (ψ x₀) * Δ ψ x₀ - ψ x₀ * star (Δ ψ x₀))) / 16 = 0 ∧
      ∀ ε : ℝ, ε ≠ 0 →
        (((ε ^ 2 : ℝ) : ℂ) *
          (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16)).im ≠ 0 ∧
        ((ε ^ 2 : ℝ) : ℂ) *
          (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16) ≠
          ((ε ^ 2 : ℝ) : ℂ) *
            (Complex.I * (star (ψ x₀) * Δ ψ x₀ - ψ x₀ * star (Δ ψ x₀)) / 16) := by
  intro Ψ₀ ψ
  have hψ_eq : ψ = -Complex.I • Ψ₀ := by dsimp only [ψ]; rw [exp_neg_I_mul_pi_div_two]
  set a : ℝ := f x₀; set b : ℝ := Δ f x₀
  have hΨ₀_val : Ψ₀ x₀ = (a : ℂ) := ofRealSchwartz_apply f x₀
  have hΔΨ₀ : Δ Ψ₀ x₀ = (b : ℂ) := by
    rw [show Ψ₀ = ofRealSchwartz f from rfl, ← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  have hΔψ : Δ ψ x₀ = -Complex.I * (b : ℂ) := by
    have hsmul : Δ (-Complex.I • Ψ₀) = -Complex.I • Δ Ψ₀ := by
      ext y; simp [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ Space3),
        LineDeriv.lineDerivOp_smul, Finset.mul_sum]
    rw [hψ_eq, hsmul, smul_apply, smul_eq_mul, hΔΨ₀]
  have hψ_val : ψ x₀ = -Complex.I * (a : ℂ) := by rw [hψ_eq, smul_apply, smul_eq_mul, hΨ₀_val]
  have htrue_Ψ : (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - Ψ₀ x₀ * star (Δ Ψ₀ x₀))) / 16 = 0 := by
    rw [hΨ₀_val, hΔΨ₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, sub_self,
      mul_zero, zero_div]
  have htrue_ψ : (Complex.I * (star (ψ x₀) * Δ ψ x₀ - ψ x₀ * star (Δ ψ x₀))) / 16 = 0 := by
    rw [hψ_val, hΔψ, star_mul', star_mul', star_neg, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]; ring
  refine ⟨hψ_eq, htrue_Ψ, htrue_ψ, fun ε hε ↦ ?_⟩
  let c : ℝ := (1 / 16 : ℝ) * ε ^ 2 * (a * b)
  have hsimp : ((ε ^ 2 : ℝ) : ℂ) *
      (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16) =
      -(c : ℂ) + (c : ℂ) * Complex.I := by
    rw [hΨ₀_val, hψ_val, hΔΨ₀]; dsimp only [c]; simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast; linear_combination ((1 / 16 : ℂ) * (ε : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) * Complex.I_sq
  have him_neg : (((ε ^ 2 : ℝ) : ℂ) *
      (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16)).im < 0 := by
    have him_eq : (((ε ^ 2 : ℝ) : ℂ) *
        (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16)).im = c := by
      rw [congrArg Complex.im hsimp, Complex.add_im, Complex.neg_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [him_eq]; dsimp only [c]; nlinarith [sq_pos_of_ne_zero hε, hprod]
  refine ⟨him_neg.ne, fun heq ↦ him_neg.ne ?_⟩
  rw [htrue_ψ, mul_zero] at heq; simpa using congrArg Complex.im heq

/-- Unit-normalized 3D Hermite ground-state counterexample at `x = 0` and `τ = π / 2`
(`ψ = e^{-i τ} Ψ₀ = -i Ψ₀`) showing that for every `ε ≠ 0` the true bracket vanishes while the
printed mixed term `ε² (i (Ψ₀* ΔΨ₀ - ψ ΔΨ₀*) / 16)` has strictly nonzero imaginary part. -/
theorem counterexample_printed_secondOrder_phi_space3 :
    let Ψ₀ : 𝓢(Space3, ℂ) := ofRealSchwartz (hermiteSchwartz3 0)
    let τ : ℝ := Real.pi / 2
    let ψ : 𝓢(Space3, ℂ) := Complex.exp (-Complex.I * (τ : ℂ)) • Ψ₀
    (∫ x : Space3, ‖Ψ₀ x‖ ^ 2) = 1 ∧ kgwH (ψ, 0, 0) = 1 ∧ ψ = -Complex.I • Ψ₀ ∧
      Δ (hermiteSchwartz3 0) 0 = -3 * hermiteSchwartz3 0 0 ∧ Δ (hermiteSchwartz3 0) 0 ≠ 0 ∧
      (Complex.I * (star (Ψ₀ 0) * Δ Ψ₀ 0 - Ψ₀ 0 * star (Δ Ψ₀ 0))) / 16 = 0 ∧
      (Complex.I * (star (ψ 0) * Δ ψ 0 - ψ 0 * star (Δ ψ 0))) / 16 =
        (Complex.I * (star (Ψ₀ 0) * Δ Ψ₀ 0 - Ψ₀ 0 * star (Δ Ψ₀ 0))) / 16 ∧
      ∀ ε : ℝ, ε ≠ 0 →
        (((ε ^ 2 : ℝ) : ℂ) *
          (Complex.I * (star (Ψ₀ 0) * Δ Ψ₀ 0 - ψ 0 * star (Δ Ψ₀ 0)) / 16)).im ≠ 0 ∧
        ((ε ^ 2 : ℝ) : ℂ) *
          (Complex.I * (star (Ψ₀ 0) * Δ Ψ₀ 0 - ψ 0 * star (Δ Ψ₀ 0)) / 16) ≠
          ((ε ^ 2 : ℝ) : ℂ) *
            (Complex.I * (star (ψ 0) * Δ ψ 0 - ψ 0 * star (Δ ψ 0)) / 16) := by
  intro Ψ₀ τ ψ
  have hint_sq : (∫ x : Space3, ‖Ψ₀ x‖ ^ 2) = 1 := by
    have hpt : ∀ x : Space3, ‖Ψ₀ x‖ ^ 2 = hermiteSchwartz3 0 x * hermiteSchwartz3 0 x := fun x ↦ by
      dsimp only [Ψ₀]; rw [ofRealSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hpt]; simpa using (isOrthonormalSchwartzFamily_iff_ite hermiteSchwartz3).mp
      isOrthonormalSchwartzFamily_hermiteSchwartz3 0 0
  have hprod : hermiteSchwartz3 0 0 * Δ (hermiteSchwartz3 0) 0 < 0 := by
    rw [laplacian_hermiteSchwartz3_zero_origin]
    nlinarith [sq_pos_of_pos hermiteSchwartz3_zero_origin_pos]
  obtain ⟨hψ_eq, htrue_Ψ, htrue_ψ, hdiscr⟩ :=
    real_schwartz_pi_div_two_discrepancy (hermiteSchwartz3 0) hprod
  have hkgwH : kgwH (ψ, 0, 0) = 1 := by
    have hof : (∫ x : Space3, ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) = ((∫ x : Space3, ‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    have hpt : ∀ x : Space3, ‖ψ x‖ ^ 2 = ‖Ψ₀ x‖ ^ 2 := fun x ↦ by
      dsimp only [ψ]; rw [smul_apply, smul_eq_mul, norm_mul, norm_exp_neg_I_mul, one_mul]
    rw [kgwH_eq_integral_norm_sq]; dsimp only; rw [hof]; simp_rw [hpt, hint_sq, Complex.ofReal_one]
  exact ⟨hint_sq, hkgwH, hψ_eq, laplacian_hermiteSchwartz3_zero_origin,
    laplacian_hermiteSchwartz3_zero_origin_ne_zero, htrue_Ψ, htrue_ψ.trans htrue_Ψ.symm, hdiscr⟩

/-- Existence of `x₀ : Space3` where `hermiteGroundState3 x₀ * Δ hermiteGroundState3 x₀ < 0`. -/
theorem exists_mul_laplacian_hermiteGroundState3_neg :
    ∃ x₀ : Space3, hermiteGroundState3 x₀ * Δ hermiteGroundState3 x₀ < 0 := by
  by_contra! hnonneg
  have hint_grad : ∫ x : Space3, gradDot hermiteGroundState3 hermiteGroundState3 x ≤ 0 := by
    rw [integral_gradDot_eq_neg_integral_mul_laplacian, Left.neg_nonpos_iff]
    exact integral_nonneg hnonneg
  have hgrad_nonneg : ∀ x : Space3, 0 ≤ gradDot hermiteGroundState3 hermiteGroundState3 x :=
    fun x ↦ by rw [gradDot_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hint_zero : ∫ x : Space3, gradDot hermiteGroundState3 hermiteGroundState3 x = 0 :=
    le_antisymm hint_grad (integral_nonneg hgrad_nonneg)
  have hae : gradDot hermiteGroundState3 hermiteGroundState3 =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hgrad_nonneg
      (gradDot hermiteGroundState3 hermiteGroundState3).integrable).mp hint_zero
  have hgrad_eq_zero : ∀ x : Space3, gradDot hermiteGroundState3 hermiteGroundState3 x = 0 :=
    fun x ↦ congrFun ((Continuous.ae_eq_iff_eq (μ := volume)
      (gradDot hermiteGroundState3 hermiteGroundState3).continuous continuous_zero).mp hae) x
  have hfderiv_zero : ∀ x : Space3, fderiv ℝ (hermiteGroundState3 : Space3 → ℝ) x = 0 := fun x ↦ by
    set b := stdOrthonormalBasis ℝ Space3
    have hsum := hgrad_eq_zero x; rw [gradDot_apply] at hsum
    have hbi : ∀ i, fderiv ℝ (hermiteGroundState3 : Space3 → ℝ) x (b i) = 0 := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg
        (∂_{b j} hermiteGroundState3 x)).mp hsum i (Finset.mem_univ i)
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using mul_self_eq_zero.mp hi0
    ext v; change (fderiv ℝ (hermiteGroundState3 : Space3 → ℝ) x) v = 0
    rw [← b.sum_repr' v, map_sum]
    simp only [ContinuousLinearMap.map_smul, hbi, smul_zero, Finset.sum_const_zero]
  have hdiff1 : Differentiable ℝ (hermiteGroundState3 : Space3 → ℝ) :=
    ((hermiteGroundState3.smooth ⊤).of_le (by simp)).differentiable_one
  have hconst : ∀ x : Space3, hermiteGroundState3 x = hermiteGroundState3 0 := fun x ↦
    is_const_of_fderiv_eq_zero hdiff1 hfderiv_zero x 0
  set a : ℝ := hermiteGroundState3 0; have ha_pos : 0 < a := hermiteGroundState3_zero_pos
  set M : ℝ := SchwartzMap.seminorm ℝ 1 0 hermiteGroundState3
  have hM_nonneg : 0 ≤ M := apply_nonneg _ _
  let x₁ : Space3 := (M / a + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hx₁_norm : ‖x₁‖ = M / a + 1 := by
    rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0,
      mul_one, Real.norm_of_nonneg (by positivity)]
  have hbound := hermiteGroundState3.le_seminorm ℝ 1 0 x₁
  rw [pow_one, norm_iteratedFDeriv_zero, hconst x₁, Real.norm_of_nonneg ha_pos.le,
    hx₁_norm] at hbound
  have hgt : M < (M / a + 1) * a := by
    rw [add_mul, div_mul_cancel₀ M ha_pos.ne', one_mul]; linarith
  linarith

/-- Companion witness directly on `Ψ₀ := ofRealSchwartz hermiteGroundState3` at `τ = π / 2`
showing that for every `ε ≠ 0` the printed mixed term has strictly nonzero imaginary part. -/
theorem counterexample_printed_secondOrder_phi_hermiteGroundState3 :
    let Ψ₀ : 𝓢(Space3, ℂ) := ofRealSchwartz hermiteGroundState3
    let τ : ℝ := Real.pi / 2
    let ψ : 𝓢(Space3, ℂ) := Complex.exp (-Complex.I * (τ : ℂ)) • Ψ₀
    (∫ x : Space3, ‖Ψ₀ x‖ ^ 2) = 1 ∧ ψ = -Complex.I • Ψ₀ ∧
      ∃ x₀ : Space3,
        (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - Ψ₀ x₀ * star (Δ Ψ₀ x₀))) / 16 = 0 ∧
        (Complex.I * (star (ψ x₀) * Δ ψ x₀ - ψ x₀ * star (Δ ψ x₀))) / 16 = 0 ∧
        ∀ ε : ℝ, ε ≠ 0 →
          (((ε ^ 2 : ℝ) : ℂ) *
            (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16)).im ≠ 0 ∧
          ((ε ^ 2 : ℝ) : ℂ) *
            (Complex.I * (star (Ψ₀ x₀) * Δ Ψ₀ x₀ - ψ x₀ * star (Δ Ψ₀ x₀)) / 16) ≠
            ((ε ^ 2 : ℝ) : ℂ) *
              (Complex.I * (star (ψ x₀) * Δ ψ x₀ - ψ x₀ * star (Δ ψ x₀)) / 16) := by
  intro Ψ₀ τ ψ
  have hint_sq : (∫ x : Space3, ‖Ψ₀ x‖ ^ 2) = 1 := by
    have hpt : ∀ x : Space3, ‖Ψ₀ x‖ ^ 2 = (hermiteGroundState3 x) ^ 2 := fun x ↦ by
      dsimp only [Ψ₀]; rw [ofRealSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]; exact integral_hermiteGroundState3_sq
  obtain ⟨x₀, hx₀⟩ := exists_mul_laplacian_hermiteGroundState3_neg
  obtain ⟨hψ_eq, htrue_Ψ, htrue_ψ, hdiscr⟩ :=
    real_schwartz_pi_div_two_discrepancy hermiteGroundState3 hx₀
  exact ⟨hint_sq, hψ_eq, x₀, htrue_Ψ, htrue_ψ, hdiscr⟩

end HermiteCounterexample

/-! ### 4. Second-Order Combination of `ϕ` and `p_ϕ` to Order `ε` -/

section SecondOrderSW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Asymptotic `O(ε²)` bound `(fun ε ↦ ε² * c) =O[𝓝 0] (fun ε ↦ ε²)` as `ε → 0`. -/
theorem isBigO_eps_sq_mul_const (c : ℝ) :
    (fun ε : ℝ ↦ ε ^ 2 * c) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) :=
  IsBigO.of_bound |c| (Filter.Eventually.of_forall fun ε ↦ by
    rw [norm_mul, Real.norm_eq_abs c, mul_comm])

/-- Differentiating the slow-time `ϕ`-equation along `IsSlowSecondOrderHamiltonSystem ε Ψ ϕ p_ϕ`
and substituting `∂_T p_ϕ` yields the second-order `ϕ`-wave equation up to `ε² * deriv J T`. -/
theorem slowSecondOrder_phi_secondDeriv_eq {ε : ℝ} {Ψ : ℝ → E → ℂ} {ϕ p_ϕ : ℝ → E → ℝ}
    (hsys : IsSlowSecondOrderHamiltonSystem ε Ψ ϕ p_ϕ) (T : ℝ) (x : E)
    (hd2ϕ : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T)
    (hdJ : DifferentiableAt ℝ
      (fun s ↦ ((Complex.I * (star (Ψ s x) * Δ (Ψ s) x - Ψ s x * star (Δ (Ψ s) x))) / 16).re) T) :
    let J : ℝ → ℝ :=
      fun s ↦ ((Complex.I * (star (Ψ s x) * Δ (Ψ s) x - Ψ s x * star (Δ (Ψ s) x))) / 16).re
    ε * deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T =
      (Δ (ϕ T) x - ‖Ψ T x‖ ^ 2) +
        ε * (-((star (Ψ T x) * Δ (Ψ T) x + Ψ T x * star (Δ (Ψ T) x)).re / 4) +
          ϕ T x * ‖Ψ T x‖ ^ 2) + ε ^ 2 * deriv J T ∧
      ((fun ε' : ℝ ↦ ε' ^ 2 * deriv J T) =O[𝓝 0] fun ε' : ℝ ↦ ε' ^ 2) := by
  intro J
  have hfn : (fun s ↦ ε * deriv (fun r ↦ ϕ r x) s) = fun s ↦ p_ϕ s x + ε ^ 2 * J s :=
    funext fun s ↦ hsys.2.2.2.1 s x
  refine ⟨?_, isBigO_eps_sq_mul_const (deriv J T)⟩
  have hd_rhs : deriv (fun s ↦ p_ϕ s x + ε ^ 2 * J s) T =
      deriv (fun s ↦ p_ϕ s x) T + ε ^ 2 * deriv J T := by
    rw [show (fun s ↦ p_ϕ s x + ε ^ 2 * J s) = (fun s ↦ p_ϕ s x) + fun s ↦ ε ^ 2 * J s from rfl,
      deriv_add (hsys.2.1 T x).2.2 (hdJ.const_mul (ε ^ 2)), deriv_const_mul (ε ^ 2) hdJ]
  rw [← deriv_const_mul ε hd2ϕ, hfn, hd_rhs, hsys.2.2.2.2 T x]

/-- Truncated order-`ε` second-order slow-time Schrödinger--Wave PDE system. -/
def IsSecondOrderSWSystem (ε : ℝ) (Ψ : ℝ → E → ℂ) (ϕ p_ϕ : ℝ → E → ℝ) : Prop :=
  (∀ T, ContDiff ℝ 4 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T) ∧ ContDiff ℝ 2 (p_ϕ T)) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
    (∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) ∧
    (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
      (-(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) +
        (ε : ℂ) * (-(1 / 8 : ℂ) * Δ (Δ (Ψ T)) x +
          (1 / 4 : ℂ) * ((ϕ T x : ℂ) * Δ (Ψ T) x + Δ (fun y ↦ (ϕ T y : ℂ) * Ψ T y) x) +
          (Complex.I / 16) * ((p_ϕ T x : ℂ) * Δ (Ψ T) x - Δ (fun y ↦ (p_ϕ T y : ℂ) * Ψ T y) x) -
          (1 / 2 : ℂ) * (ϕ T x : ℂ) ^ 2 * Ψ T x +
          (1 / 8 : ℂ) * ((‖Ψ T x‖ ^ 2 : ℝ) : ℂ) * Ψ T x)) ∧
    (∀ T x, ε * deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T = (Δ (ϕ T) x - ‖Ψ T x‖ ^ 2) +
      ε * (-((star (Ψ T x) * Δ (Ψ T) x + Ψ T x * star (Δ (Ψ T) x)).re / 4) +
        ϕ T x * ‖Ψ T x‖ ^ 2))

theorem isSecondOrderSWSystem_def (ε : ℝ) (Ψ : ℝ → E → ℂ) (ϕ p_ϕ : ℝ → E → ℝ) :
    IsSecondOrderSWSystem ε Ψ ϕ p_ϕ ↔
      (∀ T, ContDiff ℝ 4 (Ψ T) ∧ ContDiff ℝ 2 (ϕ T) ∧ ContDiff ℝ 2 (p_ϕ T)) ∧
        (∀ T x, DifferentiableAt ℝ (fun s ↦ Ψ s x) T) ∧
        (∀ T x, DifferentiableAt ℝ (fun s ↦ ϕ s x) T ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ ϕ r x) s) T) ∧
        (∀ T x, Complex.I * deriv (fun s ↦ Ψ s x) T =
          (-(1 / 2 : ℂ) * Δ (Ψ T) x + (ϕ T x : ℂ) * Ψ T x) +
            (ε : ℂ) * (-(1 / 8 : ℂ) * Δ (Δ (Ψ T)) x +
              (1 / 4 : ℂ) * ((ϕ T x : ℂ) * Δ (Ψ T) x + Δ (fun y ↦ (ϕ T y : ℂ) * Ψ T y) x) +
              (Complex.I / 16) *
                ((p_ϕ T x : ℂ) * Δ (Ψ T) x - Δ (fun y ↦ (p_ϕ T y : ℂ) * Ψ T y) x) -
              (1 / 2 : ℂ) * (ϕ T x : ℂ) ^ 2 * Ψ T x +
              (1 / 8 : ℂ) * ((‖Ψ T x‖ ^ 2 : ℝ) : ℂ) * Ψ T x)) ∧
        (∀ T x, ε * deriv (fun s ↦ deriv (fun r ↦ ϕ r x) s) T = (Δ (ϕ T) x - ‖Ψ T x‖ ^ 2) +
          ε * (-((star (Ψ T x) * Δ (Ψ T) x + Ψ T x * star (Δ (Ψ T) x)).re / 4) +
            ϕ T x * ‖Ψ T x‖ ^ 2)) := by rfl

/-- At `ε = 0`, any solution of `IsSecondOrderSWSystem 0 Ψ ϕ p_ϕ` solves `IsSWSystem 0 Ψ ϕ`. -/
theorem isSWSystem_zero_of_isSecondOrderSWSystem_zero {Ψ : ℝ → E → ℂ} {ϕ p_ϕ : ℝ → E → ℝ}
    (h : IsSecondOrderSWSystem 0 Ψ ϕ p_ϕ) : IsSWSystem 0 Ψ ϕ := by
  rcases h with ⟨hcd, hdΨ, hdϕ, heqΨ, heqϕ⟩; rw [isSWSystem_def]
  exact ⟨fun T ↦ ⟨(hcd T).1.of_le (by norm_num), (hcd T).2.1⟩, hdΨ, hdϕ,
    fun T x ↦ by simpa using heqΨ T x, fun T x ↦ by simpa using heqϕ T x⟩

private theorem isSecondOrderSWSystem_gauge_forward (ε θ : ℝ) {Ψ : ℝ → E → ℂ}
    {ϕ p_ϕ : ℝ → E → ℝ} (h : IsSecondOrderSWSystem ε Ψ ϕ p_ϕ) :
    IsSecondOrderSWSystem ε (fun T ↦ Complex.exp (Complex.I * (θ : ℂ)) • Ψ T) ϕ p_ϕ := by
  rcases h with ⟨hcd, hdΨ, hdϕ, heqΨ, heqϕ⟩
  set uθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have huθ_norm : ‖uθ‖ = 1 := by simp only [uθ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  refine ⟨fun T ↦ ⟨(hcd T).1.const_smul uθ, (hcd T).2.1, (hcd T).2.2⟩,
    fun T x ↦ (hdΨ T x).const_mul uθ, hdϕ, fun T x ↦ ?_, fun T x ↦ ?_⟩
  · dsimp only; obtain ⟨hlap1, hlap2, hlap_ϕ, hlap_p⟩ := laplacian_unit_phase_laws (hcd T).1
      (hcd T).2.1 (hcd T).2.2 uθ x
    obtain ⟨hnorm, _, _, _⟩ := unit_phase_algebra huθ_norm (Ψ T x) 0
    have hd : deriv (fun s ↦ (uθ • Ψ s) x) T = uθ * deriv (fun s ↦ Ψ s x) T := by
      simpa only [Pi.smul_apply, smul_eq_mul] using deriv_const_mul uθ (hdΨ T x)
    rw [hd, hlap2, hlap_ϕ, hlap_p, hlap1, show (uθ • Ψ T) x = uθ * Ψ T x from rfl,
      show (uθ • Δ (Ψ T)) x = uθ * Δ (Ψ T) x from rfl, hnorm]
    linear_combination uθ * heqΨ T x
  · dsimp only; obtain ⟨hlap1, _, _, _⟩ := laplacian_unit_phase_laws (hcd T).1 (hcd T).2.1
      (hcd T).2.2 uθ x
    obtain ⟨hnorm, _, _, hadd⟩ := unit_phase_algebra huθ_norm (Ψ T x) (Δ (Ψ T) x)
    rw [hlap1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hnorm, hadd]; exact heqϕ T x

/-- Global `U(1)` gauge invariance `Ψ ↦ e^{i θ} Ψ` of `IsSecondOrderSWSystem`. -/
theorem isSecondOrderSWSystem_gauge_iff (ε θ : ℝ) (Ψ : ℝ → E → ℂ) (ϕ p_ϕ : ℝ → E → ℝ) :
    IsSecondOrderSWSystem ε (fun T ↦ Complex.exp (Complex.I * (θ : ℂ)) • Ψ T) ϕ p_ϕ ↔
      IsSecondOrderSWSystem ε Ψ ϕ p_ϕ := by
  refine ⟨fun h ↦ ?_, isSecondOrderSWSystem_gauge_forward ε θ⟩
  have hback := isSecondOrderSWSystem_gauge_forward ε (-θ) h
  rwa [show (fun T ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) •
      (Complex.exp (Complex.I * (θ : ℂ)) • Ψ T)) = Ψ by
    ext T x; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    rw [show Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]] at hback

end SecondOrderSW
end Papers.arxiv_2504_20576
