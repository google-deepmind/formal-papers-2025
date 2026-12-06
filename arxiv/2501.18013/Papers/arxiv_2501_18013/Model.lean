module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Gürbüz, Aytül Gökçe, and Mahmut
   Modanlı, "A comprehensive numerical investigation of a coupled mathematical model of neuronal
   excitability", arXiv:2501.18013v1, https://arxiv.org/abs/2501.18013. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FitzHugh–Nagumo ODE, Equilibria, and Zero-Current Linear Stability (Section 2)

Formalization of the two-variable FitzHugh–Nagumo (FHN) differential system, its equilibrium
equations, Jacobian linearization, zero-current equilibrium classification, local asymptotic
stability of the resting state `(0, 0)`, and counterexamples from Section 2 of Burcu Gürbüz,
Aytül Gökçe, and Mahmut Modanlı, *A comprehensive numerical investigation of a coupled
mathematical model of neuronal excitability* (`arXiv:2501.18013v1`, `fhnbg.tex`).

## Main declarations

- **Model nonlinearity and vector field (Eq. (1), Eq. (5))**:
  `Papers.arxiv_2501_18013.fhnNonlin`, `Papers.arxiv_2501_18013.fhnNonlinDeriv`,
  `Papers.arxiv_2501_18013.fhnField`, `Papers.arxiv_2501_18013.fhnJacobian`,
  `Papers.arxiv_2501_18013.hasDerivAt_fhnNonlin`, `Papers.arxiv_2501_18013.hasFDerivAt_fhnField`.
- **Steady states and zero-current classification (Eq. (3), lines 242–258)**:
  `Papers.arxiv_2501_18013.fhnField_eq_zero_iff`,
  `Papers.arxiv_2501_18013.fhnSteady_zero_current_factor`,
  `Papers.arxiv_2501_18013.fhnField_zero_current_eq_zero_iff`,
  `Papers.arxiv_2501_18013.fhnField_zero_current_unique_eq_of_lt`.
- **Stability of `(0, 0)` at `I = 0` (Eq. (7), lines 249–258)**:
  `Papers.arxiv_2501_18013.fhnJacobian_zero_trace_neg`,
  `Papers.arxiv_2501_18013.fhnJacobian_zero_det_pos`,
  `Papers.arxiv_2501_18013.isLocallyAsymptoticallyStable_fhnField_zero`,
  `Papers.arxiv_2501_18013.fhnJacobian_zero_hurwitz_trichotomy`,
  `Papers.arxiv_2501_18013.fhnJacobian_zero_stableFocus_witness`.
- **Counterexamples (lines 233 and 239)**:
  `Papers.arxiv_2501_18013.fhnJacobian_paperLine233_ne_hasFDerivAt`,
  `Papers.arxiv_2501_18013.fhnEigenvalue_paperLine239_counterexample`.

## Source correspondence

- Eq. (1) (lines 169–175): `fhnNonlin`, `fhnField`.
- Eq. (3) (lines 198–206): `fhnField_eq_zero_iff`.
- Eq. (5) and Jacobian (lines 215–236): `fhnNonlinDeriv`, `fhnJacobian`,
  `hasDerivAt_fhnNonlin`, `hasFDerivAt_fhnField`, `fhnJacobian_paperLine233_ne_hasFDerivAt`.
- Eq. (7) (lines 237–241): `fhnEigenvalue_paperLine239_counterexample`.
- Zero-current equilibria & stability of `(0, 0)` (lines 242–258):
  `fhnSteady_zero_current_factor`, `fhnField_zero_current_eq_zero_iff`,
  `fhnField_zero_current_unique_eq_of_lt`, `fhnJacobian_zero_trace_neg`,
  `fhnJacobian_zero_det_pos`, `isLocallyAsymptoticallyStable_fhnField_zero`,
  `fhnJacobian_zero_hurwitz_trichotomy`, `fhnJacobian_zero_stableFocus_witness`.
-/

public section

open Matrix

namespace Papers.arxiv_2501_18013

/-! ### 1. FitzHugh–Nagumo Nonlinearity, Vector Field, and Jacobian -/

section ModelDefs

/-- Cubic FitzHugh–Nagumo activation nonlinearity `f(v, a) = v * (a - v) * (v - 1)`. -/
@[expose, nolint defsWithUnderscore] def fhnNonlin (a v : ℝ) : ℝ :=
  v * (a - v) * (v - 1)

theorem fhnNonlin_def (a v : ℝ) : fhnNonlin a v = v * (a - v) * (v - 1) := rfl

/-- Expanded polynomial form `f(v, a) = -v ^ 3 + (1 + a) * v ^ 2 - a * v`. -/
theorem fhnNonlin_eq_poly (a v : ℝ) :
    fhnNonlin a v = -v ^ 3 + (1 + a) * v ^ 2 - a * v := by
  rw [fhnNonlin_def]; ring

/-- Derivative `∂_v f(v, a) = -3 * v ^ 2 + 2 * (1 + a) * v - a`. -/
@[expose, nolint defsWithUnderscore] def fhnNonlinDeriv (a v : ℝ) : ℝ :=
  -3 * v ^ 2 + 2 * (1 + a) * v - a

theorem fhnNonlinDeriv_def (a v : ℝ) :
    fhnNonlinDeriv a v = -3 * v ^ 2 + 2 * (1 + a) * v - a := rfl

@[simp, grind =]
theorem fhnNonlin_zero (a : ℝ) : fhnNonlin a 0 = 0 := by
  simp [fhnNonlin_def]

@[simp, grind =]
theorem fhnNonlinDeriv_zero (a : ℝ) : fhnNonlinDeriv a 0 = -a := by
  simp [fhnNonlinDeriv_def]

/-- Exact derivative of `v ↦ f(v, a)` at any `v : ℝ`. -/
theorem hasDerivAt_fhnNonlin (a v : ℝ) :
    HasDerivAt (fhnNonlin a) (fhnNonlinDeriv a v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (a - x)) (1 * (a - v) + v * (-1)) v :=
    (hasDerivAt_id v).fun_mul (((hasDerivAt_id v).const_sub a).congr_deriv (by ring))
  have h2 : HasDerivAt (fun x : ℝ ↦ x * (a - x) * (x - 1))
      ((1 * (a - v) + v * (-1)) * (v - 1) + v * (a - v) * 1) v :=
    h1.fun_mul ((hasDerivAt_id v).sub_const 1)
  refine h2.congr_deriv ?_
  rw [fhnNonlinDeriv_def]
  ring

/-- Planar FitzHugh–Nagumo vector field `(F(v, ω), G(v, ω))` from Eq. (1):
`F(v, ω) = (f(v, a) - ω + I) / μ` and `G(v, ω) = v - γ * ω`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fhnField (a μ γ I : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((fhnNonlin a p.1 - p.2 + I) / μ, p.1 - γ * p.2)

theorem fhnField_def (a μ γ I : ℝ) (p : ℝ × ℝ) :
    fhnField a μ γ I p = ((fhnNonlin a p.1 - p.2 + I) / μ, p.1 - γ * p.2) := rfl

@[simp, grind =]
theorem fhnField_fst (a μ γ I : ℝ) (p : ℝ × ℝ) :
    (fhnField a μ γ I p).1 = (fhnNonlin a p.1 - p.2 + I) / μ := rfl

@[simp, grind =]
theorem fhnField_snd (a μ γ I : ℝ) (p : ℝ × ℝ) :
    (fhnField a μ γ I p).2 = p.1 - γ * p.2 := rfl

/-- Jacobian matrix of `fhnField a μ γ I` at `(v, ω)`:
`[[f'(v, a) / μ, -1 / μ], [1, -γ]]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fhnJacobian (a μ γ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then fhnNonlinDeriv a v / μ else -1 / μ)
    else (if j = 0 then 1 else -γ)

theorem fhnJacobian_def (a μ γ v : ℝ) :
    fhnJacobian a μ γ v =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then fhnNonlinDeriv a v / μ else -1 / μ)
        else (if j = 0 then 1 else -γ) := rfl

@[simp, grind =]
theorem fhnJacobian_zero_zero (a μ γ v : ℝ) :
    fhnJacobian a μ γ v 0 0 = fhnNonlinDeriv a v / μ := rfl

@[simp, grind =]
theorem fhnJacobian_zero_one (a μ γ v : ℝ) :
    fhnJacobian a μ γ v 0 1 = -1 / μ := rfl

@[simp, grind =]
theorem fhnJacobian_one_zero (a μ γ v : ℝ) :
    fhnJacobian a μ γ v 1 0 = 1 := rfl

@[simp, grind =]
theorem fhnJacobian_one_one (a μ γ v : ℝ) :
    fhnJacobian a μ γ v 1 1 = -γ := rfl

@[simp, grind =]
theorem fhnJacobian_trace (a μ γ v : ℝ) :
    (fhnJacobian a μ γ v).trace = fhnNonlinDeriv a v / μ - γ := by
  rw [Matrix.trace_fin_two, fhnJacobian_zero_zero, fhnJacobian_one_one, sub_eq_add_neg]

@[simp, grind =]
theorem fhnJacobian_det (a μ γ v : ℝ) :
    (fhnJacobian a μ γ v).det = (1 - γ * fhnNonlinDeriv a v) / μ := by
  rw [Matrix.det_fin_two, fhnJacobian_zero_zero, fhnJacobian_zero_one, fhnJacobian_one_zero,
    fhnJacobian_one_one]
  ring

/-- `fhnField` is smooth (`C^∞`) on `ℝ × ℝ`. -/
theorem contDiff_fhnField (a μ γ I : ℝ) :
    ContDiff ℝ ⊤ (fhnField a μ γ I) := by
  unfold fhnField fhnNonlin
  fun_prop

/-- Exact Fréchet derivative of `fhnField a μ γ I` at any point `(v, ω) : ℝ × ℝ`, matching
`ODE.prodMatrixCLM (fhnJacobian a μ γ v)`. -/
theorem hasFDerivAt_fhnField (a μ γ I : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fhnField a μ γ I) (ODE.prodMatrixCLM (fhnJacobian a μ γ p.1)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ fhnNonlin a q.1)
      (fhnNonlinDeriv a p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_fhnNonlin a p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 := ((h1.fun_sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).add_const I).const_mul μ⁻¹
  have hfst :
      HasFDerivAt (fun q : ℝ × ℝ ↦ (fhnNonlin a q.1 - q.2 + I) / μ)
        ((fhnNonlinDeriv a p.1 / μ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-1 / μ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
    · rw [div_eq_inv_mul]; rfl
    · refine ContinuousLinearMap.ext fun q ↦ ?_
      simp [div_eq_mul_inv]
      ring
  have hsnd :
      HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - γ * q.2)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).fun_sub
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul γ)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp
    ring
  refine (hfst.prodMk hsnd).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp [ODE.prodMatrixCLM_def]

end ModelDefs

/-! ### 2. Equilibrium Equations and Zero-Current Classification -/

section Equilibria

/-- Equilibrium characterization (Eq. (3)): for `μ ≠ 0` and `γ ≠ 0`,
`(v, ω)` is an equilibrium of `fhnField a μ γ I` iff `ω = v / γ` and `f(v, a) - v / γ + I = 0`. -/
theorem fhnField_eq_zero_iff {a μ γ I : ℝ} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (p : ℝ × ℝ) :
    fhnField a μ γ I p = 0 ↔ p.2 = p.1 / γ ∧ fhnNonlin a p.1 - p.1 / γ + I = 0 := by
  constructor
  · intro hp
    have h1 : (fhnNonlin a p.1 - p.2 + I) / μ = 0 := congrArg Prod.fst hp
    have h2 : p.1 - γ * p.2 = 0 := congrArg Prod.snd hp
    have hw : p.2 = p.1 / γ := by field_simp [hγ]; linarith
    have hf : fhnNonlin a p.1 - p.2 + I = 0 := (div_eq_zero_iff.mp h1).resolve_right hμ
    exact ⟨hw, hw ▸ hf⟩
  · rintro ⟨hw, hf⟩
    ext
    · simp [hw, hf]
    · simp only [fhnField_snd, Prod.snd_zero]
      field_simp [hγ]
      rw [hw]
      field_simp [hγ]
      ring

/-- Zero-current algebraic factorization (line 244):
`f(v, a) - v / γ = -v * (v ^ 2 - (a + 1) * v + (a + 1 / γ))`. -/
theorem fhnSteady_zero_current_factor (a γ v : ℝ) :
    fhnNonlin a v - v / γ = -v * (v ^ 2 - (a + 1) * v + (a + 1 / γ)) := by
  rw [fhnNonlin_eq_poly]; ring

/-- Complete classification of zero-current (`I = 0`) equilibria (lines 244–248):
`(v, ω)` is an equilibrium iff `ω = v / γ` and either `v = 0` or
`γ * (1 - a) ^ 2 ≥ 4` and `v = ((a + 1) ± √((1 - a) ^ 2 - 4 / γ)) / 2`. -/
theorem fhnField_zero_current_eq_zero_iff {a μ γ : ℝ} (hμ : μ ≠ 0) (hγ : 0 < γ)
    (p : ℝ × ℝ) :
    fhnField a μ γ 0 p = 0 ↔
      p.2 = p.1 / γ ∧
        (p.1 = 0 ∨
          (4 ≤ γ * (1 - a) ^ 2 ∧
            (p.1 = (a + 1 + Real.sqrt ((1 - a) ^ 2 - 4 / γ)) / 2 ∨
              p.1 = (a + 1 - Real.sqrt ((1 - a) ^ 2 - 4 / γ)) / 2))) := by
  rw [fhnField_eq_zero_iff hμ hγ.ne', add_zero, fhnSteady_zero_current_factor]
  refine and_congr_right fun _ ↦ ?_
  rw [mul_eq_zero, neg_eq_zero]
  refine or_congr_right ?_
  have hcomp :
      p.1 ^ 2 - (a + 1) * p.1 + (a + 1 / γ) =
        (p.1 - (a + 1) / 2) ^ 2 - ((1 - a) ^ 2 - 4 / γ) / 4 := by
    ring
  have hdisc_iff : 4 ≤ γ * (1 - a) ^ 2 ↔ 0 ≤ (1 - a) ^ 2 - 4 / γ := by
    rw [sub_nonneg, div_le_iff₀ hγ, mul_comm]
  constructor
  · intro hq
    rw [hcomp, sub_eq_zero] at hq
    have hnonneg : 0 ≤ (1 - a) ^ 2 - 4 / γ := by
      have hsq : 0 ≤ ((1 - a) ^ 2 - 4 / γ) / 4 := hq ▸ sq_nonneg (p.1 - (a + 1) / 2)
      linarith
    refine ⟨hdisc_iff.mpr hnonneg, ?_⟩
    set s : ℝ := Real.sqrt ((1 - a) ^ 2 - 4 / γ)
    have hs : s ^ 2 = (1 - a) ^ 2 - 4 / γ := Real.sq_sqrt hnonneg
    have hfac : (p.1 - (a + 1) / 2 - s / 2) * (p.1 - (a + 1) / 2 + s / 2) = 0 := by
      have : (p.1 - (a + 1) / 2 - s / 2) * (p.1 - (a + 1) / 2 + s / 2) =
          (p.1 - (a + 1) / 2) ^ 2 - s ^ 2 / 4 := by ring
      rw [this, hs]
      linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · left; linarith
    · right; linarith
  · rintro ⟨hdisc, hr | hr⟩
    · have hs : Real.sqrt ((1 - a) ^ 2 - 4 / γ) ^ 2 = (1 - a) ^ 2 - 4 / γ :=
        Real.sq_sqrt (hdisc_iff.mp hdisc)
      rw [hcomp, hr]
      linarith [show (((a + 1 + Real.sqrt ((1 - a) ^ 2 - 4 / γ)) / 2 - (a + 1) / 2) ^ 2 =
          Real.sqrt ((1 - a) ^ 2 - 4 / γ) ^ 2 / 4) by ring]
    · have hs : Real.sqrt ((1 - a) ^ 2 - 4 / γ) ^ 2 = (1 - a) ^ 2 - 4 / γ :=
        Real.sq_sqrt (hdisc_iff.mp hdisc)
      rw [hcomp, hr]
      linarith [show (((a + 1 - Real.sqrt ((1 - a) ^ 2 - 4 / γ)) / 2 - (a + 1) / 2) ^ 2 =
          Real.sqrt ((1 - a) ^ 2 - 4 / γ) ^ 2 / 4) by ring]

/-- Extinction-state uniqueness (line 248 & 258): when `I = 0` and `(1 - a) ^ 2 < 4 / γ`
(equivalently `γ * (1 - a) ^ 2 < 4`), `(0, 0)` is the unique equilibrium of `fhnField a μ γ 0`. -/
theorem fhnField_zero_current_unique_eq_of_lt {a μ γ : ℝ} (hμ : μ ≠ 0) (hγ : 0 < γ)
    (hdisc : (1 - a) ^ 2 < 4 / γ) (p : ℝ × ℝ) :
    fhnField a μ γ 0 p = 0 ↔ p = (0, 0) := by
  rw [fhnField_zero_current_eq_zero_iff hμ hγ]
  have hlt : γ * (1 - a) ^ 2 < 4 := (lt_div_iff₀' hγ).mp hdisc
  constructor
  · rintro ⟨hw, hv | ⟨hge, _⟩⟩
    · ext <;> simp [hv, hw]
    · linarith
  · intro hp
    simp [hp]

end Equilibria

/-! ### 3. Linear Stability and Focus/Node Trichotomy at `(0, 0)` -/

section ZeroStability

/-- Trace of the Jacobian at `(0, 0)` is strictly negative whenever `a > 0`, `μ > 0`, `γ > 0`. -/
theorem fhnJacobian_zero_trace_neg {a μ γ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hγ : 0 < γ) :
    (fhnJacobian a μ γ 0).trace < 0 := by
  rw [fhnJacobian_trace, fhnNonlinDeriv_zero]
  have h1 : -a / μ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hμ
  linarith

/-- Determinant of the Jacobian at `(0, 0)` is strictly positive whenever `a > 0`, `μ > 0`,
`γ > 0`. -/
theorem fhnJacobian_zero_det_pos {a μ γ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < (fhnJacobian a μ γ 0).det := by
  rw [fhnJacobian_det, fhnNonlinDeriv_zero]
  have hnum : 0 < 1 - γ * (-a) := by nlinarith
  exact div_pos hnum hμ

/-- Local asymptotic stability of `(0, 0)` for the zero-current nonlinear FitzHugh–Nagumo ODE
(lines 249–258), proved via `ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`. -/
theorem isLocallyAsymptoticallyStable_fhnField_zero {a μ γ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hγ : 0 < γ) :
    ODE.IsLocallyAsymptoticallyStable (fhnField a μ γ 0) (0, 0) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (by simp [fhnField_def])
    (hasFDerivAt_fhnField a μ γ 0 (0, 0))
    (fhnJacobian_zero_trace_neg ha hμ hγ)
    (fhnJacobian_zero_det_pos ha hμ hγ)

/-- Eigenvalue trichotomy at `(0, 0)` (lines 255–258): the resting state is a stable focus
(complex conjugate eigenvalues with negative real part), a stable node (two distinct negative real
eigenvalues), or a degenerate stable node (repeated negative real eigenvalue), depending on the
sign of `(-a / μ - γ) ^ 2 - 4 * (1 + a * γ) / μ`. -/
theorem fhnJacobian_zero_hurwitz_trichotomy {a μ γ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hγ : 0 < γ) :
    let M := fhnJacobian a μ γ 0
    (M.trace ^ 2 < 4 * M.det ∧
      ∃ ω > 0, ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
        lam = ⟨M.trace / 2, ω⟩ ∨ lam = ⟨M.trace / 2, -ω⟩) ∨
    (4 * M.det < M.trace ^ 2 ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
          lam = (r₁ : ℂ) ∨ lam = (r₂ : ℂ)) ∨
    (M.trace ^ 2 = 4 * M.det ∧
      ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
        lam = ((M.trace / 2 : ℝ) : ℂ)) :=
  ODE.charpoly_finTwo_hurwitz_trichotomy
    (fhnJacobian_zero_trace_neg ha hμ hγ)
    (fhnJacobian_zero_det_pos ha hμ hγ)

/-- Counterexample witness to line 257's remark that the unique `I = 0` resting point is always a
stable node: for `a = 0.22`, `γ = 1.18`, `μ = 0.1` (`0 < a < 1`, `μ > 0`, `γ > 0`, and
`(1 - a)^2 < 4 / γ`), `(0, 0)` is the unique equilibrium and is a stable focus (non-real complex
conjugate eigenvalues), not a node. -/
theorem fhnJacobian_zero_stableFocus_witness :
    let a : ℝ := 22 / 100
    let γ : ℝ := 118 / 100
    let μ : ℝ := 1 / 10
    let M := fhnJacobian a μ γ 0
    (0 < a ∧ a < 1 ∧ 0 < μ ∧ 0 < γ ∧ (1 - a) ^ 2 < 4 / γ) ∧
    (∃ ω > 0, ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ⟨M.trace / 2, ω⟩ ∨ lam = ⟨M.trace / 2, -ω⟩) ∧
    (∀ r : ℝ, (M.map Complex.ofReal).charpoly.eval (r : ℂ) ≠ 0) := by
  intro a γ μ M
  have htr : M.trace < 0 := fhnJacobian_zero_trace_neg (by norm_num) (by norm_num) (by norm_num)
  have hdisc : M.trace ^ 2 < 4 * M.det := by
    rw [show M = fhnJacobian a μ γ 0 from rfl, fhnJacobian_trace, fhnJacobian_det,
      fhnNonlinDeriv_zero]
    norm_num [a, γ, μ]
  have hfoc := ODE.charpoly_finTwo_stableFocus htr hdisc
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨Real.sqrt (M.det - M.trace ^ 2 / 4), hfoc.1, hfoc.2.2.2.2.2.2⟩, fun r hr ↦ ?_⟩
  rcases (hfoc.2.2.2.2.2.2 (r : ℂ)).mp hr with h1 | h2
  · have him := congrArg Complex.im h1
    simp only [Complex.ofReal_im] at him
    linarith [hfoc.1]
  · have him := congrArg Complex.im h2
    simp only [Complex.ofReal_im] at him
    linarith [hfoc.1]

end ZeroStability

/-! ### 4. Source Discrepancy Counterexamples (Lines 233 and 239) -/

section Errata

/-- Counterexample to the sign of the `(0, 1)` entry in `ℳ|_{E_*}` on line 233 of `fhnbg.tex`:
the matrix with `+1 / μ` in position `(0, 1)` disagrees with the true Fréchet derivative of
`fhnField` on `(0, 1)` whenever `μ > 0`. -/
theorem fhnJacobian_paperLine233_ne_hasFDerivAt (a μ γ : ℝ) (hμ : 0 < μ) (p : ℝ × ℝ) :
    let M_line233 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then fhnNonlinDeriv a p.1 / μ else 1 / μ)
        else (if j = 0 then 1 else -γ)
    ODE.prodMatrixCLM M_line233 ≠ ODE.prodMatrixCLM (fhnJacobian a μ γ p.1) := by
  intro M_line233 h
  have h01 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (L (0, 1)).1) h
  simp only [ODE.prodMatrixCLM_apply, M_line233, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    mul_zero, mul_one, zero_add, fhnJacobian_zero_zero, fhnJacobian_zero_one] at h01
  have h01' : (1 : ℝ) / μ = -1 / μ := h01
  have hpos : (0 : ℝ) < 1 / μ := div_pos one_pos hμ
  have hneg : -1 / μ < 0 := div_neg_of_neg_of_pos (by norm_num) hμ
  linarith

/-- Counterexample to the characteristic-root formula on line 239 of `fhnbg.tex`:
evaluating `2 λ = -Tr M + √(Tr(M^2) - 4 Det M)` either (1) at `(a, γ, μ) = (0.22, 1.18, 0.001)`
(where `Tr(M^2) - 4 Det M = 41362.9924 > 0` is strictly positive) produces a positive real number
`λ_line239 > 0` that is not an eigenvalue of `M`, or (2) over `ℂ` at the paper's benchmark
parameters `(a, γ, μ) = (0.22, 1.18, 0.008)` (where `Tr(M^2) - 4 Det M = -122.1576 < 0`) yields
roots with strictly positive real part `14.34` that do not satisfy `Det(M - λ I) = 0`. -/
theorem fhnEigenvalue_paperLine239_counterexample :
    (let a : ℝ := 22 / 100
     let μ : ℝ := 1 / 1000
     let γ : ℝ := 118 / 100
     let M := fhnJacobian a μ γ 0
     let disc : ℝ := (M * M).trace - 4 * M.det
     let lam_line239 : ℝ := (-M.trace + Real.sqrt disc) / 2
     (0 < a ∧ a < 1 ∧ 0 < μ ∧ 0 < γ ∧ (1 - a) ^ 2 < 4 / γ) ∧
     0 < disc ∧ 0 < lam_line239 ∧
     (M.map Complex.ofReal).charpoly.eval (lam_line239 : ℂ) ≠ 0) ∧
    (let a : ℝ := 22 / 100
     let μ : ℝ := 8 / 1000
     let γ : ℝ := 118 / 100
     let M := fhnJacobian a μ γ 0
     (M * M).trace - 4 * M.det < 0 ∧
     ∀ s : ℂ, s ^ 2 = (((M * M).trace - 4 * M.det : ℝ) : ℂ) →
       let lam : ℂ := (-M.trace + s) / 2
       0 < lam.re ∧ (M.map Complex.ofReal).charpoly.eval lam ≠ 0) := by
  constructor
  · intro a μ γ M disc lam_line239
    have htr : M.trace = -11059 / 50 := by
      rw [show M = fhnJacobian a μ γ 0 from rfl, fhnJacobian_trace, fhnNonlinDeriv_zero]
      norm_num [a, μ, γ]
    have hdet : M.det = 6298 / 5 := by
      rw [show M = fhnJacobian a μ γ 0 from rfl, fhnJacobian_det, fhnNonlinDeriv_zero]
      norm_num [a, μ, γ]
    have htrM2 : (M * M).trace =
        (M 0 0) ^ 2 + 2 * (M 0 1 * M 1 0) + (M 1 1) ^ 2 := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hdisc : 0 < disc := by
      dsimp [disc]
      rw [htrM2, hdet]
      simp only [M, fhnJacobian_zero_zero, fhnJacobian_zero_one, fhnJacobian_one_zero,
        fhnJacobian_one_one, fhnNonlinDeriv_zero]
      norm_num [a, μ, γ]
    have hsqrt_nonneg : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg _
    have hlam_pos : 0 < lam_line239 := by
      dsimp [lam_line239]; rw [htr]; linarith
    refine ⟨⟨by norm_num [a], by norm_num [a], by norm_num [μ], by norm_num [γ],
      by norm_num [a, γ]⟩, hdisc, hlam_pos, fun heval ↦ ?_⟩
    have hre : lam_line239 ^ 2 - M.trace * lam_line239 + M.det = 0 := by
      rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
        ← Matrix.trace_fin_two, ← Matrix.det_fin_two] at heval
      have h0 := congrArg Complex.re heval
      simpa [sq, Complex.add_re, Complex.sub_re, Complex.mul_re] using h0
    nlinarith [sq_nonneg lam_line239]
  · intro a μ γ M
    have htr : M.trace = -717 / 25 := by
      rw [show M = fhnJacobian a μ γ 0 from rfl, fhnJacobian_trace, fhnNonlinDeriv_zero]
      norm_num [a, μ, γ]
    have hdet : M.det = 3149 / 20 := by
      rw [show M = fhnJacobian a μ γ 0 from rfl, fhnJacobian_det, fhnNonlinDeriv_zero]
      norm_num [a, μ, γ]
    have htrM2 : (M * M).trace =
        (M 0 0) ^ 2 + 2 * (M 0 1 * M 1 0) + (M 1 1) ^ 2 := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hdisc_neg : (M * M).trace - 4 * M.det < 0 := by
      rw [htrM2, hdet]
      simp only [M, fhnJacobian_zero_zero, fhnJacobian_zero_one, fhnJacobian_one_zero,
        fhnJacobian_one_one, fhnNonlinDeriv_zero]
      norm_num [a, μ, γ]
    refine ⟨hdisc_neg, fun s hs ↦ ?_⟩
    intro lam
    have hs_re : s.re ^ 2 - s.im ^ 2 = (M * M).trace - 4 * M.det := by
      have h0 := congrArg Complex.re hs
      simpa [sq, Complex.mul_re] using h0
    have hs_im : 2 * s.re * s.im = 0 := by
      have h0 := congrArg Complex.im hs
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at h0
      linarith
    have hs_re0 : s.re = 0 := by
      rcases mul_eq_zero.mp (by linarith : s.re * s.im = 0) with hr | hi
      · exact hr
      · rw [hi] at hs_re
        nlinarith [sq_nonneg s.re]
    have hre : lam.re = -M.trace / 2 := by
      dsimp [lam]
      simp [hs_re0]
    have hre_pos : 0 < lam.re := by rw [hre, htr]; norm_num
    refine ⟨hre_pos, fun heval ↦ ?_⟩
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
      ← Matrix.trace_fin_two, ← Matrix.det_fin_two] at heval
    have him : (2 * lam.re - M.trace) * lam.im = 0 := by
      have h0 := congrArg Complex.im heval
      simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h0
      linarith
    have hlam_trace : 2 * lam.re - M.trace = -2 * M.trace := by rw [hre]; ring
    rw [hlam_trace] at him
    have him0 : lam.im = 0 := by
      rcases mul_eq_zero.mp him with htr0 | hi
      · linarith
      · exact hi
    have hre_quad : lam.re ^ 2 - M.trace * lam.re + M.det = 0 := by
      have h0 := congrArg Complex.re heval
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h0
      rw [him0] at h0
      linarith
    nlinarith [sq_nonneg lam.re]

end Errata

end Papers.arxiv_2501_18013

end
