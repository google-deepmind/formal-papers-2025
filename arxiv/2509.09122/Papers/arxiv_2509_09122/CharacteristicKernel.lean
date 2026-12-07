module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09122.Defs
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Characteristic Kernel, Transport PDE, and Characteristic Coordinates

Formalization of Appendix E (six subsections E.1–E.6: Eqs. (28), (30), (35), (36) in E.3,
(38) in E.4, and (39) in E.5, corresponding to `solutionh`, `abbr`, `partical3`, `dev1`,
`dev2`, and `dev3`) and the associated characteristic coordinate and clamped-continuity
infrastructure for Yuntao Lu and Yunxin Zhang, *Approximation Error of the Burst Approximation
for a Stochastic Gene Expression Model* (`arXiv:2509.09122v3`):

1. **Characteristic Kernel and Abbreviations (`pdeCoeffA`, `pdeCoeffB`, `auxC`, `auxAlpha`,
   `auxX`, `auxA`, `auxE`, `auxM`, `auxGammaDiff`, `kernelH`)**: definition of the scalar kernel
   `h(s; z, w; t)` involving the upper incomplete Gamma function `Real.upperIncompleteGamma`,
   its explicit expansion `kernelH_eq_explicit` matching Eq. (28) (`solutionh`), and its diagonal
   evaluation `kernelH_self : kernelH R t z w t = z`.
2. **Partial Derivatives and Characteristic Transport PDE (`hasDerivAt_kernelH_t`,
   `hasDerivAt_kernelH_z`, `hasDerivAt_kernelH_w`, `kernelH_satisfies_transport_pde`)**:
   verification under standard Lean axioms that `∂_t h = a(z, w) ∂_z h + b(w) ∂_w h` (Eq. (35),
   `partical3`) for `w < 1` and `0 < R.v`, together with `dev1_typographical_discrepancy`,
   `dev1_printed_ne_deriv`, `dev3_typographical_discrepancy`, and `dev3_printed_ne_deriv`
   recording the repeated product-rule terms in Eq. (36) (`dev1`, Appendix E.3) and Eq. (39)
   (`dev3`, Appendix E.5).
3. **Characteristic Coordinates and ODEs (`charW`, `charW_self`, `charW_lt_one`,
   `hasDerivAt_charW_s`, `hasDerivAt_kernelH_s`)**: verification that
   `s ↦ (h(s; z, w; t), w(s; w; t))` solves the characteristic system
   `∂_s h = -a(h, w(s))`, `∂_s w = -b(w(s))` with terminal values `(z, w)` at `s = t`.
4. **Clamped Joint Continuity (`neg_auxC_pos`, `auxX_pos`, `continuous_kernelH_clamp`,
   `continuous_deriv_kernelH_t_clamp`, `continuous_deriv_kernelH_z_clamp`,
   `continuous_deriv_kernelH_w_clamp`)**: positivity and joint continuity of `kernelH` and its
   partial derivatives on `ℝ × ℝ × ℝ × ℝ` after clamping `w` at any threshold `w₁ < 1`.
-/

@[expose] public section

namespace Papers.arxiv_2509_09122

variable {S : Type*}

/-! ### Appendix E.1: Abbreviations and Characteristic Kernel -/

/-- Characteristic drift coefficient `a(z, w) = u(1 - z) + v z (w - 1)` in `\eqref{abbr}`. -/
def pdeCoeffA (R : GeneExpressionRates S) (z w : ℝ) : ℝ :=
  R.u * (1 - z) + R.v * z * (w - 1)

/-- Characteristic drift coefficient `b(w) = δ(1 - w)` in `\eqref{abbr}`. -/
def pdeCoeffB (R : GeneExpressionRates S) (w : ℝ) : ℝ :=
  R.δ * (1 - w)

/-- Auxiliary parameter `c(w) = (v / δ)(w - 1)` in `\eqref{abbr}`. -/
noncomputable def auxC (R : GeneExpressionRates S) (w : ℝ) : ℝ :=
  (R.v / R.δ) * (w - 1)

/-- Auxiliary Gamma shape exponent `α = -u / δ` in `\eqref{abbr}`. -/
noncomputable def auxAlpha (R : GeneExpressionRates S) : ℝ :=
  -(R.u / R.δ)

/-- Auxiliary characteristic variable `X(s; w; t) = -c(w) exp(δ(s - t))` in `\eqref{abbr}`. -/
noncomputable def auxX (R : GeneExpressionRates S) (s w t : ℝ) : ℝ :=
  -(auxC R w) * Real.exp (R.δ * (s - t))

/-- Auxiliary exponential prefactor `A(s; w; t) = exp(u s + X(s; w; t))` in `\eqref{abbr}`. -/
noncomputable def auxA (R : GeneExpressionRates S) (s w t : ℝ) : ℝ :=
  Real.exp (R.u * s + auxX R s w t)

/-- Auxiliary exponential factor `E(w; t) = exp(-u t + c(w))` in `\eqref{abbr}`. -/
noncomputable def auxE (R : GeneExpressionRates S) (w t : ℝ) : ℝ :=
  Real.exp (-(R.u * t) + auxC R w)

/-- Auxiliary scaling factor `M(w; t) = (u / δ) exp(-u t) [-c(w)]^(u / δ)` in `\eqref{abbr}`. -/
noncomputable def auxM (R : GeneExpressionRates S) (w t : ℝ) : ℝ :=
  (R.u / R.δ) * Real.exp (-(R.u * t)) * (-auxC R w) ^ (R.u / R.δ)

/-- Auxiliary incomplete Gamma difference `H(s; w; t) = Γ(α; X(s; w; t)) - Γ(α; -c(w))` in
`\eqref{abbr}`. -/
noncomputable def auxGammaDiff (R : GeneExpressionRates S) (s w t : ℝ) : ℝ :=
  Real.upperIncompleteGamma (auxAlpha R) (auxX R s w t) -
    Real.upperIncompleteGamma (auxAlpha R) (-auxC R w)

/-- Scalar characteristic kernel `h(s; z, w; t) = A(s; w; t)[E(w; t) z + M(w; t) H(s; w; t)]`
in `\eqref{abbr}`. -/
noncomputable def kernelH (R : GeneExpressionRates S) (s z w t : ℝ) : ℝ :=
  auxA R s w t * (auxE R w t * z + auxM R w t * auxGammaDiff R s w t)

/-- Unfolding lemma for `kernelH`. -/
theorem kernelH_def (R : GeneExpressionRates S) (s z w t : ℝ) :
    kernelH R s z w t = auxA R s w t * (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) := rfl

private lemma neg_auxC_eq (R : GeneExpressionRates S) (w : ℝ) :
    -auxC R w = (R.v / R.δ) * (1 - w) := by
  simp only [auxC]
  ring

/-- Positivity of `-c(w)` for `0 < R.v` and `w < 1`. -/
lemma neg_auxC_pos (R : GeneExpressionRates S) {w : ℝ} (hv : 0 < R.v) (hw : w < 1) :
    0 < -auxC R w := by
  rw [neg_auxC_eq]
  exact mul_pos (div_pos hv R.δ_pos) (sub_pos.2 hw)

/-- Positivity of `X(s; w; t)` for `0 < R.v` and `w < 1`. -/
lemma auxX_pos (R : GeneExpressionRates S) (s : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    0 < auxX R s w t :=
  mul_pos (neg_auxC_pos R hv hw) (Real.exp_pos _)

/-- Explicit expanded expression for `kernelH R s z w t` matching Eq. `\eqref{solutionh}`. -/
theorem kernelH_eq_explicit (R : GeneExpressionRates S) (s z w t : ℝ) :
    kernelH R s z w t =
      Real.exp (R.u * s + (R.v / R.δ) * (1 - w) * Real.exp (R.δ * s - R.δ * t)) *
        (z * Real.exp (-(R.u * t) - (R.v / R.δ) * (1 - w)) +
          (R.u / R.δ) * ((R.v / R.δ) * (1 - w)) ^ (R.u / R.δ) * Real.exp (-(R.u * t)) *
            (Real.upperIncompleteGamma (-(R.u / R.δ))
                ((R.v / R.δ) * (1 - w) * Real.exp (R.δ * s - R.δ * t)) -
              Real.upperIncompleteGamma (-(R.u / R.δ)) ((R.v / R.δ) * (1 - w)))) := by
  have hX : auxX R s w t = (R.v / R.δ) * (1 - w) * Real.exp (R.δ * s - R.δ * t) := by
    rw [auxX, neg_auxC_eq, mul_sub R.δ s t]
  have hE : auxE R w t * z = z * Real.exp (-(R.u * t) - (R.v / R.δ) * (1 - w)) := by
    rw [auxE, mul_comm]
    congr 2
    simp only [auxC]
    ring
  have hM : auxM R w t =
      (R.u / R.δ) * ((R.v / R.δ) * (1 - w)) ^ (R.u / R.δ) * Real.exp (-(R.u * t)) := by
    rw [auxM, neg_auxC_eq]
    ring
  simp only [kernelH, auxA, auxGammaDiff, auxAlpha, hX, hE, hM, neg_auxC_eq]

/-- At `s = t`, `kernelH R t z w t = z` (used in `\eqref{partial1}` when evaluating `H(t)`). -/
theorem kernelH_self (R : GeneExpressionRates S) (z w t : ℝ) :
    kernelH R t z w t = z := by
  have hX : auxX R t w t = -auxC R w := by
    simp [auxX]
  have hG : auxGammaDiff R t w t = 0 := by
    simp [auxGammaDiff, hX]
  have hAE : auxA R t w t * auxE R w t = 1 := by
    rw [auxA, auxE, hX, ← Real.exp_add]
    have hzero : R.u * t + -auxC R w + (-(R.u * t) + auxC R w) = 0 := by ring
    rw [hzero, Real.exp_zero]
  rw [kernelH, hG, mul_zero, add_zero, ← mul_assoc, hAE, one_mul]

/-! ### Appendix E.3–E.6: Partial Derivatives and Transport PDE -/

private lemma hasDerivAt_auxX_t (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun τ ↦ auxX R s w τ)
      (auxC R w * R.δ * Real.exp (R.δ * (s - t))) t := by
  have h1 : HasDerivAt (fun τ ↦ R.δ * (s - τ)) (-R.δ) t := by
    simpa using ((hasDerivAt_id t).const_sub s).const_mul R.δ
  have h2 : HasDerivAt (fun τ ↦ -(auxC R w) * Real.exp (R.δ * (s - τ)))
      (-(auxC R w) * (Real.exp (R.δ * (s - t)) * (-R.δ))) t :=
    (Real.hasDerivAt_exp _ |>.comp t h1).const_mul (-(auxC R w))
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_auxA_t (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun τ ↦ auxA R s w τ)
      (auxA R s w t * auxC R w * R.δ * Real.exp (R.δ * (s - t))) t := by
  have h1 : HasDerivAt (fun τ ↦ R.u * s + auxX R s w τ)
      (auxC R w * R.δ * Real.exp (R.δ * (s - t))) t :=
    (hasDerivAt_auxX_t R s w t).const_add (R.u * s)
  exact (Real.hasDerivAt_exp _ |>.comp t h1).congr_deriv (by simp only [auxA]; ring)

private lemma hasDerivAt_auxE_t (R : GeneExpressionRates S) (w t : ℝ) :
    HasDerivAt (fun τ ↦ auxE R w τ) (-R.u * auxE R w t) t := by
  have h1 : HasDerivAt (fun τ ↦ -(R.u * τ) + auxC R w) (-R.u) t := by
    simpa using ((hasDerivAt_id t).const_mul R.u).neg.add_const (auxC R w)
  exact (Real.hasDerivAt_exp _ |>.comp t h1).congr_deriv (by simp only [auxE]; ring)

private lemma hasDerivAt_auxM_t (R : GeneExpressionRates S) (w t : ℝ) :
    HasDerivAt (fun τ ↦ auxM R w τ) (-R.u * auxM R w t) t := by
  have h1 : HasDerivAt (fun τ ↦ Real.exp (-(R.u * τ)))
      (Real.exp (-(R.u * t)) * (-R.u)) t := by
    have h0 : HasDerivAt (fun τ ↦ -(R.u * τ)) (-R.u) t :=
      (((hasDerivAt_id t).const_mul R.u).neg).congr_deriv (by ring)
    exact Real.hasDerivAt_exp _ |>.comp t h0
  have h2 := (h1.const_mul (R.u / R.δ)).mul_const ((-auxC R w) ^ (R.u / R.δ))
  exact h2.congr_deriv (by simp only [auxM]; ring)

private lemma hasDerivAt_auxGammaDiff_t (R : GeneExpressionRates S) (s : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun τ ↦ auxGammaDiff R s w τ)
      (-auxC R w * R.δ * Real.exp (R.δ * (s - t)) *
        (auxX R s w t) ^ (auxAlpha R - 1) * Real.exp (-auxX R s w t)) t := by
  have hXpos : 0 < auxX R s w t := auxX_pos R s t hv hw
  have h1 := (Real.hasDerivAt_upperIncompleteGamma (auxAlpha R) hXpos).comp t
    (hasDerivAt_auxX_t R s w t)
  exact (h1.sub_const _).congr_deriv (by ring)

/-- Partial derivative `∂_t h(s; z, w; t)` (Appendix E.3). -/
theorem hasDerivAt_kernelH_t (R : GeneExpressionRates S) (s z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun τ ↦ kernelH R s z w τ)
      ((auxA R s w t * auxC R w * R.δ * Real.exp (R.δ * (s - t))) *
          (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) +
        auxA R s w t * ((-R.u * auxE R w t) * z) +
        auxA R s w t * ((-R.u * auxM R w t) * auxGammaDiff R s w t) +
        auxA R s w t * (auxM R w t *
          (-auxC R w * R.δ * Real.exp (R.δ * (s - t)) *
            (auxX R s w t) ^ (auxAlpha R - 1) * Real.exp (-auxX R s w t)))) t := by
  have hB := ((hasDerivAt_auxE_t R w t).mul_const z).add
    ((hasDerivAt_auxM_t R w t).mul (hasDerivAt_auxGammaDiff_t R s t hv hw))
  exact ((hasDerivAt_auxA_t R s w t).mul hB).congr_deriv
    (by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- Discrepancy in Eq. (36) (`dev1`, Appendix E.3): in the printed four-term product-rule expansion
of `∂_t h(s; z, w; t)`, the second summand omits `∂_t` on `M(w; t)` and the third and fourth
summands omit `∂_t` on `E(w; t)`, so the printed right-hand side exceeds the true derivative
`∂_t h(s; z, w; t)` by `2 * A(s; w; t) * (E(w; t) * z) + A(s; w; t) * (M(w; t) * H(s; w; t))`. -/
theorem dev1_typographical_discrepancy (R : GeneExpressionRates S) (s z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    ((auxA R s w t * auxC R w * R.δ * Real.exp (R.δ * (s - t))) *
        (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) +
      auxA R s w t * ((-R.u * auxE R w t) * z + auxM R w t * auxGammaDiff R s w t) +
      auxA R s w t * (auxE R w t * z + (-R.u * auxM R w t) * auxGammaDiff R s w t) +
      auxA R s w t * (auxE R w t * z + auxM R w t *
        (-auxC R w * R.δ * Real.exp (R.δ * (s - t)) *
          (auxX R s w t) ^ (auxAlpha R - 1) * Real.exp (-auxX R s w t)))) -
      deriv (fun τ ↦ kernelH R s z w τ) t =
    2 * (auxA R s w t * (auxE R w t * z)) + auxA R s w t * (auxM R w t * auxGammaDiff R s w t) := by
  rw [(hasDerivAt_kernelH_t R s z t hv hw).deriv]
  ring

private lemma discrepancy_figOneRates_zero :
    2 * (auxA figOneRates 0 0 0 * (auxE figOneRates 0 0 * (1 : ℝ))) +
      auxA figOneRates 0 0 0 * (auxM figOneRates 0 0 * auxGammaDiff figOneRates 0 0 0) = 2 := by
  have hX : auxX figOneRates 0 0 0 = -auxC figOneRates 0 := by simp [auxX]
  have hG : auxGammaDiff figOneRates 0 0 0 = 0 := by simp [auxGammaDiff, hX]
  have hAE : auxA figOneRates 0 0 0 * auxE figOneRates 0 0 = 1 := by
    rw [auxA, auxE, hX, ← Real.exp_add]
    convert Real.exp_zero using 2; ring
  rw [hG, mul_zero, mul_zero, add_zero, mul_one, hAE, mul_one]

/-- Concrete counterexample to the printed product-rule identity Eq. (36) (`dev1`) in Appendix E.3:
for `figOneRates` at `(s, z, w, t) = (0, 1, 0, 0)`, the printed RHS differs from `∂_t h` by `2`. -/
theorem dev1_printed_ne_deriv :
    ((auxA figOneRates 0 0 0 * auxC figOneRates 0 * figOneRates.δ *
          Real.exp (figOneRates.δ * ((0 : ℝ) - 0))) *
        (auxE figOneRates 0 0 * (1 : ℝ) + auxM figOneRates 0 0 * auxGammaDiff figOneRates 0 0 0) +
      auxA figOneRates 0 0 0 * ((-figOneRates.u * auxE figOneRates 0 0) * (1 : ℝ) +
        auxM figOneRates 0 0 * auxGammaDiff figOneRates 0 0 0) +
      auxA figOneRates 0 0 0 * (auxE figOneRates 0 0 * (1 : ℝ) +
        (-figOneRates.u * auxM figOneRates 0 0) * auxGammaDiff figOneRates 0 0 0) +
      auxA figOneRates 0 0 0 * (auxE figOneRates 0 0 * (1 : ℝ) + auxM figOneRates 0 0 *
        (-auxC figOneRates 0 * figOneRates.δ * Real.exp (figOneRates.δ * ((0 : ℝ) - 0)) *
          (auxX figOneRates 0 0 0) ^ (auxAlpha figOneRates - 1) *
          Real.exp (-auxX figOneRates 0 0 0)))) ≠
      deriv (fun τ ↦ kernelH figOneRates 0 1 0 τ) 0 := by
  have hv : 0 < figOneRates.v := by rw [figOneRates_v]; norm_num
  have hdisc := dev1_typographical_discrepancy figOneRates 0 1 (w := 0) 0 hv (by norm_num)
  rw [discrepancy_figOneRates_zero] at hdisc; intro heq; linarith

/-- Partial derivative `∂_z h(s; z, w; t) = A(s; w; t) E(w; t)` (Eq. (38), `dev2`, Appendix E.4). -/
theorem hasDerivAt_kernelH_z (R : GeneExpressionRates S) (s z w t : ℝ) :
    HasDerivAt (fun ζ ↦ kernelH R s ζ w t) (auxA R s w t * auxE R w t) z := by
  have h1 := (((hasDerivAt_id z).const_mul (auxE R w t)).add_const
    (auxM R w t * auxGammaDiff R s w t)).const_mul (auxA R s w t)
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_auxC_w (R : GeneExpressionRates S) (w : ℝ) :
    HasDerivAt (auxC R) (R.v / R.δ) w :=
  (((hasDerivAt_id w).sub_const 1).const_mul (R.v / R.δ)).congr_deriv (by ring)

private lemma hasDerivAt_auxX_w (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun ω ↦ auxX R s ω t) (-(R.v / R.δ) * Real.exp (R.δ * (s - t))) w := by
  have h := (hasDerivAt_auxC_w R w).neg.mul_const (Real.exp (R.δ * (s - t)))
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_auxA_w (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun ω ↦ auxA R s ω t)
      (-auxA R s w t * (R.v / R.δ) * Real.exp (R.δ * (s - t))) w := by
  have h1 := (hasDerivAt_auxX_w R s w t).const_add (R.u * s)
  exact (Real.hasDerivAt_exp _ |>.comp w h1).congr_deriv (by simp only [auxA]; ring)

private lemma hasDerivAt_auxE_w (R : GeneExpressionRates S) (w t : ℝ) :
    HasDerivAt (fun ω ↦ auxE R ω t) ((R.v / R.δ) * auxE R w t) w := by
  have h1 := (hasDerivAt_auxC_w R w).const_add (-(R.u * t))
  exact (Real.hasDerivAt_exp _ |>.comp w h1).congr_deriv (by simp only [auxE]; ring)

private lemma hasDerivAt_auxM_w (R : GeneExpressionRates S) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun ω ↦ auxM R ω t)
      ((R.u * R.v / (R.δ ^ 2 * auxC R w)) * auxM R w t) w := by
  have hcpos : 0 < -auxC R w := neg_auxC_pos R hv hw
  have hcne : auxC R w ≠ 0 := by linarith
  have hδne : R.δ ≠ 0 := R.δ_pos.ne'
  have hneg : HasDerivAt (fun ω ↦ -auxC R ω) (-(R.v / R.δ)) w :=
    (hasDerivAt_auxC_w R w).neg
  have hpow := hneg.rpow_const (p := R.u / R.δ) (Or.inl hcpos.ne')
  have hM := hpow.const_mul ((R.u / R.δ) * Real.exp (-(R.u * t)))
  refine hM.congr_deriv ?_
  have hrpow : (-auxC R w) ^ (R.u / R.δ - 1) = (-auxC R w) ^ (R.u / R.δ) * (-auxC R w)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hcpos, Real.rpow_neg_one]
  rw [hrpow]
  simp only [auxM]
  field_simp [hcne, hδne]

private lemma hasDerivAt_auxGammaDiff_w (R : GeneExpressionRates S) (s : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun ω ↦ auxGammaDiff R s ω t)
      ((R.v / R.δ) * Real.exp (R.δ * (s - t)) * (auxX R s w t) ^ (auxAlpha R - 1) *
          Real.exp (-auxX R s w t) -
        (R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w)) w := by
  have h1 := (Real.hasDerivAt_upperIncompleteGamma (auxAlpha R) (auxX_pos R s t hv hw)).comp w
    (hasDerivAt_auxX_w R s w t)
  have h2 := (Real.hasDerivAt_upperIncompleteGamma (auxAlpha R) (neg_auxC_pos R hv hw)).comp w
    (hasDerivAt_auxC_w R w).neg
  refine (h1.sub h2).congr_deriv ?_
  simp only [neg_neg]
  ring

/-- Partial derivative `∂_w h(s; z, w; t)` for `w < 1` and `0 < R.v` (Appendix E.5). -/
theorem hasDerivAt_kernelH_w (R : GeneExpressionRates S) (s z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun ω ↦ kernelH R s z ω t)
      ((-auxA R s w t * (R.v / R.δ) * Real.exp (R.δ * (s - t))) *
          (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) +
        auxA R s w t * (((R.v / R.δ) * auxE R w t) * z) +
        auxA R s w t * (((R.u * R.v / (R.δ ^ 2 * auxC R w)) * auxM R w t) *
          auxGammaDiff R s w t) +
        auxA R s w t * (auxM R w t *
          ((R.v / R.δ) * Real.exp (R.δ * (s - t)) * (auxX R s w t) ^ (auxAlpha R - 1) *
              Real.exp (-auxX R s w t) -
            (R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w)))) w := by
  have hB := ((hasDerivAt_auxE_w R w t).mul_const z).add
    ((hasDerivAt_auxM_w R t hv hw).mul (hasDerivAt_auxGammaDiff_w R s t hv hw))
  exact ((hasDerivAt_auxA_w R s w t).mul hB).congr_deriv
    (by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- Discrepancy in Eq. (39) (`dev3`, Appendix E.5): in the printed four-term product-rule expansion
of `∂_w h(s; z, w; t)`, the second summand omits `∂_w` on `M(w; t)` and the third and fourth
summands omit `∂_w` on `E(w; t)`, so the printed right-hand side exceeds the true derivative
`∂_w h(s; z, w; t)` by `2 * A(s; w; t) * (E(w; t) * z) + A(s; w; t) * (M(w; t) * H(s; w; t))`. -/
theorem dev3_typographical_discrepancy (R : GeneExpressionRates S) (s z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    ((-auxA R s w t * (R.v / R.δ) * Real.exp (R.δ * (s - t))) *
        (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) +
      auxA R s w t * (((R.v / R.δ) * auxE R w t) * z + auxM R w t * auxGammaDiff R s w t) +
      auxA R s w t * (auxE R w t * z +
        ((R.u * R.v / (R.δ ^ 2 * auxC R w)) * auxM R w t) * auxGammaDiff R s w t) +
      auxA R s w t * (auxE R w t * z + auxM R w t *
        ((R.v / R.δ) * Real.exp (R.δ * (s - t)) * (auxX R s w t) ^ (auxAlpha R - 1) *
            Real.exp (-auxX R s w t) -
          (R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w)))) -
      deriv (fun ω ↦ kernelH R s z ω t) w =
    2 * (auxA R s w t * (auxE R w t * z)) + auxA R s w t * (auxM R w t * auxGammaDiff R s w t) := by
  rw [(hasDerivAt_kernelH_w R s z t hv hw).deriv]
  ring

/-- Concrete counterexample to the printed product-rule identity Eq. (39) (`dev3`) in Appendix E.5:
for `figOneRates` at `(s, z, w, t) = (0, 1, 0, 0)`, the printed RHS differs from `∂_w h` by `2`. -/
theorem dev3_printed_ne_deriv :
    ((-auxA figOneRates 0 0 0 * (figOneRates.v / figOneRates.δ) *
          Real.exp (figOneRates.δ * ((0 : ℝ) - 0))) *
        (auxE figOneRates 0 0 * (1 : ℝ) + auxM figOneRates 0 0 * auxGammaDiff figOneRates 0 0 0) +
      auxA figOneRates 0 0 0 * (((figOneRates.v / figOneRates.δ) * auxE figOneRates 0 0) * (1 : ℝ) +
        auxM figOneRates 0 0 * auxGammaDiff figOneRates 0 0 0) +
      auxA figOneRates 0 0 0 * (auxE figOneRates 0 0 * (1 : ℝ) +
        ((figOneRates.u * figOneRates.v / (figOneRates.δ ^ 2 * auxC figOneRates 0)) *
          auxM figOneRates 0 0) * auxGammaDiff figOneRates 0 0 0) +
      auxA figOneRates 0 0 0 * (auxE figOneRates 0 0 * (1 : ℝ) + auxM figOneRates 0 0 *
        ((figOneRates.v / figOneRates.δ) * Real.exp (figOneRates.δ * ((0 : ℝ) - 0)) *
            (auxX figOneRates 0 0 0) ^ (auxAlpha figOneRates - 1) *
            Real.exp (-auxX figOneRates 0 0 0) -
          (figOneRates.v / figOneRates.δ) * (-auxC figOneRates 0) ^ (auxAlpha figOneRates - 1) *
            Real.exp (auxC figOneRates 0)))) ≠
      deriv (fun ω ↦ kernelH figOneRates 0 1 ω 0) 0 := by
  have hv : 0 < figOneRates.v := by rw [figOneRates_v]; norm_num
  have hdisc := dev3_typographical_discrepancy figOneRates 0 1 (w := 0) 0 hv (by norm_num)
  rw [discrepancy_figOneRates_zero] at hdisc; intro heq; linarith

/-- **Transport PDE for the characteristic kernel (Eq. (35), `partical3`, Appendix E.2 & E.6)**:
`∂_t h(s; z, w; t) = a(z, w) ∂_z h(s; z, w; t) + b(w) ∂_w h(s; z, w; t)` for `w < 1` and
`0 < R.v`. -/
theorem kernelH_satisfies_transport_pde (R : GeneExpressionRates S) (s z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    deriv (fun τ ↦ kernelH R s z w τ) t =
      pdeCoeffA R z w * deriv (fun ζ ↦ kernelH R s ζ w t) z +
        pdeCoeffB R w * deriv (fun ω ↦ kernelH R s z ω t) w := by
  rw [(hasDerivAt_kernelH_t R s z t hv hw).deriv,
    (hasDerivAt_kernelH_z R s z w t).deriv,
    (hasDerivAt_kernelH_w R s z t hv hw).deriv]
  have hcpos : 0 < -auxC R w := neg_auxC_pos R hv hw
  have hcne : auxC R w ≠ 0 := by linarith
  have hδne : R.δ ≠ 0 := R.δ_pos.ne'
  have hvne : R.v ≠ 0 := hv.ne'
  have hw1 : w - 1 ≠ 0 := by linarith
  have hM_gamma : auxM R w t * ((-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w)) =
      (R.u / R.δ) * (-auxC R w)⁻¹ * auxE R w t := by
    simp only [auxM, auxE, auxAlpha]
    have hrpow : (-auxC R w) ^ (R.u / R.δ) * (-auxC R w) ^ (-(R.u / R.δ) - 1) =
        (-auxC R w)⁻¹ := by
      rw [← Real.rpow_add hcpos]
      have hexp : R.u / R.δ + (-(R.u / R.δ) - 1) = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    calc (R.u / R.δ) * Real.exp (-(R.u * t)) * (-auxC R w) ^ (R.u / R.δ) *
          ((-auxC R w) ^ (-(R.u / R.δ) - 1) * Real.exp (auxC R w))
        = (R.u / R.δ) * (Real.exp (-(R.u * t)) * Real.exp (auxC R w)) *
            ((-auxC R w) ^ (R.u / R.δ) * (-auxC R w) ^ (-(R.u / R.δ) - 1)) := by ring
      _ = (R.u / R.δ) * Real.exp (-(R.u * t) + auxC R w) * (-auxC R w)⁻¹ := by
            rw [← Real.exp_add, hrpow]
      _ = (R.u / R.δ) * (-auxC R w)⁻¹ * Real.exp (-(R.u * t) + auxC R w) := by ring
  have hM_cancel : pdeCoeffB R w *
      (auxA R s w t * (auxM R w t *
        (-((R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w))))) =
      -R.u * auxA R s w t * auxE R w t := by
    have h1 : pdeCoeffB R w *
        (auxA R s w t * (auxM R w t *
          (-((R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w))))) =
        -pdeCoeffB R w * (R.v / R.δ) * auxA R s w t *
          (auxM R w t * ((-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w))) := by ring
    rw [h1, hM_gamma]
    simp only [pdeCoeffB, auxC]
    field_simp [hcne, hδne, hvne, hw1]
    ring
  have hsplit : pdeCoeffA R z w * (auxA R s w t * auxE R w t) +
      pdeCoeffB R w *
        ((-auxA R s w t * (R.v / R.δ) * Real.exp (R.δ * (s - t))) *
            (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) +
          auxA R s w t * (((R.v / R.δ) * auxE R w t) * z) +
          auxA R s w t * (((R.u * R.v / (R.δ ^ 2 * auxC R w)) * auxM R w t) *
            auxGammaDiff R s w t) +
          auxA R s w t * (auxM R w t *
            ((R.v / R.δ) * Real.exp (R.δ * (s - t)) * (auxX R s w t) ^ (auxAlpha R - 1) *
                Real.exp (-auxX R s w t) -
              (R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w)))) =
      (pdeCoeffA R z w * (auxA R s w t * auxE R w t) +
        pdeCoeffB R w *
          ((-auxA R s w t * (R.v / R.δ) * Real.exp (R.δ * (s - t))) *
              (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) +
            auxA R s w t * (((R.v / R.δ) * auxE R w t) * z) +
            auxA R s w t * (((R.u * R.v / (R.δ ^ 2 * auxC R w)) * auxM R w t) *
              auxGammaDiff R s w t) +
            auxA R s w t * (auxM R w t *
              ((R.v / R.δ) * Real.exp (R.δ * (s - t)) * (auxX R s w t) ^ (auxAlpha R - 1) *
                Real.exp (-auxX R s w t))))) +
      pdeCoeffB R w *
        (auxA R s w t * (auxM R w t *
          (-((R.v / R.δ) * (-auxC R w) ^ (auxAlpha R - 1) * Real.exp (auxC R w))))) := by ring
  rw [hsplit, hM_cancel]
  simp only [pdeCoeffA, pdeCoeffB, auxC]
  field_simp [hcne, hδne, hvne, hw1]
  ring

/-! ### Characteristic Coordinates and ODEs -/

/-- Characteristic protein coordinate `w(s; w; t) = 1 - (1 - w) exp(δ(s - t))` solving the
characteristic ODE `dw/ds = -b(w)` with terminal condition `w(t) = w`. -/
noncomputable def charW (R : GeneExpressionRates S) (s w t : ℝ) : ℝ :=
  1 - (1 - w) * Real.exp (R.δ * (s - t))

/-- Unfolding lemma for `charW`. -/
theorem charW_def (R : GeneExpressionRates S) (s w t : ℝ) :
    charW R s w t = 1 - (1 - w) * Real.exp (R.δ * (s - t)) := rfl

/-- At `s = t`, the characteristic protein coordinate satisfies `charW R t w t = w`. -/
@[simp]
theorem charW_self (R : GeneExpressionRates S) (w t : ℝ) : charW R t w t = w := by simp [charW]

/-- Along any characteristic with terminal value `w < 1`, `charW R s w t < 1`. -/
theorem charW_lt_one (R : GeneExpressionRates S) (s : ℝ) {w : ℝ} (t : ℝ) (hw : w < 1) :
    charW R s w t < 1 := by
  have hpos : 0 < (1 - w) * Real.exp (R.δ * (s - t)) := mul_pos (sub_pos.2 hw) (Real.exp_pos _)
  simp only [charW]; linarith

/-- Characteristic ODE for the protein coordinate: `∂_s charW(s; w; t) = -b(charW(s; w; t))`. -/
theorem hasDerivAt_charW_s (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun σ ↦ charW R σ w t) (-pdeCoeffB R (charW R s w t)) s := by
  have h1 : HasDerivAt (fun σ ↦ R.δ * (σ - t)) R.δ s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul R.δ
  exact (((Real.hasDerivAt_exp _ |>.comp s h1).const_mul (1 - w)).const_sub 1).congr_deriv
    (by simp only [pdeCoeffB, charW]; ring)

private lemma hasDerivAt_auxX_s (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun σ ↦ auxX R σ w t) (R.δ * auxX R s w t) s := by
  have h1 : HasDerivAt (fun σ ↦ R.δ * (σ - t)) R.δ s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul R.δ
  exact ((Real.hasDerivAt_exp _ |>.comp s h1).const_mul (-(auxC R w))).congr_deriv
    (by simp only [auxX]; ring)

private lemma hasDerivAt_auxA_s (R : GeneExpressionRates S) (s w t : ℝ) :
    HasDerivAt (fun σ ↦ auxA R σ w t) (auxA R s w t * (R.u + R.δ * auxX R s w t)) s := by
  have h1 : HasDerivAt (fun σ ↦ R.u * σ + auxX R σ w t) (R.u + R.δ * auxX R s w t) s :=
    (((hasDerivAt_id s).const_mul R.u).congr_deriv (by ring)).add (hasDerivAt_auxX_s R s w t)
  exact (Real.hasDerivAt_exp _ |>.comp s h1).congr_deriv (by simp only [auxA])

private lemma hasDerivAt_auxGammaDiff_s (R : GeneExpressionRates S) (s : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun σ ↦ auxGammaDiff R σ w t)
      (-(R.δ * auxX R s w t * (auxX R s w t) ^ (auxAlpha R - 1) * Real.exp (-auxX R s w t))) s :=
  (((Real.hasDerivAt_upperIncompleteGamma (auxAlpha R) (auxX_pos R s t hv hw)).comp s
    (hasDerivAt_auxX_s R s w t)).sub_const _).congr_deriv (by ring)

/-- Characteristic ODE for the scalar kernel `h(s; z, w; t)`:
`∂_s h(s; z, w; t) = -a(h(s; z, w; t), charW(s; w; t))` for `w < 1` and `0 < R.v`. -/
theorem hasDerivAt_kernelH_s (R : GeneExpressionRates S) (s z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun σ ↦ kernelH R σ z w t)
      (-pdeCoeffA R (kernelH R s z w t) (charW R s w t)) s := by
  have hXpos : 0 < auxX R s w t := auxX_pos R s t hv hw
  have hcpos : 0 < -auxC R w := neg_auxC_pos R hv hw
  have hδne : R.δ ≠ 0 := R.δ_pos.ne'
  have hB := ((hasDerivAt_auxGammaDiff_s R s t hv hw).const_mul (auxM R w t)).const_add
    (auxE R w t * z)
  refine ((hasDerivAt_auxA_s R s w t).mul hB).congr_deriv ?_
  have hX_pow : auxX R s w t * (auxX R s w t) ^ (auxAlpha R - 1) =
      (auxX R s w t) ^ (auxAlpha R) := by
    calc auxX R s w t * (auxX R s w t) ^ (auxAlpha R - 1)
        = (auxX R s w t) ^ (1 : ℝ) * (auxX R s w t) ^ (auxAlpha R - 1) := by
            rw [Real.rpow_one]
      _ = (auxX R s w t) ^ (1 + (auxAlpha R - 1)) := (Real.rpow_add hXpos _ _).symm
      _ = (auxX R s w t) ^ (auxAlpha R) := by ring_nf
  have hX_rpow : (auxX R s w t) ^ (auxAlpha R) =
      (-auxC R w) ^ (auxAlpha R) * Real.exp (-(R.u * (s - t))) := by
    rw [auxX, Real.mul_rpow hcpos.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; simp only [auxAlpha]; field_simp [hδne]
  have hAM_cancel : auxA R s w t * (auxM R w t *
      (-(R.δ * auxX R s w t * (auxX R s w t) ^ (auxAlpha R - 1) *
        Real.exp (-auxX R s w t)))) = -R.u := by
    have hrpow_inv : (-auxC R w) ^ (R.u / R.δ) * (-auxC R w) ^ (auxAlpha R) = 1 := by
      rw [← Real.rpow_add hcpos]; simp only [auxAlpha, add_neg_cancel, Real.rpow_zero]
    have hexp_inv : Real.exp (R.u * s + auxX R s w t) * Real.exp (-(R.u * t)) *
        Real.exp (-(R.u * (s - t))) * Real.exp (-auxX R s w t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      convert Real.exp_zero using 2; ring
    calc auxA R s w t * (auxM R w t *
          (-(R.δ * auxX R s w t * (auxX R s w t) ^ (auxAlpha R - 1) *
            Real.exp (-auxX R s w t))))
        = auxA R s w t * (auxM R w t * (-(R.δ * (auxX R s w t *
            (auxX R s w t) ^ (auxAlpha R - 1)) * Real.exp (-auxX R s w t)))) := by ring
      _ = -(R.u / R.δ * R.δ) *
            (Real.exp (R.u * s + auxX R s w t) * Real.exp (-(R.u * t)) *
              Real.exp (-(R.u * (s - t))) * Real.exp (-auxX R s w t)) *
            ((-auxC R w) ^ (R.u / R.δ) * (-auxC R w) ^ (auxAlpha R)) := by
            rw [hX_pow, hX_rpow, auxA, auxM]; ring
      _ = -R.u := by rw [hexp_inv, hrpow_inv, mul_one, mul_one, div_mul_cancel₀ _ hδne]
  have hδX : R.δ * auxX R s w t = R.v * (1 - charW R s w t) := by
    simp only [auxX, auxC, charW]; field_simp [hδne]; ring
  have hterm1 : (auxA R s w t * (R.u + R.δ * auxX R s w t)) *
      (auxE R w t * z + auxM R w t * auxGammaDiff R s w t) =
      (R.u + R.v * (1 - charW R s w t)) * kernelH R s z w t := by rw [hδX, kernelH]; ring
  rw [hterm1, hAM_cancel]; simp only [pdeCoeffA]; ring

/-! ### Clamped Joint Continuity of the Characteristic Kernel and Partial Derivatives -/

private lemma continuous_auxC_clamp (R : GeneExpressionRates S) (w₁ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ auxC R (min q.2.2.1 w₁) := by
  have hclamp : Continuous fun w : ℝ ↦ min w w₁ := continuous_id.min continuous_const
  unfold auxC; fun_prop

private lemma continuous_auxX_clamp (R : GeneExpressionRates S) (w₁ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ auxX R q.1 (min q.2.2.1 w₁) q.2.2.2 := by
  have hc := continuous_auxC_clamp R w₁
  unfold auxX; fun_prop

private lemma continuous_auxA_clamp (R : GeneExpressionRates S) (w₁ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 := by
  have hX := continuous_auxX_clamp R w₁
  unfold auxA; fun_prop

private lemma continuous_auxE_clamp (R : GeneExpressionRates S) (w₁ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ auxE R (min q.2.2.1 w₁) q.2.2.2 := by
  have hc := continuous_auxC_clamp R w₁
  unfold auxE; fun_prop

private lemma continuous_auxM_clamp (R : GeneExpressionRates S) (w₁ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ auxM R (min q.2.2.1 w₁) q.2.2.2 := by
  have hc := continuous_auxC_clamp R w₁
  unfold auxM
  have hpow : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ (-auxC R (min q.2.2.1 w₁)) ^ (R.u / R.δ) :=
    hc.neg.rpow_const fun _ ↦ Or.inr (div_nonneg R.u_pos.le R.δ_pos.le)
  fun_prop

private lemma continuous_auxGammaDiff_clamp (R : GeneExpressionRates S) (hv : 0 < R.v)
    {w₁ : ℝ} (hw₁ : w₁ < 1) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ auxGammaDiff R q.1 (min q.2.2.1 w₁) q.2.2.2 := by
  have hc := continuous_auxC_clamp R w₁
  have hX := continuous_auxX_clamp R w₁
  have hG1 : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      Real.upperIncompleteGamma (auxAlpha R) (auxX R q.1 (min q.2.2.1 w₁) q.2.2.2) :=
    (Real.continuousOn_upperIncompleteGamma_Ioi (auxAlpha R)).comp_continuous hX fun q ↦
      auxX_pos R q.1 q.2.2.2 hv (lt_of_le_of_lt (min_le_right _ _) hw₁)
  have hG2 : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      Real.upperIncompleteGamma (auxAlpha R) (-auxC R (min q.2.2.1 w₁)) :=
    (Real.continuousOn_upperIncompleteGamma_Ioi (auxAlpha R)).comp_continuous hc.neg fun q ↦
      neg_auxC_pos R hv (lt_of_le_of_lt (min_le_right _ _) hw₁)
  unfold auxGammaDiff; fun_prop

/-- Joint continuity of `kernelH` after clamping the protein variable `w` at any `w₁ < 1`. -/
lemma continuous_kernelH_clamp (R : GeneExpressionRates S) (hv : 0 < R.v)
    {w₁ : ℝ} (hw₁ : w₁ < 1) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      kernelH R q.1 q.2.1 (min q.2.2.1 w₁) q.2.2.2 := by
  have hA := continuous_auxA_clamp R w₁
  have hE := continuous_auxE_clamp R w₁
  have hM := continuous_auxM_clamp R w₁
  have hG := continuous_auxGammaDiff_clamp R hv hw₁
  unfold kernelH; fun_prop

/-- Joint continuity of `∂_t kernelH` after clamping the protein variable `w` at any `w₁ < 1`. -/
lemma continuous_deriv_kernelH_t_clamp (R : GeneExpressionRates S) (hv : 0 < R.v)
    {w₁ : ℝ} (hw₁ : w₁ < 1) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun τ ↦ kernelH R q.1 q.2.1 (min q.2.2.1 w₁) τ) q.2.2.2 := by
  have hc := continuous_auxC_clamp R w₁
  have hX := continuous_auxX_clamp R w₁
  have hA := continuous_auxA_clamp R w₁
  have hE := continuous_auxE_clamp R w₁
  have hM := continuous_auxM_clamp R w₁
  have hG := continuous_auxGammaDiff_clamp R hv hw₁
  have hXrpow : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      (auxX R q.1 (min q.2.2.1 w₁) q.2.2.2) ^ (auxAlpha R - 1) :=
    hX.rpow_const fun q ↦ Or.inl
      (auxX_pos R q.1 q.2.2.2 hv (lt_of_le_of_lt (min_le_right _ _) hw₁)).ne'
  have hcongr : (fun q : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun τ ↦ kernelH R q.1 q.2.1 (min q.2.2.1 w₁) τ) q.2.2.2) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        (auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 * auxC R (min q.2.2.1 w₁) * R.δ *
            Real.exp (R.δ * (q.1 - q.2.2.2))) *
          (auxE R (min q.2.2.1 w₁) q.2.2.2 * q.2.1 +
            auxM R (min q.2.2.1 w₁) q.2.2.2 * auxGammaDiff R q.1 (min q.2.2.1 w₁) q.2.2.2) +
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 *
          ((-R.u * auxE R (min q.2.2.1 w₁) q.2.2.2) * q.2.1) +
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 *
          ((-R.u * auxM R (min q.2.2.1 w₁) q.2.2.2) *
            auxGammaDiff R q.1 (min q.2.2.1 w₁) q.2.2.2) +
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 * (auxM R (min q.2.2.1 w₁) q.2.2.2 *
          (-auxC R (min q.2.2.1 w₁) * R.δ * Real.exp (R.δ * (q.1 - q.2.2.2)) *
            (auxX R q.1 (min q.2.2.1 w₁) q.2.2.2) ^ (auxAlpha R - 1) *
              Real.exp (-auxX R q.1 (min q.2.2.1 w₁) q.2.2.2))) := by
    ext q
    exact (hasDerivAt_kernelH_t R q.1 q.2.1 q.2.2.2 hv
      (lt_of_le_of_lt (min_le_right _ _) hw₁)).deriv
  rw [hcongr]
  fun_prop

/-- Joint continuity of `∂_z kernelH` after clamping the protein variable `w` at `w₁`. -/
lemma continuous_deriv_kernelH_z_clamp (R : GeneExpressionRates S) {w₁ : ℝ} :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun ζ ↦ kernelH R q.1 ζ (min q.2.2.1 w₁) q.2.2.2) q.2.1 := by
  have hA := continuous_auxA_clamp R w₁
  have hE := continuous_auxE_clamp R w₁
  have hcongr : (fun q : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun ζ ↦ kernelH R q.1 ζ (min q.2.2.1 w₁) q.2.2.2) q.2.1) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 * auxE R (min q.2.2.1 w₁) q.2.2.2 := by
    ext q
    exact (hasDerivAt_kernelH_z R q.1 q.2.1 (min q.2.2.1 w₁) q.2.2.2).deriv
  rw [hcongr]
  fun_prop

/-- Joint continuity of `∂_w kernelH` after clamping the protein variable `w` at any `w₁ < 1`. -/
lemma continuous_deriv_kernelH_w_clamp (R : GeneExpressionRates S) (hv : 0 < R.v)
    {w₁ : ℝ} (hw₁ : w₁ < 1) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun ω ↦ kernelH R q.1 q.2.1 ω q.2.2.2) (min q.2.2.1 w₁) := by
  have hc := continuous_auxC_clamp R w₁
  have hcne : ∀ q : ℝ × ℝ × ℝ × ℝ, auxC R (min q.2.2.1 w₁) ≠ 0 := fun q ↦ by
    linarith [neg_auxC_pos R hv (lt_of_le_of_lt (min_le_right q.2.2.1 w₁) hw₁)]
  have hcinv : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ (auxC R (min q.2.2.1 w₁))⁻¹ :=
    hc.inv₀ hcne
  have hX := continuous_auxX_clamp R w₁
  have hA := continuous_auxA_clamp R w₁
  have hE := continuous_auxE_clamp R w₁
  have hM := continuous_auxM_clamp R w₁
  have hG := continuous_auxGammaDiff_clamp R hv hw₁
  have hXrpow : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      (auxX R q.1 (min q.2.2.1 w₁) q.2.2.2) ^ (auxAlpha R - 1) :=
    hX.rpow_const fun q ↦ Or.inl
      (auxX_pos R q.1 q.2.2.2 hv (lt_of_le_of_lt (min_le_right _ _) hw₁)).ne'
  have hcrpow : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      (-auxC R (min q.2.2.1 w₁)) ^ (auxAlpha R - 1) :=
    hc.neg.rpow_const fun q ↦ Or.inl
      (neg_auxC_pos R hv (lt_of_le_of_lt (min_le_right _ _) hw₁)).ne'
  have hcongr : (fun q : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun ω ↦ kernelH R q.1 q.2.1 ω q.2.2.2) (min q.2.2.1 w₁)) =
      fun q : ℝ × ℝ × ℝ × ℝ ↦
        (-auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 * (R.v / R.δ) *
            Real.exp (R.δ * (q.1 - q.2.2.2))) *
          (auxE R (min q.2.2.1 w₁) q.2.2.2 * q.2.1 +
            auxM R (min q.2.2.1 w₁) q.2.2.2 * auxGammaDiff R q.1 (min q.2.2.1 w₁) q.2.2.2) +
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 *
          (((R.v / R.δ) * auxE R (min q.2.2.1 w₁) q.2.2.2) * q.2.1) +
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 *
          (((R.u * R.v / R.δ ^ 2) * (auxC R (min q.2.2.1 w₁))⁻¹ *
              auxM R (min q.2.2.1 w₁) q.2.2.2) *
            auxGammaDiff R q.1 (min q.2.2.1 w₁) q.2.2.2) +
        auxA R q.1 (min q.2.2.1 w₁) q.2.2.2 * (auxM R (min q.2.2.1 w₁) q.2.2.2 *
          ((R.v / R.δ) * Real.exp (R.δ * (q.1 - q.2.2.2)) *
              (auxX R q.1 (min q.2.2.1 w₁) q.2.2.2) ^ (auxAlpha R - 1) *
              Real.exp (-auxX R q.1 (min q.2.2.1 w₁) q.2.2.2) -
            (R.v / R.δ) * (-auxC R (min q.2.2.1 w₁)) ^ (auxAlpha R - 1) *
              Real.exp (auxC R (min q.2.2.1 w₁)))) := by
    ext q
    rw [(hasDerivAt_kernelH_w R q.1 q.2.1 q.2.2.2 hv
      (lt_of_le_of_lt (min_le_right _ _) hw₁)).deriv]
    ring
  rw [hcongr]
  fun_prop

end Papers.arxiv_2509_09122
