module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Representations

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Papers.arxiv_2512_11806.NonSolvability
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

/-!
# Schrödinger Representation Errata, Uniform Lower Bound, and Counterexample

This module establishes three results for `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`):
1. The Schrödinger representation errata (`L167` and `L185–186`, `(3.7)`): Egwe's literal `L167`
   formula `paperPiL167` fails the homomorphism identity under `CRHeisenberg n` multiplication,
   and Egwe's literal `(3.7)` infinitesimal operators satisfy `[D_Y, D_X] \phi = -i\lambda \phi`
   rather than `4 i \lambda \phi`.
2. Uniform `L^2` lower bound and global bounded left inverse for the unsolvable homogeneous
   degree-2 Lewy factor `lewyFactorP n = -(X_1 - i Y_1) X_1`: for every `\lambda \neq 0` and
   `\phi \in \mathcal{S}(\mathbb{R}^n)`,
   `2 |\lambda| \|\phi\|_2 \le \|\pi_\lambda(P)\phi\|_2`, yielding a bounded operator `B_\lambda`
   with `\|B_\lambda\| \le (2|\lambda|)^{-1}` and `B_\lambda(\pi_\lambda(P)\phi) = \phi`.
3. Disproof of Egwe's literal bounded-left-inverse theorem (`L188–191`): `lewyFactorP n` is
   homogeneous of degree `2` and satisfies `HasSchrodingerBoundedLeftInverse n (lewyFactorP n)`,
   yet is not locally solvable at `1 \in CRHeisenberg n` for any `n \ge 1`.

## Main declarations

- `paperPiL167`, `erratum_L167_pi_not_hom`, `erratum_L185_commutator_mismatch`:
  verified errata for `L167` and `L185–186` (`(3.7)`).
- `norm_schrodingerSchwartzOp_lewyFactorP_ge`, `HasSchrodingerBoundedLeftInverse`,
  `exists_boundedLeftInverse_lewyFactorP`, `hasSchrodingerBoundedLeftInverse_lewyFactorP`:
  uniform `L^2` lower bound and bounded left inverse for `lewyFactorP n`.
- `egwe_literal_theorem_false`: disproof of Egwe's literal bounded-left-inverse solvability
  criterion (`L188–191`).

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L166–L191).

## Mathematical notes

- At `L167`, the literal Schrödinger formula fails `U(p * q) = U(p) \circ U(q)` under
  `CRHeisenberg n` multiplication (`erratum_L167_pi_not_hom`).
- At `L185–186` `(3.7)`, missing factors of `2` and a sign discrepancy in `\pi_\lambda(Y_j)`
  yield `[D_Y, D_X] \phi = -i \lambda \phi \neq 4 i \lambda \phi`
  (`erratum_L185_commutator_mismatch`).
- At `L188–191`, existence of a bounded left inverse for `\pi_\lambda(P)` across
  `\lambda \in \mathbb{R}^*` does not imply local solvability (`egwe_literal_theorem_false`;
  the sharp criterion requires a bounded right inverse, equivalently a bounded left inverse
  for `P^*`).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped LineDeriv SchwartzMap NNReal

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Schrödinger Errata (`L167`, `L185–186`) -/

section SchrodingerErrata

/-- Egwe's literal `L167` Schrödinger formula
`[\pi_\lambda(x, y, t)\phi](u) = e^{i\lambda(t + \langle u + x/2, y\rangle)}\phi(u + x)`
(`Invariant_DOP_Hn.tex`, `L167`). -/
def paperPiL167 (n : ℕ) (lam : ℝ) (p : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) : ℂ :=
  Complex.exp (Complex.I *
    ((lam * (p.vert + inner ℝ (u + (1 / 2 : ℝ) • horizRe p) (horizIm p)) : ℝ) : ℂ)) *
    φ (u + horizRe p)

private lemma paperPiL167_def_aux (n : ℕ) (lam : ℝ) (p : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) :
    paperPiL167 n lam p φ u =
      Complex.exp (Complex.I *
        ((lam * (p.vert + inner ℝ (u + (1 / 2 : ℝ) • horizRe p) (horizIm p)) : ℝ) : ℂ)) *
        φ (u + horizRe p) := rfl

theorem paperPiL167_def (n : ℕ) (lam : ℝ) (p : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) :
    paperPiL167 n lam p φ u =
      Complex.exp (Complex.I *
        ((lam * (p.vert + inner ℝ (u + (1 / 2 : ℝ) • horizRe p) (horizIm p)) : ℝ) : ℂ)) *
        φ (u + horizRe p) :=
  paperPiL167_def_aux n lam p φ u

private lemma hermitePiSchwartz_zero_ne_zero (n : ℕ) (u : EuclidRn n) :
    hermitePiSchwartz n (fun _ ↦ 0) u ≠ 0 := by
  rw [hermitePiSchwartz_apply]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [Complex.ofReal_ne_zero, TauCeti.hermiteFunction_zero]
  exact div_ne_zero (Real.exp_pos _).ne'
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'

/-- Erratum for `Invariant_DOP_Hn.tex` `L167`: for `n ≥ 1` and `lam ≠ 0`, Egwe's literal
Schrödinger formula `paperPiL167` fails `U(p * q) = U(p) ∘ U(q)` under `CRHeisenberg n`
multiplication. -/
theorem erratum_L167_pi_not_hom (n : ℕ) [NeZero n] {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ (p q : CRHeisenberg n) (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n),
      paperPiL167 n lam (p * q) φ u ≠
        paperPiL167 n lam p (paperPiL167 n lam q φ) u := by
  let r : ℝ := 2 * Real.pi / (5 * lam)
  let p : CRHeisenberg n := ⟨EuclideanSpace.single 0 (r : ℂ), 0⟩
  let q : CRHeisenberg n := ⟨EuclideanSpace.single 0 Complex.I, 0⟩
  let φ : 𝓢(EuclidRn n, ℂ) := hermitePiSchwartz n (fun _ ↦ 0)
  refine ⟨p, q, φ, 0, fun heq ↦ ?_⟩
  have hr_p : horizRe p = r • EuclideanSpace.single 0 (1 : ℝ) := by
    ext k; simp [p, PiLp.single_apply]; split_ifs <;> simp
  have hi_p : horizIm p = 0 := by
    ext k; simp [p, PiLp.single_apply]; split_ifs <;> simp
  have hr_q : horizRe q = 0 := by
    ext k; simp [q, PiLp.single_apply]; split_ifs <;> simp
  have hi_q : horizIm q = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k; simp [q, PiLp.single_apply]; split_ifs <;> simp
  have hpq_vert : (p * q).vert = -2 * r := by
    rw [CRHeisenberg.mul_vert_eq_sum]
    simp only [p, q, zero_add]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hinn : inner ℝ (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 1 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hLHS : paperPiL167 n lam (p * q) φ 0 =
      Complex.exp (Complex.I * ((-3 * Real.pi / 5 : ℝ) : ℂ)) *
        φ (r • EuclideanSpace.single 0 (1 : ℝ)) := by
    rw [paperPiL167_def, horizRe_mul, horizIm_mul, hr_p, hr_q, hi_p, hi_q, add_zero, zero_add,
      zero_add, hpq_vert, smul_smul, inner_smul_left, hinn, mul_one]
    simp only [starRingEnd_apply, star_trivial, zero_add]
    have hang : lam * (-2 * r + 1 / 2 * r) = -3 * Real.pi / 5 := by
      dsimp only [r]; field_simp [hlam]; ring
    rw [hang]
  have hRHS : paperPiL167 n lam p (paperPiL167 n lam q φ) 0 =
      Complex.exp (Complex.I * ((2 * Real.pi / 5 : ℝ) : ℂ)) *
        φ (r • EuclideanSpace.single 0 (1 : ℝ)) := by
    rw [paperPiL167_def, hr_p, hi_p]
    dsimp only [p]
    simp only [inner_zero_right, add_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [paperPiL167_def, hr_q, hi_q, smul_zero, add_zero, zero_add, zero_add,
      inner_smul_left, hinn, mul_one]
    simp only [starRingEnd_apply, star_trivial]
    have hang : lam * r = 2 * Real.pi / 5 := by
      dsimp only [r]; field_simp [hlam]
    rw [hang]
  rw [hLHS, hRHS] at heq
  have hcexp := mul_right_cancel₀ (hermitePiSchwartz_zero_ne_zero n _) heq
  have hexp_eq : Complex.exp (Complex.I * ((-3 * Real.pi / 5 : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((2 * Real.pi / 5 : ℝ) : ℂ)) := by
    rw [show Complex.I * ((-3 * Real.pi / 5 : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi / 5 : ℝ) : ℂ) + -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  rw [hexp_eq] at hcexp
  have hne := Complex.exp_ne_zero (Complex.I * ((2 * Real.pi / 5 : ℝ) : ℂ))
  have h1 : (-1 : ℂ) = 1 := mul_left_cancel₀ hne (by simpa [mul_neg_one] using hcexp)
  norm_num at h1

private lemma hasTemperateGrowth_coord {n : ℕ} (j : Fin n) :
    Function.HasTemperateGrowth (fun u : EuclidRn n ↦ ((u j : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).hasTemperateGrowth

private def coordMulCLM {n : ℕ} (j : Fin n) : 𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun u : EuclidRn n ↦ ((u j : ℝ) : ℂ))

private lemma coordMulCLM_apply {n : ℕ} (j : Fin n) (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) :
    coordMulCLM j φ u = ((u j : ℝ) : ℂ) * φ u := by
  rw [coordMulCLM, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord j)]; rfl

private lemma lineDerivOp_coordMulCLM {n : ℕ} (j : Fin n) (φ : 𝓢(EuclidRn n, ℂ))
    (u : EuclidRn n) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} (coordMulCLM j φ) u =
      φ u + ((u j : ℝ) : ℂ) * ∂_{EuclideanSpace.single j (1 : ℝ)} φ u := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let c : EuclidRn n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hfun : ⇑(coordMulCLM j φ) = (c : EuclidRn n → ℂ) * (φ : EuclidRn n → ℂ) :=
    funext fun x ↦ coordMulCLM_apply j φ x
  have hc : HasFDerivAt c c u := c.hasFDerivAt
  have hφ : HasFDerivAt (φ : EuclidRn n → ℂ) (fderiv ℝ φ u) u :=
    ((φ.smooth ⊤).differentiable (by simp) u).hasFDerivAt
  rw [hfun, (hc.mul hφ).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hce : c (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    simp [c, Complex.ofRealCLM_apply]
  have hcu : c u = ((u j : ℝ) : ℂ) := rfl
  rw [hce, hcu]
  ring

private lemma real_sign_mul_abs' (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

/-- Erratum for `Invariant_DOP_Hn.tex` `L185–186` `(3.7)`: for `lam ≠ 0` and `j : Fin n`,
Egwe's literal `(3.7)` operators `D_X := |lam|^{1/2} \partial_j`,
`D_Y := i |lam|^{1/2} \mathrm{sgn}(lam) u_j`, and `D_T := i lam` satisfy
`[D_Y, D_X] \phi = -i lam \phi`, and hence fail `[D_Y, D_X] \phi = 4 D_T \phi` on
`𝓢(EuclidRn n, ℂ)`. -/
theorem erratum_L185_commutator_mismatch {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) (j : Fin n) :
    let D_X : 𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ) :=
      (Real.sqrt |lam| : ℂ) •
        LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ))
    let D_Y : 𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ) :=
      (Complex.I * Real.sqrt |lam| * Real.sign lam : ℂ) •
        SchwartzMap.smulLeftCLM ℂ (fun u : EuclidRn n ↦ ((u j : ℝ) : ℂ))
    let D_T : 𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ) :=
      (Complex.I * lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ)
    (∀ φ : 𝓢(EuclidRn n, ℂ),
      D_Y (D_X φ) - D_X (D_Y φ) = -(Complex.I * lam : ℂ) • φ) ∧
    (∃ φ : 𝓢(EuclidRn n, ℂ),
      D_Y (D_X φ) - D_X (D_Y φ) ≠ (4 : ℂ) • D_T φ) := by
  intro D_X D_Y D_T
  have hcoeff : ((Real.sqrt |lam| : ℝ) : ℂ) *
      (Complex.I * ((Real.sqrt |lam| : ℝ) : ℂ) * ((Real.sign lam : ℝ) : ℂ)) =
      Complex.I * (lam : ℂ) := by
    have hsq : ((Real.sqrt |lam| : ℝ) : ℂ) * ((Real.sqrt |lam| : ℝ) : ℂ) = ((|lam| : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (abs_nonneg lam)
    have hsr : ((Real.sign lam : ℝ) : ℂ) * ((|lam| : ℝ) : ℂ) = (lam : ℂ) := by
      exact_mod_cast real_sign_mul_abs' lam
    calc ((Real.sqrt |lam| : ℝ) : ℂ) *
          (Complex.I * ((Real.sqrt |lam| : ℝ) : ℂ) * ((Real.sign lam : ℝ) : ℂ))
        = Complex.I * (((Real.sign lam : ℝ) : ℂ) *
            (((Real.sqrt |lam| : ℝ) : ℂ) * ((Real.sqrt |lam| : ℝ) : ℂ))) := by ring
      _ = Complex.I * (((Real.sign lam : ℝ) : ℂ) * ((|lam| : ℝ) : ℂ)) := by rw [hsq]
      _ = Complex.I * (lam : ℂ) := by rw [hsr]
  have hid : ∀ φ : 𝓢(EuclidRn n, ℂ),
      D_Y (D_X φ) - D_X (D_Y φ) = -(Complex.I * lam : ℂ) • φ := by
    intro φ
    ext u
    have hDY : D_Y = (Complex.I * Real.sqrt |lam| * Real.sign lam : ℂ) • coordMulCLM j := rfl
    rw [hDY]
    simp only [D_X, sub_apply, smul_apply, smul_eq_mul, LineDeriv.lineDerivOpCLM_apply,
      map_smul]
    rw [coordMulCLM_apply, lineDerivOp_coordMulCLM]
    refine (?_ : _ = -(((Real.sqrt |lam| : ℝ) : ℂ) *
      (Complex.I * ((Real.sqrt |lam| : ℝ) : ℂ) * ((Real.sign lam : ℝ) : ℂ))) * φ u).trans ?_
    · ring
    · rw [hcoeff]
  refine ⟨hid, hermitePiSchwartz n (fun _ ↦ 0), fun h ↦ ?_⟩
  rw [hid] at h
  have h0 := congrArg (fun ψ : 𝓢(EuclidRn n, ℂ) ↦ ψ 0) h
  simp only [D_T, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h0
  have h5 : (5 : ℂ) * (Complex.I * (lam : ℂ)) * hermitePiSchwartz n (fun _ ↦ 0) 0 = 0 := by
    linear_combination -h0
  have hne : (5 : ℂ) * (Complex.I * (lam : ℂ)) * hermitePiSchwartz n (fun _ ↦ 0) 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hlam))) (hermitePiSchwartz_zero_ne_zero n 0)
  exact hne h5

end SchrodingerErrata

/-! ### 2. Uniform Lower Bound and Bounded Left Inverse for `lewyFactorP` -/

section LewyBoundedLeftInverse

private lemma lineDerivOp_postcomp_conj' {n : ℕ} (v : EuclidRn n) (φ : 𝓢(EuclidRn n, ℂ))
    (u : EuclidRn n) :
    ∂_{v} (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) u = starRingEnd ℂ (∂_{v} φ u) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp : ⇑(φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ φ := rfl
  rw [hcomp, ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp u
    ((φ.smooth ⊤).differentiable (by simp) u).hasFDerivAt).fderiv]; rfl

private lemma schwartz_toLp_add' {n : ℕ} (φ ψ : 𝓢(EuclidRn n, ℂ)) :
    (φ + ψ).toLp 2 (volume : Measure (EuclidRn n)) = φ.toLp 2 volume + ψ.toLp 2 volume := by
  simpa only [SchwartzMap.toLpCLM_apply] using
    map_add (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))) φ ψ

private lemma schwartz_toLp_sub' {n : ℕ} (φ ψ : 𝓢(EuclidRn n, ℂ)) :
    (φ - ψ).toLp 2 (volume : Measure (EuclidRn n)) = φ.toLp 2 volume - ψ.toLp 2 volume := by
  simpa only [SchwartzMap.toLpCLM_apply] using
    map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))) φ ψ

private lemma schwartz_toLp_smul' {n : ℕ} (c : ℂ) (φ : 𝓢(EuclidRn n, ℂ)) :
    (c • φ).toLp 2 (volume : Measure (EuclidRn n)) = c • φ.toLp 2 volume := by
  simpa only [SchwartzMap.toLpCLM_apply] using
    map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))) c φ

private lemma two_re_inner_coordMul_lineDeriv (n : ℕ) [NeZero n] (φ : 𝓢(EuclidRn n, ℂ)) :
    2 * (⟪(coordMulCLM 0 (∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} φ)).toLp 2,
        φ.toLp 2⟫_ℂ).re = -‖φ.toLp 2‖ ^ 2 := by
  let e₀ : EuclidRn n := EuclideanSpace.single 0 (1 : ℝ)
  let φc : 𝓢(EuclidRn n, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hibp := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure (EuclidRn n))) (coordMulCLM 0 φ) φc e₀
  have hLHS : (∫ u : EuclidRn n, (coordMulCLM 0 φ) u * (∂_{e₀} φc) u) =
      ⟪(coordMulCLM 0 (∂_{e₀} φ)).toLp 2, φ.toLp 2⟫_ℂ := by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [φc]
    rw [coordMulCLM_apply, lineDerivOp_postcomp_conj', RCLike.inner_apply, coordMulCLM_apply,
      map_mul, Complex.conj_ofReal]
    ring
  have h1_int : Integrable (fun u : EuclidRn n ↦ φ u * φc u) volume := by
    have hfun : (fun u : EuclidRn n ↦ φ u * φc u) =
        ⇑(SchwartzMap.smulLeftCLM ℂ (φ : EuclidRn n → ℂ) φc) := by
      ext u
      rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth]
      rfl
    rw [hfun]
    exact (SchwartzMap.smulLeftCLM ℂ (φ : EuclidRn n → ℂ) φc).integrable
  have h2_int : Integrable (fun u : EuclidRn n ↦ (((u 0 : ℝ) : ℂ) * ∂_{e₀} φ u) * φc u)
      volume := by
    have hfun : (fun u : EuclidRn n ↦ (((u 0 : ℝ) : ℂ) * ∂_{e₀} φ u) * φc u) =
        ⇑(SchwartzMap.smulLeftCLM ℂ (coordMulCLM 0 (∂_{e₀} φ) : EuclidRn n → ℂ) φc) := by
      ext u
      rw [SchwartzMap.smulLeftCLM_apply_apply (coordMulCLM 0 (∂_{e₀} φ)).hasTemperateGrowth,
        coordMulCLM_apply]
      rfl
    rw [hfun]
    exact (SchwartzMap.smulLeftCLM ℂ (coordMulCLM 0 (∂_{e₀} φ) : EuclidRn n → ℂ) φc).integrable
  have hRHS_eq : (fun u : EuclidRn n ↦ (∂_{e₀} (coordMulCLM 0 φ)) u * φc u) =
      fun u ↦ φ u * φc u + (((u 0 : ℝ) : ℂ) * ∂_{e₀} φ u) * φc u := by
    ext u
    rw [lineDerivOp_coordMulCLM, add_mul]
  have hconj : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = starRingEnd ℂ z := fun _ ↦ rfl
  have hI1 : (∫ u : EuclidRn n, φ u * φc u) = ⟪φ.toLp 2, φ.toLp 2⟫_ℂ := by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [φc]
    rw [RCLike.inner_apply, SchwartzMap.postcompCLM_apply, hconj]
  have hI2 : (∫ u : EuclidRn n, (((u 0 : ℝ) : ℂ) * ∂_{e₀} φ u) * φc u) =
      ⟪φ.toLp 2, (coordMulCLM 0 (∂_{e₀} φ)).toLp 2⟫_ℂ := by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [φc]
    rw [RCLike.inner_apply, coordMulCLM_apply, SchwartzMap.postcompCLM_apply, hconj]
  rw [hLHS, hRHS_eq, integral_add h1_int h2_int, hI1, hI2] at hibp
  have hre := congrArg Complex.re hibp
  have hsymm : (⟪φ.toLp 2, (coordMulCLM 0 (∂_{e₀} φ)).toLp 2⟫_ℂ).re =
      (⟪(coordMulCLM 0 (∂_{e₀} φ)).toLp 2, φ.toLp 2⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hself : (⟪φ.toLp 2, φ.toLp 2⟫_ℂ).re = ‖φ.toLp 2‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [Complex.neg_re, Complex.add_re, hsymm, hself] at hre
  linarith

private lemma re_inner_coordMul_lineDeriv_eq (n : ℕ) [NeZero n] (g : 𝓢(EuclidRn n, ℂ)) :
    (⟪(coordMulCLM 0 g).toLp 2,
        (∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} g).toLp 2⟫_ℂ).re =
      (⟪(coordMulCLM 0 (∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} g)).toLp 2,
        g.toLp 2⟫_ℂ).re := by
  let e₀ : EuclidRn n := EuclideanSpace.single 0 (1 : ℝ)
  have hinner : ⟪(coordMulCLM 0 g).toLp 2, (∂_{e₀} g).toLp 2⟫_ℂ =
      ⟪g.toLp 2, (coordMulCLM 0 (∂_{e₀} g)).toLp 2⟫_ℂ := by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.inner_apply, coordMulCLM_apply, coordMulCLM_apply, map_mul,
      Complex.conj_ofReal]
    ring
  rw [hinner, ← inner_conj_symm, Complex.conj_re]

private lemma schrodingerSchwartzOp_pdoX_unit (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (j : Fin n) :
    schrodingerSchwartzOp n s (pdoX j) = (2 : ℂ) •
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ)) := by
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [schrodingerSchwartzOp_pdoX, habs, Real.sqrt_one, Complex.ofReal_one, mul_one]

private lemma schrodingerSchwartzOp_pdoY_unit (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (j : Fin n) (φ : 𝓢(EuclidRn n, ℂ)) :
    schrodingerSchwartzOp n s (pdoY j) φ = (-2 * Complex.I * (s : ℂ)) • coordMulCLM j φ := by
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsgn : Real.sign s = s := by
    rcases hs with rfl | rfl
    · exact Real.sign_one
    · exact Real.sign_of_neg (by norm_num)
  ext u
  rw [schrodingerSchwartzOp_pdoY, smul_apply, smul_eq_mul, coordMulCLM_apply,
    habs, hsgn, Real.sqrt_one, Complex.ofReal_one]
  ring

private lemma lewyFactorP_split (n : ℕ) [NeZero n] :
    lewyFactorP n = -(pdoX (0 : Fin n) * pdoX 0) + (Complex.I • pdoY 0) * pdoX 0 := by
  rw [lewyFactorP_def, sub_mul, neg_sub]
  abel

private lemma norm_lewyFactorP_neg_one_ge (n : ℕ) [NeZero n] (φ : 𝓢(EuclidRn n, ℂ)) :
    2 * ‖φ.toLp 2‖ ≤ ‖(schrodingerSchwartzOp n (-1) (lewyFactorP n) φ).toLp 2‖ := by
  let e₀ : EuclidRn n := EuclideanSpace.single 0 (1 : ℝ)
  have hs : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hdecomp : schrodingerSchwartzOp n (-1) (lewyFactorP n) φ =
      -(schrodingerSchwartzOp n (-1) (pdoX 0 * pdoX 0) φ) +
        (-4 : ℂ) • coordMulCLM 0 (∂_{e₀} φ) := by
    rw [lewyFactorP_split, map_add, map_neg, add_apply, neg_apply]
    congr 1
    rw [map_mul, map_smul, mul_apply_eq_comp, schrodingerSchwartzOp_pdoX_unit n hs 0]
    simp only [smul_apply, LineDeriv.lineDerivOpCLM_apply]
    rw [schrodingerSchwartzOp_pdoY_unit n hs 0]
    simp only [map_smul, smul_smul]
    congr 1
    push_cast
    calc Complex.I * (-2 * Complex.I * (-1 : ℂ) * 2) = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have h1_nonneg : 0 ≤ (⟪(-(schrodingerSchwartzOp n (-1) (pdoX 0 * pdoX 0) φ)).toLp 2,
      φ.toLp 2⟫_ℂ).re := by
    have hneg_xx : (-(schrodingerSchwartzOp n (-1) (pdoX 0 * pdoX 0) φ)).toLp 2 =
        -(schrodingerSchwartzOp n (-1) (pdoX 0 * pdoX 0) φ).toLp 2 := by
      simpa only [SchwartzMap.toLpCLM_apply] using
        map_neg (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
          (schrodingerSchwartzOp n (-1) (pdoX 0 * pdoX 0) φ)
    have hneg_x : (-(schrodingerSchwartzOp n (-1) (pdoX 0) φ)).toLp 2 =
        -(schrodingerSchwartzOp n (-1) (pdoX 0) φ).toLp 2 := by
      simpa only [SchwartzMap.toLpCLM_apply] using
        map_neg (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
          (schrodingerSchwartzOp n (-1) (pdoX 0) φ)
    rw [hneg_xx, inner_neg_left, map_mul, mul_apply_eq_comp,
      inner_schrodingerSchwartzOp_toLp n (-1) (pdoX 0) (schrodingerSchwartzOp n (-1) (pdoX 0) φ) φ,
      formalAdjointPDO_pdoX, map_neg, neg_apply, hneg_x, inner_neg_right, neg_neg,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    exact sq_nonneg _
  have h2_eq : (⟪((-4 : ℂ) • coordMulCLM 0 (∂_{e₀} φ)).toLp 2, φ.toLp 2⟫_ℂ).re =
      2 * ‖φ.toLp 2‖ ^ 2 := by
    rw [schwartz_toLp_smul', inner_smul_left]
    simp only [map_neg, map_ofNat, neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    linarith [two_re_inner_coordMul_lineDeriv n φ]
  have hre : 2 * ‖φ.toLp 2‖ ^ 2 ≤
      (⟪(schrodingerSchwartzOp n (-1) (lewyFactorP n) φ).toLp 2, φ.toLp 2⟫_ℂ).re := by
    rw [hdecomp, schwartz_toLp_add', inner_add_left, Complex.add_re, h2_eq]
    linarith
  have hcs : (⟪(schrodingerSchwartzOp n (-1) (lewyFactorP n) φ).toLp 2, φ.toLp 2⟫_ℂ).re ≤
      ‖(schrodingerSchwartzOp n (-1) (lewyFactorP n) φ).toLp 2‖ * ‖φ.toLp 2‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (φ.toLp 2 (volume : Measure (EuclidRn n)))) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · nlinarith

private lemma norm_lewyFactorP_one_ge (n : ℕ) [NeZero n] (φ : 𝓢(EuclidRn n, ℂ)) :
    2 * ‖φ.toLp 2‖ ≤ ‖(schrodingerSchwartzOp n 1 (lewyFactorP n) φ).toLp 2‖ := by
  let e₀ : EuclidRn n := EuclideanSpace.single 0 (1 : ℝ)
  let g : 𝓢(EuclidRn n, ℂ) := ∂_{e₀} φ
  have hs : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hdecomp : schrodingerSchwartzOp n 1 (lewyFactorP n) φ =
      (4 : ℂ) • (coordMulCLM 0 g - ∂_{e₀} g) := by
    rw [lewyFactorP_split, map_add, map_neg, map_mul, map_mul, map_smul,
      add_apply, neg_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      schrodingerSchwartzOp_pdoX_unit n hs 0]
    simp only [smul_apply]
    rw [schrodingerSchwartzOp_pdoY_unit n hs 0]
    simp only [map_smul, smul_smul, LineDeriv.lineDerivOpCLM_apply]
    ext u
    simp only [add_apply, neg_apply, smul_apply, sub_apply, smul_eq_mul]
    dsimp only [g]
    push_cast
    linear_combination (-4 * coordMulCLM 0 (∂_{e₀} φ) u) * Complex.I_mul_I
  have hnorm_eq : ‖(schrodingerSchwartzOp n 1 (lewyFactorP n) φ).toLp 2‖ =
      4 * ‖(coordMulCLM 0 g).toLp 2 - (∂_{e₀} g).toLp 2‖ := by
    rw [hdecomp, schwartz_toLp_smul', schwartz_toLp_sub', norm_smul]
    norm_num
  have hsq : ‖(coordMulCLM 0 g).toLp 2‖ ^ 2 ≤
      ‖(coordMulCLM 0 g).toLp 2 - (∂_{e₀} g).toLp 2‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    rw [re_inner_coordMul_lineDeriv_eq n g, two_re_inner_coordMul_lineDeriv n g]
    linarith [sq_nonneg ‖(∂_{e₀} g).toLp 2 (volume : Measure (EuclidRn n))‖,
      sq_nonneg ‖g.toLp 2 (volume : Measure (EuclidRn n))‖]
  have hle_diff : ‖(coordMulCLM 0 g).toLp 2‖ ≤
      ‖(coordMulCLM 0 g).toLp 2 - (∂_{e₀} g).toLp 2‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  have hibp_φ : ‖φ.toLp 2‖ ^ 2 ≤ 2 * ‖(coordMulCLM 0 g).toLp 2‖ * ‖φ.toLp 2‖ := by
    have hibp := two_re_inner_coordMul_lineDeriv n φ
    have hre_abs : ‖φ.toLp 2‖ ^ 2 ≤
        2 * ‖⟪(coordMulCLM 0 g).toLp 2, φ.toLp 2⟫_ℂ‖ := by
      have hneg_re : ‖φ.toLp 2‖ ^ 2 = 2 * -(⟪(coordMulCLM 0 g).toLp 2, φ.toLp 2⟫_ℂ).re := by
        dsimp only [g, e₀]; linarith
      rw [hneg_re]
      gcongr
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    exact hre_abs.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num))
  rcases eq_or_lt_of_le (norm_nonneg (φ.toLp 2 (volume : Measure (EuclidRn n)))) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h1 : ‖φ.toLp 2‖ ≤ 2 * ‖(coordMulCLM 0 g).toLp 2‖ := by nlinarith
    rw [hnorm_eq]; linarith

/-- Uniform `L^2` lower bound for `schrodingerSchwartzOp n lam (lewyFactorP n)` across all
`lam ≠ 0` and Schwartz functions `φ : 𝓢(EuclidRn n, ℂ)`. -/
theorem norm_schrodingerSchwartzOp_lewyFactorP_ge (n : ℕ) [NeZero n] {lam : ℝ} (hlam : lam ≠ 0)
    (φ : 𝓢(EuclidRn n, ℂ)) :
    2 * |lam| * ‖φ.toLp 2‖ ≤ ‖(schrodingerSchwartzOp n lam (lewyFactorP n) φ).toLp 2‖ := by
  have hhom := schrodingerSchwartzOp_of_isHomogeneous n hlam (isHomogeneous_lewyFactorP n)
  have hφ := congrArg (fun T ↦ (T φ).toLp 2 (volume : Measure (EuclidRn n))) hhom
  simp only [smul_apply, schwartz_toLp_smul'] at hφ
  have hsq : ((Real.sqrt |lam| : ℂ) ^ 2) = ((|lam| : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (abs_nonneg lam)
  rw [hsq] at hφ
  have hnorm : ‖(schrodingerSchwartzOp n lam (lewyFactorP n) φ).toLp 2‖ =
      |lam| * ‖(schrodingerSchwartzOp n (Real.sign lam) (lewyFactorP n) φ).toLp 2‖ := by
    rw [hφ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg lam)]
  rw [hnorm, show 2 * |lam| * ‖φ.toLp 2 volume‖ = |lam| * (2 * ‖φ.toLp 2 volume‖) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [Real.sign_of_neg hneg]; exact norm_lewyFactorP_neg_one_ge n φ
  · rw [Real.sign_of_pos hpos]; exact norm_lewyFactorP_one_ge n φ

/-- Existence of a bounded left inverse on `SchrodingerHilbert n` for
`schrodingerSchwartzOp n lam P` across every non-zero Schrödinger parameter `lam ≠ 0`
(`Invariant_DOP_Hn.tex`, `L188–191`). -/
def HasSchrodingerBoundedLeftInverse (n : ℕ) (P : LeftInvariantPDO n) : Prop :=
  ∀ lam : ℝ, lam ≠ 0 →
    ∃ B : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
      ∀ φ : 𝓢(EuclidRn n, ℂ), B ((schrodingerSchwartzOp n lam P φ).toLp 2) = φ.toLp 2

private lemma hasSchrodingerBoundedLeftInverse_def_aux (n : ℕ) (P : LeftInvariantPDO n) :
    HasSchrodingerBoundedLeftInverse n P ↔
      ∀ lam : ℝ, lam ≠ 0 →
        ∃ B : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
          ∀ φ : 𝓢(EuclidRn n, ℂ),
            B ((schrodingerSchwartzOp n lam P φ).toLp 2) = φ.toLp 2 :=
  Iff.rfl

theorem hasSchrodingerBoundedLeftInverse_def (n : ℕ) (P : LeftInvariantPDO n) :
    HasSchrodingerBoundedLeftInverse n P ↔
      ∀ lam : ℝ, lam ≠ 0 →
        ∃ B : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
          ∀ φ : 𝓢(EuclidRn n, ℂ),
            B ((schrodingerSchwartzOp n lam P φ).toLp 2) = φ.toLp 2 :=
  hasSchrodingerBoundedLeftInverse_def_aux n P

/-- Explicit bounded left inverse `B : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n` for
`schrodingerSchwartzOp n lam (lewyFactorP n)` with `‖B‖ ≤ (2 * |lam|)⁻¹` whenever `lam ≠ 0`. -/
theorem exists_boundedLeftInverse_lewyFactorP (n : ℕ) [NeZero n] {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ B : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
      ‖B‖ ≤ (2 * |lam|)⁻¹ ∧
      ∀ φ : 𝓢(EuclidRn n, ℂ),
        B ((schrodingerSchwartzOp n lam (lewyFactorP n) φ).toLp 2) = φ.toLp 2 := by
  let H := SchrodingerHilbert n
  let toL2 : 𝓢(EuclidRn n, ℂ) →L[ℂ] H :=
    SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))
  let T : 𝓢(EuclidRn n, ℂ) →ₗ[ℂ] H :=
    (toL2.comp (schrodingerSchwartzOp n lam (lewyFactorP n))).toLinearMap
  let S : 𝓢(EuclidRn n, ℂ) →ₗ[ℂ] H := toL2.toLinearMap
  let C : ℝ := (2 * |lam|)⁻¹
  have h2lam : 0 < 2 * |lam| := by positivity
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ φ : 𝓢(EuclidRn n, ℂ), ‖S φ‖ ≤ C * ‖T φ‖ := fun φ ↦ by
    have hge := norm_schrodingerSchwartzOp_lewyFactorP_ge n hlam φ
    have hS : S φ = φ.toLp 2 := rfl
    have hT : T φ = (schrodingerSchwartzOp n lam (lewyFactorP n) φ).toLp 2 := rfl
    rw [hS, hT, inv_mul_eq_div, le_div_iff₀' h2lam]
    exact hge
  let V : Submodule ℂ H := LinearMap.range T
  let g : V →L[ℂ] H := S.compLeftInverse T
  have hg_norm : ‖g‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound g hC fun y ↦ ?_
    obtain ⟨φ, hφ⟩ := y.2
    rw [LinearMap.compLeftInverse_apply_of_bdd S T ⟨C, hbound⟩ φ y.1 hφ]
    change ‖S φ‖ ≤ C * ‖(y : H)‖
    rw [← hφ]
    exact hbound φ
  let K : Submodule ℂ H := V.topologicalClosure
  let inc : V →L[ℂ] K :=
    LinearMap.mkContinuous (Submodule.inclusion V.le_topologicalClosure) 1 fun x ↦ by
      rw [one_mul]; rfl
  have hinc_norm : ∀ x : V, ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖inc x‖ := fun x ↦ by
    change ‖x‖ ≤ (1 : ℝ) * ‖(x : H)‖
    rw [one_mul]; rfl
  have hinc_dense : DenseRange inc := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    have hy : (y : H) ∈ closure (V : Set H) := y.2
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨⟨v, hv⟩, hdist⟩
  have hinc_iso : Isometry inc := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hinc_ui : IsUniformInducing inc := hinc_iso.isUniformInducing
  let B₀ : K →L[ℂ] H := g.extend inc
  have hB₀_norm : ‖B₀‖ ≤ C := by
    have h1 := g.opNorm_extend_le (N := 1) hinc_dense hinc_norm
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans hg_norm
  let B : H →L[ℂ] H := B₀.comp K.orthogonalProjectionOnto
  have hproj_norm : ‖K.orthogonalProjectionOnto‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact K.norm_projection_orthogonal_le x
  refine ⟨B, ?_, fun φ ↦ ?_⟩
  · calc ‖B‖ ≤ ‖B₀‖ * ‖K.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul hB₀_norm hproj_norm (norm_nonneg K.orthogonalProjectionOnto) hC
      _ = C := mul_one C
  · have hTφ : (schrodingerSchwartzOp n lam (lewyFactorP n) φ).toLp 2 = T φ := rfl
    rw [hTφ]
    let v : V := ⟨T φ, LinearMap.mem_range_self T φ⟩
    have hproj : K.orthogonalProjectionOnto (T φ) = inc v := by
      apply Subtype.ext
      change (K.orthogonalProjectionOnto (T φ) : H) = (v : H)
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
      exact V.le_topologicalClosure v.2
    change B₀ (K.orthogonalProjectionOnto (T φ)) = S φ
    rw [hproj, ContinuousLinearMap.extend_eq g hinc_dense hinc_ui v]
    exact LinearMap.compLeftInverse_apply_of_bdd S T ⟨C, hbound⟩ φ (T φ) rfl

/-- `lewyFactorP n` admits a bounded left inverse on `SchrodingerHilbert n` for every `lam ≠ 0`. -/
theorem hasSchrodingerBoundedLeftInverse_lewyFactorP (n : ℕ) [NeZero n] :
    HasSchrodingerBoundedLeftInverse n (lewyFactorP n) := by
  rw [hasSchrodingerBoundedLeftInverse_def]
  intro lam hlam
  obtain ⟨B, _, hB⟩ := exists_boundedLeftInverse_lewyFactorP n hlam
  exact ⟨B, hB⟩

end LewyBoundedLeftInverse

/-! ### 3. Disproof of Egwe's Literal Bounded-Left-Inverse Theorem (`L188–191`) -/

section Counterexample

/-- Disproof of Egwe's literal bounded-left-inverse theorem (`Invariant_DOP_Hn.tex`, `L188–191`):
for every `n ≥ 1`, `lewyFactorP n` is homogeneous of degree `2` and has a bounded left inverse in
every infinite-dimensional Schrödinger representation `lam ≠ 0`, yet is not locally solvable at
`1 ∈ CRHeisenberg n`. -/
theorem egwe_literal_theorem_false (n : ℕ) [NeZero n] :
    ¬ (∀ P : LeftInvariantPDO n, (∃ d : ℕ, IsHomogeneous P d) →
      HasSchrodingerBoundedLeftInverse n P → IsLocallySolvableAt P 1) := by
  intro h
  exact not_isLocallySolvableAt_lewyFactorP n
    (h (lewyFactorP n) ⟨2, isHomogeneous_lewyFactorP n⟩
      (hasSchrodingerBoundedLeftInverse_lewyFactorP n))

end Counterexample

/-- Preserved alias for `paperPiL167_def`. -/
theorem paperPi_L167_def (n : ℕ) (lam : ℝ) (p : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) :
    paperPiL167 n lam p φ u =
      Complex.exp (Complex.I *
        ((lam * (p.vert + inner ℝ (u + (1 / 2 : ℝ) • horizRe p) (horizIm p)) : ℝ) : ℂ)) *
        φ (u + horizRe p) :=
  paperPiL167_def_aux n lam p φ u

end Papers.arxiv_2512_11806

end
