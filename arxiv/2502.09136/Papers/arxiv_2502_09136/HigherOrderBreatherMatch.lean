module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09136.HigherOrderMinSub

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 6 (Part 4): Sine-Gordon Dressed Oscillon and `O(\lambda^3)` Breather Match

Formalizes the corrected truncated sine-Gordon dressed oscillon and its uniform `O(|\lambda|^5)`
agreement with the exact sine-Gordon breather from Section 6 of *Oscillons from $Q$-balls*
(`arXiv:2502.09136v2`, Eqs. 1104–1117):
* `sgDressedTruncated` and `sgDressedTruncated_eq_hoDressed`: proves `sgDressedTruncated` equals
  the truncated higher-order dressing `hoDressedOscillon 0 (1 / 6) (deformedQBall 6 lam)`.
* `sgDressedTruncated_closed_form` and `erratum_eq1104_sgDressed_counterexample`: closed rational
  formula and field-evaluated counterexample to Eq. (1104)–(1105).
* `sgBreather_taylor_order3`, `sgDressedTruncated_taylor_order3`, and
  `sgDressedTruncated_matches_sgBreather`: uniform `O(|\lambda|^5)` agreement (`\le 56 |\lambda|^5`)
  between `sgDressedTruncated` and `sgBreather` over `ℝ^2` for `|\lambda| \le 1/2`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 6, Eqs. (1104)–(1117).

## Formalization Notes

* Eqs. (1104)–(1105): omits the rescaling factor `\kappa_{\mathrm{Eq.1080}}^{-1} = 2\sqrt{2}`
  on `\Psi` and `(2\sqrt{2})^3 = 16\sqrt{2}` on `\Psi^3` in `\phi_R^{\mathrm{sG}}`, and prints
  `+\lambda^2 - 2\lambda^2\cos(2\omega t)` instead of `+8\lambda^2 - 16\lambda^2\cos(2\omega t)`;
  refuted directly on `sgDressedTruncated` in `erratum_eq1104_sgDressed_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

/-! ### 1. Corrected Sine-Gordon Dressed Field and `O(\lambda^3)` Breather Match (Eqs. 1104–1117) -/

section SineGordonBreatherMatch

/-- Corrected truncated 5th-order sine-Gordon dressed oscillon (repaired Eq. 1104):
substituting `deformedQBall 6 lam` into `\phi_R^{(\le 3)} = \kappa^{-1} \Psi +`
`\alpha_3 \kappa^{-3} \Psi^3 + \mathrm{c.c.}` with `\kappa = \sqrt{3 a_4 / 4} = 1 / (2\sqrt{2})`
and `\alpha_3 = -1/48` (Eqs. 1009, 1040, 1080) yields
`\phi_R^{\mathrm{sG}}(x, t) = 4\sqrt{2}\, r \cos(\omega t) -`
`\frac{2\sqrt{2}}{3} r^3 \cos(3\omega t)`
where `r = \lambda / \sqrt{1 + \sqrt{1 - 2\lambda^2}\cosh(2\lambda x)}`. -/
def sgDressedTruncated (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let r := lam / Real.sqrt (1 + Real.sqrt (1 - 2 * lam ^ 2) * Real.cosh (2 * lam * p.1))
  4 * Real.sqrt 2 * r * Real.cos (w * p.2) -
    (2 * Real.sqrt 2 / 3) * r ^ 3 * Real.cos (3 * (w * p.2))

/-- Exact derivation of `sgDressedTruncated` from the general truncated higher-order dressing map
`hoDressedOscillon` applied to the sine-Gordon deformed $Q$-ball `deformedQBall 6 lam`
(`a_3 = 0, a_4 = 1/6, \gamma = 6`, Eqs. 1040, 1080, 1100, 1104). -/
theorem sgDressedTruncated_eq_hoDressed (lam : ℝ) (p : ℝ × ℝ) :
    sgDressedTruncated lam p = hoDressedOscillon 0 (1 / 6) (deformedQBall 6 lam) p := by
  have h := hoDressedOscillon_deformedQBall 0 (1 / 6) 6 lam p
  dsimp only at h
  have hκ_eq : higherOrderQBallScale 0 (1 / 6) = (2 * Real.sqrt 2)⁻¹ := by
    rw [higherOrderQBallScale_def]
    have h1 : (5 * (0 : ℝ) ^ 2 / 6 + 3 * (1 / 6 : ℝ) / 4 : ℝ) = (1 / 8 : ℝ) := by norm_num
    rw [h1]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [← h8, ← Real.sqrt_inv]
    norm_num
  have hκ_inv : (higherOrderQBallScale 0 (1 / 6))⁻¹ = 2 * Real.sqrt 2 := by
    rw [hκ_eq, inv_inv]
  have hα₂ : hoAlpha2 0 = 0 := by rw [hoAlpha2_def]; norm_num
  have hβ₂ : hoBeta2 0 = 0 := by rw [hoBeta2_def]; norm_num
  have hα₃ : hoAlpha3 0 (1 / 6) = -1 / 48 := by rw [hoAlpha3_def]; norm_num
  have hκ2_eq : higherOrderQBallScale 0 (1 / 6) ^ 2 = (8 : ℝ)⁻¹ := by
    rw [hκ_eq, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hκ3_eq : higherOrderQBallScale 0 (1 / 6) ^ 3 = (16 * Real.sqrt 2)⁻¹ := by
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hκ_eq, inv_pow]
    congr 1
    calc (2 * Real.sqrt 2) ^ 3 = 8 * (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hs2]; ring
  rw [h, hκ_inv, hκ2_eq, hκ3_eq, hα₂, hβ₂, hα₃]
  dsimp only [sgDressedTruncated]
  simp only [div_inv_eq_mul]
  have hD' : 1 + Real.sqrt (1 - 2 * lam ^ 2) * Real.cosh (2 * lam * p.1) =
      Real.sqrt (1 - 6 * lam ^ 2 / 3) * Real.cosh (2 * lam * p.1) + 1 := by
    rw [show (6 : ℝ) * lam ^ 2 / 3 = 2 * lam ^ 2 by ring, add_comm]
  rw [hD', show 3 * (Real.sqrt (1 - lam ^ 2) * p.2) = 3 * Real.sqrt (1 - lam ^ 2) * p.2 by ring]
  ring

/-- Closed rational-trigonometric form of the corrected sine-Gordon dressed field (repaired
Eq. 1104):
`\phi_R^{\mathrm{sG}}(x, t) = \frac{2\sqrt{2}\,\lambda\cos(\omega t)}{24 D^{3/2}}`
`(48 + 8\lambda^2 - 16\lambda^2 \cos(2\omega t) + 48\sqrt{1 - 2\lambda^2}\cosh(2\lambda x))`
where `D = 1 + \sqrt{1 - 2\lambda^2}\cosh(2\lambda x)`. -/
theorem sgDressedTruncated_closed_form (lam : ℝ) (p : ℝ × ℝ) :
    let w := Real.sqrt (1 - lam ^ 2)
    let s := Real.sqrt (1 - 2 * lam ^ 2)
    let D := 1 + s * Real.cosh (2 * lam * p.1)
    sgDressedTruncated lam p =
      (2 * Real.sqrt 2 * lam * Real.cos (w * p.2)) / (24 * D * Real.sqrt D) *
        (48 + 8 * lam ^ 2 - 16 * lam ^ 2 * Real.cos (2 * (w * p.2)) +
          48 * s * Real.cosh (2 * lam * p.1)) := by
  intro w s D
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hcosh_pos : 0 < Real.cosh (2 * lam * p.1) := Real.cosh_pos _
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hsD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hcos3 : Real.cos (3 * (w * p.2)) =
      Real.cos (w * p.2) * (2 * Real.cos (2 * (w * p.2)) - 1) := by
    have h3 : Real.cos (3 * (w * p.2)) = 4 * Real.cos (w * p.2) ^ 3 - 3 * Real.cos (w * p.2) :=
      Real.cos_three_mul (w * p.2)
    have h2 : Real.cos (2 * (w * p.2)) = 2 * Real.cos (w * p.2) ^ 2 - 1 :=
      Real.cos_two_mul (w * p.2)
    rw [h3, h2]; ring
  simp only [sgDressedTruncated]
  change 4 * Real.sqrt 2 * (lam / Real.sqrt D) * Real.cos (w * p.2) -
      (2 * Real.sqrt 2 / 3) * (lam / Real.sqrt D) ^ 3 * Real.cos (3 * (w * p.2)) = _
  rw [hcos3]
  have hpow3 : (Real.sqrt D) ^ 3 = D * Real.sqrt D := by
    calc (Real.sqrt D) ^ 3 = (Real.sqrt D) ^ 2 * Real.sqrt D := by ring
      _ = D * Real.sqrt D := by rw [hD_sq]
  rw [div_pow, hpow3]
  field_simp [hD_ne, hsD_ne]
  dsimp [D]
  rw [show w * p.2 * 2 = 2 * (w * p.2) by ring, show lam * 2 * p.1 = 2 * lam * p.1 by ring]
  ring

/-- Counterexample to Eqs. (1104)–(1105) (`RG_oscillon_long_v9.tex`, lines 1104–1105): at the
valid sine-Gordon parameter `\lambda = 1/2` (`6 (1/2)^2 = 3/2 < 3` and `|1/2| \le 1`, so
`deformedQBall 6 (1/2)` solves the deformed $Q$-ball PDE) and spacetime point `(0, 0)`,
`sgDressedTruncated (1/2) (0, 0)` equals `hoDressedOscillon 0 (1/6) (deformedQBall 6 (1/2)) (0, 0)`
and differs strictly from the paper's unrescaled Eq. (1104)–(1105) formula. -/
theorem erratum_eq1104_sgDressed_counterexample :
    (6 : ℝ) * (1 / 2 : ℝ) ^ 2 < 3 ∧ |(1 / 2 : ℝ)| ≤ 1 ∧
    sgDressedTruncated (1 / 2) (0, 0) =
      hoDressedOscillon 0 (1 / 6) (deformedQBall 6 (1 / 2)) (0, 0) ∧
    let lam : ℝ := 1 / 2
    let p : ℝ × ℝ := (0, 0)
    let w := Real.sqrt (1 - lam ^ 2)
    let s := Real.sqrt (1 - 2 * lam ^ 2)
    let D := 1 + s * Real.cosh (2 * lam * p.1)
    let paperSgDressed : ℝ :=
      (lam * Real.cos (w * p.2)) / (24 * D * Real.sqrt D) *
        (48 + lam ^ 2 - 2 * lam ^ 2 * Real.cos (2 * (w * p.2)) +
          48 * s * Real.cosh (2 * lam * p.1))
    sgDressedTruncated lam p ≠ paperSgDressed := by
  refine ⟨by norm_num, by norm_num, sgDressedTruncated_eq_hoDressed (1 / 2) (0, 0), ?_⟩
  intro lam p w s D paperSgDressed heq
  rw [sgDressedTruncated_closed_form lam p] at heq
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hcosh_pos : 0 < Real.cosh (2 * lam * p.1) := Real.cosh_pos _
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hden_ne : 24 * D * Real.sqrt D ≠ 0 := by positivity
  have heq' := congrArg (· * (24 * D * Real.sqrt D)) heq
  dsimp only [paperSgDressed] at heq'
  change (2 * Real.sqrt 2 * lam * Real.cos (w * p.2)) / (24 * D * Real.sqrt D) *
      (48 + 8 * lam ^ 2 - 16 * lam ^ 2 * Real.cos (2 * (w * p.2)) +
        48 * s * Real.cosh (2 * lam * p.1)) * (24 * D * Real.sqrt D) =
    (lam * Real.cos (w * p.2)) / (24 * D * Real.sqrt D) *
      (48 + lam ^ 2 - 2 * lam ^ 2 * Real.cos (2 * (w * p.2)) +
        48 * s * Real.cosh (2 * lam * p.1)) * (24 * D * Real.sqrt D) at heq'
  have hcancel (a b : ℝ) : a / (24 * D * Real.sqrt D) * b * (24 * D * Real.sqrt D) = a * b := by
    calc a / (24 * D * Real.sqrt D) * b * (24 * D * Real.sqrt D)
        = (a / (24 * D * Real.sqrt D) * (24 * D * Real.sqrt D)) * b := by ring
      _ = a * b := by rw [div_mul_cancel₀ a hden_ne]
  rw [hcancel, hcancel] at heq'
  have hp0 : p.1 = 0 := rfl
  have hp2 : p.2 = 0 := rfl
  have hlam : lam = 1 / 2 := rfl
  have hs_eq : s = (Real.sqrt 2)⁻¹ := by
    dsimp [s, lam]
    rw [show (1 - 2 * (1 / 2 : ℝ) ^ 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  rw [hp0, hp2, hlam, mul_zero, mul_zero, mul_zero, Real.cosh_zero, Real.cos_zero,
    hs_eq] at heq'
  have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2' : 48 * (Real.sqrt 2)⁻¹ = 24 * Real.sqrt 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2' : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      calc 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by rw [h2]
        _ = Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
        _ = Real.sqrt 2 := by rw [hs2, mul_one]
    calc 48 * (Real.sqrt 2)⁻¹ = 24 * (2 * (Real.sqrt 2)⁻¹) := by ring
      _ = 24 * Real.sqrt 2 := by rw [h2']
  have hlhs : 2 * Real.sqrt 2 * (1 / 2) * 1 *
        (48 + 8 * (1 / 2) ^ 2 - 16 * (1 / 2) ^ 2 * 1 + 48 * (Real.sqrt 2)⁻¹ * 1) =
      46 * Real.sqrt 2 + 48 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
  have hrhs : 1 / 2 * 1 *
        (48 + (1 / 2) ^ 2 - 2 * (1 / 2) ^ 2 * 1 + 48 * (Real.sqrt 2)⁻¹ * 1) =
      191 / 8 + (48 * (Real.sqrt 2)⁻¹) / 2 := by ring
  rw [hlhs, hrhs, hs2, hs2'] at heq'
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  linarith

/-- Leading-plus-cubic expansion formula appearing in Eq. (1111):
`\phi_{\mathrm{approx}}(\lambda, x, t) =`
`(4\lambda + 2\lambda^3)\frac{\cos(\omega t)}{\cosh(\lambda x)}`
`- \frac{4\lambda^3}{3}\frac{\cos(\omega t)^3}{\cosh(\lambda x)^3}`. -/
def sgOrder3Approx (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  (4 * lam + 2 * lam ^ 3) * (Real.cos (w * p.2) / Real.cosh (lam * p.1)) -
    (4 * lam ^ 3 / 3) * (Real.cos (w * p.2) / Real.cosh (lam * p.1)) ^ 3

/-- Elementary fifth-order Taylor remainder bound for `\arctan`: for all `u \in \mathbb{R}`,
`|\arctan u - (u - u^3 / 3)| \le |u|^5 / 5`. -/
private lemma abs_arctan_sub_cubic_le (u : ℝ) :
    |Real.arctan u - (u - u ^ 3 / 3)| ≤ |u| ^ 5 / 5 := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hf_deriv (t : ℝ) : HasDerivAt f (t ^ 4 / (1 + t ^ 2)) t := by
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - t ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_
        ring
      exact (hasDerivAt_id t).sub hp
    refine (h1.sub h2).congr_deriv ?_
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hstep_pos {x : ℝ} (hx0 : 0 ≤ x) :
      0 ≤ f x ∧ f x ≤ x ^ 5 / 5 := by
    have hlo : 0 ≤ f x := by
      have hmono : MonotoneOn f (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
        · exact (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
        · intro t _
          rw [(hf_deriv t).deriv]
          positivity
      rw [← hf0]
      exact hmono (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
    have hhi : f x ≤ x ^ 5 / 5 := by
      let g : ℝ → ℝ := fun t ↦ t ^ 5 / 5 - f t
      have hg_deriv (t : ℝ) : HasDerivAt g (t ^ 4 - t ^ 4 / (1 + t ^ 2)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
          refine ((hasDerivAt_pow 5 t).div_const 5).congr_deriv ?_
          ring
        exact hp.sub (hf_deriv t)
      have hmono : MonotoneOn g (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        · exact (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        · intro t _
          rw [(hg_deriv t).deriv]
          have hpos : 0 < 1 + t ^ 2 := by positivity
          have hle : t ^ 4 / (1 + t ^ 2) ≤ t ^ 4 := by
            rw [div_le_iff₀ hpos]
            nlinarith [sq_nonneg (t ^ 2), sq_nonneg t]
          linarith
      have hg0 : g 0 = 0 := by simp [g, hf0]
      have hgx := hmono (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
      rw [hg0] at hgx
      dsimp [g] at hgx
      linarith
    exact ⟨hlo, hhi⟩
  have hodd : f (-u) = -f u := by
    dsimp [f]; rw [Real.arctan_neg]; ring
  rcases le_total 0 u with hu0 | hu0
  · obtain ⟨hlo, hhi⟩ := hstep_pos hu0
    rw [abs_of_nonneg hlo, abs_of_nonneg hu0]
    exact hhi
  · have hmu0 : 0 ≤ -u := by linarith
    obtain ⟨hlo, hhi⟩ := hstep_pos hmu0
    rw [hodd] at hlo hhi
    have hf_le0 : Real.arctan u - (u - u ^ 3 / 3) ≤ 0 := by dsimp [f] at hlo; linarith
    have hf_ge : -((-u) ^ 5 / 5) ≤ Real.arctan u - (u - u ^ 3 / 3) := by dsimp [f] at hhi; linarith
    rw [abs_of_nonpos hf_le0, abs_of_nonpos hu0]
    linarith

/-- Exact `O(\lambda^5)` uniform approximation of the sine-Gordon breather `sgBreather` (Eq. 1115)
by the third-order expansion `sgOrder3Approx` (Eq. 1111): for all `|\lambda| \le 1/2` and all
`(x, t) \in \mathbb{R}^2`,
`|\phi_{\mathrm{breather}}(\lambda, x, t) - \phi_{\mathrm{approx}}(\lambda, x, t)| \le`
`16 |\lambda|^5`. -/
theorem sgBreather_taylor_order3 {lam : ℝ} (hlam : |lam| ≤ 1 / 2) (p : ℝ × ℝ) :
    |sgBreather lam p - sgOrder3Approx lam p| ≤ 16 * |lam| ^ 5 := by
  let w := Real.sqrt (1 - lam ^ 2)
  let q := Real.cos (w * p.2) / Real.cosh (lam * p.1)
  have hlam2 : lam ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.mpr (show |lam| ≤ |(1 / 2 : ℝ)| by simpa using hlam)
    linarith
  have hw2 : w ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by linarith)
  have hw_ge : 3 / 4 ≤ w := by
    have hnn : 0 ≤ w := Real.sqrt_nonneg _
    nlinarith
  have hw_le1 : w ≤ 1 := by
    have hnn : 0 ≤ w := Real.sqrt_nonneg _
    nlinarith
  have hw_pos : 0 < w := by linarith
  have hq_abs : |q| ≤ 1 := by
    dsimp [q]
    rw [abs_div, abs_of_pos (Real.cosh_pos _)]
    have hc : |Real.cos (w * p.2)| ≤ 1 := Real.abs_cos_le_one _
    have hch : 1 ≤ Real.cosh (lam * p.1) := Real.one_le_cosh _
    rw [div_le_one (Real.cosh_pos _)]
    linarith
  let u := lam * q / w
  have hu_abs : |u| ≤ |lam| / (3 / 4) := by
    dsimp [u]
    rw [abs_div, abs_mul, abs_of_pos hw_pos]
    have hnum : |lam| * |q| ≤ |lam| := mul_le_of_le_one_right (abs_nonneg _) hq_abs
    calc |lam| * |q| / w ≤ |lam| / w := div_le_div_of_nonneg_right hnum hw_pos.le
      _ ≤ |lam| / (3 / 4) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hw_ge
  have harctan : |4 * Real.arctan u - 4 * (u - u ^ 3 / 3)| ≤ (4 / 5) * |u| ^ 5 := by
    have h := abs_arctan_sub_cubic_le u
    have heq : 4 * Real.arctan u - 4 * (u - u ^ 3 / 3) =
        4 * (Real.arctan u - (u - u ^ 3 / 3)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hw_inv1 : |w⁻¹ - (1 + lam ^ 2 / 2)| ≤ (5 / 4) * lam ^ 4 := by
    have hne : w ≠ 0 := hw_pos.ne'
    have hprod_pos : 0 < w * (1 + w * (1 + lam ^ 2 / 2)) := by
      have h1 : 0 < 1 + w * (1 + lam ^ 2 / 2) := by nlinarith [sq_nonneg lam]
      exact mul_pos hw_pos h1
    have hid : w⁻¹ - (1 + lam ^ 2 / 2) =
        lam ^ 4 * (3 / 4 + lam ^ 2 / 4) / (w * (1 + w * (1 + lam ^ 2 / 2))) := by
      have hnum : 1 - w ^ 2 * (1 + lam ^ 2 / 2) ^ 2 = lam ^ 4 * (3 / 4 + lam ^ 2 / 4) := by
        rw [hw2]; ring
      have hden_ne : 1 + w * (1 + lam ^ 2 / 2) ≠ 0 := by nlinarith [sq_nonneg lam]
      field_simp [hne, hden_ne]
      linarith
    rw [hid, abs_of_nonneg (div_nonneg (by positivity) hprod_pos.le), div_le_iff₀ hprod_pos]
    have hlb : 21 / 16 ≤ w * (1 + w * (1 + lam ^ 2 / 2)) := by nlinarith [sq_nonneg lam]
    have hub : 3 / 4 + lam ^ 2 / 4 ≤ 13 / 16 := by linarith
    have hlam4_nn : 0 ≤ lam ^ 4 := by positivity
    nlinarith
  have hw_inv3 : |w⁻¹ ^ 3 - 1| ≤ 5 * lam ^ 2 := by
    have hne : w ≠ 0 := hw_pos.ne'
    have hid : w⁻¹ ^ 3 - 1 = lam ^ 2 * (1 + w + w ^ 2) / (w ^ 3 * (1 + w)) := by
      have hden_ne : 1 + w ≠ 0 := by linarith
      field_simp [hne, hden_ne]
      nlinarith [hw2]
    have hden_pos : 0 < w ^ 3 * (1 + w) := by positivity
    rw [hid, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), div_le_iff₀ hden_pos]
    have hnum_le : 1 + w + w ^ 2 ≤ 3 := by nlinarith
    have hw3_ge : (3 / 4 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw_ge 3
    have hden_ge : 189 / 256 ≤ w ^ 3 * (1 + w) := by nlinarith
    have hlam2_nn : 0 ≤ lam ^ 2 := sq_nonneg lam
    nlinarith
  have hsg_eq : sgBreather lam p = 4 * Real.arctan u := by
    rw [sgBreather_apply]
    congr 1
    have hch_ne : Real.cosh (lam * p.1) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp only [u, q, w]
    field_simp [hw_pos.ne', hch_ne]
  have hsplit : sgBreather lam p - sgOrder3Approx lam p =
      (4 * Real.arctan u - 4 * (u - u ^ 3 / 3)) +
        4 * lam * q * (w⁻¹ - (1 + lam ^ 2 / 2)) -
        (4 / 3) * lam ^ 3 * q ^ 3 * (w⁻¹ ^ 3 - 1) := by
    rw [hsg_eq]
    have happ : sgOrder3Approx lam p =
        (4 * lam + 2 * lam ^ 3) * q - (4 * lam ^ 3 / 3) * q ^ 3 := rfl
    rw [happ]
    have hu_def : u = lam * q * w⁻¹ := div_eq_mul_inv (lam * q) w
    rw [hu_def]
    ring
  rw [hsplit]
  have ht1 : |(4 * Real.arctan u - 4 * (u - u ^ 3 / 3)) +
      4 * lam * q * (w⁻¹ - (1 + lam ^ 2 / 2)) -
      (4 / 3) * lam ^ 3 * q ^ 3 * (w⁻¹ ^ 3 - 1)| ≤
      |4 * Real.arctan u - 4 * (u - u ^ 3 / 3)| +
        |4 * lam * q * (w⁻¹ - (1 + lam ^ 2 / 2))| +
        |(4 / 3) * lam ^ 3 * q ^ 3 * (w⁻¹ ^ 3 - 1)| := by
    have h1 := abs_sub ((4 * Real.arctan u - 4 * (u - u ^ 3 / 3)) +
      4 * lam * q * (w⁻¹ - (1 + lam ^ 2 / 2))) ((4 / 3) * lam ^ 3 * q ^ 3 * (w⁻¹ ^ 3 - 1))
    have h2 := abs_add_le (4 * Real.arctan u - 4 * (u - u ^ 3 / 3))
      (4 * lam * q * (w⁻¹ - (1 + lam ^ 2 / 2)))
    linarith
  have hb1 : (4 / 5) * |u| ^ 5 ≤ 4 * |lam| ^ 5 := by
    have hu5 : |u| ^ 5 ≤ (|lam| / (3 / 4)) ^ 5 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_abs 5
    have hpow : (|lam| / (3 / 4)) ^ 5 = (1024 / 243) * |lam| ^ 5 := by ring
    rw [hpow] at hu5
    have hnn : 0 ≤ |lam| ^ 5 := pow_nonneg (abs_nonneg _) 5
    nlinarith
  have hb2 : |4 * lam * q * (w⁻¹ - (1 + lam ^ 2 / 2))| ≤ 5 * |lam| ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlam4 : lam ^ 4 = |lam| ^ 4 := by
      have hsq : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
      calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
        _ = (|lam| ^ 2) ^ 2 := by rw [hsq]
        _ = |lam| ^ 4 := by ring
    have h1 : 4 * |lam| * |q| ≤ 4 * |lam| := by nlinarith [abs_nonneg lam, hq_abs]
    have h2 : |w⁻¹ - (1 + lam ^ 2 / 2)| ≤ (5 / 4) * |lam| ^ 4 := by rwa [← hlam4]
    calc 4 * |lam| * |q| * |w⁻¹ - (1 + lam ^ 2 / 2)|
        ≤ (4 * |lam|) * ((5 / 4) * |lam| ^ 4) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 5 * |lam| ^ 5 := by ring
  have hb3 : |(4 / 3) * lam ^ 3 * q ^ 3 * (w⁻¹ ^ 3 - 1)| ≤ (20 / 3) * |lam| ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_pow, abs_pow]
    have hq3 : |q| ^ 3 ≤ 1 := by
      calc |q| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hq_abs 3
        _ = 1 := by norm_num
    have hlam2_eq : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    have h1 : (4 / 3) * |lam| ^ 3 * |q| ^ 3 ≤ (4 / 3) * |lam| ^ 3 := by
      have hnn : 0 ≤ (4 / 3 : ℝ) * |lam| ^ 3 := by positivity
      nlinarith
    have h2 : |w⁻¹ ^ 3 - 1| ≤ 5 * |lam| ^ 2 := by rwa [← hlam2_eq]
    calc (4 / 3) * |lam| ^ 3 * |q| ^ 3 * |w⁻¹ ^ 3 - 1|
        ≤ ((4 / 3) * |lam| ^ 3) * (5 * |lam| ^ 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (20 / 3) * |lam| ^ 5 := by ring
  have hnn : 0 ≤ |lam| ^ 5 := pow_nonneg (abs_nonneg _) 5
  linarith [ht1, harctan, hb1, hb2, hb3, hnn]

private lemma order5_bound_combine {e1 e2 e3 x : ℝ} (hx : 0 ≤ x)
    (h1 : |e1| ≤ (160 / 9) * x) (h2 : |e2| ≤ (20 / 3) * x) (h3 : |e3| ≤ (80 / 9) * x) :
    |e1 + e2 - e3| ≤ 40 * x := by
  have htri : |e1 + e2 - e3| ≤ |e1| + |e2| + |e3| :=
    (abs_sub (e1 + e2) e3).trans (add_le_add (abs_add_le e1 e2) le_rfl)
  linarith

/-- Exact `O(\lambda^5)` uniform approximation of the corrected 5th-order sine-Gordon dressed
oscillon `sgDressedTruncated` by the same third-order profile `sgOrder3Approx` (Eq. 1111): for all
`|\lambda| \le 1/2` and all `(x, t) \in \mathbb{R}^2`,
`|\phi_R^{\mathrm{sG}}(\lambda, x, t) - \phi_{\mathrm{approx}}(\lambda, x, t)| \le`
`40 |\lambda|^5`. -/
theorem sgDressedTruncated_taylor_order3 {lam : ℝ} (hlam : |lam| ≤ 1 / 2) (p : ℝ × ℝ) :
    |sgDressedTruncated lam p - sgOrder3Approx lam p| ≤ 40 * |lam| ^ 5 := by
  let w := Real.sqrt (1 - lam ^ 2)
  let s := Real.sqrt (1 - 2 * lam ^ 2)
  let h := Real.cosh (lam * p.1)
  let c := Real.cos (w * p.2)
  let D := 1 + s * Real.cosh (2 * lam * p.1)
  have hlam2 : lam ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.mpr (show |lam| ≤ |(1 / 2 : ℝ)| by simpa using hlam)
    linarith
  have hs2 : s ^ 2 = 1 - 2 * lam ^ 2 := Real.sq_sqrt (by linarith)
  have hs_ge : 1 / 2 ≤ s := by
    have hnn : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ s ^ 2 := by linarith [hs2, hlam2]
    nlinarith [hnn, hsq]
  have hs_le : s ≤ 1 := by
    have hnn : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : s ^ 2 ≤ 1 ^ 2 := by linarith [hs2, sq_nonneg lam]
    nlinarith [hnn, hsq]
  have hh_ge : 1 ≤ h := Real.one_le_cosh _
  have hh_pos : 0 < h := Real.cosh_pos _
  have hc_abs : |c| ≤ 1 := Real.abs_cos_le_one _
  have hcosh2 : Real.cosh (2 * lam * p.1) = 2 * h ^ 2 - 1 := by
    have h2 : Real.cosh (2 * (lam * p.1)) = 2 * Real.cosh (lam * p.1) ^ 2 - 1 := by
      have hc := Real.cosh_two_mul (lam * p.1)
      have hsq := Real.cosh_sq_sub_sinh_sq (lam * p.1)
      linarith
    simpa [mul_assoc, h] using h2
  let δ : ℝ := (1 - s) * (1 - (2 * h ^ 2)⁻¹)
  have hD_eq : D = 2 * h ^ 2 * (1 - δ) := by
    have hh2_ne : 2 * h ^ 2 ≠ 0 := by positivity
    dsimp [D, δ]
    rw [hcosh2]
    field_simp [hh2_ne]
    ring
  have h1ms : 1 - s = 2 * lam ^ 2 / (1 + s) := by
    have hne : 1 + s ≠ 0 := by linarith
    field_simp [hne]
    linarith [hs2]
  have h1ms_nn : 0 ≤ 1 - s := by linarith
  have h1ms_le : 1 - s ≤ (4 / 3) * lam ^ 2 := by
    rw [h1ms, div_le_iff₀ (by linarith : 0 < 1 + s)]
    have h32 : 3 / 2 ≤ 1 + s := by linarith [hs_ge]
    calc 2 * lam ^ 2 = ((4 / 3) * lam ^ 2) * (3 / 2) := by ring
      _ ≤ ((4 / 3) * lam ^ 2) * (1 + s) := mul_le_mul_of_nonneg_left h32 (by positivity)
  have h2h2_ge1 : 1 ≤ 2 * h ^ 2 := by
    have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh_ge
    linarith
  have hδ_nn : 0 ≤ δ := by
    have hfac : 0 ≤ 1 - (2 * h ^ 2)⁻¹ := by
      have : (2 * h ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2h2_ge1
      linarith
    exact mul_nonneg h1ms_nn hfac
  have hδ_le : δ ≤ (4 / 3) * lam ^ 2 := by
    have hfac : 1 - (2 * h ^ 2)⁻¹ ≤ 1 := by
      have : 0 ≤ (2 * h ^ 2)⁻¹ := by positivity
      linarith
    calc δ = (1 - s) * (1 - (2 * h ^ 2)⁻¹) := rfl
      _ ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hfac h1ms_nn
      _ ≤ (4 / 3) * lam ^ 2 := by linarith
  have hδ_le_half : δ ≤ 1 / 3 := by linarith
  let ρ := Real.sqrt (1 - δ)
  have hρ2 : ρ ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hρ_ge : 4 / 5 ≤ ρ := by
    have hnn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hsq : (4 / 5 : ℝ) ^ 2 ≤ ρ ^ 2 := by linarith [hρ2, hδ_le_half]
    nlinarith [hnn, hsq]
  have hρ_le1 : ρ ≤ 1 := by
    have hnn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hsq : ρ ^ 2 ≤ 1 ^ 2 := by linarith [hρ2, hδ_nn]
    nlinarith [hnn, hsq]
  have hρ_pos : 0 < ρ := by linarith
  have hD_sqrt : Real.sqrt D = Real.sqrt 2 * h * ρ := by
    rw [hD_eq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * h ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hh_pos.le]
  let r := lam / Real.sqrt D
  have hr_eq : Real.sqrt 2 * r = lam / (h * ρ) := by
    dsimp [r]
    rw [hD_sqrt]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2ne, hh_pos.ne', hρ_pos.ne']
  have hδ_err : |δ - (lam ^ 2 * (1 - (2 * h ^ 2)⁻¹))| ≤ (4 / 3) * lam ^ 4 := by
    have h1ms_err : 1 - s - lam ^ 2 = 2 * lam ^ 4 / ((1 + s) ^ 2) := by
      have hne : 1 + s ≠ 0 := by linarith
      have h1 : (1 - s) - lam ^ 2 = (1 - s) ^ 2 / 2 := by linarith [hs2]
      rw [h1, h1ms]
      field_simp [hne]
    have hfac_nn : 0 ≤ 1 - (2 * h ^ 2)⁻¹ := by
      have : (2 * h ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2h2_ge1
      linarith
    have hfac_le1 : 1 - (2 * h ^ 2)⁻¹ ≤ 1 := by
      have : 0 ≤ (2 * h ^ 2)⁻¹ := by positivity
      linarith
    have hdiff : δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹) =
        (2 * lam ^ 4 / (1 + s) ^ 2) * (1 - (2 * h ^ 2)⁻¹) := by
      dsimp [δ]; rw [← h1ms_err]; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity) hfac_nn)]
    have hden_ge : 9 / 4 ≤ (1 + s) ^ 2 := by
      have h32 : 3 / 2 ≤ 1 + s := by linarith [hs_ge]
      calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (1 + s) ^ 2 := pow_le_pow_left₀ (by norm_num) h32 2
    have hlam4_nn : 0 ≤ lam ^ 4 := by positivity
    have hq : 2 * lam ^ 4 / (1 + s) ^ 2 ≤ (8 / 9) * lam ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc 2 * lam ^ 4 = ((8 / 9) * lam ^ 4) * (9 / 4) := by ring
        _ ≤ ((8 / 9) * lam ^ 4) * (1 + s) ^ 2 :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    calc (2 * lam ^ 4 / (1 + s) ^ 2) * (1 - (2 * h ^ 2)⁻¹)
        ≤ ((8 / 9) * lam ^ 4) * 1 := mul_le_mul hq hfac_le1 hfac_nn (by positivity)
      _ ≤ (4 / 3) * lam ^ 4 := by linarith
  have hρ_inv1 : |ρ⁻¹ - (1 + δ / 2)| ≤ 2 * δ ^ 2 := by
    have hne : ρ ≠ 0 := hρ_pos.ne'
    have hδ1 : 1 ≤ 1 + δ / 2 := by linarith [hδ_nn]
    have hρ_mul : 4 / 5 ≤ ρ * (1 + δ / 2) := by
      calc (4 / 5 : ℝ) = (4 / 5) * 1 := by norm_num
        _ ≤ ρ * (1 + δ / 2) := mul_le_mul hρ_ge hδ1 zero_le_one hρ_pos.le
    have h1_pos : 0 < 1 + ρ * (1 + δ / 2) := by linarith [hρ_mul]
    have hden_pos : 0 < ρ * (1 + ρ * (1 + δ / 2)) := mul_pos hρ_pos h1_pos
    have hid : ρ⁻¹ - (1 + δ / 2) =
        δ ^ 2 * (3 / 4 + δ / 4) / (ρ * (1 + ρ * (1 + δ / 2))) := by
      have hnum : 1 - ρ ^ 2 * (1 + δ / 2) ^ 2 = δ ^ 2 * (3 / 4 + δ / 4) := by
        rw [hρ2]; ring
      field_simp [hne, h1_pos.ne']
      linarith
    rw [hid, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), div_le_iff₀ hden_pos]
    have hlb : 1 ≤ ρ * (1 + ρ * (1 + δ / 2)) := by
      have h1 : 9 / 5 ≤ 1 + ρ * (1 + δ / 2) := by linarith [hρ_mul]
      calc (1 : ℝ) ≤ (4 / 5) * (9 / 5) := by norm_num
        _ ≤ ρ * (1 + ρ * (1 + δ / 2)) := mul_le_mul hρ_ge h1 (by norm_num) hρ_pos.le
    have hub : 3 / 4 + δ / 4 ≤ 1 := by linarith [hδ_le_half]
    have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
    calc δ ^ 2 * (3 / 4 + δ / 4) ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hub hδ2_nn
      _ ≤ 2 * δ ^ 2 * 1 := by linarith
      _ ≤ 2 * δ ^ 2 * (ρ * (1 + ρ * (1 + δ / 2))) :=
          mul_le_mul_of_nonneg_left hlb (by positivity)
  have hρ_inv3 : |ρ⁻¹ ^ 3 - 1| ≤ 5 * δ := by
    have hne : ρ ≠ 0 := hρ_pos.ne'
    have hden_pos : 0 < ρ ^ 3 * (1 + ρ) := by positivity
    have hid : ρ⁻¹ ^ 3 - 1 = δ * (1 + ρ + ρ ^ 2) / (ρ ^ 3 * (1 + ρ)) := by
      have hden_ne : 1 + ρ ≠ 0 := by linarith [hρ_pos]
      have hnum : 1 + ρ - ρ ^ 3 * (1 + ρ) = δ * (1 + ρ + ρ ^ 2) := by
        have hδ_eq : δ = 1 - ρ ^ 2 := by linarith [hρ2]
        rw [hδ_eq]; ring
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 hne) hden_ne)]
      calc (ρ⁻¹ ^ 3 - 1) * (ρ ^ 3 * (1 + ρ))
          = (ρ⁻¹ * ρ) ^ 3 * (1 + ρ) - ρ ^ 3 * (1 + ρ) := by ring
        _ = 1 ^ 3 * (1 + ρ) - ρ ^ 3 * (1 + ρ) := by rw [inv_mul_cancel₀ hne]
        _ = 1 + ρ - ρ ^ 3 * (1 + ρ) := by ring
        _ = δ * (1 + ρ + ρ ^ 2) := hnum
    rw [hid, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), div_le_iff₀ hden_pos]
    have hρ2_le1 : ρ ^ 2 ≤ 1 := by linarith [hρ2, hδ_nn]
    have hnum_le : 1 + ρ + ρ ^ 2 ≤ 3 := by linarith [hρ_le1, hρ2_le1]
    have hρ3_ge : (4 / 5 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hρ_ge 3
    have hden_ge : 576 / 625 ≤ ρ ^ 3 * (1 + ρ) := by
      have h1 : 9 / 5 ≤ 1 + ρ := by linarith [hρ_ge]
      calc (576 / 625 : ℝ) = (4 / 5 : ℝ) ^ 3 * (9 / 5) := by norm_num
        _ ≤ ρ ^ 3 * (1 + ρ) := mul_le_mul hρ3_ge h1 (by norm_num) (by positivity)
    calc δ * (1 + ρ + ρ ^ 2) ≤ δ * 3 := mul_le_mul_of_nonneg_left hnum_le hδ_nn
      _ ≤ (5 * δ) * (576 / 625) := by linarith [hδ_nn]
      _ ≤ (5 * δ) * (ρ ^ 3 * (1 + ρ)) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hcos3 : Real.cos (3 * (w * p.2)) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul (w * p.2)
  have hdressed : sgDressedTruncated lam p =
      (4 * lam * c / h) * ρ⁻¹ + (lam ^ 3 * c / h ^ 3) * ρ⁻¹ ^ 3 -
        ((4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3) * ρ⁻¹ ^ 3 := by
    simp only [sgDressedTruncated]
    change 4 * Real.sqrt 2 * r * c - (2 * Real.sqrt 2 / 3) * r ^ 3 * Real.cos (3 * (w * p.2)) = _
    rw [hcos3]
    have hr3 : 2 * Real.sqrt 2 * r ^ 3 = (lam / (h * ρ)) ^ 3 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc 2 * Real.sqrt 2 * r ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 * r ^ 3 := by rw [h2]
        _ = (Real.sqrt 2 * r) ^ 3 := by ring
        _ = (lam / (h * ρ)) ^ 3 := by rw [hr_eq]
    calc 4 * Real.sqrt 2 * r * c - (2 * Real.sqrt 2 / 3) * r ^ 3 * (4 * c ^ 3 - 3 * c)
        = 4 * (Real.sqrt 2 * r) * c - (1 / 3) * (2 * Real.sqrt 2 * r ^ 3) * (4 * c ^ 3 - 3 * c) :=
            by ring
      _ = 4 * (lam / (h * ρ)) * c - (1 / 3) * (lam / (h * ρ)) ^ 3 * (4 * c ^ 3 - 3 * c) := by
            rw [hr_eq, hr3]
      _ = (4 * lam * c / h) * ρ⁻¹ + (lam ^ 3 * c / h ^ 3) * ρ⁻¹ ^ 3 -
            ((4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3) * ρ⁻¹ ^ 3 := by ring
  have hsplit : sgDressedTruncated lam p - sgOrder3Approx lam p =
      (4 * lam * c / h) * ((ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹))) +
        (lam ^ 3 * c / h ^ 3) * (ρ⁻¹ ^ 3 - 1) -
        ((4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3) * (ρ⁻¹ ^ 3 - 1) := by
    rw [hdressed]
    simp only [sgOrder3Approx]
    change (4 * lam * c / h) * ρ⁻¹ + (lam ^ 3 * c / h ^ 3) * ρ⁻¹ ^ 3 -
        ((4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3) * ρ⁻¹ ^ 3 -
        ((4 * lam + 2 * lam ^ 3) * (c / h) - (4 * lam ^ 3 / 3) * (c / h) ^ 3) = _
    have hh_ne : h ≠ 0 := hh_pos.ne'
    field_simp [hh_ne]
    ring
  rw [hsplit]
  have hlam2_eq : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
  have hlam4_eq : lam ^ 4 = |lam| ^ 4 := by
    calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
      _ = (|lam| ^ 2) ^ 2 := by rw [hlam2_eq]
      _ = |lam| ^ 4 := by ring
  have hδ2_le : δ ^ 2 ≤ (16 / 9) * |lam| ^ 4 := by
    have h1 : δ ^ 2 ≤ ((4 / 3) * lam ^ 2) ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
    calc δ ^ 2 ≤ ((4 / 3) * lam ^ 2) ^ 2 := h1
      _ = (16 / 9) * lam ^ 4 := by ring
      _ = (16 / 9) * |lam| ^ 4 := by rw [hlam4_eq]
  have hterm1 : |(4 * lam * c / h) *
      ((ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹)))| ≤
      (160 / 9) * |lam| ^ 5 := by
    rw [abs_mul]
    have hf1 : |4 * lam * c / h| ≤ 4 * |lam| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hh_pos]
      have hnum : 4 * |lam| * |c| ≤ 4 * |lam| :=
        mul_le_of_le_one_right (by positivity) hc_abs
      calc 4 * |lam| * |c| / h ≤ 4 * |lam| / h := div_le_div_of_nonneg_right hnum hh_pos.le
        _ ≤ 4 * |lam| / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hh_ge
        _ = 4 * |lam| := div_one _
    have hf2 : |(ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹))| ≤
        (40 / 9) * |lam| ^ 4 := by
      have htri := abs_add_le (ρ⁻¹ - (1 + δ / 2)) ((1 / 2) * (δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      have ha : |ρ⁻¹ - (1 + δ / 2)| ≤ (32 / 9) * |lam| ^ 4 :=
        hρ_inv1.trans (by
          calc 2 * δ ^ 2 ≤ 2 * ((16 / 9) * |lam| ^ 4) :=
                mul_le_mul_of_nonneg_left hδ2_le zero_le_two
            _ = (32 / 9) * |lam| ^ 4 := by ring)
      have hb : (1 / 2) * |δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹)| ≤ (2 / 3) * |lam| ^ 4 := by
        rw [hlam4_eq] at hδ_err
        calc (1 / 2) * |δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹)|
            ≤ (1 / 2) * ((4 / 3) * |lam| ^ 4) :=
              mul_le_mul_of_nonneg_left hδ_err (by norm_num)
          _ = (2 / 3) * |lam| ^ 4 := by ring
      calc |(ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹))|
          ≤ |ρ⁻¹ - (1 + δ / 2)| + (1 / 2) * |δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹)| := htri
        _ ≤ (32 / 9) * |lam| ^ 4 + (2 / 3) * |lam| ^ 4 := add_le_add ha hb
        _ ≤ (40 / 9) * |lam| ^ 4 := by
            have hnn : 0 ≤ |lam| ^ 4 := pow_nonneg (abs_nonneg _) 4
            calc (32 / 9) * |lam| ^ 4 + (2 / 3) * |lam| ^ 4
                = (38 / 9) * |lam| ^ 4 := by ring
              _ ≤ (40 / 9) * |lam| ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) hnn
    calc |4 * lam * c / h| *
          |(ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - lam ^ 2 * (1 - (2 * h ^ 2)⁻¹))|
        ≤ (4 * |lam|) * ((40 / 9) * |lam| ^ 4) :=
          mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
      _ = (160 / 9) * |lam| ^ 5 := by ring
  have hρ3_le : |ρ⁻¹ ^ 3 - 1| ≤ (20 / 3) * |lam| ^ 2 := by
    rw [hlam2_eq] at hδ_le
    calc |ρ⁻¹ ^ 3 - 1| ≤ 5 * δ := hρ_inv3
      _ ≤ 5 * ((4 / 3) * |lam| ^ 2) := mul_le_mul_of_nonneg_left hδ_le (by norm_num)
      _ = (20 / 3) * |lam| ^ 2 := by ring
  have hterm2 : |(lam ^ 3 * c / h ^ 3) * (ρ⁻¹ ^ 3 - 1)| ≤ (20 / 3) * |lam| ^ 5 := by
    rw [abs_mul]
    have hf1 : |lam ^ 3 * c / h ^ 3| ≤ |lam| ^ 3 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (pow_pos hh_pos 3)]
      have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh_ge
      have hnum : |lam| ^ 3 * |c| ≤ |lam| ^ 3 :=
        mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3) hc_abs
      calc |lam| ^ 3 * |c| / h ^ 3 ≤ |lam| ^ 3 / h ^ 3 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ |lam| ^ 3 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hh3
        _ = |lam| ^ 3 := div_one _
    calc |lam ^ 3 * c / h ^ 3| * |ρ⁻¹ ^ 3 - 1|
        ≤ |lam| ^ 3 * ((20 / 3) * |lam| ^ 2) :=
          mul_le_mul hf1 hρ3_le (abs_nonneg _) (by positivity)
      _ = (20 / 3) * |lam| ^ 5 := by ring
  have hterm3 : |((4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3) * (ρ⁻¹ ^ 3 - 1)| ≤ (80 / 9) * |lam| ^ 5 := by
    rw [abs_mul]
    have hf1 : |(4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3| ≤ (4 / 3) * |lam| ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_pow, abs_pow,
        abs_of_pos (pow_pos hh_pos 3)]
      have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh_ge
      have hc3 : |c| ^ 3 ≤ 1 := by
        calc |c| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hc_abs 3
          _ = 1 := by norm_num
      have hnum : (4 / 3) * |lam| ^ 3 * |c| ^ 3 ≤ (4 / 3) * |lam| ^ 3 :=
        mul_le_of_le_one_right (by positivity) hc3
      calc (4 / 3) * |lam| ^ 3 * |c| ^ 3 / h ^ 3 ≤ (4 / 3) * |lam| ^ 3 / h ^ 3 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (4 / 3) * |lam| ^ 3 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hh3
        _ = (4 / 3) * |lam| ^ 3 := div_one _
    calc |(4 / 3) * lam ^ 3 * c ^ 3 / h ^ 3| * |ρ⁻¹ ^ 3 - 1|
        ≤ ((4 / 3) * |lam| ^ 3) * ((20 / 3) * |lam| ^ 2) :=
          mul_le_mul hf1 hρ3_le (abs_nonneg _) (by positivity)
      _ = (80 / 9) * |lam| ^ 5 := by ring
  exact order5_bound_combine (pow_nonneg (abs_nonneg _) 5) hterm1 hterm2 hterm3

/-- Direct `O(\lambda^5)` agreement between the 5th-order RGPE sine-Gordon dressed oscillon and
the exact sine-Gordon breather (Section 6, Eqs. 1111–1117): for all `|\lambda| \le 1/2` and all
`(x, t) \in \mathbb{R}^2`,
`|\phi_R^{\mathrm{sG}}(\lambda, x, t) - \phi_{\mathrm{breather}}(\lambda, x, t)| \le`
`56 |\lambda|^5`. -/
theorem sgDressedTruncated_matches_sgBreather {lam : ℝ} (hlam : |lam| ≤ 1 / 2) (p : ℝ × ℝ) :
    |sgDressedTruncated lam p - sgBreather lam p| ≤ 56 * |lam| ^ 5 := by
  have h1 := sgDressedTruncated_taylor_order3 hlam p
  have h2 := sgBreather_taylor_order3 hlam p
  have htri : |sgDressedTruncated lam p - sgBreather lam p| ≤
      |sgDressedTruncated lam p - sgOrder3Approx lam p| +
        |sgBreather lam p - sgOrder3Approx lam p| := by
    have h := abs_sub_le (sgDressedTruncated lam p) (sgOrder3Approx lam p) (sgBreather lam p)
    rw [abs_sub_comm (sgOrder3Approx lam p) (sgBreather lam p)] at h
    exact h
  linarith

end SineGordonBreatherMatch

end Papers.arxiv_2502_09136
