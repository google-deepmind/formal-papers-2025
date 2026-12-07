module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diego García-Pérez, Emilio Parrado-Hernández,
John Shawe-Taylor, "Some theoretical improvements on the tightness of PAC-Bayes risk certificates
for neural networks", arXiv:2510.07935 (v2), https://arxiv.org/abs/2510.07935v2. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_07935.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import PaperLib.Statistics.CoinBetting.BinaryInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Implicit Differentiation of Maurer's Bound and Appendix B Analysis

This module formalizes Section 4 and Appendix B of Diego García-Pérez, Emilio Parrado-Hernández,
and John Shawe-Taylor, *"Some theoretical improvements on the tightness of PAC-Bayes risk
certificates for neural networks"* (`arXiv:2510.07935v2`):

1. **Real-argument KL inverse and implicit constraint**:
   - `binaryKLInvReal p K` wrapping `binaryKLInv` via `Set.projIcc 0 1 zero_le_one p`, together
     with strict attainment and `[p, 1)` uniqueness `eq_binaryKLInvReal_of_binaryKLDiv_eq`.
   - `maurerImplicitFun p K q := binaryKLDiv p q - K`, product-domain form `maurerImplicitProdFun`,
     and scaling factor `maurerScalingFactor p q := ((1 - p) / (1 - q) - p / q)⁻¹`.
2. **Smoothness and genuine Mathlib Implicit Function Theorem instantiation**:
   - `contDiffAt_maurerImplicitProdFun` (`C^∞`) and `isInvertible_fderiv_maurerImplicitProdFun_inr`
     on the open interior $0 < p < q < 1$.
   - `exists_contDiffAt_implicitFunction_maurer` instantiating `ContDiffAt.implicitFunction`,
     yielding `contDiffAt_binaryKLInvReal`, `hasStrictFDerivAt_binaryKLInvReal`, and
     `hasFDerivAt_binaryKLInvReal` on `Ioo 0 1 ×ˢ Ioi 0`.
   - **Section 4 Eq. (8)** (`hasFDerivAt_binaryKLInvReal_comp`, `hasDerivAt_binaryKLInvReal_comp`)
     directly for `θ ↦ binaryKLInvReal (p θ) (K θ)` without any external `hq` hypothesis, alongside
     general implicit-curve forms (`hasFDerivAt_maurer_implicit*`, `hasDerivAt_maurer_implicit*`).
3. **Appendix B boundary degeneracy and Eq. (11) sign discrepancy**:
   - Boundary $p = q$ degeneracy (`main.tex` line 281): vanishing partial derivative
     `hasDerivAt_maurerImplicitFun_q_diag` and non-differentiability of `binaryKLInvReal p` at
     $K = 0$ (`not_hasDerivAt_binaryKLInvReal_zero`).
   - Sign erratum on `+ \nabla_\theta K` in the final equality of Appendix B Eq. (11) (`main.tex`
     line 300): exact discrepancy `appendix_eq11_literal_rhs_discrepancy` and smooth parametric
     counterexample `exists_smooth_curve_refuting_appendix_eq11_literal`.

## Main declarations

* `Papers.arxiv_2510_07935.binaryKLInvReal`,
  `Papers.arxiv_2510_07935.eq_binaryKLInvReal_of_binaryKLDiv_eq`
* `Papers.arxiv_2510_07935.maurerImplicitFun`,
  `Papers.arxiv_2510_07935.maurerImplicitProdFun`,
  `Papers.arxiv_2510_07935.maurerScalingFactor`,
  `Papers.arxiv_2510_07935.maurerGradientFormula`
* `Papers.arxiv_2510_07935.exists_contDiffAt_implicitFunction_maurer`,
  `Papers.arxiv_2510_07935.contDiffAt_binaryKLInvReal`,
  `Papers.arxiv_2510_07935.hasFDerivAt_binaryKLInvReal`,
  `Papers.arxiv_2510_07935.hasFDerivAt_binaryKLInvReal_comp`
* `Papers.arxiv_2510_07935.hasFDerivAt_maurer_implicit`,
  `Papers.arxiv_2510_07935.hasFDerivAt_maurer_implicit_eq11_middle`,
  `Papers.arxiv_2510_07935.hasFDerivAt_maurer_implicit_eq11_repaired`
* `Papers.arxiv_2510_07935.hasDerivAt_maurerImplicitFun_q_diag`,
  `Papers.arxiv_2510_07935.not_hasDerivAt_binaryKLInvReal_zero`
* `Papers.arxiv_2510_07935.appendixEq11LiteralFormula`,
  `Papers.arxiv_2510_07935.appendix_eq11_literal_rhs_discrepancy`,
  `Papers.arxiv_2510_07935.exists_smooth_curve_refuting_appendix_eq11_literal`

## Source correspondence

* Section 4 (`\label{eq: maurer objective}`, `inputs/sec4.tex`): `maurerScalingFactor`,
  `maurerGradientFormula`, `hasFDerivAt_binaryKLInvReal_comp`, `hasFDerivAt_maurer_implicit`.
* Appendix B (`\label{appendix: mb reasoning}`, `main.tex`
  lines 260–311): `maurerImplicitFun`, `exists_contDiffAt_implicitFunction_maurer`,
  `contDiffAt_binaryKLInvReal`, `hasFDerivAt_maurer_implicit_eq11_middle`,
  `hasFDerivAt_maurer_implicit_eq11_repaired`, `hasDerivAt_maurerImplicitFun_q_diag`,
  `not_hasDerivAt_binaryKLInvReal_zero`, `exists_smooth_curve_refuting_appendix_eq11_literal`.

## Formalization Notes

* Appendix B (`main.tex` line 281): the IFT claim includes the boundary $p = q$ ($K = 0$), where
  $\partial f / \partial q = 0$ (`hasDerivAt_maurerImplicitFun_q_diag`) and
  $K \mapsto \mathrm{kl}^{-1}(p, K)$ is not differentiable at $K = 0$
  (`not_hasDerivAt_binaryKLInvReal_zero`).
* Appendix B, Equation (11) (`\label{eq: maurer objective all}`, `main.tex` line 300): the
  final expression prints `+ \nabla_\theta K` inside `- \xi (\cdots)`, whereas
  `\partial f / \partial K = -1` yields `- \nabla_\theta K`
  (`appendix_eq11_literal_rhs_discrepancy`, `exists_smooth_curve_refuting_appendix_eq11_literal`).
-/

public section

namespace Papers.arxiv_2510_07935

open InformationTheory Filter Real Set ContinuousLinearMap
open scoped ENNReal Topology unitInterval

/-! ### Real-argument KL inverse, implicit function, and scaling factor -/

section ImplicitSetup

/-- Real-valued wrapper of `binaryKLInv` using projection to `[0, 1]`. -/
noncomputable def binaryKLInvReal (p K : ℝ) : ℝ :=
  binaryKLInv (Set.projIcc 0 1 zero_le_one p) K

/-- Definitional unfolding of `binaryKLInvReal`. -/
theorem binaryKLInvReal_def (p K : ℝ) :
    binaryKLInvReal p K = binaryKLInv (Set.projIcc 0 1 zero_le_one p) K := by rfl

/-- On `[0, 1]`, `binaryKLInvReal p K` agrees with `binaryKLInv ⟨p, hp⟩ K`. -/
theorem binaryKLInvReal_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (K : ℝ) :
    binaryKLInvReal p K = binaryKLInv ⟨p, hp⟩ K := by
  rw [binaryKLInvReal_def, Set.projIcc_of_mem zero_le_one hp]

/-- Range bound `binaryKLInvReal p K ∈ [0, 1]`. -/
theorem binaryKLInvReal_mem_Icc (p K : ℝ) : binaryKLInvReal p K ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryKLInvReal_def]
  exact binaryKLInv_mem_Icc _ K

/-- Strict upper bound `binaryKLInvReal p K < 1` whenever `p < 1`. -/
theorem binaryKLInvReal_lt_one {p : ℝ} (hp1 : p < 1) (K : ℝ) : binaryKLInvReal p K < 1 := by
  rw [binaryKLInvReal_def]
  apply binaryKLInv_lt_one
  change ((Set.projIcc 0 1 zero_le_one p : unitInterval) : ℝ) < 1
  rw [Set.coe_projIcc]
  exact max_lt zero_lt_one (min_lt_iff.mpr (Or.inr hp1))

/-- Lower bound `p ≤ binaryKLInvReal p K` whenever `p ∈ [0, 1]`. -/
theorem le_binaryKLInvReal {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (K : ℝ) :
    p ≤ binaryKLInvReal p K := by
  rw [binaryKLInvReal_of_mem_Icc hp]
  exact le_binaryKLInv ⟨p, hp⟩ K

/-- Strict lower bound `p < binaryKLInvReal p K` whenever `p ∈ [0, 1)` and `0 < K`. -/
theorem lt_binaryKLInvReal {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hK : 0 < K) :
    p < binaryKLInvReal p K := by
  have hle : p ≤ binaryKLInvReal p K := le_binaryKLInvReal ⟨hp0, hp1.le⟩ K
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    have hpos : 0 < binaryKLInv ⟨p, hp0, hp1.le⟩ K := by
      rw [← binaryKLInvReal_of_mem_Icc ⟨hp0, hp1.le⟩]
      by_contra hnp
      have h0 : binaryKLInvReal p K = 0 :=
        le_antisymm (not_lt.mp hnp) (binaryKLInvReal_mem_Icc p K).1
      have hp_zero : p = 0 := by linarith
      have hkl : binaryKLInvReal 0 K = 0 := by rwa [hp_zero] at h0
      have hp0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      rw [binaryKLInvReal_of_mem_Icc hp0_mem] at hkl
      have heq_kl : K ≤ 0 := by
        have hbb := binaryKL_binaryKLUpperInv_eq (p := (0 : unitInterval))
          (by norm_num) (ENNReal.ofReal K)
        have hu : (⟨binaryKLUpperInv 0 (ENNReal.ofReal K),
            binaryKLUpperInv_mem_Icc 0 (ENNReal.ofReal K)⟩ : unitInterval) = 0 := by
          ext
          simpa [binaryKLInv_def] using hkl
        simpa [hu] using hbb
      linarith
    have heq_kl := binaryKLDiv_binaryKLInv_eq (p := ⟨p, hp0, hp1.le⟩) hp1 hK.le hpos
    rw [← binaryKLInvReal_of_mem_Icc ⟨hp0, hp1.le⟩, ← heq, binaryKLDiv_self] at heq_kl
    linarith
  · exact hlt

/-- Exact attainment `binaryKLDiv p (binaryKLInvReal p K) = K` for `p ∈ [0, 1)` and `0 ≤ K`. -/
theorem binaryKLDiv_binaryKLInvReal_eq {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hK : 0 ≤ K) :
    binaryKLDiv p (binaryKLInvReal p K) = K := by
  rw [binaryKLInvReal_of_mem_Icc ⟨hp0, hp1.le⟩]
  rcases hK.eq_or_lt with rfl | hK_pos
  · simp
  · have hpos : 0 < binaryKLInv ⟨p, hp0, hp1.le⟩ K :=
      hp0.trans_lt (by simpa [binaryKLInvReal_of_mem_Icc ⟨hp0, hp1.le⟩] using
        lt_binaryKLInvReal hp0 hp1 hK_pos)
    exact binaryKLDiv_binaryKLInv_eq hp1 hK hpos

/-- Uniqueness on `[p, 1)`: any `q ∈ [p, 1)` solving `binaryKLDiv p q = K` equals
`binaryKLInvReal p K`. -/
theorem eq_binaryKLInvReal_of_binaryKLDiv_eq {p K q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hpq : p ≤ q) (hq1 : q < 1) (heq : binaryKLDiv p q = K) :
    q = binaryKLInvReal p K := by
  have hq0 : 0 < q ∨ (p = 0 ∧ q = 0) := by
    rcases (hp0.trans hpq).eq_or_lt with h0 | hpos
    · right
      exact ⟨le_antisymm (by linarith) hp0, h0.symm⟩
    · left; exact hpos
  have hK_nn : 0 ≤ K := by
    rw [← heq]
    rcases hq0 with hpos | ⟨rfl, rfl⟩
    · exact binaryKLDiv_nonneg ⟨hp0, hp1.le⟩ ⟨hpos, hq1⟩
    · simp
  have hinv_eq : binaryKLDiv p (binaryKLInvReal p K) = K :=
    binaryKLDiv_binaryKLInvReal_eq hp0 hp1 hK_nn
  exact (strictMonoOn_binaryKLDiv_right hp0 hp1).injOn
    ⟨hpq, hq1⟩ ⟨le_binaryKLInvReal ⟨hp0, hp1.le⟩ K, binaryKLInvReal_lt_one hp1 K⟩
    (heq.trans hinv_eq.symm)

/-- The implicit constraint function `f(p, K, q) := binaryKLDiv p q - K` characterizing
Maurer's PAC-Bayes bound. -/
noncomputable def maurerImplicitFun (p K q : ℝ) : ℝ :=
  binaryKLDiv p q - K

/-- Definitional unfolding of `maurerImplicitFun`. -/
theorem maurerImplicitFun_def (p K q : ℝ) :
    maurerImplicitFun p K q = binaryKLDiv p q - K := by rfl

/-- Product-domain form of `maurerImplicitFun` for `ContDiffAt.implicitFunction`. -/
noncomputable def maurerImplicitProdFun (u : (ℝ × ℝ) × ℝ) : ℝ :=
  maurerImplicitFun u.1.1 u.1.2 u.2

/-- Definitional unfolding of `maurerImplicitProdFun`. -/
theorem maurerImplicitProdFun_def (u : (ℝ × ℝ) × ℝ) :
    maurerImplicitProdFun u = maurerImplicitFun u.1.1 u.1.2 u.2 := by rfl

/-- The implicit equation `f(p, K, q) = 0` holds iff `binaryKLDiv p q = K`. -/
theorem maurerImplicitFun_eq_zero_iff (p K q : ℝ) :
    maurerImplicitFun p K q = 0 ↔ binaryKLDiv p q = K := by
  rw [maurerImplicitFun_def, sub_eq_zero]

/-- The implicit-differentiation scaling factor
`ξ(p, q) := ((1 - p) / (1 - q) - p / q)⁻¹` from Section 4. -/
noncomputable def maurerScalingFactor (p q : ℝ) : ℝ :=
  ((1 - p) / (1 - q) - p / q)⁻¹

/-- Definitional unfolding of `maurerScalingFactor`. -/
theorem maurerScalingFactor_def (p q : ℝ) :
    maurerScalingFactor p q = ((1 - p) / (1 - q) - p / q)⁻¹ := by rfl

/-- Exact algebraic form `(1 - p)/(1 - q) - p/q = (q - p)/(q * (1 - q))` for `q ∉ {0, 1}`. -/
theorem binaryKLDiv_rightDeriv_eq {p q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (1 - p) / (1 - q) - p / q = (q - p) / (q * (1 - q)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [hq0, h1q]
  ring

/-- Positivity of `(1 - p)/(1 - q) - p/q` whenever `p < q` and `0 < q < 1`. -/
theorem binaryKLDiv_rightDeriv_pos {p q : ℝ} (hpq : p < q) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < (1 - p) / (1 - q) - p / q := by
  rw [binaryKLDiv_rightDeriv_eq hq0.ne' hq1.ne]
  exact div_pos (sub_pos.mpr hpq) (mul_pos hq0 (sub_pos.mpr hq1))

/-- Positivity of `maurerScalingFactor p q` whenever `p < q` and `0 < q < 1`. -/
theorem maurerScalingFactor_pos {p q : ℝ} (hpq : p < q) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < maurerScalingFactor p q := by
  rw [maurerScalingFactor_def]
  exact inv_pos.mpr (binaryKLDiv_rightDeriv_pos hpq hq0 hq1)

/-- Cancellation `maurerScalingFactor p q * ((1 - p)/(1 - q) - p/q) = 1`. -/
theorem maurerScalingFactor_mul_rightDeriv {p q : ℝ} (hpq : p ≠ q) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    maurerScalingFactor p q * ((1 - p) / (1 - q) - p / q) = 1 := by
  have hne : (1 - p) / (1 - q) - p / q ≠ 0 := by
    rw [binaryKLDiv_rightDeriv_eq hq0 hq1]
    exact div_ne_zero (sub_ne_zero.mpr hpq.symm) (mul_ne_zero hq0 (sub_ne_zero.mpr hq1.symm))
  rw [maurerScalingFactor_def, inv_mul_cancel₀ hne]

/-- Closed form `maurerScalingFactor p q = q * (1 - q) / (q - p)`. -/
theorem maurerScalingFactor_eq_div {p q : ℝ} (hpq : p ≠ q) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    maurerScalingFactor p q = q * (1 - q) / (q - p) := by
  have h1 := maurerScalingFactor_mul_rightDeriv hpq hq0 hq1
  rw [binaryKLDiv_rightDeriv_eq hq0 hq1] at h1
  rw [eq_div_iff (sub_ne_zero.mpr hpq.symm)]
  have h2 : q * (1 - q) ≠ 0 := mul_ne_zero hq0 (sub_ne_zero.mpr hq1.symm)
  calc maurerScalingFactor p q * (q - p)
      = maurerScalingFactor p q * ((q - p) / (q * (1 - q))) * (q * (1 - q)) := by
          field_simp [h2]
    _ = q * (1 - q) := by rw [h1, one_mul]

/-- The Section 4 Equation (8) gradient formula in any real
vector space `V`. -/
noncomputable def maurerGradientFormula {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℝ) (dp dK : V) : V :=
  maurerScalingFactor p q • ((Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) • dp + dK)

/-- Definitional unfolding of `maurerGradientFormula`. -/
theorem maurerGradientFormula_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℝ) (dp dK : V) :
    maurerGradientFormula p q dp dK =
      maurerScalingFactor p q •
        ((Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) • dp + dK) := by rfl

/-- Negated-difference form matching the repaired final equality of Appendix B Equation (11). -/
theorem maurerGradientFormula_eq_neg_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℝ) (dp dK : V) :
    maurerGradientFormula p q dp dK =
      -(maurerScalingFactor p q •
        ((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp - dK)) := by
  rw [maurerGradientFormula_def, ← smul_neg]
  congr 1
  calc (Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) • dp + dK
      = (-(Real.log (p / q) - Real.log ((1 - p) / (1 - q)))) • dp + dK := by rw [neg_sub]
    _ = -((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp) + dK := by rw [neg_smul]
    _ = -((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp - dK) := by abel

end ImplicitSetup

/-! ### Smoothness, chain rule, and Mathlib Implicit Function Theorem instantiation -/

section SmoothnessAndIFT

/-- Joint Fréchet derivative chain rule for `θ ↦ maurerImplicitFun (p θ) (K θ) (q θ)` on any
real normed space `E`, where `0 < p θ < 1` and `0 < q θ < 1`. -/
theorem hasFDerivAt_maurerImplicitFun_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p K q : E → ℝ} {θ : E} {dp dK dq : StrongDual ℝ E}
    (hp : HasFDerivAt p dp θ) (hK : HasFDerivAt K dK θ) (hq : HasFDerivAt q dq θ)
    (hp0 : 0 < p θ) (hp1 : p θ < 1) (hq0 : 0 < q θ) (hq1 : q θ < 1) :
    HasFDerivAt (fun x ↦ maurerImplicitFun (p x) (K x) (q x))
      ((Real.log (p θ / q θ) - Real.log ((1 - p θ) / (1 - q θ))) • dp - dK +
        ((1 - p θ) / (1 - q θ) - p θ / q θ) • dq) θ := by
  have hp_ne : p θ ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p θ ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hq_ne : q θ ≠ 0 := hq0.ne'
  have h1q_ne : 1 - q θ ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have h1p : HasFDerivAt (fun x ↦ 1 - p x) (-dp) θ := by
    simpa using (hasFDerivAt_const (1 : ℝ) θ).fun_sub hp
  have h1q : HasFDerivAt (fun x ↦ 1 - q x) (-dq) θ := by
    simpa using (hasFDerivAt_const (1 : ℝ) θ).fun_sub hq
  have hqinv : HasFDerivAt (fun x ↦ (q x)⁻¹) (-(q θ ^ 2)⁻¹ • dq) θ :=
    (hasDerivAt_inv hq_ne).comp_hasFDerivAt θ hq
  have h1qinv : HasFDerivAt (fun x ↦ (1 - q x)⁻¹) (-((1 - q θ) ^ 2)⁻¹ • (-dq)) θ :=
    (hasDerivAt_inv h1q_ne).comp_hasFDerivAt θ h1q
  have hpdiv : HasFDerivAt (fun x ↦ p x / q x)
      (p θ • (-(q θ ^ 2)⁻¹ • dq) + (q θ)⁻¹ • dp) θ := by
    simpa only [div_eq_mul_inv] using hp.fun_mul hqinv
  have h1pdiv : HasFDerivAt (fun x ↦ (1 - p x) / (1 - q x))
      ((1 - p θ) • (-((1 - q θ) ^ 2)⁻¹ • (-dq)) + (1 - q θ)⁻¹ • (-dp)) θ := by
    simpa only [div_eq_mul_inv] using h1p.fun_mul h1qinv
  have hlog1 := hpdiv.log (div_ne_zero hp_ne hq_ne)
  have hlog2 := h1pdiv.log (div_ne_zero h1p_ne h1q_ne)
  have hcomb := ((hp.fun_mul hlog1).fun_add (h1p.fun_mul hlog2)).fun_sub hK
  have hfun : (fun x ↦ p x * Real.log (p x / q x) +
      (1 - p x) * Real.log ((1 - p x) / (1 - q x)) - K x) =
      fun x ↦ maurerImplicitFun (p x) (K x) (q x) := by
    ext x
    rw [maurerImplicitFun_def, binaryKLDiv_def]
  rw [hfun] at hcomb
  convert hcomb using 1
  ext v
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul]
  field_simp [hp_ne, h1p_ne, hq_ne, h1q_ne]
  ring

/-- Partial derivative of `binaryKLDiv · q` on `(0, 1)`. -/
theorem hasDerivAt_binaryKLDiv_left {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun p' ↦ binaryKLDiv p' q)
      (Real.log (p / q) - Real.log ((1 - p) / (1 - q))) p := by
  have hfd := hasFDerivAt_maurerImplicitFun_comp
    (hasDerivAt_id p).hasFDerivAt (hasDerivAt_const p (0 : ℝ)).hasFDerivAt
    (hasDerivAt_const p q).hasFDerivAt hp0 hp1 hq0 hq1
  have hfun : (fun x ↦ maurerImplicitFun (id x) 0 q) = fun p' ↦ binaryKLDiv p' q := by
    ext x
    rw [maurerImplicitFun_def, sub_zero, id_eq]
  rw [hfun] at hfd
  simpa using hfd.hasDerivAt

/-- Partial derivative `∂f/∂p` of `maurerImplicitFun`. -/
theorem hasDerivAt_maurerImplicitFun_p {p : ℝ} (K : ℝ) {q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun p' ↦ maurerImplicitFun p' K q)
      (Real.log (p / q) - Real.log ((1 - p) / (1 - q))) p := by
  have hfd := (hasDerivAt_binaryKLDiv_left hp0 hp1 hq0 hq1).sub_const K
  simpa only [maurerImplicitFun_def] using hfd

/-- Partial derivative `∂f/∂K = -1` of `maurerImplicitFun`. -/
theorem hasDerivAt_maurerImplicitFun_K (p K q : ℝ) :
    HasDerivAt (fun K' ↦ maurerImplicitFun p K' q) (-1) K := by
  have h := (hasDerivAt_id' K).const_sub (binaryKLDiv p q)
  simpa only [maurerImplicitFun_def] using h

/-- Partial derivative `∂f/∂q` of `maurerImplicitFun`. -/
theorem hasDerivAt_maurerImplicitFun_q (p K : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun q' ↦ maurerImplicitFun p K q') ((1 - p) / (1 - q) - p / q) q := by
  have hfd := (hasDerivAt_binaryKLDiv_right p hq0 hq1).sub_const K
  simpa only [maurerImplicitFun_def] using hfd

/-- Smoothness (`C^∞`) of `maurerImplicitProdFun` on the open region `0 < p < 1, 0 < q < 1`. -/
theorem contDiffAt_maurerImplicitProdFun {p₀ K₀ q₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    ContDiffAt ℝ ⊤ maurerImplicitProdFun ((p₀, K₀), q₀) := by
  have hp_cd : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ u.1.1) ((p₀, K₀), q₀) :=
    contDiffAt_fst.fst
  have hK_cd : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ u.1.2) ((p₀, K₀), q₀) :=
    contDiffAt_fst.snd
  have hq_cd : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ u.2) ((p₀, K₀), q₀) := contDiffAt_snd
  have h1p_cd : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ 1 - u.1.1) ((p₀, K₀), q₀) :=
    contDiffAt_const.sub hp_cd
  have h1q_cd : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ 1 - u.2) ((p₀, K₀), q₀) :=
    contDiffAt_const.sub hq_cd
  have hdiv1 : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ u.1.1 / u.2) ((p₀, K₀), q₀) :=
    hp_cd.div hq_cd hq0.ne'
  have hdiv2 : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ (1 - u.1.1) / (1 - u.2)) ((p₀, K₀), q₀) :=
    h1p_cd.div h1q_cd (sub_pos.mpr hq1).ne'
  have hlog1 : ContDiffAt ℝ ⊤ (fun u : (ℝ × ℝ) × ℝ ↦ Real.log (u.1.1 / u.2)) ((p₀, K₀), q₀) :=
    hdiv1.log (div_pos hp0 hq0).ne'
  have hlog2 : ContDiffAt ℝ ⊤
      (fun u : (ℝ × ℝ) × ℝ ↦ Real.log ((1 - u.1.1) / (1 - u.2))) ((p₀, K₀), q₀) :=
    hdiv2.log (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)).ne'
  have hcomb := ((hp_cd.mul hlog1).add (h1p_cd.mul hlog2)).sub hK_cd
  have hfun : (fun u : (ℝ × ℝ) × ℝ ↦ u.1.1 * Real.log (u.1.1 / u.2) +
      (1 - u.1.1) * Real.log ((1 - u.1.1) / (1 - u.2)) - u.1.2) =
      maurerImplicitProdFun := by
    ext u
    rw [maurerImplicitProdFun_def, maurerImplicitFun_def, binaryKLDiv_def]
  rwa [hfun] at hcomb

private lemma hasFDerivAt_maurerImplicitProdFun {p₀ K₀ q₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    HasFDerivAt maurerImplicitProdFun
      ((Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
        ((1 - p₀) / (1 - q₀) - p₀ / q₀) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      ((p₀, K₀), q₀) := by
  have hp := (hasFDerivAt_fst.fst :
    HasFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ u.1.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) ((p₀, K₀), q₀))
  have hK := (hasFDerivAt_fst.snd :
    HasFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ u.1.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) ((p₀, K₀), q₀))
  have hq := (hasFDerivAt_snd :
    HasFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ u.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) ((p₀, K₀), q₀))
  have hc := hasFDerivAt_maurerImplicitFun_comp hp hK hq hp0 hp1 hq0 hq1
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ maurerImplicitProdFun_def u)

private noncomputable def smulIdEquiv {c : ℝ} (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  let f := c • ContinuousLinearMap.id ℝ ℝ
  let g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  ⟨⟨f.toLinearMap, g, fun x ↦ by simp [f, g, hc], fun x ↦ by simp [f, g, hc]⟩,
    f.continuous, g.continuous⟩

private lemma smulIdEquiv_coe {c : ℝ} (hc : c ≠ 0) :
    (smulIdEquiv hc : ℝ →L[ℝ] ℝ) = c • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  simp [smulIdEquiv]

private lemma smul_id_isInvertible {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible :=
  ⟨smulIdEquiv hc, smulIdEquiv_coe hc⟩

/-- Invertibility of the `q`-partial derivative of `maurerImplicitProdFun` on `0 < p₀ < q₀ < 1`. -/
theorem isInvertible_fderiv_maurerImplicitProdFun_inr {p₀ K₀ q₀ : ℝ}
    (hp0 : 0 < p₀) (hpq : p₀ < q₀) (hq1 : q₀ < 1) :
    (fderiv ℝ maurerImplicitProdFun ((p₀, K₀), q₀) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  have hfd := hasFDerivAt_maurerImplicitProdFun (K₀ := K₀) hp0 (hpq.trans hq1)
    (hp0.trans hpq) hq1
  rw [hfd.fderiv]
  have hcomp :
      ((Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
        ((1 - p₀) / (1 - q₀) - p₀ / q₀) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) ∘L
        .inr ℝ (ℝ × ℝ) ℝ =
      ((1 - p₀) / (1 - q₀) - p₀ / q₀) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [hcomp]
  exact smul_id_isInvertible (binaryKLDiv_rightDeriv_pos hpq (hp0.trans hpq) hq1).ne'

/-- **Instantiation of Mathlib's Implicit Function Theorem (`ContDiffAt.implicitFunction`)** on
`maurerImplicitProdFun` at any interior solution `0 < p₀ < q₀ < 1` with `K₀ = binaryKLDiv p₀ q₀`:
there exists a `C^∞` implicit function `g` locally solving `binaryKLDiv p (g (p, K)) = K`, which
coincides locally with `binaryKLInvReal` and satisfies the exact Section 4 derivative. -/
theorem exists_contDiffAt_implicitFunction_maurer {p₀ q₀ : ℝ}
    (hp0 : 0 < p₀) (hpq : p₀ < q₀) (hq1 : q₀ < 1) :
    let K₀ := binaryKLDiv p₀ q₀
    ∃ g : ℝ × ℝ → ℝ,
      g (p₀, K₀) = q₀ ∧
      ContDiffAt ℝ ⊤ g (p₀, K₀) ∧
      (∀ᶠ x in 𝓝 (p₀, K₀), maurerImplicitFun x.1 x.2 (g x) = 0) ∧
      (∀ᶠ x in 𝓝 (p₀, K₀), g x = binaryKLInvReal x.1 x.2) ∧
      HasStrictFDerivAt g
        (maurerGradientFormula p₀ q₀
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (p₀, K₀) := by
  intro K₀
  have hcd := contDiffAt_maurerImplicitProdFun (K₀ := K₀) hp0 (hpq.trans hq1)
    (hp0.trans hpq) hq1
  have hinv := isInvertible_fderiv_maurerImplicitProdFun_inr (K₀ := K₀) hp0 hpq hq1
  let ψ := hcd.implicitFunction (by simp) hinv
  have hself : ψ (p₀, K₀) = q₀ := hcd.implicitFunction_apply_self (by simp) hinv
  have hcd_ψ : ContDiffAt ℝ ⊤ ψ (p₀, K₀) := hcd.contDiffAt_implicitFunction (by simp) hinv
  have hev_eq : ∀ᶠ x in 𝓝 (p₀, K₀), maurerImplicitFun x.1 x.2 (ψ x) = 0 := by
    filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with x hx
    simpa [maurerImplicitProdFun_def, maurerImplicitFun_def, K₀] using hx
  have hcont_ψ : ContinuousAt ψ (p₀, K₀) := hcd_ψ.continuousAt
  have hev_p0 : ∀ᶠ x in 𝓝 (p₀, K₀), 0 < x.1 :=
    continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds hp0)
  have hq1' : ψ (p₀, K₀) < 1 := by simpa [hself] using hq1
  have hev_q1 : ∀ᶠ x in 𝓝 (p₀, K₀), ψ x < 1 :=
    hcont_ψ.eventually (isOpen_Iio.mem_nhds hq1')
  have hdiff_pos : (0 : ℝ) < (fun x : ℝ × ℝ ↦ ψ x - x.1) (p₀, K₀) := by
    simpa [hself] using sub_pos.mpr hpq
  have hev_pq : ∀ᶠ x in 𝓝 (p₀, K₀), (0 : ℝ) < ψ x - x.1 :=
    (hcont_ψ.sub continuous_fst.continuousAt).eventually (isOpen_Ioi.mem_nhds hdiff_pos)
  have hev_binv : ∀ᶠ x in 𝓝 (p₀, K₀), ψ x = binaryKLInvReal x.1 x.2 := by
    filter_upwards [hev_eq, hev_p0, hev_pq, hev_q1] with x hx hx0 hxpq hx1
    have hlt : x.1 < ψ x := sub_pos.mp hxpq
    have hkl : binaryKLDiv x.1 (ψ x) = x.2 := (maurerImplicitFun_eq_zero_iff _ _ _).mp hx
    exact eq_binaryKLInvReal_of_binaryKLDiv_eq hx0.le (hlt.trans hx1) hlt.le hx1 hkl
  have hsd := hcd.hasStrictFDerivAt_implicitFunction (by simp) hinv
  have hfd_f := hasFDerivAt_maurerImplicitProdFun (K₀ := K₀) hp0 (hpq.trans hq1)
    (hp0.trans hpq) hq1
  rw [hfd_f.fderiv] at hsd
  have hlin_eq :
      -(
        (((Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
          ((1 - p₀) / (1 - q₀) - p₀ / q₀) •
            ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) ∘L .inr ℝ (ℝ × ℝ) ℝ).inverse ∘L
        (((Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
          ((1 - p₀) / (1 - q₀) - p₀ / q₀) •
            ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) ∘L .inl ℝ (ℝ × ℝ) ℝ)) =
      maurerGradientFormula p₀ q₀
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    have hrinv :
        (((Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
          ((1 - p₀) / (1 - q₀) - p₀ / q₀) •
            ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) ∘L .inr ℝ (ℝ × ℝ) ℝ) =
        ((1 - p₀) / (1 - q₀) - p₀ / q₀) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro y
      simp
    have hinveq :
        (((1 - p₀) / (1 - q₀) - p₀ / q₀) • ContinuousLinearMap.id ℝ ℝ).inverse =
          maurerScalingFactor p₀ q₀ • ContinuousLinearMap.id ℝ ℝ := by
      have hne := (binaryKLDiv_rightDeriv_pos hpq (hp0.trans hpq) hq1).ne'
      rw [← smulIdEquiv_coe hne, ContinuousLinearMap.inverse_equiv (smulIdEquiv hne)]
      apply ContinuousLinearMap.ext
      intro y
      rw [maurerScalingFactor_def]
      dsimp [smulIdEquiv]
      rfl
    rw [hrinv, hinveq]
    apply ContinuousLinearMap.ext
    intro v
    simp [maurerGradientFormula_def]
    ring
  rw [hlin_eq] at hsd
  exact ⟨ψ, hself, hcd_ψ, hev_eq, hev_binv, hsd⟩

/-- Smoothness (`C^∞`) of `(p, K) ↦ binaryKLInvReal p K` on `(0, 1) × (0, ∞)` via the
Implicit Function Theorem. -/
theorem contDiffAt_binaryKLInvReal {p₀ K₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hK0 : 0 < K₀) :
    ContDiffAt ℝ ⊤ (Function.uncurry binaryKLInvReal) (p₀, K₀) := by
  let q₀ := binaryKLInvReal p₀ K₀
  have hpq : p₀ < q₀ := lt_binaryKLInvReal hp0.le hp1 hK0
  have hq1 : q₀ < 1 := binaryKLInvReal_lt_one hp1 K₀
  have hK_eq : binaryKLDiv p₀ q₀ = K₀ := binaryKLDiv_binaryKLInvReal_eq hp0.le hp1 hK0.le
  obtain ⟨g, _, hcd, _, hev, _⟩ := exists_contDiffAt_implicitFunction_maurer hp0 hpq hq1
  rw [hK_eq] at hcd hev
  exact hcd.congr_of_eventuallyEq (hev.mono fun _ hx ↦ by simpa [Function.uncurry] using hx.symm)

/-- Strict Fréchet differentiability of `(p, K) ↦ binaryKLInvReal p K` on `(0, 1) × (0, ∞)` with
exact Section 4 derivative. -/
theorem hasStrictFDerivAt_binaryKLInvReal {p₀ K₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hK0 : 0 < K₀) :
    HasStrictFDerivAt (Function.uncurry binaryKLInvReal)
      (maurerGradientFormula p₀ (binaryKLInvReal p₀ K₀)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (p₀, K₀) := by
  let q₀ := binaryKLInvReal p₀ K₀
  have hpq : p₀ < q₀ := lt_binaryKLInvReal hp0.le hp1 hK0
  have hq1 : q₀ < 1 := binaryKLInvReal_lt_one hp1 K₀
  have hK_eq : binaryKLDiv p₀ q₀ = K₀ := binaryKLDiv_binaryKLInvReal_eq hp0.le hp1 hK0.le
  obtain ⟨g, _, _, _, hev, hsd⟩ := exists_contDiffAt_implicitFunction_maurer hp0 hpq hq1
  rw [hK_eq] at hev hsd
  exact hsd.congr_of_eventuallyEq (hev.mono fun _ hx ↦ by simpa [Function.uncurry] using hx)

/-- Fréchet differentiability of `(p, K) ↦ binaryKLInvReal p K` on `(0, 1) × (0, ∞)`. -/
theorem hasFDerivAt_binaryKLInvReal {p₀ K₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hK0 : 0 < K₀) :
    HasFDerivAt (Function.uncurry binaryKLInvReal)
      (maurerGradientFormula p₀ (binaryKLInvReal p₀ K₀)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (p₀, K₀) :=
  (hasStrictFDerivAt_binaryKLInvReal hp0 hp1 hK0).hasFDerivAt

/-- **Section 4, Equation (8)** for `binaryKLInvReal` directly:
for differentiable maps `p, K : E → ℝ` with `0 < p θ < 1` and `0 < K θ` (no external `hq` needed),
$$\nabla_\theta \mathrm{kl}^{-1}(p(\theta), K(\theta)) =
  \xi(p(\theta), q(\theta)) \left(\left(\log\frac{1 - p(\theta)}{1 - q(\theta)} -
    \log\frac{p(\theta)}{q(\theta)}\right) \nabla_\theta p(\theta) +
    \nabla_\theta K(\theta)\right).$$ -/
theorem hasFDerivAt_binaryKLInvReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p K : E → ℝ} {θ : E} {dp dK : StrongDual ℝ E}
    (hp : HasFDerivAt p dp θ) (hK : HasFDerivAt K dK θ)
    (hp0 : 0 < p θ) (hp1 : p θ < 1) (hK0 : 0 < K θ) :
    HasFDerivAt (fun x ↦ binaryKLInvReal (p x) (K x))
      (maurerGradientFormula (p θ) (binaryKLInvReal (p θ) (K θ)) dp dK) θ := by
  have hcomp := (hasFDerivAt_binaryKLInvReal hp0 hp1 hK0).comp θ (hp.prodMk hK)
  have hfun : (Function.uncurry binaryKLInvReal ∘ fun x ↦ (p x, K x)) =
      fun x ↦ binaryKLInvReal (p x) (K x) := funext fun _ ↦ rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [maurerGradientFormula_def]

/-- One-dimensional `HasDerivAt` version of Section 4 Equation (8) for `binaryKLInvReal`. -/
theorem hasDerivAt_binaryKLInvReal_comp {p K : ℝ → ℝ} {θ dp dK : ℝ}
    (hp : HasDerivAt p dp θ) (hK : HasDerivAt K dK θ)
    (hp0 : 0 < p θ) (hp1 : p θ < 1) (hK0 : 0 < K θ) :
    HasDerivAt (fun x ↦ binaryKLInvReal (p x) (K x))
      (maurerGradientFormula (p θ) (binaryKLInvReal (p θ) (K θ)) dp dK) θ := by
  have hfd := hasFDerivAt_binaryKLInvReal_comp hp.hasFDerivAt hK.hasFDerivAt hp0 hp1 hK0
  simpa [maurerGradientFormula_def, mul_add] using hfd.hasDerivAt

end SmoothnessAndIFT

/-! ### General implicit curves, boundary degeneracy, and Appendix B Eq. (11) errata -/

section ImplicitEqAndErrata

private lemma maurer_implicit_linear_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : ℝ} {dp dK dq : V} (hpq : p < q) (hq0 : 0 < q) (hq1 : q < 1)
    (hzero : (Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp - dK +
      ((1 - p) / (1 - q) - p / q) • dq = 0) :
    dq = maurerGradientFormula p q dp dK := by
  have hmul : ((1 - p) / (1 - q) - p / q) • dq =
      (Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) • dp + dK := by
    have h1 := eq_neg_of_add_eq_zero_right hzero
    calc ((1 - p) / (1 - q) - p / q) • dq
        = -((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp - dK) := h1
      _ = -((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp) + dK := by
            rw [neg_sub, sub_eq_add_neg, add_comm]
      _ = (Real.log ((1 - p) / (1 - q)) - Real.log (p / q)) • dp + dK := by
            rw [← neg_smul, neg_sub]
  have hscaled := congrArg (fun v : V ↦ maurerScalingFactor p q • v) hmul
  rw [smul_smul, maurerScalingFactor_mul_rightDeriv hpq.ne hq0.ne' hq1.ne, one_smul] at hscaled
  exact hscaled

/-- **Section 4, Equation (8)** for any differentiable implicit triple `p, K, q` solving
`maurerImplicitFun (p θ') (K θ') (q θ') = 0`. -/
theorem hasFDerivAt_maurer_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p K q : E → ℝ} {θ : E} {dp dK dq : StrongDual ℝ E}
    (hp : HasFDerivAt p dp θ) (hK : HasFDerivAt K dK θ) (hq : HasFDerivAt q dq θ)
    (himp : ∀ θ', maurerImplicitFun (p θ') (K θ') (q θ') = 0)
    (hp0 : 0 < p θ) (hpq : p θ < q θ) (hq1 : q θ < 1) :
    dq = maurerGradientFormula (p θ) (q θ) dp dK := by
  have hcomp := hasFDerivAt_maurerImplicitFun_comp hp hK hq hp0 (hpq.trans hq1)
    (hp0.trans hpq) hq1
  have hconst : HasFDerivAt (fun x ↦ maurerImplicitFun (p x) (K x) (q x))
      (0 : StrongDual ℝ E) θ := by
    have hfun : (fun x ↦ maurerImplicitFun (p x) (K x) (q x)) = fun _ ↦ (0 : ℝ) :=
      funext himp
    rw [hfun]
    exact hasFDerivAt_const (0 : ℝ) θ
  exact maurer_implicit_linear_eq hpq (hp0.trans hpq) hq1 (hcomp.unique hconst)

/-- **Appendix B, Equation (11), middle equality** (`\label{eq: maurer objective all}`,
`main.tex` line 299). -/
theorem hasFDerivAt_maurer_implicit_eq11_middle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p K q : E → ℝ} {θ : E} {dp dK dq : StrongDual ℝ E}
    (hp : HasFDerivAt p dp θ) (hK : HasFDerivAt K dK θ) (hq : HasFDerivAt q dq θ)
    (himp : ∀ θ', maurerImplicitFun (p θ') (K θ') (q θ') = 0)
    (hp0 : 0 < p θ) (hpq : p θ < q θ) (hq1 : q θ < 1) :
    dq = -(((1 - p θ) / (1 - q θ) - p θ / q θ)⁻¹ •
      ((Real.log (p θ / q θ) - Real.log ((1 - p θ) / (1 - q θ))) • dp + (-1 : ℝ) • dK)) := by
  have h8 := hasFDerivAt_maurer_implicit hp hK hq himp hp0 hpq hq1
  rw [h8, maurerGradientFormula_eq_neg_sub, maurerScalingFactor_def]
  congr 2
  rw [sub_eq_add_neg, neg_one_smul]

/-- **Appendix B, Equation (11), repaired final equality**. -/
theorem hasFDerivAt_maurer_implicit_eq11_repaired {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p K q : E → ℝ} {θ : E} {dp dK dq : StrongDual ℝ E}
    (hp : HasFDerivAt p dp θ) (hK : HasFDerivAt K dK θ) (hq : HasFDerivAt q dq θ)
    (himp : ∀ θ', maurerImplicitFun (p θ') (K θ') (q θ') = 0)
    (hp0 : 0 < p θ) (hpq : p θ < q θ) (hq1 : q θ < 1) :
    dq = -(maurerScalingFactor (p θ) (q θ) •
      ((Real.log (p θ / q θ) - Real.log ((1 - p θ) / (1 - q θ))) • dp - dK)) := by
  rw [hasFDerivAt_maurer_implicit hp hK hq himp hp0 hpq hq1, maurerGradientFormula_eq_neg_sub]

/-- One-dimensional `HasDerivAt` version of Eq. (8) for a general implicit curve. -/
theorem hasDerivAt_maurer_implicit {p K q : ℝ → ℝ} {θ dp dK dq : ℝ}
    (hp : HasDerivAt p dp θ) (hK : HasDerivAt K dK θ) (hq : HasDerivAt q dq θ)
    (himp : ∀ θ', maurerImplicitFun (p θ') (K θ') (q θ') = 0)
    (hp0 : 0 < p θ) (hpq : p θ < q θ) (hq1 : q θ < 1) :
    dq = maurerGradientFormula (p θ) (q θ) dp dK := by
  have hfd := hasFDerivAt_maurer_implicit hp.hasFDerivAt hK.hasFDerivAt hq.hasFDerivAt
    himp hp0 hpq hq1
  have h1 := DFunLike.congr_fun hfd (1 : ℝ)
  simp only [maurerGradientFormula_def, smul_apply, add_apply, smul_eq_mul,
    toSpanSingleton_apply, one_mul] at h1
  exact h1

/-- One-dimensional `HasDerivAt` version of the middle equality of Appendix B Eq. (11). -/
theorem hasDerivAt_maurer_implicit_eq11_middle {p K q : ℝ → ℝ} {θ dp dK dq : ℝ}
    (hp : HasDerivAt p dp θ) (hK : HasDerivAt K dK θ) (hq : HasDerivAt q dq θ)
    (himp : ∀ θ', maurerImplicitFun (p θ') (K θ') (q θ') = 0)
    (hp0 : 0 < p θ) (hpq : p θ < q θ) (hq1 : q θ < 1) :
    dq = -(((1 - p θ) / (1 - q θ) - p θ / q θ)⁻¹ *
      ((Real.log (p θ / q θ) - Real.log ((1 - p θ) / (1 - q θ))) * dp + (-1 : ℝ) * dK)) := by
  have hfd := hasFDerivAt_maurer_implicit_eq11_middle
    hp.hasFDerivAt hK.hasFDerivAt hq.hasFDerivAt himp hp0 hpq hq1
  have h1 := DFunLike.congr_fun hfd (1 : ℝ)
  simp only [neg_apply, smul_apply, add_apply, smul_eq_mul,
    toSpanSingleton_apply, one_mul] at h1
  exact h1

/-- One-dimensional `HasDerivAt` version of the repaired final equality of Appendix B Eq. (11). -/
theorem hasDerivAt_maurer_implicit_eq11_repaired {p K q : ℝ → ℝ} {θ dp dK dq : ℝ}
    (hp : HasDerivAt p dp θ) (hK : HasDerivAt K dK θ) (hq : HasDerivAt q dq θ)
    (himp : ∀ θ', maurerImplicitFun (p θ') (K θ') (q θ') = 0)
    (hp0 : 0 < p θ) (hpq : p θ < q θ) (hq1 : q θ < 1) :
    dq = -(maurerScalingFactor (p θ) (q θ) *
      ((Real.log (p θ / q θ) - Real.log ((1 - p θ) / (1 - q θ))) * dp - dK)) := by
  rw [hasDerivAt_maurer_implicit hp hK hq himp hp0 hpq hq1, maurerGradientFormula_eq_neg_sub]
  simp

/-- **Appendix B boundary `p = q` degeneracy (`main.tex` line 281)**: on the diagonal `q = p`,
the partial derivative `∂f/∂q` of `maurerImplicitFun p K` vanishes identically, so the IFT
invertibility hypothesis fails at `p = q` (`K = 0`). -/
theorem hasDerivAt_maurerImplicitFun_q_diag {p : ℝ} (K : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q' ↦ maurerImplicitFun p K q') 0 p := by
  have h := hasDerivAt_maurerImplicitFun_q p K hp0 hp1
  rwa [div_self (sub_pos.mpr hp1).ne', div_self hp0.ne', sub_self] at h

/-- **Appendix B `K = 0` non-differentiability (`main.tex` line 281)**: for every `p ∈ (0, 1)`,
the map `K ↦ binaryKLInvReal p K` fails to have a finite derivative at `K = 0`. -/
theorem not_hasDerivAt_binaryKLInvReal_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ d : ℝ, ¬ HasDerivAt (binaryKLInvReal p) d 0 := by
  intro d hd
  let pu : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have ht : Tendsto (fun K ↦ (binaryKLInvReal p K - binaryKLInvReal p 0) / K)
      (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    rw [hasDerivAt_iff_tendsto_slope] at hd
    convert hd using 1
    ext K
    simp [slope_def_field]
  have hq_cont : ContinuousAt (fun q ↦ binaryKLDiv p q) p :=
    (hasDerivAt_binaryKLDiv_right p hp0 hp1).continuousAt
  have hK_tend : Tendsto (fun q ↦ binaryKLDiv p q) (𝓝[>] p) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [binaryKLDiv_self] using hq_cont.tendsto.mono_left nhdsWithin_le_nhds
    · have hIoo : Set.Ioo p 1 ∈ 𝓝[>] p :=
        Ioo_mem_nhdsGT hp1
      filter_upwards [hIoo] with q hq
      exact (binaryKLDiv_pos_iff ⟨hp0.le, hp1.le⟩
        ⟨hp0.trans hq.1, hq.2⟩).mpr hq.1.ne |>.ne'
  have hcomp := ht.comp hK_tend
  have h0_eq : binaryKLInvReal p 0 = p := by
    rw [binaryKLInvReal_of_mem_Icc ⟨hp0.le, hp1.le⟩, binaryKLInv_zero_right]
  let c : ℝ := p * ((1 - p) / 2)
  have hc_pos : 0 < c := mul_pos hp0 (div_pos (sub_pos.mpr hp1) two_pos)
  let M : ℝ := max d 0 + 2
  have hM_pos : 0 < M := by positivity
  have hdM : d < M := by linarith [le_max_left d 0]
  have hltM : ∀ᶠ q in 𝓝[>] p,
      (binaryKLInvReal p (binaryKLDiv p q) - binaryKLInvReal p 0) / binaryKLDiv p q < M :=
    hcomp.eventually (isOpen_Iio.mem_nhds hdM)
  have hIoo_small : Set.Ioo p (min ((1 + p) / 2) (p + c / M)) ∈ 𝓝[>] p :=
    Ioo_mem_nhdsGT (lt_min (by linarith) (by linarith [div_pos hc_pos hM_pos]))
  have hbound : ∀ᶠ q in 𝓝[>] p,
      c / (q - p) ≤
        (binaryKLInvReal p (binaryKLDiv p q) - binaryKLInvReal p 0) / binaryKLDiv p q ∧
      c / (q - p) > M := by
    filter_upwards [hIoo_small] with q hq
    have hq_mid : q < (1 + p) / 2 := lt_of_lt_of_le hq.2 (min_le_left _ _)
    have hq_small : q - p < c / M := by
      have := lt_of_lt_of_le hq.2 (min_le_right _ _)
      linarith
    have hq1 : q < 1 := by linarith
    have hq_pos : 0 < q := hp0.trans hq.1
    have hinv_q : binaryKLInvReal p (binaryKLDiv p q) = q :=
      (eq_binaryKLInvReal_of_binaryKLDiv_eq hp0.le hp1 hq.1.le hq1 rfl).symm
    have hkl_pos : 0 < binaryKLDiv p q :=
      (binaryKLDiv_pos_iff ⟨hp0.le, hp1.le⟩ ⟨hq_pos, hq1⟩).mpr hq.1.ne
    have hkl_le : binaryKLDiv p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
      let qu : unitInterval := ⟨q, hq_pos.le, hq1.le⟩
      have henn := binaryKL_le_ofReal_sq_sub_div pu (q := qu) hq_pos hq1
      rw [binaryKL_eq_ofReal_binaryKLDiv pu (q := qu) hq_pos hq1] at henn
      exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _)
        (mul_nonneg hq_pos.le (sub_pos.mpr hq1).le))).mp henn
    have hdenom_lb : c ≤ q * (1 - q) :=
      mul_le_mul hq.1.le (by linarith) (by positivity) hq_pos.le
    have hkl_le' : binaryKLDiv p q ≤ (q - p) ^ 2 / c := by
      refine hkl_le.trans ?_
      rw [show (p - q) ^ 2 = (q - p) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hc_pos hdenom_lb
    have hqp : 0 < q - p := sub_pos.mpr hq.1
    refine ⟨?_, ?_⟩
    · rw [hinv_q, h0_eq, div_le_div_iff₀ hqp hkl_pos]
      calc c * binaryKLDiv p q ≤ c * ((q - p) ^ 2 / c) :=
            mul_le_mul_of_nonneg_left hkl_le' hc_pos.le
        _ = (q - p) * (q - p) := by field_simp [hc_pos.ne']
    · exact (lt_div_iff₀ hqp).mpr (by rwa [mul_comm, ← lt_div_iff₀ hM_pos])
  obtain ⟨q, hq_lt, hq_ge, hq_gtM⟩ := (hltM.and hbound).exists
  linarith

/-- The literal final expression printed on line 300 of `main.tex` in Appendix B Equation (11):
$-\xi(p, q) \cdot ((\log(p / q) - \log((1 - p) / (1 - q))) \cdot dp + dK)$,
with `+ dK` instead of `- dK`. -/
noncomputable def appendixEq11LiteralFormula {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℝ) (dp dK : V) : V :=
  -(maurerScalingFactor p q • ((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp + dK))

/-- Definitional unfolding of `appendixEq11LiteralFormula`. -/
theorem appendixEq11LiteralFormula_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℝ) (dp dK : V) :
    appendixEq11LiteralFormula p q dp dK =
      -(maurerScalingFactor p q •
        ((Real.log (p / q) - Real.log ((1 - p) / (1 - q))) • dp + dK)) := by rfl

/-- Exact discrepancy between Section 4 Equation (8) (`maurerGradientFormula`) and the literal
final expression on line 300 of `main.tex` (`appendixEq11LiteralFormula`):
the two expressions differ by `(2 * ξ(p, q)) • dK`. -/
theorem appendix_eq11_literal_rhs_discrepancy {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : ℝ) (dp dK : V) :
    maurerGradientFormula p q dp dK - appendixEq11LiteralFormula p q dp dK =
      (2 * maurerScalingFactor p q) • dK := by
  rw [maurerGradientFormula_eq_neg_sub, appendixEq11LiteralFormula_def,
    sub_neg_eq_add, smul_sub, smul_add, neg_sub, ← smul_smul, two_smul ℝ]
  abel

/-- Whenever `0 < p < q < 1` and `dK ≠ 0` in a real vector space, `appendixEq11LiteralFormula`
differs strictly from `maurerGradientFormula`. -/
theorem appendix_eq11_literal_rhs_ne_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : ℝ} {dp dK : V} (hpq : p < q) (hq0 : 0 < q) (hq1 : q < 1) (hdK : dK ≠ 0) :
    appendixEq11LiteralFormula p q dp dK ≠ maurerGradientFormula p q dp dK := by
  intro heq
  have hdiff : maurerGradientFormula p q dp dK - appendixEq11LiteralFormula p q dp dK = 0 :=
    sub_eq_zero.mpr heq.symm
  rw [appendix_eq11_literal_rhs_discrepancy] at hdiff
  have hcoef : (2 * maurerScalingFactor p q) ≠ 0 :=
    (mul_pos two_pos (maurerScalingFactor_pos hpq hq0 hq1)).ne'
  exact hdK ((smul_eq_zero_iff_right hcoef).mp hdiff)

/-- Smooth 1D counterexample curve refuting the `+ \nabla_\theta K` sign in the literal final
expression of Appendix B Equation (11) (`main.tex` line 300): for `p(θ) = 1/4`,
`q(θ) = 1/2 + θ`, and `K(θ) = binaryKLDiv (1/4) (1/2 + θ)` around `θ = 0`, we have
`0 < p 0 < q 0 < 1`, `0 < K 0`, `maurerImplicitFun (p θ) (K θ) (q θ) = 0`, and
`q'(0) = 1 = maurerGradientFormula`, whereas `appendixEq11LiteralFormula = -1 ≠ q'(0)`. -/
theorem exists_smooth_curve_refuting_appendix_eq11_literal :
    ∃ (p K q : ℝ → ℝ) (dp dK dq : ℝ),
      (∀ θ, maurerImplicitFun (p θ) (K θ) (q θ) = 0) ∧
      0 < p 0 ∧ p 0 < q 0 ∧ q 0 < 1 ∧ 0 < K 0 ∧
      HasDerivAt p dp 0 ∧ HasDerivAt K dK 0 ∧ HasDerivAt q dq 0 ∧
      dq = 1 ∧
      maurerGradientFormula (p 0) (q 0) dp dK = dq ∧
      appendixEq11LiteralFormula (p 0) (q 0) dp dK = -1 ∧
      appendixEq11LiteralFormula (p 0) (q 0) dp dK ≠ dq := by
  let p : ℝ → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let q : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) + θ
  let K : ℝ → ℝ := fun θ ↦ binaryKLDiv (1 / 4) (q θ)
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hp1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hp_deriv : HasDerivAt p 0 0 := hasDerivAt_const 0 (1 / 4 : ℝ)
  have hq_deriv : HasDerivAt q 1 0 := by
    dsimp only [q]
    exact (hasDerivAt_id' (0 : ℝ)).const_add (1 / 2 : ℝ)
  have hq_val0 : q 0 = 1 / 2 := by simp [q]
  have hK_deriv_right : HasDerivAt (fun y ↦ binaryKLDiv (1 / 4) y)
      ((1 - 1 / 4 : ℝ) / (1 - 1 / 2) - (1 / 4) / (1 / 2)) (q 0) := by
    rw [hq_val0]
    exact hasDerivAt_binaryKLDiv_right (1 / 4) hq0 hq1
  have hK_deriv : HasDerivAt K 1 0 := by
    have hcomp := hK_deriv_right.comp (0 : ℝ) hq_deriv
    dsimp only [Function.comp_def] at hcomp
    convert hcomp using 1
    norm_num
  have hK_pos : 0 < K 0 := by
    change 0 < binaryKLDiv (1 / 4) (1 / 2 + 0)
    rw [add_zero]
    exact (binaryKLDiv_pos_iff ⟨hp0.le, hp1.le⟩ ⟨hq0, hq1⟩).mpr (by norm_num)
  have himp : ∀ θ, maurerImplicitFun (p θ) (K θ) (q θ) = 0 := fun θ ↦ by
    rw [maurerImplicitFun_def, sub_self]
  have hxi : maurerScalingFactor (1 / 4) (1 / 2) = 1 := by
    rw [maurerScalingFactor_def]
    norm_num
  have hgood : maurerGradientFormula (p 0) (q 0) (0 : ℝ) (1 : ℝ) = 1 := by
    change maurerGradientFormula (1 / 4) (1 / 2 + 0) (0 : ℝ) (1 : ℝ) = 1
    rw [add_zero, maurerGradientFormula_def, hxi]
    simp
  have hbad : appendixEq11LiteralFormula (p 0) (q 0) (0 : ℝ) (1 : ℝ) = -1 := by
    change appendixEq11LiteralFormula (1 / 4) (1 / 2 + 0) (0 : ℝ) (1 : ℝ) = -1
    rw [add_zero, appendixEq11LiteralFormula_def, hxi]
    simp
  refine ⟨p, K, q, 0, 1, 1, himp, by norm_num [p], by norm_num [p, q], by norm_num [q],
    hK_pos, hp_deriv, hK_deriv, hq_deriv, rfl, hgood, hbad, ?_⟩
  rw [hbad]
  norm_num

end ImplicitEqAndErrata

end Papers.arxiv_2510_07935
