module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Yahao Ding, Zhaohui Yang,
   Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei, "Toward Efficient and
   Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication
   Approach", arXiv:2510.11514 (v2), https://arxiv.org/abs/2510.11514. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_11514.SystemModel

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Performance Indicators and CRB Schur LMI (`arXiv:2510.11514v2`, Section IV & Eq. (35))

This module formalizes Section IV and the CRB Schur-complement reformulation `\eqref{eq35}` of
Yang et al., *"Toward Efficient and Privacy-Aware eHealth Systems: An Integrated Sensing, Computing,
and Semantic Communication Approach"* (`arXiv:2510.11514v2`):

- Semantic communication metrics (`\eqref{eq11}`, `\eqref{eq14}`, `\eqref{eq16}`, `\eqref{eq17}`):
  semantic rate `S_k`, BLEU-based lower bound `ρ_{k,LB}`, worst-case eavesdropper rate `S_{l|k}`,
  and worst-case semantic secrecy rate `SSR_k`, together with positivity, upper-bound, and
  monotonicity properties.
- Computing and transmission power (`\eqref{eq18}`, `\eqref{eq19}`, `\eqref{eq20}`): logarithmic
  computing power `P_comp = ∑ k, (-F ln ρ_k)` (including vanishing at `ρ_k = 1`, nonnegativity,
  strict antitonicity, convexity on `(0, ∞)^K`, and contrast with the power-law baseline),
  communication-and-sensing transmit power `P_{c&s} = Re(Tr(R_x))`, and the power budget
  `powerBudgetSatisfied`.
- Sensing Fisher information and CRB (`\eqref{eq21}`–`\eqref{eq25}`, `\eqref{eq35}`): exact
  derivative `steeringMatDeriv` of `steeringMat θ = a(θ) a(θ)ᴴ`, diagonal FIM blocks `J_{θθ}`
  and `J_{ββ}`, counterexample to the literal complex expression in `\eqref{eq23}`, repaired real
  `1 × 2` cross-block `fimThetaBeta`, full real `3 × 3` FIM `fimMatrix`, Schur-complement
  `crbTheta`, and exact equivalence between the LMI `crbLMI` and `U ≤ crbDenom` via
  `Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement`.

## Main declarations

- `Papers.arxiv_2510_11514.semanticRate`, `Papers.arxiv_2510_11514.bleuLowerBound`,
  `Papers.arxiv_2510_11514.eavesdropperSemanticRate`,
  `Papers.arxiv_2510_11514.worstCaseSSR`.
- `Papers.arxiv_2510_11514.computingPower`, `Papers.arxiv_2510_11514.txPower`,
  `Papers.arxiv_2510_11514.powerBudgetSatisfied`,
  `Papers.arxiv_2510_11514.convexOn_computingPower`.
- `Papers.arxiv_2510_11514.steeringVecDeriv`, `Papers.arxiv_2510_11514.steeringMat`,
  `Papers.arxiv_2510_11514.steeringMatDeriv`,
  `Papers.arxiv_2510_11514.hasDerivAt_steeringMat_apply`.
- `Papers.arxiv_2510_11514.fimThetaTheta`, `Papers.arxiv_2510_11514.fimBetaBeta`,
  `Papers.arxiv_2510_11514.fimThetaBetaLiteral`,
  `Papers.arxiv_2510_11514.exists_fimThetaBetaLiteral_nonreal`,
  `Papers.arxiv_2510_11514.fimThetaBeta`, `Papers.arxiv_2510_11514.fimMatrix`,
  `Papers.arxiv_2510_11514.crbDenom`, `Papers.arxiv_2510_11514.crbTheta`,
  `Papers.arxiv_2510_11514.crbLMI`, `Papers.arxiv_2510_11514.crbLMI_iff_le_crbDenom`,
  `Papers.arxiv_2510_11514.crbTheta_le_inv_of_crbLMI`.

## Source correspondence

- `main.tex`, Section IV (`L507-L639`) and `\eqref{eq35}`
  (`L730-L738`).

## Formalization Notes

- Equation `\eqref{eq23}` (`main.tex:608`) places `\Re{\cdot}` inside `\beta_l^* ... [1, j]`,
  producing a complex vector whenever `\beta_l \notin \mathbb{R}` or the trace is nonzero.
  `exists_fimThetaBetaLiteral_nonreal` witnesses this failure, and `fimThetaBeta` gives the
  repaired real `1 × 2` block `\frac{2T}{\sigma_e^2} [\Re(\beta_l^* z), -\Im(\beta_l^* z)]`.
- In `main.tex:737`, `U_l ≥ 0` is stated alongside `U_l⁻¹` in `\eqref{eq46a}`; bridging
  `crbLMI` to `CRB(θ_l) ≤ U_l⁻¹` requires strict positivity `0 < U_l`.
-/

public section

open Complex Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2510_11514

section SemanticCommunication

/-- Semantic transmission rate `S_k = (ι / ρ_k) log_2(1 + γ_k)` (`\eqref{eq11}`,
`main.tex:515`). -/
noncomputable def semanticRate (ι ρ γ : ℝ) : ℝ :=
  (ι / ρ) * Real.logb 2 (1 + γ)

/-- Definitional unfolding of `semanticRate`. -/
lemma semanticRate_def (ι ρ γ : ℝ) :
    semanticRate ι ρ γ = (ι / ρ) * Real.logb 2 (1 + γ) := by rfl

/-- Nonnegativity of `semanticRate` for `0 ≤ ι`, `0 < ρ`, and `0 ≤ γ`. -/
theorem semanticRate_nonneg {ι ρ γ : ℝ} (hι : 0 ≤ ι) (hρ : 0 < ρ) (hγ : 0 ≤ γ) :
    0 ≤ semanticRate ι ρ γ := by
  rw [semanticRate_def]
  exact mul_nonneg (div_nonneg hι hρ.le) (Real.logb_nonneg (by norm_num) (by linarith))

/-- At `ρ = 1` (semantic extraction disabled), `semanticRate ι 1 γ = ι log_2(1 + γ)`
(`main.tex:517`). -/
@[simp]
theorem semanticRate_one (ι γ : ℝ) :
    semanticRate ι 1 γ = ι * Real.logb 2 (1 + γ) := by
  rw [semanticRate_def, div_one]

/-- Reducing the semantic extraction ratio `ρ` strictly increases `semanticRate` when `0 < ι` and
`0 < γ`. -/
theorem semanticRate_strictAnti_rho {ι γ ρ₁ ρ₂ : ℝ} (hι : 0 < ι) (hγ : 0 < γ)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) :
    semanticRate ι ρ₂ γ < semanticRate ι ρ₁ γ := by
  rw [semanticRate_def, semanticRate_def]
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hι hρ₁ hρ₁₂) hlog

/-- BLEU-based lower bound `ρ_{k,LB} = 1 / (1 - ln Q + ∑_g w_{g,k} ln p_{g,k})` on the semantic
extraction ratio (`\eqref{eq14}`, `main.tex:519`). -/
noncomputable def bleuLowerBound {G : ℕ} (Q : ℝ) (w p : Fin G → ℝ) : ℝ :=
  1 / (1 - Real.log Q + ∑ g : Fin G, w g * Real.log (p g))

/-- Definitional unfolding of `bleuLowerBound`. -/
lemma bleuLowerBound_def {G : ℕ} (Q : ℝ) (w p : Fin G → ℝ) :
    bleuLowerBound Q w p = 1 / (1 - Real.log Q + ∑ g : Fin G, w g * Real.log (p g)) := by rfl

/-- When the BLEU lower bound satisfies `ln Q ≤ ∑_g w_g ln p_g`, `bleuLowerBound Q w p ∈ (0, 1]`. -/
theorem bleuLowerBound_pos_and_le_one {G : ℕ} {Q : ℝ} {w p : Fin G → ℝ}
    (hQ : Real.log Q ≤ ∑ g : Fin G, w g * Real.log (p g)) :
    0 < bleuLowerBound Q w p ∧ bleuLowerBound Q w p ≤ 1 := by
  rw [bleuLowerBound_def]
  have hden : 1 ≤ 1 - Real.log Q + ∑ g : Fin G, w g * Real.log (p g) := by linarith
  exact ⟨one_div_pos.mpr (lt_of_lt_of_le one_pos hden),
    (div_le_one (lt_of_lt_of_le one_pos hden)).mpr hden⟩

/-- Worst-case eavesdropping semantic rate `S_{l|k} = (ι / ρ_k) log_2(1 + Γ_{l|k})` of patient `l`
relative to medical device `k` (`\eqref{eq16}`, `main.tex:526`). -/
noncomputable def eavesdropperSemanticRate (ι ρ γPat : ℝ) : ℝ :=
  semanticRate ι ρ γPat

/-- Definitional unfolding of `eavesdropperSemanticRate`. -/
lemma eavesdropperSemanticRate_def (ι ρ γPat : ℝ) :
    eavesdropperSemanticRate ι ρ γPat = semanticRate ι ρ γPat := by rfl

/-- Worst-case semantic secrecy rate `SSR_k = max(min_{l ∈ L} (S_k - S_{l|k}), 0)`
(`\eqref{eq17}`, `main.tex:531`) for a nonempty patient set (`[NeZero L]`). -/
noncomputable def worstCaseSSR {L : ℕ} [NeZero L] (sDev : ℝ) (sPat : Fin L → ℝ) : ℝ :=
  max (Finset.univ.inf' Finset.univ_nonempty fun l ↦ sDev - sPat l) 0

/-- Definitional unfolding of `worstCaseSSR`. -/
lemma worstCaseSSR_def {L : ℕ} [NeZero L] (sDev : ℝ) (sPat : Fin L → ℝ) :
    worstCaseSSR sDev sPat =
      max (Finset.univ.inf' Finset.univ_nonempty fun l ↦ sDev - sPat l) 0 := by rfl

/-- `worstCaseSSR` is always nonnegative. -/
theorem worstCaseSSR_nonneg {L : ℕ} [NeZero L] (sDev : ℝ) (sPat : Fin L → ℝ) :
    0 ≤ worstCaseSSR sDev sPat := by
  rw [worstCaseSSR_def]
  exact le_max_right _ _

/-- If every eavesdropper gap `sDev - sPat l` dominates `lam`, then `lam ≤ worstCaseSSR sDev sPat`.
-/
theorem le_worstCaseSSR_of_forall {L : ℕ} [NeZero L] {sDev lam : ℝ} {sPat : Fin L → ℝ}
    (h : ∀ l : Fin L, lam ≤ sDev - sPat l) :
    lam ≤ worstCaseSSR sDev sPat := by
  rw [worstCaseSSR_def]
  exact le_max_of_le_left ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun l _ ↦ h l)

/-- Epigraph equivalence for strictly positive `0 < lam`: `lam ≤ worstCaseSSR sDev sPat` holds if
and only if `lam ≤ sDev - sPat l` for every patient `l`. -/
theorem le_worstCaseSSR_iff_of_pos {L : ℕ} [NeZero L] {sDev lam : ℝ} (hlam : 0 < lam)
    (sPat : Fin L → ℝ) :
    lam ≤ worstCaseSSR sDev sPat ↔ ∀ l : Fin L, lam ≤ sDev - sPat l := by
  refine ⟨fun h l ↦ ?_, le_worstCaseSSR_of_forall⟩
  rw [worstCaseSSR_def] at h
  rcases le_max_iff.mp h with hle | h0
  · exact hle.trans (Finset.inf'_le (fun l' ↦ sDev - sPat l') (Finset.mem_univ l))
  · exact absurd hlam (not_lt.mpr h0)

/-- When all secrecy differences `sDev - sPat l` are nonnegative, `worstCaseSSR` equals their
minimum over `l : Fin L`. -/
theorem worstCaseSSR_eq_min_of_nonneg {L : ℕ} [NeZero L] {sDev : ℝ} {sPat : Fin L → ℝ}
    (h : ∀ l : Fin L, 0 ≤ sDev - sPat l) :
    worstCaseSSR sDev sPat = Finset.univ.inf' Finset.univ_nonempty fun l ↦ sDev - sPat l := by
  rw [worstCaseSSR_def]
  exact max_eq_left ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun l _ ↦ h l)

end SemanticCommunication

section ComputingAndPower

/-- Semantic computing power `P_comp = ∑ k, (-F ln ρ_k)` (`\eqref{eq18}`, `main.tex:538`). -/
noncomputable def computingPower {K : ℕ} (F : ℝ) (ρ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, -F * Real.log (ρ k)

/-- Definitional unfolding of `computingPower`. -/
lemma computingPower_def {K : ℕ} (F : ℝ) (ρ : Fin K → ℝ) :
    computingPower F ρ = ∑ k : Fin K, -F * Real.log (ρ k) := by rfl

/-- When semantic extraction is disabled (`ρ_k = 1` for all `k`), computing power is `0`
(`main.tex:567`). -/
@[simp]
theorem computingPower_one (K : ℕ) (F : ℝ) :
    computingPower F (fun _ : Fin K ↦ 1) = 0 := by
  simp [computingPower_def]

/-- Nonnegativity of `computingPower` when `0 ≤ F` and `0 < ρ_k ≤ 1` for all `k`. -/
theorem computingPower_nonneg {K : ℕ} {F : ℝ} {ρ : Fin K → ℝ} (hF : 0 ≤ F)
    (hρ : ∀ k, 0 < ρ k ∧ ρ k ≤ 1) :
    0 ≤ computingPower F ρ := by
  rw [computingPower_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hlog : Real.log (ρ k) ≤ 0 := Real.log_nonpos (hρ k).1.le (hρ k).2
  nlinarith

/-- Strict antitonicity of `computingPower` on `(0, ∞)^K` when `0 < F`: lowering any `ρ_k`
strictly increases computing power (`main.tex:537, 879`). -/
theorem computingPower_strictAnti {K : ℕ} {F : ℝ} (hF : 0 < F) {ρ₁ ρ₂ : Fin K → ℝ}
    (hpos : ∀ k, 0 < ρ₁ k) (hle : ∀ k, ρ₁ k ≤ ρ₂ k) (hlt : ∃ k₀, ρ₁ k₀ < ρ₂ k₀) :
    computingPower F ρ₂ < computingPower F ρ₁ := by
  rw [computingPower_def, computingPower_def]
  obtain ⟨k₀, hk₀⟩ := hlt
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · have hlog : Real.log (ρ₁ k) ≤ Real.log (ρ₂ k) := Real.log_le_log (hpos k) (hle k)
    nlinarith
  · have hlog : Real.log (ρ₁ k₀) < Real.log (ρ₂ k₀) := Real.log_lt_log (hpos k₀) hk₀
    nlinarith

/-- Convexity of `computingPower F` on the positive orthant `{ρ : Fin K → ℝ | ∀ k, 0 < ρ k}` for
`0 ≤ F`. -/
theorem convexOn_computingPower (K : ℕ) {F : ℝ} (hF : 0 ≤ F) :
    ConvexOn ℝ {ρ : Fin K → ℝ | ∀ k, 0 < ρ k} (computingPower F) := by
  have hconv : Convex ℝ {ρ : Fin K → ℝ | ∀ j, 0 < ρ j} := by
    intro x hx y hy a b ha hb _ j
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hy j
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx j)) (mul_nonneg hb (hy j).le)
  have hterm : ∀ k : Fin K,
      ConvexOn ℝ {ρ : Fin K → ℝ | ∀ j, 0 < ρ j} (fun ρ ↦ -F * Real.log (ρ k)) := by
    intro k
    have hneg : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ -Real.log x) :=
      neg_convexOn_iff.mpr strictConcaveOn_log_Ioi.concaveOn
    have hsmul : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ F * (-Real.log x)) := hneg.smul hF
    have hproj : ConvexOn ℝ ((LinearMap.proj k : (Fin K → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi (0 : ℝ))
        (fun ρ : Fin K → ℝ ↦ -F * Real.log (ρ k)) := by
      simpa [Function.comp_def, neg_mul, mul_neg] using
        hsmul.comp_linearMap (LinearMap.proj k : (Fin K → ℝ) →ₗ[ℝ] ℝ)
    exact hproj.subset (fun ρ hρ ↦ hρ k) hconv
  have hsum : ∀ s : Finset (Fin K), ConvexOn ℝ {ρ : Fin K → ℝ | ∀ j, 0 < ρ j}
      (fun ρ : Fin K → ℝ ↦ ∑ k ∈ s, -F * Real.log (ρ k)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using convexOn_const (0 : ℝ) hconv
    | insert a s ha ih =>
      have heq : (fun ρ : Fin K → ℝ ↦ ∑ k ∈ insert a s, -F * Real.log (ρ k)) =
          (fun ρ : Fin K → ℝ ↦ -F * Real.log (ρ a)) +
            (fun ρ : Fin K → ℝ ↦ ∑ k ∈ s, -F * Real.log (ρ k)) := by
        ext ρ
        dsimp only [Pi.add_apply]
        exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  have hfin : (fun ρ : Fin K → ℝ ↦ ∑ k : Fin K, -F * Real.log (ρ k)) = computingPower F := by
    ext ρ; exact (computingPower_def F ρ).symm
  rw [← hfin]
  exact hsum Finset.univ

/-- Power-law baseline computing power `C₁ ρ^(-C₂)` (`main.tex:542`). -/
noncomputable def computingPowerPowerLaw (C₁ C₂ ρ : ℝ) : ℝ :=
  C₁ * ρ ^ (-C₂)

/-- Definitional unfolding of `computingPowerPowerLaw`. -/
lemma computingPowerPowerLaw_def (C₁ C₂ ρ : ℝ) :
    computingPowerPowerLaw C₁ C₂ ρ = C₁ * ρ ^ (-C₂) := by rfl

/-- At `ρ = 1`, the power-law baseline produces `C₁ > 0` whenever `C₁ > 0`, whereas
`computingPower` vanishes (`main.tex:567`). -/
theorem computingPowerPowerLaw_one_pos {C₁ : ℝ} (hC : 0 < C₁) (C₂ : ℝ) :
    0 < computingPowerPowerLaw C₁ C₂ 1 := by
  rw [computingPowerPowerLaw_def, Real.one_rpow, mul_one]
  exact hC

/-- Communication and sensing transmit power `P_{c&s} = Re(Tr(R_x))` (`\eqref{eq19}`,
`main.tex:573`). -/
noncomputable def txPower {N K L : ℕ} (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) : ℝ :=
  ((transmitCovariance w r).trace).re

/-- Definitional unfolding of `txPower`. -/
lemma txPower_def {N K L : ℕ} (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    txPower w r = ((transmitCovariance w r).trace).re := by rfl

/-- Norm-squared expansion `P_{c&s} = ∑ k, ‖w_k‖² + ∑ l, ‖r_l‖²` (`\eqref{eq19}`). -/
theorem txPower_eq_sum_sq {N K L : ℕ} (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    txPower w r =
      (∑ k : Fin K, ∑ i : Fin N, ‖w k i‖ ^ 2) + (∑ l : Fin L, ∑ i : Fin N, ‖r l i‖ ^ 2) := by
  rw [txPower_def, trace_transmitCovariance_eq]

/-- Transmit power `P_{c&s}` is always nonnegative. -/
theorem txPower_nonneg {N K L : ℕ} (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    0 ≤ txPower w r := by
  rw [txPower_eq_sum_sq]
  positivity

/-- Total power budget constraint `P_comp + P_{c&s} ≤ P_t` (`\eqref{eq20}`, `main.tex:578`). -/
def powerBudgetSatisfied {N K L : ℕ} (F Pt : ℝ) (ρ : Fin K → ℝ)
    (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) : Prop :=
  computingPower F ρ + txPower w r ≤ Pt

/-- Equivalence characterizing `powerBudgetSatisfied`. -/
lemma powerBudgetSatisfied_iff {N K L : ℕ} (F Pt : ℝ) (ρ : Fin K → ℝ)
    (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    powerBudgetSatisfied F Pt ρ w r ↔ computingPower F ρ + txPower w r ≤ Pt := by rfl

end ComputingAndPower

section SensingCRB

/-- Angular derivative `∂a(θ)/∂θ` of the ULA steering vector (`main.tex:600`). -/
noncomputable def steeringVecDeriv (N : ℕ) (dOverLam θ : ℝ) : Fin N → ℂ :=
  fun n : Fin N ↦
    (((-(2 * Real.pi * dOverLam * Real.cos θ * (n : ℕ)) : ℝ) : ℂ) * Complex.I) *
      steeringVec N dOverLam θ n

/-- Definitional unfolding of `steeringVecDeriv`. -/
lemma steeringVecDeriv_def (N : ℕ) (dOverLam θ : ℝ) :
    steeringVecDeriv N dOverLam θ = fun n : Fin N ↦
      (((-(2 * Real.pi * dOverLam * Real.cos θ * (n : ℕ)) : ℝ) : ℂ) * Complex.I) *
        steeringVec N dOverLam θ n := by rfl

/-- Entrywise derivative of `steeringVec N dOverLam · n` with respect to angle `θ`. -/
theorem hasDerivAt_steeringVec_apply (N : ℕ) (dOverLam θ : ℝ) (n : Fin N) :
    HasDerivAt (fun α : ℝ ↦ steeringVec N dOverLam α n)
      (steeringVecDeriv N dOverLam θ n) θ := by
  have h1 : HasDerivAt (fun α : ℝ ↦ -(2 * Real.pi * dOverLam * Real.sin α * (n : ℕ)))
      (-(2 * Real.pi * dOverLam * Real.cos θ * (n : ℕ))) θ := by
    have hs := ((Real.hasDerivAt_sin θ).const_mul (-(2 * Real.pi * dOverLam))).mul_const
      ((n : ℕ) : ℝ)
    convert hs using 1 <;> [ext α; skip] <;> ring
  have h2 : HasDerivAt
      (fun α : ℝ ↦ (((-(2 * Real.pi * dOverLam * Real.sin α * (n : ℕ)) : ℝ) : ℂ) * Complex.I))
      (((-(2 * Real.pi * dOverLam * Real.cos θ * (n : ℕ)) : ℝ) : ℂ) * Complex.I) θ :=
    h1.ofReal_comp.mul_const Complex.I
  simpa only [steeringVec_apply, steeringVecDeriv_def, mul_comm] using h2.cexp

/-- ULA steering outer-product matrix `B(θ) = a(θ) a(θ)ᴴ` (`main.tex:600`). -/
noncomputable def steeringMat (N : ℕ) (dOverLam θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  rankOneMatrix (steeringVec N dOverLam θ)

/-- Definitional unfolding of `steeringMat`. -/
lemma steeringMat_def (N : ℕ) (dOverLam θ : ℝ) :
    steeringMat N dOverLam θ = rankOneMatrix (steeringVec N dOverLam θ) := by rfl

/-- Derivative `Ḃ(θ) = ∂B(θ)/∂θ = a'(θ) a(θ)ᴴ + a(θ) a'(θ)ᴴ` (`main.tex:600`). -/
noncomputable def steeringMatDeriv (N : ℕ) (dOverLam θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec (steeringVecDeriv N dOverLam θ) (star (steeringVec N dOverLam θ)) +
    Matrix.vecMulVec (steeringVec N dOverLam θ) (star (steeringVecDeriv N dOverLam θ))

/-- Definitional unfolding of `steeringMatDeriv`. -/
lemma steeringMatDeriv_def (N : ℕ) (dOverLam θ : ℝ) :
    steeringMatDeriv N dOverLam θ =
      Matrix.vecMulVec (steeringVecDeriv N dOverLam θ) (star (steeringVec N dOverLam θ)) +
        Matrix.vecMulVec (steeringVec N dOverLam θ) (star (steeringVecDeriv N dOverLam θ)) := by
  rfl

/-- `steeringMat N dOverLam θ` is Hermitian. -/
theorem isHermitian_steeringMat (N : ℕ) (dOverLam θ : ℝ) :
    (steeringMat N dOverLam θ).IsHermitian :=
  isHermitian_rankOneMatrix _

/-- `steeringMatDeriv N dOverLam θ` is Hermitian. -/
theorem isHermitian_steeringMatDeriv (N : ℕ) (dOverLam θ : ℝ) :
    (steeringMatDeriv N dOverLam θ).IsHermitian := by
  rw [steeringMatDeriv_def]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_add, star_mul, star_star]
  ring

/-- Entrywise derivative of `steeringMat N dOverLam · i j` equals
`steeringMatDeriv N dOverLam θ i j` (`main.tex:600`). -/
theorem hasDerivAt_steeringMat_apply (N : ℕ) (dOverLam θ : ℝ) (i j : Fin N) :
    HasDerivAt (fun α : ℝ ↦ steeringMat N dOverLam α i j)
      (steeringMatDeriv N dOverLam θ i j) θ := by
  have hi := hasDerivAt_steeringVec_apply N dOverLam θ i
  have hj := hasDerivAt_steeringVec_apply N dOverLam θ j
  have hjConj : HasDerivAt (fun α : ℝ ↦ star (steeringVec N dOverLam α j))
      (star (steeringVecDeriv N dOverLam θ j)) θ := by
    simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hj)
  have h1 : (fun α : ℝ ↦ steeringMat N dOverLam α i j) =
      fun α : ℝ ↦ steeringVec N dOverLam α i * star (steeringVec N dOverLam α j) := by
    ext α; simp only [steeringMat_def, rankOneMatrix_apply]
  have h2 : steeringMatDeriv N dOverLam θ i j =
      steeringVecDeriv N dOverLam θ i * star (steeringVec N dOverLam θ j) +
        steeringVec N dOverLam θ i * star (steeringVecDeriv N dOverLam θ j) := by
    simp only [steeringMatDeriv_def, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [h1, h2]
  exact hi.mul hjConj

/-- Diagonal FIM entry `J_{θ_l θ_l} = (2 T |β_l|² / σ_e²) Re(Tr(Ḃ R_x Ḃᴴ))`
(`\eqref{eq22}`, `main.tex:602`). -/
noncomputable def fimThetaTheta {N : ℕ} (T σeSq : ℝ) (β : ℂ)
    (BDot Rx : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (2 * T * ‖β‖ ^ 2 / σeSq) * (Matrix.trace (BDot * Rx * BDotᴴ)).re

/-- Definitional unfolding of `fimThetaTheta`. -/
lemma fimThetaTheta_def {N : ℕ} (T σeSq : ℝ) (β : ℂ) (BDot Rx : Matrix (Fin N) (Fin N) ℂ) :
    fimThetaTheta T σeSq β BDot Rx =
      (2 * T * ‖β‖ ^ 2 / σeSq) * (Matrix.trace (BDot * Rx * BDotᴴ)).re := by rfl

/-- Nonnegativity of `J_{θ_l θ_l}` when `0 ≤ T`, `0 ≤ σeSq`, and `Rx` is positive semidefinite. -/
theorem fimThetaTheta_nonneg {N : ℕ} {T σeSq : ℝ} (hT : 0 ≤ T) (hσ : 0 ≤ σeSq) (β : ℂ)
    (BDot : Matrix (Fin N) (Fin N) ℂ) {Rx : Matrix (Fin N) (Fin N) ℂ} (hRx : Rx.PosSemidef) :
    0 ≤ fimThetaTheta T σeSq β BDot Rx := by
  rw [fimThetaTheta_def]
  have hpsd : (BDot * Rx * BDotᴴ).PosSemidef := hRx.mul_mul_conjTranspose_same BDot
  have htr : 0 ≤ (Matrix.trace (BDot * Rx * BDotᴴ)).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa [Pi.single_apply] using hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT) (sq_nonneg _)) hσ) htr

/-- Diagonal `2 × 2` FIM block `J_{β_l β_l} = (2 T / σ_e²) Re(Tr(B R_x Bᴴ)) I₂`
(`main.tex:605`). -/
noncomputable def fimBetaBeta {N : ℕ} (T σeSq : ℝ) (B Rx : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((2 * T / σeSq) * (Matrix.trace (B * Rx * Bᴴ)).re) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `fimBetaBeta`. -/
lemma fimBetaBeta_def {N : ℕ} (T σeSq : ℝ) (B Rx : Matrix (Fin N) (Fin N) ℂ) :
    fimBetaBeta T σeSq B Rx =
      ((2 * T / σeSq) * (Matrix.trace (B * Rx * Bᴴ)).re) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Positive definiteness of `J_{β_l β_l}` when `0 < T`, `0 < σeSq`, and `Re(Tr(B R_x Bᴴ)) > 0`. -/
theorem posDef_fimBetaBeta {N : ℕ} {T σeSq : ℝ} (hT : 0 < T) (hσ : 0 < σeSq)
    {B Rx : Matrix (Fin N) (Fin N) ℂ} (htr : 0 < (Matrix.trace (B * Rx * Bᴴ)).re) :
    (fimBetaBeta T σeSq B Rx).PosDef := by
  rw [fimBetaBeta_def]
  exact Matrix.PosDef.one.smul (mul_pos (div_pos (mul_pos two_pos hT) hσ) htr)

/-- Literal complex expression written in `\eqref{eq23}` (`main.tex:608`), where `\Re{\cdot}` is
placed inside the product `β_l^* ... [1, j]`. -/
noncomputable def fimThetaBetaLiteral {N : ℕ} (T σeSq : ℝ) (β : ℂ)
    (B Rx BDot : Matrix (Fin N) (Fin N) ℂ) : Fin 2 → ℂ :=
  ((2 * T : ℂ) * star β / (σeSq : ℂ) * ((Matrix.trace (B * Rx * BDotᴴ)).re : ℂ)) •
    ![1, Complex.I]

/-- Concrete witness showing literal `\eqref{eq23}` (`main.tex:608`) fails to be real-valued
(`im ≠ 0` on the second component, and also on the first when `β ∉ ℝ`) even under standard
positive system parameters. -/
theorem exists_fimThetaBetaLiteral_nonreal :
    ∃ (T σeSq : ℝ) (β : ℂ) (B Rx BDot : Matrix (Fin 1) (Fin 1) ℂ),
      0 < T ∧ 0 < σeSq ∧ β ≠ 0 ∧ Rx.PosDef ∧
        (fimThetaBetaLiteral T σeSq β B Rx BDot 1).im ≠ 0 := by
  refine ⟨1, 1, 1, 1, 1, 1, one_pos, one_pos, one_ne_zero, Matrix.PosDef.one, ?_⟩
  simp [fimThetaBetaLiteral]

/-- Repaired real `1 × 2` FIM cross-block `J_{θ_l β_l}` for real parameters `[Re β_l, Im β_l]`:
`(2 T / σ_e²) [Re(β_l^* Tr(B R_x Ḃᴴ)), -Im(β_l^* Tr(B R_x Ḃᴴ))]` (`\eqref{eq23}` repair). -/
noncomputable def fimThetaBeta {N : ℕ} (T σeSq : ℝ) (β : ℂ)
    (B Rx BDot : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin 1) (Fin 2) ℝ :=
  let z := star β * Matrix.trace (B * Rx * BDotᴴ)
  (2 * T / σeSq) • Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then z.re else -z.im)

/-- Definitional unfolding of `fimThetaBeta`. -/
lemma fimThetaBeta_def {N : ℕ} (T σeSq : ℝ) (β : ℂ) (B Rx BDot : Matrix (Fin N) (Fin N) ℂ) :
    fimThetaBeta T σeSq β B Rx BDot =
      let z := star β * Matrix.trace (B * Rx * BDotᴴ)
      (2 * T / σeSq) • Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then z.re else -z.im) :=
  by rfl

/-- Full real `3 × 3` symmetric Fisher information matrix `J_l` (`\eqref{eq21}`, `main.tex:593`). -/
def fimMatrix (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ) (Jββ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ)) Jθβ Jθβᵀ Jββ

/-- Definitional unfolding of `fimMatrix`. -/
lemma fimMatrix_def (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Matrix (Fin 2) (Fin 2) ℝ) :
    fimMatrix Jθθ Jθβ Jββ =
      Matrix.fromBlocks (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ)) Jθβ Jθβᵀ Jββ := by rfl

/-- Schur-complement scalar `J_{θ_l θ_l} - (J_{θ_l β_l} J_{β_l β_l}⁻¹ J_{θ_l β_l}ᵀ)_{0,0}`
(`\eqref{eq25}`, `main.tex:613`). -/
noncomputable def crbDenom (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Matrix.schurComplement (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ)) Jθβ Jββ 0 0

/-- Definitional unfolding of `crbDenom`. -/
lemma crbDenom_def (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ) (Jββ : Matrix (Fin 2) (Fin 2) ℝ) :
    crbDenom Jθθ Jθβ Jββ =
      Jθθ - (Jθβ * Jββ⁻¹ * Jθβᵀ) 0 0 := by
  rfl

/-- Cramér–Rao bound `CRB(θ_l) = (J_{θ_l θ_l} - J_{θ_l β_l} J_{β_l β_l}⁻¹ J_{θ_l β_l}ᵀ)⁻¹`
(`\eqref{eq25}`, `main.tex:613`). -/
noncomputable def crbTheta (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (crbDenom Jθθ Jθβ Jββ)⁻¹

/-- Definitional unfolding of `crbTheta`. -/
lemma crbTheta_def (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ) (Jββ : Matrix (Fin 2) (Fin 2) ℝ) :
    crbTheta Jθθ Jθβ Jββ = (crbDenom Jθθ Jθβ Jββ)⁻¹ := by rfl

/-- Epigraph LMI reformulation
`[J_{θ_l θ_l} - U_l, J_{θ_l β_l}; J_{θ_l β_l}ᵀ, J_{β_l β_l}] succeq 0`
(`\eqref{eq35}`, `main.tex:732`). -/
def crbLMI (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ) (Jββ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ) : Prop :=
  (Matrix.fromBlocks (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ - U)) Jθβ Jθβᵀ Jββ).PosSemidef

/-- Definitional unfolding of `crbLMI`. -/
lemma crbLMI_def (Jθθ : ℝ) (Jθβ : Matrix (Fin 1) (Fin 2) ℝ) (Jββ : Matrix (Fin 2) (Fin 2) ℝ)
    (U : ℝ) :
    crbLMI Jθθ Jθβ Jββ U ↔
      (Matrix.fromBlocks (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ - U)) Jθβ Jθβᵀ Jββ).PosSemidef := by
  rfl

private lemma posSemidef_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosSemidef ↔ 0 ≤ M 0 0 := by
  constructor
  · intro h
    simpa [dotProduct, Matrix.mulVec] using h.dotProduct_mulVec_nonneg ![1]
  · intro h
    have hHerm : M.IsHermitian := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    simpa [dotProduct, Matrix.mulVec, mul_comm, mul_left_comm] using
      mul_nonneg (mul_self_nonneg (x 0)) h

/-- Exact Schur-complement equivalence for `\eqref{eq35}`: whenever `J_{β_l β_l}` is positive
definite, `crbLMI Jθθ Jθβ Jββ U` holds if and only if `U ≤ crbDenom Jθθ Jθβ Jββ`. -/
theorem crbLMI_iff_le_crbDenom {Jθθ U : ℝ} (Jθβ : Matrix (Fin 1) (Fin 2) ℝ)
    {Jββ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : Jββ.PosDef) :
    crbLMI Jθθ Jθβ Jββ U ↔ U ≤ crbDenom Jθθ Jθβ Jββ := by
  have hβ' :
      (Matrix.fromBlocks (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ - U)) Jθβ Jθβᵀ Jββ).PosSemidef ↔
        (Matrix.schurComplement (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ - U)) Jθβ Jββ).PosSemidef :=
    by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement
          (Matrix.of (fun (_ _ : Fin 1) ↦ Jθθ - U)) Jθβ hβ
  rw [crbLMI_def, hβ', posSemidef_fin_one_iff, crbDenom_def]
  simp only [Matrix.schurComplement_apply, Matrix.of_apply,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  constructor <;> intro h <;> linarith

/-- Under `J_{β_l β_l} ≻ 0` and strict positivity `0 < U`, feasibility in `\eqref{eq35}` yields
`CRB(θ_l) ≤ U⁻¹` (`main.tex:737`), with equality at `U = crbDenom`. -/
theorem crbTheta_le_inv_of_crbLMI {Jθθ U : ℝ} (Jθβ : Matrix (Fin 1) (Fin 2) ℝ)
    {Jββ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : Jββ.PosDef) (hU : 0 < U)
    (hlmi : crbLMI Jθθ Jθβ Jββ U) :
    crbTheta Jθθ Jθβ Jββ ≤ U⁻¹ := by
  have hle : U ≤ crbDenom Jθθ Jθβ Jββ := (crbLMI_iff_le_crbDenom Jθβ hβ).mp hlmi
  rw [crbTheta_def]
  exact inv_anti₀ hU hle

/-- Tight attainment of `CRB(θ_l)` in `\eqref{eq35}` at `U = crbDenom Jθθ Jθβ Jββ` when
`crbDenom > 0`. -/
theorem crbLMI_and_eq_of_crbDenom_pos {Jθθ : ℝ} (Jθβ : Matrix (Fin 1) (Fin 2) ℝ)
    {Jββ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : Jββ.PosDef) :
    crbLMI Jθθ Jθβ Jββ (crbDenom Jθθ Jθβ Jββ) ∧
      crbTheta Jθθ Jθβ Jββ = (crbDenom Jθθ Jθβ Jββ)⁻¹ :=
  ⟨(crbLMI_iff_le_crbDenom Jθβ hβ).mpr le_rfl, crbTheta_def _ _ _⟩

end SensingCRB

end Papers.arxiv_2510_11514
