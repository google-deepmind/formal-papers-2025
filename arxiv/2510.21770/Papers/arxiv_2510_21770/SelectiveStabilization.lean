module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Numerical Fragility in
   Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization",
   arXiv:2510.21770 (v2), https://arxiv.org/abs/2510.21770. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21770.LayerNormError
public import Papers.arxiv_2510_21770.SelfAttentionError
public import Papers.arxiv_2510_21770.UnifiedStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# Layer-Wise Risk Scores, Frozen-Scale Monotonicity, and Bound-Guided Selective Stabilization

Formalization of Section 3.6,
Appendix A.5, Section 4 (`\label{sec:algorithm}`, Algorithm 1 `\label{alg:bgss}`),
Appendix, and Appendix A.7
of Baek (2026) under standard Lean axioms:

1. **Layer-Wise Risk Score & LayerNorm Dominance (`Section 3.6`)**:
   `layerRiskScore`, `totalPredictor`, `unified_relative_bound_in_risk_scores`, and
   `lnDominanceRatio`.
2. **Proposition 6 (`\label{prop:bgss}`, `Appendix A.5`)**:
   frozen-scale LayerNorm magnitude `frozenLnAbsMag`, exact derivative `hasDerivAt_frozenLnAbsMag`,
   antitonicity and strict antitonicity on `(0, ∞)`, frozen-scale layer contribution
   `frozenLayerRiskScore`, and the exact reduction identity `frozenLayerRiskScore_sub_eq`.
3. **Practical Causal Risk Surrogates (`Section 4.1`, `Appendix A.7`)**:
   `surrogateKappaSoftmax`, `surrogateChiScore`, `surrogateAttnCoeff`,
   `chiScore_eq_kappaSoftmax_mul_kappaScore`, `surrogateLnFactor`, `surrogateLnAbsMag`,
   `surrogateLocalMag`, `surrogateRiskScore`, `surrogateLnDominance`, `surrogateRhoLN`,
   nonnegativity, and frozen-scale antitonicity.
4. **BGSS Selection, Clipped Monotone Update, Algorithm 1 & Policy 2 (`Section 4.1`, Appendix)**:
   `clipReal`, `bgssTargetEps`, `bgssCandEps`, `bgssUpdateEps` (monotone increase, box preservation,
   minimality, target-ratio guarantee, saturation optimality, surrogate score non-increase),
   `isBgssEligible`, `bgssEligibleSet`, `bgssActiveSet`, `bgssSelectedSet`, `bgssStepEps`,
   `bgssStepCooldown`, and `epsBumpUpdate`.
5. **Non-Vacuity Witness (`exists_nontrivial_bgss_stabilization`)**:
   concrete two-layer, two-dimensional witness exercising selection, stabilizer update, cooldown,
   and strict reduction of `frozenLayerRiskScore`.

## Source correspondence

- `camera_ready.tex` (`arXiv:2510.21770v2`):
  - Section 3.6 (`\label{subsec:bgss_theory}`, lines 522–661) & Appendix A.5
    (`\label{app:bgss-proof}`, lines 1957–2040): `layerRiskScore`, `totalPredictor`,
    `unified_relative_bound_in_risk_scores`, `lnDominanceRatio`, `frozenLnAbsMag`,
    `hasDerivAt_frozenLnAbsMag`, `frozenLayerRiskScore`, `frozenLayerRiskScore_sub_eq`.
  - Section 4 (`\label{sec:algorithm}`, lines 663–928) &
    Algorithm 1 (`\label{alg:bgss}`, lines 880–913): causal surrogates, `bgssUpdateEps`,
    `bgssSelectedSet`, `bgssStepEps`, `bgssStepCooldown`.
  - Appendix (`\label{alg:eps-bump}`, lines 2042–2061) & Appendix A.7 (`\label{app:estimation}`,
    lines 2166–2193): `epsBumpUpdate` and `chiScore_eq_kappaSoftmax_mul_kappaScore`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21770

open scoped Matrix Topology Filter

section RiskScoresAndDominance

/-- Layer-wise first-order risk score
$G_{\ell,t} := (M_{\ell,t} / \|X_{L,t}\|) \prod_{k=\ell+1}^L (1 + \rho_{k,t})$ (`eq:bgss-layer`). -/
@[expose] noncomputable def layerRiskScore (m_ell normXL : ℝ) {L : ℕ}
    (ρ : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  (m_ell / normXL) * downstreamTransport ρ ℓ

/-- Definitional expansion of `layerRiskScore`. -/
lemma layerRiskScore_def (m_ell normXL : ℝ) {L : ℕ} (ρ : Fin L → ℝ) :
    layerRiskScore m_ell normXL ρ = fun ℓ ↦ (m_ell / normXL) * downstreamTransport ρ ℓ := rfl

/-- Applied evaluation of `layerRiskScore`. -/
@[simp, grind =]
lemma layerRiskScore_apply (m_ell normXL : ℝ) {L : ℕ} (ρ : Fin L → ℝ) (ℓ : Fin L) :
    layerRiskScore m_ell normXL ρ ℓ = (m_ell / normXL) * downstreamTransport ρ ℓ := rfl

/-- Nonnegativity of `layerRiskScore` when `0 ≤ m_ell`, `0 ≤ normXL`, and `0 ≤ ρ k` for all `k`. -/
theorem layerRiskScore_nonneg {m_ell normXL : ℝ} (hm : 0 ≤ m_ell) (hXL : 0 ≤ normXL)
    {L : ℕ} {ρ : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (ℓ : Fin L) :
    0 ≤ layerRiskScore m_ell normXL ρ ℓ := by
  rw [layerRiskScore_apply]
  exact mul_nonneg (div_nonneg hm hXL) (downstreamTransport_nonneg hρ ℓ)

/-- Combined end-to-end first-order fragility predictor $\sum_{\ell=1}^L G_\ell$
(`eq:bgss-predictor`). -/
@[expose] noncomputable def totalPredictor {L : ℕ} (G : Fin L → ℝ) : ℝ :=
  ∑ ℓ : Fin L, G ℓ

/-- Definitional expansion of `totalPredictor`. -/
lemma totalPredictor_def {L : ℕ} :
    (totalPredictor : (Fin L → ℝ) → ℝ) = fun G ↦ ∑ ℓ : Fin L, G ℓ := rfl

/-- Applied evaluation of `totalPredictor`. -/
@[simp, grind =]
lemma totalPredictor_apply {L : ℕ} (G : Fin L → ℝ) :
    totalPredictor G = ∑ ℓ : Fin L, G ℓ := rfl

/-- **Theorem 5 / Section 3.6 (`eq:bgss-predictor`)**:
Unified relative forward stability bound expressed directly in terms of `totalPredictor` applied
to the layer-wise risk scores `layerRiskScore (M ℓ) ‖X_L‖ ρ ℓ`. -/
theorem unified_relative_bound_in_risk_scores {d : Type*} [Fintype d] [DecidableEq d] {ι : Type*}
    (L : ℕ) (X_L : EuclideanSpace ℝ d)
    (X_tilde : ℝ → Fin (L + 1) → EuclideanSpace ℝ d)
    (X_exact : Fin (L + 1) → EuclideanSpace ℝ d)
    (hXL_eq : X_exact (Fin.last L) = X_L) (hXL : 0 < ‖X_L‖)
    (F : Fin L → Matrix d d ℝ) (ρ : Fin L → ℝ)
    (hρ : ∀ ℓ, 0 ≤ ρ ℓ) (hF : ∀ ℓ, Matrix.l2OpNorm (F ℓ) ≤ ρ ℓ)
    (R : Fin L → Finset ι)
    (Δ_ker : Fin L → ι → ℝ → EuclideanSpace ℝ d) (b : Fin L → ι → ℝ)
    (Δ_eff : Fin L → ℝ → EuclideanSpace ℝ d)
    (hΔ_eff : ∀ ℓ u, Δ_eff ℓ u = ∑ r ∈ R ℓ, Δ_ker ℓ r u)
    (hΔ_ker : ∀ ℓ : Fin L, ∀ r ∈ R ℓ, ∃ rem_r : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_ker ℓ r u‖ ≤ u * b ℓ r + |rem_r u|) ∧
      rem_r =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2)
    (Δ_attn : Fin L → ℝ → EuclideanSpace ℝ d) (A : Fin L → ℝ)
    (hΔ_attn : ∀ ℓ : Fin L, ∃ rem_a : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_attn ℓ u‖ ≤ u * A ℓ + |rem_a u|) ∧
      rem_a =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2)
    (Δ_LN : Fin L → ℝ → EuclideanSpace ℝ d) (M_LN : Fin L → ℝ)
    (hΔ_LN : ∀ ℓ : Fin L, ∃ rem_l : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_LN ℓ u‖ ≤ u * M_LN ℓ + |rem_l u|) ∧
      rem_l =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2)
    (r_higher : Fin L → ℝ → EuclideanSpace ℝ d)
    (hr_higher : ∀ ℓ : Fin L, r_higher ℓ =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2)
    (hE0 : ∀ u, 0 ≤ u → X_tilde u 0 - X_exact 0 = 0)
    (hrec : ∀ u, 0 ≤ u → ∀ ℓ : Fin L,
      X_tilde u ℓ.succ - X_exact ℓ.succ =
        Matrix.toEuclideanRectCLM (1 + F ℓ) (X_tilde u ℓ.castSucc - X_exact ℓ.castSucc) +
          (Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u) + r_higher ℓ u) :
    let M_eff : Fin L → ℝ := fun ℓ ↦ ∑ r ∈ R ℓ, b ℓ r
    let M : Fin L → ℝ := fun ℓ ↦ localFragilityMag (M_eff ℓ) (A ℓ) (M_LN ℓ)
    ∃ rem : ℝ → ℝ,
      (∀ u, 0 ≤ u →
        ‖X_tilde u (Fin.last L) - X_L‖ / ‖X_L‖ ≤
          u * totalPredictor (fun ℓ ↦ layerRiskScore (M ℓ) ‖X_L‖ ρ ℓ) + |rem u|) ∧
      rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
  simpa only [totalPredictor_apply, layerRiskScore_apply] using
    unified_forward_stability L X_L X_tilde X_exact hXL_eq hXL F ρ hρ hF R Δ_ker b Δ_eff
      hΔ_eff hΔ_ker Δ_attn A hΔ_attn Δ_LN M_LN hΔ_LN r_higher hr_higher hE0 hrec

/-- LayerNorm dominance ratio $\phi_{\ell,t} := M^{\mathrm{LN}}_{\ell,t} / M_{\ell,t}$,
set to `0` when $M_{\ell,t} = 0$ (`eq:bgss-phi`). -/
@[expose] noncomputable def lnDominanceRatio (mLN mTot : ℝ) : ℝ :=
  if mTot = 0 then 0 else mLN / mTot

/-- Definitional expansion of `lnDominanceRatio`. -/
lemma lnDominanceRatio_def :
    lnDominanceRatio = fun mLN mTot ↦ if mTot = 0 then 0 else mLN / mTot := rfl

/-- Applied evaluation of `lnDominanceRatio`. -/
@[simp, grind =]
lemma lnDominanceRatio_apply (mLN mTot : ℝ) :
    lnDominanceRatio mLN mTot = if mTot = 0 then 0 else mLN / mTot := rfl

/-- By convention, `lnDominanceRatio mLN 0 = 0` (`Section 3.6`, line 588). -/
theorem lnDominanceRatio_zero_right (mLN : ℝ) :
    lnDominanceRatio mLN 0 = 0 := by
  simp [lnDominanceRatio_apply]

/-- When `mTot ≠ 0`, `lnDominanceRatio mLN mTot` equals `mLN / mTot`. -/
theorem lnDominanceRatio_of_ne_zero (mLN : ℝ) {mTot : ℝ} (hmTot : mTot ≠ 0) :
    lnDominanceRatio mLN mTot = mLN / mTot := by
  simp [lnDominanceRatio_apply, hmTot]

/-- `lnDominanceRatio mLN mTot` is nonnegative when `0 ≤ mLN` and `0 ≤ mTot`. -/
theorem lnDominanceRatio_nonneg {mLN mTot : ℝ} (hmLN : 0 ≤ mLN) (hmTot : 0 ≤ mTot) :
    0 ≤ lnDominanceRatio mLN mTot := by
  rw [lnDominanceRatio_apply]
  split_ifs
  · exact le_rfl
  · exact div_nonneg hmLN hmTot

/-- When all three local fragility components are nonnegative, `lnDominanceRatio` lies in
`[0, 1]`. -/
theorem lnDominanceRatio_le_one {mEff attnCoeff mLN : ℝ}
    (hmEff : 0 ≤ mEff) (hattn : 0 ≤ attnCoeff) (hmLN : 0 ≤ mLN) :
    lnDominanceRatio mLN (localFragilityMag mEff attnCoeff mLN) ≤ 1 := by
  rw [lnDominanceRatio_apply, localFragilityMag_apply]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : 0 < mEff + attnCoeff + mLN :=
      lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [div_le_one hpos]
    linarith

end RiskScoresAndDominance

section FrozenScaleMonotonicity

private lemma downstreamTransport_pos {L : ℕ} {ρ : Fin L → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (ℓ : Fin L) :
    0 < downstreamTransport ρ ℓ := by
  rw [downstreamTransport_apply]
  exact Finset.prod_pos fun k _ ↦ by linarith [hρ k]

/-- Frozen-scale LayerNorm normalization-path magnitude
$M^{\mathrm{frz}}_{\mathrm{LN},\ell,t}(\varepsilon) :=
\|\mathrm{Diag}(\gamma_\ell)\|_2 \frac{\varepsilon + 2 v_{\ell,t}}{(v_{\ell,t} + \varepsilon)^{3/2}}
(a_{\ell,t} \|x_{\ell,t}\|_2)$ (`eq:bgss-cln`). -/
@[expose] noncomputable def frozenLnAbsMag (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) : ℝ :=
  diagL2Norm γ * lnFactor (NeuralNetwork.coordVar x) eps * (a_ln * ‖WithLp.toLp 2 x‖)

/-- Definitional expansion of `frozenLnAbsMag`. -/
lemma frozenLnAbsMag_def (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) :
    frozenLnAbsMag d γ x eps a_ln =
      diagL2Norm γ * lnFactor (NeuralNetwork.coordVar x) eps * (a_ln * ‖WithLp.toLp 2 x‖) :=
  rfl

/-- Applied evaluation of `frozenLnAbsMag`. -/
@[simp, grind =]
lemma frozenLnAbsMag_apply (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) :
    frozenLnAbsMag d γ x eps a_ln =
      diagL2Norm γ * lnFactor (NeuralNetwork.coordVar x) eps * (a_ln * ‖WithLp.toLp 2 x‖) :=
  rfl

/-- Agreement of `frozenLnAbsMag` with `lnAbsMag` at a fixed site `(γ, x, a_ln)`. -/
theorem frozenLnAbsMag_eq_lnAbsMag (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) :
    frozenLnAbsMag d γ x eps a_ln = lnAbsMag d γ x eps a_ln := by
  rw [frozenLnAbsMag_apply, lnAbsMag_def]

/-- Nonnegativity of `frozenLnAbsMag` when `0 < eps` and `0 ≤ a_ln`. -/
theorem frozenLnAbsMag_nonneg (d : ℕ) (γ x : Fin d → ℝ) {eps a_ln : ℝ}
    (heps : 0 < eps) (ha : 0 ≤ a_ln) :
    0 ≤ frozenLnAbsMag d γ x eps a_ln := by
  rw [frozenLnAbsMag_apply]
  exact mul_nonneg
    (mul_nonneg (diagL2Norm_nonneg γ) (lnFactor_pos (NeuralNetwork.coordVar_nonneg x) heps).le)
    (mul_nonneg ha (norm_nonneg _))

/-- **Proposition 6 (`prop:bgss`, `eq:bgss-derivative`, `Appendix A.5` Step 1)**:
Exact $\varepsilon$-derivative of $M^{\mathrm{frz}}_{\mathrm{LN},\ell,t}(\varepsilon)$ for
$\varepsilon > 0$. -/
theorem hasDerivAt_frozenLnAbsMag (d : ℕ) (γ x : Fin d → ℝ) {eps a_ln : ℝ} (heps : 0 < eps) :
    HasDerivAt (fun ε ↦ frozenLnAbsMag d γ x ε a_ln)
      (-(diagL2Norm γ / 2) * (a_ln * ‖WithLp.toLp 2 x‖) *
        ((eps + 4 * NeuralNetwork.coordVar x) /
          (NeuralNetwork.coordVar x + eps) ^ ((5 : ℝ) / 2))) eps := by
  have hln := (hasDerivAt_lnFactor (NeuralNetwork.coordVar_nonneg x) heps).const_mul
    (diagL2Norm γ * (a_ln * ‖WithLp.toLp 2 x‖))
  have hfun : (fun ε ↦ (diagL2Norm γ * (a_ln * ‖WithLp.toLp 2 x‖)) *
      lnFactor (NeuralNetwork.coordVar x) ε) =
      fun ε ↦ frozenLnAbsMag d γ x ε a_ln := by
    ext ε
    rw [frozenLnAbsMag_apply]
    ring
  rw [hfun] at hln
  convert hln using 1
  ring

/-- **Proposition 6 (`eq:bgss-derivative`)**:
For `0 ≤ a_ln` and `0 < eps`, the exact $\varepsilon$-derivative of `frozenLnAbsMag` is
nonpositive. -/
theorem deriv_frozenLnAbsMag_nonpos (d : ℕ) (γ x : Fin d → ℝ) {eps a_ln : ℝ}
    (heps : 0 < eps) (ha : 0 ≤ a_ln) :
    -(diagL2Norm γ / 2) * (a_ln * ‖WithLp.toLp 2 x‖) *
      ((eps + 4 * NeuralNetwork.coordVar x) /
        (NeuralNetwork.coordVar x + eps) ^ ((5 : ℝ) / 2)) ≤ 0 := by
  have hv := NeuralNetwork.coordVar_nonneg x
  have hnonneg : 0 ≤ (diagL2Norm γ / 2) * (a_ln * ‖WithLp.toLp 2 x‖) *
      ((eps + 4 * NeuralNetwork.coordVar x) /
        (NeuralNetwork.coordVar x + eps) ^ ((5 : ℝ) / 2)) := by
    refine mul_nonneg (mul_nonneg (div_nonneg (diagL2Norm_nonneg γ) (by norm_num))
      (mul_nonneg ha (norm_nonneg _))) ?_
    exact div_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  linarith

/-- **Proposition 6 (`prop:bgss`)**:
For `0 ≤ a_ln`, `frozenLnAbsMag d γ x · a_ln` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_frozenLnAbsMag (d : ℕ) (γ x : Fin d → ℝ) {a_ln : ℝ} (ha : 0 ≤ a_ln) :
    AntitoneOn (fun eps ↦ frozenLnAbsMag d γ x eps a_ln) (Set.Ioi (0 : ℝ)) := by
  intro eps1 heps1 eps2 heps2 hle
  dsimp only
  rw [frozenLnAbsMag_apply, frozenLnAbsMag_apply]
  have hanti :=
    (strictAntiOn_lnFactor (NeuralNetwork.coordVar_nonneg x)).antitoneOn heps1 heps2 hle
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hanti (diagL2Norm_nonneg γ))
    (mul_nonneg ha (norm_nonneg _))

/-- **Proposition 6 (`prop:bgss`)**:
Whenever `0 < a_ln` and `0 < diagL2Norm γ * ‖WithLp.toLp 2 x‖`, `frozenLnAbsMag d γ x · a_ln` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_frozenLnAbsMag (d : ℕ) (γ x : Fin d → ℝ) {a_ln : ℝ}
    (ha : 0 < a_ln) (hpos : 0 < diagL2Norm γ * ‖WithLp.toLp 2 x‖) :
    StrictAntiOn (fun eps ↦ frozenLnAbsMag d γ x eps a_ln) (Set.Ioi (0 : ℝ)) := by
  intro eps1 heps1 eps2 heps2 hlt
  have hstrict := strictAntiOn_lnFactor (NeuralNetwork.coordVar_nonneg x) heps1 heps2 hlt
  have hcoeff : 0 < diagL2Norm γ * (a_ln * ‖WithLp.toLp 2 x‖) := by
    have : diagL2Norm γ * (a_ln * ‖WithLp.toLp 2 x‖) =
        a_ln * (diagL2Norm γ * ‖WithLp.toLp 2 x‖) := by ring
    rw [this]
    exact mul_pos ha hpos
  calc
    frozenLnAbsMag d γ x eps2 a_ln
        = (diagL2Norm γ * (a_ln * ‖WithLp.toLp 2 x‖)) *
            lnFactor (NeuralNetwork.coordVar x) eps2 := by
          rw [frozenLnAbsMag_apply]; ring
    _ < (diagL2Norm γ * (a_ln * ‖WithLp.toLp 2 x‖)) *
          lnFactor (NeuralNetwork.coordVar x) eps1 :=
        mul_lt_mul_of_pos_left hstrict hcoeff
    _ = frozenLnAbsMag d γ x eps1 a_ln := by
          rw [frozenLnAbsMag_apply]; ring

/-- Frozen-scale layer-wise risk score
$G^{\mathrm{frz}}_{\ell,t}(\varepsilon) :=
((M^{\mathrm{eff}}_{\ell,t} + A_{\ell,t} + M^{\mathrm{frz}}_{\mathrm{LN},\ell,t}(\varepsilon)) /
\|X_{L,t}\|) \prod_{k=\ell+1}^L (1 + \rho_{k,t})$ (`eq:bgss-g-eps`). -/
@[expose] noncomputable def frozenLayerRiskScore (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    (eps a_ln normXL : ℝ) {L : ℕ} (ρ : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  layerRiskScore (localFragilityMag mEff attnCoeff (frozenLnAbsMag d γ x eps a_ln)) normXL ρ ℓ

/-- Definitional expansion of `frozenLayerRiskScore`. -/
lemma frozenLayerRiskScore_def (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    (eps a_ln normXL : ℝ) {L : ℕ} (ρ : Fin L → ℝ) :
    frozenLayerRiskScore mEff attnCoeff γ x eps a_ln normXL ρ =
      fun ℓ ↦
        layerRiskScore
          (localFragilityMag mEff attnCoeff (frozenLnAbsMag d γ x eps a_ln)) normXL ρ ℓ :=
  rfl

/-- Applied evaluation of `frozenLayerRiskScore`. -/
@[simp, grind =]
lemma frozenLayerRiskScore_apply (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    (eps a_ln normXL : ℝ) {L : ℕ} (ρ : Fin L → ℝ) (ℓ : Fin L) :
    frozenLayerRiskScore mEff attnCoeff γ x eps a_ln normXL ρ ℓ =
      layerRiskScore
        (localFragilityMag mEff attnCoeff (frozenLnAbsMag d γ x eps a_ln)) normXL ρ ℓ :=
  rfl

/-- **Proposition 6 (`prop:bgss`, `Appendix A.5` Step 2)**:
For `0 ≤ a_ln`, `0 ≤ normXL`, and `0 ≤ ρ k`, the frozen-scale layer risk score
`frozenLayerRiskScore` is nonincreasing in `ε ∈ (0, ∞)`. -/
theorem antitoneOn_frozenLayerRiskScore (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    {a_ln normXL : ℝ} (ha : 0 ≤ a_ln) (hXL : 0 ≤ normXL)
    {L : ℕ} {ρ : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (ℓ : Fin L) :
    AntitoneOn
      (fun eps ↦ frozenLayerRiskScore mEff attnCoeff γ x eps a_ln normXL ρ ℓ)
      (Set.Ioi (0 : ℝ)) := by
  intro eps1 heps1 eps2 heps2 hle
  dsimp only
  rw [frozenLayerRiskScore_apply, frozenLayerRiskScore_apply,
    layerRiskScore_apply, layerRiskScore_apply,
    localFragilityMag_apply, localFragilityMag_apply]
  have hln := antitoneOn_frozenLnAbsMag d γ x ha heps1 heps2 hle
  have hloc : mEff + attnCoeff + frozenLnAbsMag d γ x eps2 a_ln ≤
      mEff + attnCoeff + frozenLnAbsMag d γ x eps1 a_ln := by linarith
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hloc hXL)
    (downstreamTransport_nonneg hρ ℓ)

/-- Strict antitonicity of `frozenLayerRiskScore` on `(0, ∞)` when `0 < a_ln`,
`0 < diagL2Norm γ * ‖WithLp.toLp 2 x‖`, `0 < normXL`, and `0 ≤ ρ k`. -/
theorem strictAntiOn_frozenLayerRiskScore (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    {a_ln normXL : ℝ} (ha : 0 < a_ln) (hpos : 0 < diagL2Norm γ * ‖WithLp.toLp 2 x‖)
    (hXL : 0 < normXL) {L : ℕ} {ρ : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (ℓ : Fin L) :
    StrictAntiOn
      (fun eps ↦ frozenLayerRiskScore mEff attnCoeff γ x eps a_ln normXL ρ ℓ)
      (Set.Ioi (0 : ℝ)) := by
  intro eps1 heps1 eps2 heps2 hlt
  dsimp only
  rw [frozenLayerRiskScore_apply, frozenLayerRiskScore_apply,
    layerRiskScore_apply, layerRiskScore_apply,
    localFragilityMag_apply, localFragilityMag_apply]
  have hln := strictAntiOn_frozenLnAbsMag d γ x ha hpos heps1 heps2 hlt
  have hloc : mEff + attnCoeff + frozenLnAbsMag d γ x eps2 a_ln <
      mEff + attnCoeff + frozenLnAbsMag d γ x eps1 a_ln := by linarith
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right hloc hXL)
    (downstreamTransport_pos hρ ℓ)

/-- **Proposition 6 (`eq:bgss-reduction`, `Appendix A.5` Step 3)**:
Exact frozen-scale risk reduction identity isolating the LayerNorm magnitude difference. -/
theorem frozenLayerRiskScore_sub_eq (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    (eps eps' a_ln normXL : ℝ) {L : ℕ} (ρ : Fin L → ℝ) (ℓ : Fin L) :
    frozenLayerRiskScore mEff attnCoeff γ x eps a_ln normXL ρ ℓ -
      frozenLayerRiskScore mEff attnCoeff γ x eps' a_ln normXL ρ ℓ =
    (1 / normXL) * (frozenLnAbsMag d γ x eps a_ln - frozenLnAbsMag d γ x eps' a_ln) *
      downstreamTransport ρ ℓ := by
  rw [frozenLayerRiskScore_apply, frozenLayerRiskScore_apply,
    layerRiskScore_apply, layerRiskScore_apply,
    localFragilityMag_apply, localFragilityMag_apply]
  ring

/-- Nonnegativity of the frozen-scale risk reduction when `0 < eps ≤ eps'`. -/
theorem frozenLayerRiskScore_sub_nonneg (mEff attnCoeff : ℝ) {d : ℕ} (γ x : Fin d → ℝ)
    {eps eps' a_ln normXL : ℝ} (heps : 0 < eps) (hle : eps ≤ eps') (ha : 0 ≤ a_ln)
    (hXL : 0 ≤ normXL) {L : ℕ} {ρ : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (ℓ : Fin L) :
    0 ≤ frozenLayerRiskScore mEff attnCoeff γ x eps a_ln normXL ρ ℓ -
      frozenLayerRiskScore mEff attnCoeff γ x eps' a_ln normXL ρ ℓ := by
  have heps' : 0 < eps' := lt_of_lt_of_le heps hle
  have hanti := antitoneOn_frozenLayerRiskScore mEff attnCoeff γ x ha hXL hρ ℓ heps heps' hle
  linarith

end FrozenScaleMonotonicity

section CausalSurrogates

open scoped Matrix.Norms.Frobenius

/-- Causal softmax condition-number surrogate
$\widehat{\kappa}_{\mathrm{softmax}} :=
(\|\widehat{S}\| / \|\widehat{P}\|)\,\widehat{d}_{\mathrm{smx}}$ (`Section 4.1`, line 713). -/
@[expose] noncomputable def surrogateKappaSoftmax (normS normP dSmx : ℝ) : ℝ :=
  (normS / normP) * dSmx

/-- Definitional expansion of `surrogateKappaSoftmax`. -/
lemma surrogateKappaSoftmax_def :
    surrogateKappaSoftmax = fun normS normP dSmx ↦ (normS / normP) * dSmx := rfl

/-- Applied evaluation of `surrogateKappaSoftmax`. -/
@[simp, grind =]
lemma surrogateKappaSoftmax_apply (normS normP dSmx : ℝ) :
    surrogateKappaSoftmax normS normP dSmx = (normS / normP) * dSmx := rfl

/-- Nonnegativity of `surrogateKappaSoftmax`. -/
theorem surrogateKappaSoftmax_nonneg {normS normP dSmx : ℝ}
    (hS : 0 ≤ normS) (hP : 0 ≤ normP) (hd : 0 ≤ dSmx) :
    0 ≤ surrogateKappaSoftmax normS normP dSmx := by
  rw [surrogateKappaSoftmax_apply]
  exact mul_nonneg (div_nonneg hS hP) hd

/-- Causal score-amplification surrogate
$\widehat{\chi}_{\mathrm{score}} :=
(\|\widehat{Q}\|\,\|\widehat{K}\| / (\|\widehat{P}\|\,\sqrt{d}))\,\widehat{d}_{\mathrm{smx}}$
(`Section 4.1`, line 719). -/
@[expose] noncomputable def surrogateChiScore (d : ℕ) (normQ normK normP dSmx : ℝ) : ℝ :=
  ((normQ * normK) / (normP * Real.sqrt (d : ℝ))) * dSmx

/-- Definitional expansion of `surrogateChiScore`. -/
lemma surrogateChiScore_def (d : ℕ) :
    surrogateChiScore d =
      fun normQ normK normP dSmx ↦ ((normQ * normK) / (normP * Real.sqrt (d : ℝ))) * dSmx := rfl

/-- Applied evaluation of `surrogateChiScore`. -/
@[simp, grind =]
lemma surrogateChiScore_apply (d : ℕ) (normQ normK normP dSmx : ℝ) :
    surrogateChiScore d normQ normK normP dSmx =
      ((normQ * normK) / (normP * Real.sqrt (d : ℝ))) * dSmx := rfl

/-- Nonnegativity of `surrogateChiScore`. -/
theorem surrogateChiScore_nonneg (d : ℕ) {normQ normK normP dSmx : ℝ}
    (hQ : 0 ≤ normQ) (hK : 0 ≤ normK) (hP : 0 ≤ normP) (hd : 0 ≤ dSmx) :
    0 ≤ surrogateChiScore d normQ normK normP dSmx := by
  rw [surrogateChiScore_apply]
  exact mul_nonneg
    (div_nonneg (mul_nonneg hQ hK) (mul_nonneg hP (Real.sqrt_nonneg _)))
    hd

/-- Causal attention-side fragility surrogate
$\widehat{A}_{\ell,t} := (\widehat{\kappa}_{\mathrm{softmax}} + \widehat{\chi}_{\mathrm{score}})
\,\|\widehat{P}\|\,\|\widehat{V}\|_2$ (`Section 4.1`, line 726). -/
@[expose] noncomputable def surrogateAttnCoeff (d : ℕ)
    (normS normQ normK normP opNormV dSmx : ℝ) : ℝ :=
  (surrogateKappaSoftmax normS normP dSmx + surrogateChiScore d normQ normK normP dSmx) *
    normP * opNormV

/-- Definitional expansion of `surrogateAttnCoeff`. -/
lemma surrogateAttnCoeff_def (d : ℕ) :
    surrogateAttnCoeff d = fun normS normQ normK normP opNormV dSmx ↦
      (surrogateKappaSoftmax normS normP dSmx + surrogateChiScore d normQ normK normP dSmx) *
        normP * opNormV := rfl

/-- Applied evaluation of `surrogateAttnCoeff`. -/
@[simp, grind =]
lemma surrogateAttnCoeff_apply (d : ℕ) (normS normQ normK normP opNormV dSmx : ℝ) :
    surrogateAttnCoeff d normS normQ normK normP opNormV dSmx =
      (surrogateKappaSoftmax normS normP dSmx + surrogateChiScore d normQ normK normP dSmx) *
        normP * opNormV := rfl

/-- Nonnegativity of `surrogateAttnCoeff`. -/
theorem surrogateAttnCoeff_nonneg (d : ℕ) {normS normQ normK normP opNormV dSmx : ℝ}
    (hS : 0 ≤ normS) (hQ : 0 ≤ normQ) (hK : 0 ≤ normK) (hP : 0 ≤ normP)
    (hV : 0 ≤ opNormV) (hd : 0 ≤ dSmx) :
    0 ≤ surrogateAttnCoeff d normS normQ normK normP opNormV dSmx := by
  rw [surrogateAttnCoeff_apply]
  exact mul_nonneg
    (mul_nonneg
      (add_nonneg (surrogateKappaSoftmax_nonneg hS hP hd)
        (surrogateChiScore_nonneg d hQ hK hP hd))
      hP)
    hV

/-- Cancellation of `normP` in `surrogateAttnCoeff` whenever `normP ≠ 0`. -/
theorem surrogateAttnCoeff_eq_of_normP_ne_zero (d : ℕ)
    {normS normQ normK normP opNormV dSmx : ℝ} (hnormP : normP ≠ 0) :
    surrogateAttnCoeff d normS normQ normK normP opNormV dSmx =
      (normS + (normQ * normK) / Real.sqrt (d : ℝ)) * dSmx * opNormV := by
  rw [surrogateAttnCoeff_apply, surrogateKappaSoftmax_apply, surrogateChiScore_apply]
  field_simp [hnormP]

/-- **Appendix A.7 (`\label{app:estimation}`, line 2173)**:
When `‖S‖ ≠ 0`, `chiScore Q K P` factors as `kappaSoftmax S P` times the score-conditioning
diagnostic `(‖Q‖ * ‖K‖) / (‖S‖ * √d)`. -/
theorem chiScore_eq_kappaSoftmax_mul_kappaScore {n d : ℕ}
    (Q K : Matrix (Fin n) (Fin d) ℝ) (S P : Matrix (Fin n) (Fin n) ℝ)
    (hS : ‖S‖ ≠ 0) :
    chiScore Q K P = kappaSoftmax S P * ((‖Q‖ * ‖K‖) / (‖S‖ * Real.sqrt (d : ℝ))) := by
  rw [chiScore_def, kappaSoftmax_def]
  field_simp [hS]

/-- Monotone LayerNorm surrogate factor
$\widehat{C}_{\mathrm{LN}} :=
(\varepsilon + 2\widehat{\sigma}^2) / (\widehat{\sigma}^2 + \varepsilon)^{3/2}$
(`Section 4.1`, line 737). -/
@[expose] noncomputable def surrogateLnFactor (vHat eps : ℝ) : ℝ :=
  lnFactor vHat eps

/-- Definitional expansion of `surrogateLnFactor`. -/
lemma surrogateLnFactor_def :
    surrogateLnFactor = fun vHat eps ↦ lnFactor vHat eps := rfl

/-- Applied evaluation of `surrogateLnFactor`. -/
@[simp, grind =]
lemma surrogateLnFactor_apply (vHat eps : ℝ) :
    surrogateLnFactor vHat eps = lnFactor vHat eps := rfl

/-- Positivity of `surrogateLnFactor` for `0 ≤ vHat` and `0 < eps`. -/
theorem surrogateLnFactor_pos {vHat eps : ℝ} (hv : 0 ≤ vHat) (heps : 0 < eps) :
    0 < surrogateLnFactor vHat eps := by
  rw [surrogateLnFactor_apply]
  exact lnFactor_pos hv heps

/-- Surrogate LayerNorm magnitude
$\widehat{M}^{\mathrm{LN}} := \|\widehat{Z}^{\mathrm{LN}}\|\,\widehat{C}_{\mathrm{LN}}$
(`Section 4.1`, line 745; frozen-scale form at line 870). -/
@[expose] noncomputable def surrogateLnAbsMag (normZ vHat eps : ℝ) : ℝ :=
  normZ * surrogateLnFactor vHat eps

/-- Definitional expansion of `surrogateLnAbsMag`. -/
lemma surrogateLnAbsMag_def :
    surrogateLnAbsMag = fun normZ vHat eps ↦ normZ * surrogateLnFactor vHat eps := rfl

/-- Applied evaluation of `surrogateLnAbsMag`. -/
@[simp, grind =]
lemma surrogateLnAbsMag_apply (normZ vHat eps : ℝ) :
    surrogateLnAbsMag normZ vHat eps = normZ * surrogateLnFactor vHat eps := rfl

/-- Nonnegativity of `surrogateLnAbsMag` when `0 ≤ normZ`, `0 ≤ vHat`, and `0 < eps`. -/
theorem surrogateLnAbsMag_nonneg {normZ vHat eps : ℝ}
    (hZ : 0 ≤ normZ) (hv : 0 ≤ vHat) (heps : 0 < eps) :
    0 ≤ surrogateLnAbsMag normZ vHat eps := by
  rw [surrogateLnAbsMag_apply]
  exact mul_nonneg hZ (surrogateLnFactor_pos hv heps).le

/-- Surrogate total local fragility magnitude
$\widehat{M}_{\ell,t} :=
\widehat{M}^{\mathrm{eff}}_{\ell,t} + \widehat{A}_{\ell,t} + \widehat{M}^{\mathrm{LN}}_{\ell,t}$
(`Section 4.1`, line 750). -/
@[expose] noncomputable def surrogateLocalMag (mEffHat attnHat mLNHat : ℝ) : ℝ :=
  localFragilityMag mEffHat attnHat mLNHat

/-- Definitional expansion of `surrogateLocalMag`. -/
lemma surrogateLocalMag_def :
    surrogateLocalMag = fun mEffHat attnHat mLNHat ↦ localFragilityMag mEffHat attnHat mLNHat :=
  rfl

/-- Applied evaluation of `surrogateLocalMag`. -/
@[simp, grind =]
lemma surrogateLocalMag_apply (mEffHat attnHat mLNHat : ℝ) :
    surrogateLocalMag mEffHat attnHat mLNHat = localFragilityMag mEffHat attnHat mLNHat :=
  rfl

/-- Nonnegativity of `surrogateLocalMag`. -/
theorem surrogateLocalMag_nonneg {mEffHat attnHat mLNHat : ℝ}
    (hmEff : 0 ≤ mEffHat) (hattn : 0 ≤ attnHat) (hmLN : 0 ≤ mLNHat) :
    0 ≤ surrogateLocalMag mEffHat attnHat mLNHat := by
  rw [surrogateLocalMag_apply]
  exact localFragilityMag_nonneg hmEff hattn hmLN

/-- Practical causal layer-wise risk score
$\widehat{G}_{\ell,t} :=
(\widehat{M}_{\ell,t} / \|\widehat{X}_{L,t}\|) \prod_{k=\ell+1}^L (1 + \widehat{\rho}_{k,t})$
(`eq:alg-risk`). -/
@[expose] noncomputable def surrogateRiskScore (mHat normXLHat : ℝ) {L : ℕ}
    (ρHat : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  layerRiskScore mHat normXLHat ρHat ℓ

/-- Definitional expansion of `surrogateRiskScore`. -/
lemma surrogateRiskScore_def (mHat normXLHat : ℝ) {L : ℕ} (ρHat : Fin L → ℝ) :
    surrogateRiskScore mHat normXLHat ρHat = fun ℓ ↦ layerRiskScore mHat normXLHat ρHat ℓ := rfl

/-- Applied evaluation of `surrogateRiskScore`. -/
@[simp, grind =]
lemma surrogateRiskScore_apply (mHat normXLHat : ℝ) {L : ℕ}
    (ρHat : Fin L → ℝ) (ℓ : Fin L) :
    surrogateRiskScore mHat normXLHat ρHat ℓ = layerRiskScore mHat normXLHat ρHat ℓ := rfl

/-- Nonnegativity of `surrogateRiskScore`. -/
theorem surrogateRiskScore_nonneg {mHat normXLHat : ℝ} (hm : 0 ≤ mHat) (hXL : 0 ≤ normXLHat)
    {L : ℕ} {ρHat : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρHat k) (ℓ : Fin L) :
    0 ≤ surrogateRiskScore mHat normXLHat ρHat ℓ := by
  rw [surrogateRiskScore_apply]
  exact layerRiskScore_nonneg hm hXL hρ ℓ

/-- Practical LayerNorm dominance ratio
$\widehat{\phi}_{\ell,t} := \widehat{M}^{\mathrm{LN}}_{\ell,t} / \widehat{M}_{\ell,t}$,
set to `0` when $\widehat{M}_{\ell,t} = 0$ (`eq:alg-phi`). -/
@[expose] noncomputable def surrogateLnDominance (mLNHat mTotHat : ℝ) : ℝ :=
  lnDominanceRatio mLNHat mTotHat

/-- Definitional expansion of `surrogateLnDominance`. -/
lemma surrogateLnDominance_def :
    surrogateLnDominance = fun mLNHat mTotHat ↦ lnDominanceRatio mLNHat mTotHat := rfl

/-- Applied evaluation of `surrogateLnDominance`. -/
@[simp, grind =]
lemma surrogateLnDominance_apply (mLNHat mTotHat : ℝ) :
    surrogateLnDominance mLNHat mTotHat = lnDominanceRatio mLNHat mTotHat := rfl

/-- Nonnegativity of `surrogateLnDominance`. -/
theorem surrogateLnDominance_nonneg {mLNHat mTotHat : ℝ}
    (hmLN : 0 ≤ mLNHat) (hmTot : 0 ≤ mTotHat) :
    0 ≤ surrogateLnDominance mLNHat mTotHat := by
  rw [surrogateLnDominance_apply]
  exact lnDominanceRatio_nonneg hmLN hmTot

/-- Upper bound `surrogateLnDominance ≤ 1` when all three local surrogate magnitudes are
nonnegative. -/
theorem surrogateLnDominance_le_one {mEffHat attnHat mLNHat : ℝ}
    (hmEff : 0 ≤ mEffHat) (hattn : 0 ≤ attnHat) (hmLN : 0 ≤ mLNHat) :
    surrogateLnDominance mLNHat (surrogateLocalMag mEffHat attnHat mLNHat) ≤ 1 := by
  rw [surrogateLnDominance_apply, surrogateLocalMag_apply]
  exact lnDominanceRatio_le_one hmEff hattn hmLN

/-- Practical scale-aware $\varepsilon$-dominance indicator
$\widehat{\rho}_{\mathrm{LN},\ell,t} :=
(\widehat{\sigma}_{\ell,t}^2 / \varepsilon_{\ell,t})\,d_{\mathrm{model}}\,\epsilon_{\mathrm{mach}}$
(`eq:alg-rho-ln`). -/
@[expose] noncomputable def surrogateRhoLN (d : ℕ) (vHat eps u : ℝ) : ℝ :=
  rhoLN d vHat eps u

/-- Definitional expansion of `surrogateRhoLN`. -/
lemma surrogateRhoLN_def (d : ℕ) :
    surrogateRhoLN d = fun vHat eps u ↦ rhoLN d vHat eps u := rfl

/-- Applied evaluation of `surrogateRhoLN`. -/
@[simp, grind =]
lemma surrogateRhoLN_apply (d : ℕ) (vHat eps u : ℝ) :
    surrogateRhoLN d vHat eps u = rhoLN d vHat eps u := rfl

/-- Nonnegativity of `surrogateRhoLN`. -/
theorem surrogateRhoLN_nonneg (d : ℕ) {vHat eps u : ℝ}
    (hv : 0 ≤ vHat) (heps : 0 ≤ eps) (hu : 0 ≤ u) :
    0 ≤ surrogateRhoLN d vHat eps u := by
  rw [surrogateRhoLN_apply, rhoLN_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hv heps) (Nat.cast_nonneg d)) hu

/-- **Section 4.1 (line 875)**:
For `0 ≤ normZ` and `0 ≤ vHat`, `surrogateLnAbsMag normZ vHat` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_surrogateLnAbsMag {normZ vHat : ℝ} (hZ : 0 ≤ normZ) (hv : 0 ≤ vHat) :
    AntitoneOn (fun eps ↦ surrogateLnAbsMag normZ vHat eps) (Set.Ioi (0 : ℝ)) := by
  intro eps1 heps1 eps2 heps2 hle
  dsimp only
  rw [surrogateLnAbsMag_apply, surrogateLnAbsMag_apply,
    surrogateLnFactor_apply, surrogateLnFactor_apply]
  exact mul_le_mul_of_nonneg_left
    ((strictAntiOn_lnFactor hv).antitoneOn heps1 heps2 hle)
    hZ

/-- **Section 4.1 (line 876)**:
Frozen-statistics monotonicity of `surrogateRiskScore` on `(0, ∞)` when `0 ≤ normZ`, `0 ≤ vHat`,
`0 ≤ normXLHat`, and `0 ≤ ρHat k`. -/
theorem antitoneOn_surrogateRiskScore (mEffHat attnHat : ℝ) {normZ vHat normXLHat : ℝ}
    (hZ : 0 ≤ normZ) (hv : 0 ≤ vHat) (hXL : 0 ≤ normXLHat)
    {L : ℕ} {ρHat : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρHat k) (ℓ : Fin L) :
    AntitoneOn
      (fun eps ↦
        surrogateRiskScore
          (surrogateLocalMag mEffHat attnHat (surrogateLnAbsMag normZ vHat eps))
          normXLHat ρHat ℓ)
      (Set.Ioi (0 : ℝ)) := by
  intro eps1 heps1 eps2 heps2 hle
  dsimp only
  rw [surrogateRiskScore_apply, surrogateRiskScore_apply,
    layerRiskScore_apply, layerRiskScore_apply,
    surrogateLocalMag_apply, surrogateLocalMag_apply,
    localFragilityMag_apply, localFragilityMag_apply]
  have hln := antitoneOn_surrogateLnAbsMag hZ hv heps1 heps2 hle
  have hloc : mEffHat + attnHat + surrogateLnAbsMag normZ vHat eps2 ≤
      mEffHat + attnHat + surrogateLnAbsMag normZ vHat eps1 := by linarith
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hloc hXL)
    (downstreamTransport_nonneg hρ ℓ)

end CausalSurrogates

section BGSSControllerAndPolicy

/-- Box clipping `clip(x, lo, hi) := max lo (min x hi)` (`Section 4.1`, `eq:alg-eps-cand`). -/
@[expose] noncomputable def clipReal (x lo hi : ℝ) : ℝ :=
  max lo (min x hi)

/-- Definitional expansion of `clipReal`. -/
lemma clipReal_def :
    clipReal = fun x lo hi ↦ max lo (min x hi) := rfl

/-- Applied evaluation of `clipReal`. -/
@[simp, grind =]
lemma clipReal_apply (x lo hi : ℝ) :
    clipReal x lo hi = max lo (min x hi) := rfl

/-- `lo ≤ clipReal x lo hi`. -/
theorem le_clipReal_left (x lo hi : ℝ) :
    lo ≤ clipReal x lo hi := by
  rw [clipReal_apply]
  exact le_max_left lo (min x hi)

/-- `clipReal x lo hi ≤ hi` whenever `lo ≤ hi`. -/
theorem clipReal_le_right (x lo hi : ℝ) (h : lo ≤ hi) :
    clipReal x lo hi ≤ hi := by
  rw [clipReal_apply]
  exact max_le h (min_le_right x hi)

/-- `clipReal x lo hi = x` when `lo ≤ x ≤ hi`. -/
theorem clipReal_eq_self {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clipReal x lo hi = x := by
  rw [clipReal_apply, min_eq_left hhi, max_eq_right hlo]

/-- `clipReal x lo hi = lo` when `x ≤ lo ≤ hi`. -/
theorem clipReal_eq_left {x lo hi : ℝ} (hx : x ≤ lo) (h : lo ≤ hi) :
    clipReal x lo hi = lo := by
  rw [clipReal_apply, min_eq_left (hx.trans h), max_eq_left hx]

/-- `clipReal x lo hi = hi` when `lo ≤ hi ≤ x`. -/
theorem clipReal_eq_right {x lo hi : ℝ} (hx : hi ≤ x) (h : lo ≤ hi) :
    clipReal x lo hi = hi := by
  rw [clipReal_apply, min_eq_right hx, max_eq_right h]

/-- Unclipped target stabilizer $(\widehat{\sigma}^2 d_{\mathrm{model}} u) / \rho_*$
(`Section 4.1`, `eq:alg-eps-cand`). -/
@[expose] noncomputable def bgssTargetEps (d : ℕ) (vHat u rhoStar : ℝ) : ℝ :=
  (vHat * (d : ℝ) * u) / rhoStar

/-- Definitional expansion of `bgssTargetEps`. -/
lemma bgssTargetEps_def (d : ℕ) :
    bgssTargetEps d = fun vHat u rhoStar ↦ (vHat * (d : ℝ) * u) / rhoStar := rfl

/-- Applied evaluation of `bgssTargetEps`. -/
@[simp, grind =]
lemma bgssTargetEps_apply (d : ℕ) (vHat u rhoStar : ℝ) :
    bgssTargetEps d vHat u rhoStar = (vHat * (d : ℝ) * u) / rhoStar := rfl

/-- Clipped candidate stabilizer
$\varepsilon^{\mathrm{cand}}_{\ell,t} :=
\mathrm{clip}((\widehat{\sigma}^2 d_{\mathrm{model}} u) / \rho_*,
\varepsilon_{\min}, \varepsilon_{\max})$ (`eq:alg-eps-cand`). -/
@[expose] noncomputable def bgssCandEps (d : ℕ) (vHat u rhoStar epsMin epsMax : ℝ) : ℝ :=
  clipReal (bgssTargetEps d vHat u rhoStar) epsMin epsMax

/-- Definitional expansion of `bgssCandEps`. -/
lemma bgssCandEps_def (d : ℕ) :
    bgssCandEps d = fun vHat u rhoStar epsMin epsMax ↦
      clipReal (bgssTargetEps d vHat u rhoStar) epsMin epsMax := rfl

/-- Applied evaluation of `bgssCandEps`. -/
@[simp, grind =]
lemma bgssCandEps_apply (d : ℕ) (vHat u rhoStar epsMin epsMax : ℝ) :
    bgssCandEps d vHat u rhoStar epsMin epsMax =
      clipReal (bgssTargetEps d vHat u rhoStar) epsMin epsMax := rfl

/-- Monotone clipped stabilizer update
$\varepsilon_{\ell,t+1} := \max\{\varepsilon_{\ell,t}, \varepsilon^{\mathrm{cand}}_{\ell,t}\}$
(`eq:alg-eps-update`). -/
@[expose] noncomputable def bgssUpdateEps (d : ℕ) (eps vHat u rhoStar epsMin epsMax : ℝ) : ℝ :=
  max eps (bgssCandEps d vHat u rhoStar epsMin epsMax)

/-- Definitional expansion of `bgssUpdateEps`. -/
lemma bgssUpdateEps_def (d : ℕ) :
    bgssUpdateEps d = fun eps vHat u rhoStar epsMin epsMax ↦
      max eps (bgssCandEps d vHat u rhoStar epsMin epsMax) := rfl

/-- Applied evaluation of `bgssUpdateEps`. -/
@[simp, grind =]
lemma bgssUpdateEps_apply (d : ℕ) (eps vHat u rhoStar epsMin epsMax : ℝ) :
    bgssUpdateEps d eps vHat u rhoStar epsMin epsMax =
      max eps (bgssCandEps d vHat u rhoStar epsMin epsMax) := rfl

/-- **Section 4.1 (`eq:alg-eps-update`)**: `bgssUpdateEps` is monotone
(`eps ≤ bgssUpdateEps ...`). -/
theorem bgssUpdateEps_ge_self (d : ℕ) (eps vHat u rhoStar epsMin epsMax : ℝ) :
    eps ≤ bgssUpdateEps d eps vHat u rhoStar epsMin epsMax := by
  rw [bgssUpdateEps_apply]
  exact le_max_left _ _

/-- **Section 4.1 (`eq:alg-eps-update`)**: `bgssUpdateEps` preserves `[epsMin, epsMax]`. -/
theorem bgssUpdateEps_mem_Icc (d : ℕ) {eps vHat u rhoStar epsMin epsMax : ℝ}
    (heps : eps ∈ Set.Icc epsMin epsMax) :
    bgssUpdateEps d eps vHat u rhoStar epsMin epsMax ∈ Set.Icc epsMin epsMax := by
  rw [bgssUpdateEps_apply]
  refine ⟨heps.1.trans (le_max_left _ _), ?_⟩
  exact max_le heps.2 (clipReal_le_right _ _ _ (heps.1.trans heps.2))

/-- **Section 4.1 (lines 845–849)**:
`bgssUpdateEps` is the smallest bounded monotone update achieving `surrogateRhoLN ≤ rhoStar`. -/
theorem bgssUpdateEps_le_of_feasible (d : ℕ) {eps eps' vHat u rhoStar epsMin epsMax : ℝ}
    (hrho : 0 < rhoStar) (heps' : 0 < eps') (heps'_min : epsMin ≤ eps')
    (heps_le : eps ≤ eps') (hratio : surrogateRhoLN d vHat eps' u ≤ rhoStar) :
    bgssUpdateEps d eps vHat u rhoStar epsMin epsMax ≤ eps' := by
  rw [surrogateRhoLN_apply, rhoLN_def] at hratio
  have hmul : vHat * (d : ℝ) * u ≤ rhoStar * eps' := by
    have hdiv : (vHat * (d : ℝ) * u) / eps' ≤ rhoStar := by
      convert hratio using 1
      ring
    exact (div_le_iff₀ heps').mp hdiv
  have htarg : bgssTargetEps d vHat u rhoStar ≤ eps' := by
    rw [bgssTargetEps_apply, div_le_iff₀ hrho]
    linarith
  have hcand : bgssCandEps d vHat u rhoStar epsMin epsMax ≤ eps' := by
    rw [bgssCandEps_apply, clipReal_apply]
    exact max_le heps'_min ((min_le_left _ _).trans htarg)
  rw [bgssUpdateEps_apply]
  exact max_le heps_le hcand

/-- **Section 4.1 (lines 854–867)**:
Under frozen monitored statistics, the post-update ratio satisfies `surrogateRhoLN ≤ rhoStar`
whenever `bgssTargetEps d vHat u rhoStar ≤ epsMax`. -/
theorem surrogateRhoLN_bgssUpdateEps_le (d : ℕ) {eps vHat u rhoStar epsMin epsMax : ℝ}
    (hrho : 0 < rhoStar) (hepsMin : 0 < epsMin)
    (hfeas : bgssTargetEps d vHat u rhoStar ≤ epsMax) :
    surrogateRhoLN d vHat
      (bgssUpdateEps d eps vHat u rhoStar epsMin epsMax) u ≤ rhoStar := by
  have htarg_le : bgssTargetEps d vHat u rhoStar ≤
      bgssUpdateEps d eps vHat u rhoStar epsMin epsMax := by
    rw [bgssUpdateEps_apply, bgssCandEps_apply, clipReal_apply, min_eq_left hfeas]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have heps_pos : 0 < bgssUpdateEps d eps vHat u rhoStar epsMin epsMax := by
    have hmin_le : epsMin ≤ bgssUpdateEps d eps vHat u rhoStar epsMin epsMax := by
      rw [bgssUpdateEps_apply, bgssCandEps_apply]
      exact (le_clipReal_left _ _ _).trans (le_max_right _ _)
    exact lt_of_lt_of_le hepsMin hmin_le
  rw [bgssTargetEps_apply, div_le_iff₀ hrho] at htarg_le
  rw [surrogateRhoLN_apply, rhoLN_def]
  have hdiv : (vHat * (d : ℝ) * u) /
      bgssUpdateEps d eps vHat u rhoStar epsMin epsMax ≤ rhoStar := by
    rw [div_le_iff₀ heps_pos]
    linarith
  convert hdiv using 1
  ring

/-- **Section 4.1 (lines 849–852)**:
When `eps ≤ epsMax`, `epsMin ≤ epsMax`, and `epsMax ≤ bgssTargetEps d vHat u rhoStar`,
`bgssUpdateEps` saturates at `epsMax`. -/
theorem bgssUpdateEps_eq_epsMax_of_saturates (d : ℕ) {eps vHat u rhoStar epsMin epsMax : ℝ}
    (hbox : epsMin ≤ epsMax) (heps : eps ≤ epsMax)
    (hsat : epsMax ≤ bgssTargetEps d vHat u rhoStar) :
    bgssUpdateEps d eps vHat u rhoStar epsMin epsMax = epsMax := by
  rw [bgssUpdateEps_apply, bgssCandEps_apply, clipReal_eq_right hsat hbox, max_eq_right heps]

/-- **Section 4.1 (lines 849–852)**:
In the saturated regime, `bgssUpdateEps` achieves the minimal possible monitored ratio over all
positive `eps' ∈ [epsMin, epsMax]`. -/
theorem surrogateRhoLN_bgssUpdateEps_le_of_saturates (d : ℕ)
    {eps eps' vHat u rhoStar epsMin epsMax : ℝ}
    (hv : 0 ≤ vHat) (hu : 0 ≤ u) (hbox : epsMin ≤ epsMax) (heps : eps ≤ epsMax)
    (hsat : epsMax ≤ bgssTargetEps d vHat u rhoStar)
    (heps' : 0 < eps') (heps'_max : eps' ≤ epsMax) :
    surrogateRhoLN d vHat (bgssUpdateEps d eps vHat u rhoStar epsMin epsMax) u ≤
      surrogateRhoLN d vHat eps' u := by
  rw [bgssUpdateEps_eq_epsMax_of_saturates d hbox heps hsat,
    surrogateRhoLN_apply, surrogateRhoLN_apply, rhoLN_def, rhoLN_def]
  have hnum : 0 ≤ vHat * (d : ℝ) * u :=
    mul_nonneg (mul_nonneg hv (Nat.cast_nonneg d)) hu
  have hdiv : (vHat * (d : ℝ) * u) / epsMax ≤ (vHat * (d : ℝ) * u) / eps' :=
    div_le_div_of_nonneg_left hnum heps' heps'_max
  convert hdiv using 1 <;> ring

/-- **Section 4.1 (lines 868–878)**:
Frozen-statistics surrogate layer risk score is nonincreasing under `bgssUpdateEps`. -/
theorem surrogateRiskScore_bgssUpdateEps_le (d : ℕ) (mEffHat attnHat : ℝ)
    {eps normZ vHat normXLHat u rhoStar epsMin epsMax : ℝ}
    (heps : 0 < eps) (hZ : 0 ≤ normZ) (hv : 0 ≤ vHat) (hXL : 0 ≤ normXLHat)
    {L : ℕ} {ρHat : Fin L → ℝ} (hρ : ∀ k, 0 ≤ ρHat k) (ℓ : Fin L) :
    surrogateRiskScore
        (surrogateLocalMag mEffHat attnHat
          (surrogateLnAbsMag normZ vHat (bgssUpdateEps d eps vHat u rhoStar epsMin epsMax)))
        normXLHat ρHat ℓ ≤
      surrogateRiskScore
        (surrogateLocalMag mEffHat attnHat (surrogateLnAbsMag normZ vHat eps))
        normXLHat ρHat ℓ := by
  have hge := bgssUpdateEps_ge_self d eps vHat u rhoStar epsMin epsMax
  have heps' : 0 < bgssUpdateEps d eps vHat u rhoStar epsMin epsMax := lt_of_lt_of_le heps hge
  exact antitoneOn_surrogateRiskScore mEffHat attnHat hZ hv hXL hρ ℓ heps heps' hge

/-- Eligibility predicate for BGSS (`Section 4.1`, line 803; `Algorithm 1`, line 893):
`tauG ≤ gHat`, `tauPhi ≤ phiHat`, and `rhoLNHat < 1`. -/
@[expose] def isBgssEligible (gHat phiHat rhoLNHat tauG tauPhi : ℝ) : Prop :=
  tauG ≤ gHat ∧ tauPhi ≤ phiHat ∧ rhoLNHat < 1

/-- Definitional expansion of `isBgssEligible`. -/
lemma isBgssEligible_def :
    isBgssEligible = fun gHat phiHat rhoLNHat tauG tauPhi ↦
      tauG ≤ gHat ∧ tauPhi ≤ phiHat ∧ rhoLNHat < 1 := rfl

/-- Applied evaluation of `isBgssEligible`. -/
@[simp, grind =]
lemma isBgssEligible_apply (gHat phiHat rhoLNHat tauG tauPhi : ℝ) :
    isBgssEligible gHat phiHat rhoLNHat tauG tauPhi =
      (tauG ≤ gHat ∧ tauPhi ≤ phiHat ∧ rhoLNHat < 1) := rfl

/-- Eligible layer set $\mathcal{E}_t$ (`Section 4.1`, line 803; `Algorithm 1`, line 893). -/
@[expose] noncomputable def bgssEligibleSet {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (tauG tauPhi : ℝ) : Finset (Fin L) :=
  let := Classical.decPred fun ℓ ↦ isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi
  Finset.univ.filter fun ℓ ↦ isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi

/-- Definitional expansion of `bgssEligibleSet`. -/
lemma bgssEligibleSet_def {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ) (tauG tauPhi : ℝ) :
    bgssEligibleSet gHat phiHat rhoLNHat tauG tauPhi =
      let := Classical.decPred fun ℓ ↦
        isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi
      Finset.univ.filter fun ℓ ↦ isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi := rfl

/-- Membership characterization for `bgssEligibleSet`. -/
@[simp, grind =]
theorem mem_bgssEligibleSet {L : ℕ} {gHat phiHat rhoLNHat : Fin L → ℝ}
    {tauG tauPhi : ℝ} {ℓ : Fin L} :
    ℓ ∈ bgssEligibleSet gHat phiHat rhoLNHat tauG tauPhi ↔
      isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi := by
  let := Classical.decPred fun ℓ ↦ isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi
  rw [bgssEligibleSet_def, Finset.mem_filter]
  simp

/-- Active eligible layer set obtained by removing layers with positive cooldown counters from
$\mathcal{E}_t$ (`Section 4.1`, line 817; `Algorithm 1`, line 894). -/
@[expose] noncomputable def bgssActiveSet {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (tauG tauPhi : ℝ) : Finset (Fin L) :=
  (bgssEligibleSet gHat phiHat rhoLNHat tauG tauPhi).filter fun ℓ ↦ cooldown ℓ = 0

/-- Definitional expansion of `bgssActiveSet`. -/
lemma bgssActiveSet_def {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (tauG tauPhi : ℝ) :
    bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi =
      (bgssEligibleSet gHat phiHat rhoLNHat tauG tauPhi).filter fun ℓ ↦ cooldown ℓ = 0 := rfl

/-- Membership characterization for `bgssActiveSet`. -/
@[simp, grind =]
theorem mem_bgssActiveSet {L : ℕ} {gHat phiHat rhoLNHat : Fin L → ℝ}
    {cooldown : Fin L → ℕ} {tauG tauPhi : ℝ} {ℓ : Fin L} :
    ℓ ∈ bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi ↔
      isBgssEligible (gHat ℓ) (phiHat ℓ) (rhoLNHat ℓ) tauG tauPhi ∧ cooldown ℓ = 0 := by
  simp [bgssActiveSet_def]

/-- Descending score comparator with index tie-breaking on `Fin L`. -/
@[expose] def bgssRankRel {L : ℕ} (gHat : Fin L → ℝ) (a b : Fin L) : Prop :=
  gHat b < gHat a ∨ (gHat a = gHat b ∧ a ≤ b)

/-- Transitivity of `bgssRankRel`. -/
instance instIsTransBgssRankRel {L : ℕ} (gHat : Fin L → ℝ) :
    IsTrans (Fin L) (bgssRankRel gHat) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨heq1, hle1⟩ <;> rcases hbc with h2 | ⟨heq2, hle2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, hle1.trans hle2⟩

/-- Antisymmetry of `bgssRankRel`. -/
instance instAntisymmBgssRankRel {L : ℕ} (gHat : Fin L → ℝ) :
    Std.Antisymm (bgssRankRel gHat) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨heq1, hle1⟩
    · rcases hba with h2 | ⟨heq2, _⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (heq2 ▸ h1) (lt_irrefl _)
    · rcases hba with h2 | ⟨_, hle2⟩
      · exact absurd (heq1 ▸ h2) (lt_irrefl _)
      · exact le_antisymm hle1 hle2

/-- Totality of `bgssRankRel`. -/
instance instTotalBgssRankRel {L : ℕ} (gHat : Fin L → ℝ) :
    Std.Total (bgssRankRel gHat) where
  total a b := by
    rcases lt_trichotomy (gHat a) (gHat b) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inl (Or.inl hgt)

/-- Top-`B` selected layer subset of `bgssActiveSet` ranked by descending `gHat` (tie-broken by
layer index `Fin L`) (`Section 4.1`, line 818; `Algorithm 1`, line 895). -/
@[expose] noncomputable def bgssSelectedSet {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (tauG tauPhi : ℝ) (B : ℕ) : Finset (Fin L) :=
  let := Classical.decRel (bgssRankRel gHat)
  (((bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).sort
    (bgssRankRel gHat)).take B).toFinset

/-- Definitional expansion of `bgssSelectedSet`. -/
lemma bgssSelectedSet_def {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (tauG tauPhi : ℝ) (B : ℕ) :
    bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B =
      let := Classical.decRel (bgssRankRel gHat)
      (((bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).sort
        (bgssRankRel gHat)).take B).toFinset := rfl

/-- Every selected layer belongs to `bgssActiveSet` (hence is eligible with `cooldown ℓ = 0`). -/
theorem bgssSelectedSet_subset_active {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (tauG tauPhi : ℝ) (B : ℕ) :
    bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B ⊆
      bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi := by
  classical
  intro ℓ hℓ
  rw [bgssSelectedSet_def, List.mem_toFinset] at hℓ
  exact ((bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).mem_sort
    (bgssRankRel gHat)).mp (List.mem_of_mem_take hℓ)

/-- At most `B` layers are selected (`Algorithm 1`, line 895). -/
theorem card_bgssSelectedSet_le {L : ℕ} (gHat phiHat rhoLNHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (tauG tauPhi : ℝ) (B : ℕ) :
    (bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B).card ≤ B := by
  classical
  rw [bgssSelectedSet_def]
  exact (List.toFinset_card_le _).trans (List.length_take_le B _)

/-- **Top-`B` ranking property (`Section 4.1`, line 818; `Algorithm 1`, line 895)**:
Any selected layer `ℓ₁` has risk score `gHat ℓ₁` at least as large as any unselected active
eligible layer `ℓ₂`. -/
theorem bgssSelectedSet_top_rank {L : ℕ} {gHat phiHat rhoLNHat : Fin L → ℝ}
    {cooldown : Fin L → ℕ} {tauG tauPhi : ℝ} {B : ℕ} {ℓ₁ ℓ₂ : Fin L}
    (h1 : ℓ₁ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B)
    (h2 : ℓ₂ ∈ bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi \
      bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B) :
    gHat ℓ₂ ≤ gHat ℓ₁ := by
  classical
  rw [Finset.mem_sdiff] at h2
  let l := (bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).sort (bgssRankRel gHat)
  have h1_take : ℓ₁ ∈ l.take B := by
    simpa [bgssSelectedSet_def, l] using h1
  have h2_not_take : ℓ₂ ∉ l.take B := by
    simpa [bgssSelectedSet_def, l] using h2.2
  have h2_mem : ℓ₂ ∈ l :=
    ((bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).mem_sort
      (bgssRankRel gHat)).mpr h2.1
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp h1_take
  rw [List.length_take] at hi_len
  have hi_B : i < B := (Nat.lt_min.mp hi_len).1
  have hi_l : i < l.length := (Nat.lt_min.mp hi_len).2
  have hli : l[i] = ℓ₁ := by
    have htake : (l.take B)[i]'(by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hi_B, hi_l⟩) =
        l[i] := List.getElem_take
    exact htake.symm.trans hi_eq
  obtain ⟨j, hj_l, hj_eq⟩ := List.mem_iff_getElem.mp h2_mem
  have hij : i ≤ j := by
    by_contra hnot
    push Not at hnot
    have hj_B : j < B := hnot.trans hi_B
    have hj_take_len : j < (l.take B).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨hj_B, hj_l⟩
    have hj_in : ℓ₂ ∈ l.take B := by
      refine List.mem_iff_getElem.mpr ⟨j, hj_take_len, ?_⟩
      rw [List.getElem_take]
      exact hj_eq
    exact h2_not_take hj_in
  rcases eq_or_lt_of_le hij with rfl | hlt_ij
  · rw [← hli, ← hj_eq]
  · have hpair := (bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).pairwise_sort
      (bgssRankRel gHat)
    have hrel : bgssRankRel gHat l[i] l[j] :=
      (List.pairwise_iff_getElem.mp hpair) i j hi_l hj_l hlt_ij
    rw [hli, hj_eq] at hrel
    rcases hrel with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.ge

/-- One-step BGSS stabilizer update across all `L` layers (`Algorithm 1`, lines 896–910). -/
@[expose] noncomputable def bgssStepEps {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B : ℕ)
    (ℓ : Fin L) : ℝ :=
  if ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B then
    bgssUpdateEps d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax
  else
    eps ℓ

/-- Definitional expansion of `bgssStepEps`. -/
lemma bgssStepEps_def {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B : ℕ) :
    bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin epsMax B =
      fun ℓ ↦
        if ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B then
          bgssUpdateEps d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax
        else
          eps ℓ := rfl

/-- Applied evaluation of `bgssStepEps`. -/
@[simp, grind =]
lemma bgssStepEps_apply {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B : ℕ)
    (ℓ : Fin L) :
    bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin epsMax B ℓ =
      if ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B then
        bgssUpdateEps d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax
      else
        eps ℓ := rfl

/-- One-step BGSS cooldown counter update across all `L` layers (`Algorithm 1`, lines 906–909). -/
@[expose] noncomputable def bgssStepCooldown {L : ℕ} (d : ℕ)
    (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B c : ℕ)
    (ℓ : Fin L) : ℕ :=
  if ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B ∧
      eps ℓ < bgssUpdateEps d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax then
    c
  else
    cooldown ℓ

/-- Definitional expansion of `bgssStepCooldown`. -/
lemma bgssStepCooldown_def {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B c : ℕ) :
    bgssStepCooldown d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin
        epsMax B c =
      fun ℓ ↦
        if ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B ∧
            eps ℓ < bgssUpdateEps d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax then
          c
        else
          cooldown ℓ := rfl

/-- Applied evaluation of `bgssStepCooldown`. -/
@[simp, grind =]
lemma bgssStepCooldown_apply {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B c : ℕ)
    (ℓ : Fin L) :
    bgssStepCooldown d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin
        epsMax B c ℓ =
      if ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B ∧
          eps ℓ < bgssUpdateEps d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax then
        c
      else
        cooldown ℓ := rfl

/-- Global monotonicity of `bgssStepEps` across every layer `ℓ`. -/
theorem bgssStepEps_ge_self {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B : ℕ)
    (ℓ : Fin L) :
    eps ℓ ≤
      bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar
        epsMin epsMax B ℓ := by
  rw [bgssStepEps_apply]
  split_ifs
  · exact bgssUpdateEps_ge_self d (eps ℓ) (vHat ℓ) u rhoStar epsMin epsMax
  · exact le_rfl

/-- Unselected layers keep their stabilizer unchanged (`Section 4.1`, line 843). -/
theorem bgssStepEps_eq_of_not_selected {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B : ℕ)
    {ℓ : Fin L} (hnot : ℓ ∉ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B) :
    bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin epsMax B ℓ =
      eps ℓ := by
  simp [bgssStepEps_apply, hnot]

/-- At most `B` layers modify their stabilizer in a single BGSS step (`Algorithm 1`, line 895). -/
theorem card_bgssStepEps_changed_le {L : ℕ} (d : ℕ) (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ)
    (cooldown : Fin L → ℕ) (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B : ℕ) :
    (Finset.univ.filter fun ℓ : Fin L ↦
      bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar
        epsMin epsMax B ℓ ≠ eps ℓ).card ≤ B := by
  have hsub :
      (Finset.univ.filter fun ℓ : Fin L ↦
        bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar
          epsMin epsMax B ℓ ≠ eps ℓ) ⊆
      bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    by_contra hnot
    exact hℓ.2 (bgssStepEps_eq_of_not_selected d eps gHat phiHat rhoLNHat vHat cooldown u
      tauG tauPhi rhoStar epsMin epsMax B hnot)
  exact (Finset.card_le_card hsub).trans
    (card_bgssSelectedSet_le gHat phiHat rhoLNHat cooldown tauG tauPhi B)

/-- Whenever a layer's stabilizer strictly increases, its cooldown counter is set to `c`
(`Algorithm 1`, lines 906–909). -/
theorem bgssStepCooldown_eq_of_increased {L : ℕ} (d : ℕ)
    (eps gHat phiHat rhoLNHat vHat : Fin L → ℝ) (cooldown : Fin L → ℕ)
    (u tauG tauPhi rhoStar epsMin epsMax : ℝ) (B c : ℕ) {ℓ : Fin L}
    (hinc : eps ℓ <
      bgssStepEps d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar
        epsMin epsMax B ℓ) :
    bgssStepCooldown d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin
      epsMax B c ℓ = c := by
  have hsel : ℓ ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B := by
    by_contra hnot
    rw [bgssStepEps_eq_of_not_selected d eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi
      rhoStar epsMin epsMax B hnot] at hinc
    exact lt_irrefl _ hinc
  simp only [bgssStepEps_apply, hsel, ↓reduceIte] at hinc
  simp only [bgssStepCooldown_apply, hsel, hinc, and_self, ↓reduceIte]

/-- Ascending value comparator with index tie-breaking on `Fin m`. -/
@[expose] def sampleOrderRel {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) : Prop :=
  v i < v j ∨ (v i = v j ∧ i ≤ j)

private lemma sampleOrderRel_iff_bgssRankRel {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    sampleOrderRel v i j ↔ bgssRankRel (fun k ↦ -v k) i j := by
  simp only [sampleOrderRel, bgssRankRel, neg_lt_neg_iff, neg_inj]

/-- Transitivity of `sampleOrderRel`. -/
instance instIsTransSampleOrderRel {m : ℕ} (v : Fin m → ℝ) :
    IsTrans (Fin m) (sampleOrderRel v) where
  trans a b c hab hbc := (sampleOrderRel_iff_bgssRankRel v a c).mpr
    ((instIsTransBgssRankRel _).trans a b c ((sampleOrderRel_iff_bgssRankRel v a b).mp hab)
      ((sampleOrderRel_iff_bgssRankRel v b c).mp hbc))

/-- Antisymmetry of `sampleOrderRel`. -/
instance instAntisymmSampleOrderRel {m : ℕ} (v : Fin m → ℝ) :
    Std.Antisymm (sampleOrderRel v) where
  antisymm a b hab hba := (instAntisymmBgssRankRel _).antisymm a b
    ((sampleOrderRel_iff_bgssRankRel v a b).mp hab) ((sampleOrderRel_iff_bgssRankRel v b a).mp hba)

/-- Totality of `sampleOrderRel`. -/
instance instTotalSampleOrderRel {m : ℕ} (v : Fin m → ℝ) :
    Std.Total (sampleOrderRel v) where
  total a b := ((instTotalBgssRankRel (fun k ↦ -v k)).total a b).imp
    (sampleOrderRel_iff_bgssRankRel v a b).mpr (sampleOrderRel_iff_bgssRankRel v b a).mpr

/-- Order-statistic sample median $\mathrm{median}(\sigma^2(x))$ over a minibatch of `m` examples
(`0` when `m = 0`) (`Appendix`, line 2054). -/
@[expose] noncomputable def sampleMedian {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  let := Classical.decRel (sampleOrderRel v)
  if hm : 0 < m then
    (((Finset.univ : Finset (Fin m)).sort (sampleOrderRel v)).map v)[m / 2]'(by
      simp only [List.length_map, Finset.length_sort, Finset.card_univ, Fintype.card_fin]
      exact Nat.div_lt_self hm (by decide))
  else
    0

/-- Definitional expansion of `sampleMedian`. -/
lemma sampleMedian_def {m : ℕ} (v : Fin m → ℝ) :
    sampleMedian v =
      let := Classical.decRel (sampleOrderRel v)
      if hm : 0 < m then
        (((Finset.univ : Finset (Fin m)).sort (sampleOrderRel v)).map v)[m / 2]'(by
          simp only [List.length_map, Finset.length_sort, Finset.card_univ, Fintype.card_fin]
          exact Nat.div_lt_self hm (by decide))
      else
        0 := rfl

/-- Nonnegativity of `sampleMedian v` whenever `0 ≤ v i` for all `i`. -/
theorem sampleMedian_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ sampleMedian v := by
  classical
  rw [sampleMedian_def]
  dsimp only
  split_ifs with hm
  · rw [List.getElem_map]
    exact hv _
  · exact le_rfl

/-- **Appendix (`\label{alg:eps-bump}`, lines 2042–2061)**:
Minibatch $\varepsilon$-bump policy triggered when `surrogateRhoLN d vTrig eps u < 1`, updating
`eps` monotonically toward the median-variance target inside `[epsMin, epsMax]`. -/
@[expose] noncomputable def epsBumpUpdate {m : ℕ} (d : ℕ) (eps vTrig : ℝ) (v : Fin m → ℝ)
    (u rhoStar epsMin epsMax : ℝ) : ℝ :=
  if surrogateRhoLN d vTrig eps u < 1 then
    bgssUpdateEps d eps (sampleMedian v) u rhoStar epsMin epsMax
  else
    eps

/-- Definitional expansion of `epsBumpUpdate`. -/
lemma epsBumpUpdate_def {m : ℕ} (d : ℕ) (eps vTrig : ℝ) (v : Fin m → ℝ)
    (u rhoStar epsMin epsMax : ℝ) :
    epsBumpUpdate d eps vTrig v u rhoStar epsMin epsMax =
      if surrogateRhoLN d vTrig eps u < 1 then
        bgssUpdateEps d eps (sampleMedian v) u rhoStar epsMin epsMax
      else
        eps := rfl

/-- Applied evaluation of `epsBumpUpdate`. -/
@[simp, grind =]
lemma epsBumpUpdate_apply {m : ℕ} (d : ℕ) (eps vTrig : ℝ) (v : Fin m → ℝ)
    (u rhoStar epsMin epsMax : ℝ) :
    epsBumpUpdate d eps vTrig v u rhoStar epsMin epsMax =
      if surrogateRhoLN d vTrig eps u < 1 then
        bgssUpdateEps d eps (sampleMedian v) u rhoStar epsMin epsMax
      else
        eps := rfl

/-- Monotonicity of `epsBumpUpdate` (`\label{alg:eps-bump}`, line 2056). -/
theorem epsBumpUpdate_ge_self {m : ℕ} (d : ℕ) (eps vTrig : ℝ) (v : Fin m → ℝ)
    (u rhoStar epsMin epsMax : ℝ) :
    eps ≤ epsBumpUpdate d eps vTrig v u rhoStar epsMin epsMax := by
  rw [epsBumpUpdate_apply]
  split_ifs
  · exact bgssUpdateEps_ge_self d eps (sampleMedian v) u rhoStar epsMin epsMax
  · exact le_rfl

/-- Box preservation of `epsBumpUpdate` on `[epsMin, epsMax]`. -/
theorem epsBumpUpdate_mem_Icc {m : ℕ} (d : ℕ) {eps vTrig : ℝ} {v : Fin m → ℝ}
    {u rhoStar epsMin epsMax : ℝ} (heps : eps ∈ Set.Icc epsMin epsMax) :
    epsBumpUpdate d eps vTrig v u rhoStar epsMin epsMax ∈ Set.Icc epsMin epsMax := by
  rw [epsBumpUpdate_apply]
  split_ifs
  · exact bgssUpdateEps_mem_Icc d heps
  · exact heps

/-- When triggered (`surrogateRhoLN d vTrig eps u < 1`) and feasible
(`bgssTargetEps d (sampleMedian v) u rhoStar ≤ epsMax`), `epsBumpUpdate` enforces
`surrogateRhoLN d (sampleMedian v) eps_new u ≤ rhoStar`. -/
theorem surrogateRhoLN_median_epsBumpUpdate_le {m : ℕ} (d : ℕ)
    {eps vTrig : ℝ} {v : Fin m → ℝ} {u rhoStar epsMin epsMax : ℝ}
    (htrig : surrogateRhoLN d vTrig eps u < 1) (hrho : 0 < rhoStar) (hepsMin : 0 < epsMin)
    (hfeas : bgssTargetEps d (sampleMedian v) u rhoStar ≤ epsMax) :
    surrogateRhoLN d (sampleMedian v)
      (epsBumpUpdate d eps vTrig v u rhoStar epsMin epsMax) u ≤ rhoStar := by
  simp only [epsBumpUpdate_apply, htrig, ↓reduceIte]
  exact surrogateRhoLN_bgssUpdateEps_le d hrho hepsMin hfeas

end BGSSControllerAndPolicy

section NonVacuityWitness

/-- Concrete nontrivial two-layer, two-dimensional witness for BGSS selective stabilization:
layer `0` is eligible, active, and selected (`B = 1`), `bgssStepEps` strictly increases `ε_0`,
enforces `surrogateRhoLN ≤ rhoStar`, sets cooldown to `c`, leaves layer `1` unchanged, and
strictly decreases `frozenLayerRiskScore`. -/
theorem exists_nontrivial_bgss_stabilization :
    let γ : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, -1]
    let a_ln : ℝ := 1
    let mEff : ℝ := 1
    let attnCoeff : ℝ := 1
    let normXL : ℝ := 1
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let eps : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let vHat : Fin 2 → ℝ := ![1, 1]
    let gHat : Fin 2 → ℝ := ![2, 3 / 2]
    let phiHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let rhoLNHat : Fin 2 → ℝ := ![1 / 5, 1 / 5]
    let cooldown : Fin 2 → ℕ := ![0, 0]
    let u : ℝ := 1 / 100
    let tauG : ℝ := 1
    let tauPhi : ℝ := 1 / 10
    let rhoStar : ℝ := 1 / 10
    let epsMin : ℝ := 1 / 100
    let epsMax : ℝ := 1
    let B : ℕ := 1
    let c : ℕ := 3
    let epsNext :=
      bgssStepEps 2 eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin epsMax B
    let cdNext :=
      bgssStepCooldown 2 eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin
        epsMax B c
    isBgssEligible (gHat 0) (phiHat 0) (rhoLNHat 0) tauG tauPhi ∧
      (0 : Fin 2) ∈ bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi ∧
      (0 : Fin 2) ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B ∧
      eps 0 < epsNext 0 ∧
      surrogateRhoLN 2 (vHat 0) (epsNext 0) u ≤ rhoStar ∧
      cdNext 0 = c ∧
      epsNext 1 = eps 1 ∧
      cdNext 1 = cooldown 1 ∧
      frozenLayerRiskScore mEff attnCoeff γ x (epsNext 0) a_ln normXL ρ 0 <
        frozenLayerRiskScore mEff attnCoeff γ x (eps 0) a_ln normXL ρ 0 := by
  classical
  dsimp only
  let γ : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := ![1, -1]
  let a_ln : ℝ := 1
  let mEff : ℝ := 1
  let attnCoeff : ℝ := 1
  let normXL : ℝ := 1
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let eps : Fin 2 → ℝ := ![1 / 10, 1 / 10]
  let vHat : Fin 2 → ℝ := ![1, 1]
  let gHat : Fin 2 → ℝ := ![2, 3 / 2]
  let phiHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let rhoLNHat : Fin 2 → ℝ := ![1 / 5, 1 / 5]
  let cooldown : Fin 2 → ℕ := ![0, 0]
  let u : ℝ := 1 / 100
  let tauG : ℝ := 1
  let tauPhi : ℝ := 1 / 10
  let rhoStar : ℝ := 1 / 10
  let epsMin : ℝ := 1 / 100
  let epsMax : ℝ := 1
  let B : ℕ := 1
  let c : ℕ := 3
  let epsNext :=
    bgssStepEps 2 eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin epsMax B
  let cdNext :=
    bgssStepCooldown 2 eps gHat phiHat rhoLNHat vHat cooldown u tauG tauPhi rhoStar epsMin
      epsMax B c
  have helig0 : isBgssEligible (gHat 0) (phiHat 0) (rhoLNHat 0) tauG tauPhi := by
    rw [isBgssEligible_apply]
    norm_num [gHat, phiHat, rhoLNHat, tauG, tauPhi]
  have helig1 : isBgssEligible (gHat 1) (phiHat 1) (rhoLNHat 1) tauG tauPhi := by
    rw [isBgssEligible_apply]
    norm_num [gHat, phiHat, rhoLNHat, tauG, tauPhi]
  have hact0 : (0 : Fin 2) ∈ bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi := by
    rw [mem_bgssActiveSet]
    exact ⟨helig0, by simp [cooldown]⟩
  have hact1 : (1 : Fin 2) ∈ bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi := by
    rw [mem_bgssActiveSet]
    exact ⟨helig1, by simp [cooldown]⟩
  have hsel_nonempty :
      (bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B).Nonempty := by
    let l := (bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).sort (bgssRankRel gHat)
    have hcard : 0 < (bgssActiveSet gHat phiHat rhoLNHat cooldown tauG tauPhi).card :=
      Finset.card_pos.mpr ⟨0, hact0⟩
    have hlen : 0 < l.length := by
      simpa [l] using hcard
    have htake_len : 0 < (l.take B).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨by decide, hlen⟩
    refine ⟨(l.take B)[0], ?_⟩
    rw [bgssSelectedSet_def, List.mem_toFinset]
    exact List.getElem_mem htake_len
  have hsel0 : (0 : Fin 2) ∈ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B := by
    obtain ⟨ℓ, hℓ⟩ := hsel_nonempty
    fin_cases ℓ
    · exact hℓ
    · by_contra hnot0
      have hrank := bgssSelectedSet_top_rank hℓ
        (Finset.mem_sdiff.mpr ⟨hact0, hnot0⟩)
      norm_num [gHat] at hrank
  have hnot_sel1 : (1 : Fin 2) ∉ bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B := by
    intro hsel1
    have hcard := card_bgssSelectedSet_le gHat phiHat rhoLNHat cooldown tauG tauPhi B
    have hpair : ({0, 1} : Finset (Fin 2)) ⊆
        bgssSelectedSet gHat phiHat rhoLNHat cooldown tauG tauPhi B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hsel0
      · exact hsel1
    have htwo : ({0, 1} : Finset (Fin 2)).card ≤ B :=
      (Finset.card_le_card hpair).trans hcard
    norm_num [B] at htwo
  have heps0_val : epsNext 0 = 1 / 5 := by
    dsimp only [epsNext]
    simp only [bgssStepEps_apply, hsel0, ↓reduceIte, bgssUpdateEps_apply, bgssCandEps_apply,
      bgssTargetEps_apply, clipReal_apply]
    norm_num [eps, vHat, u, rhoStar, epsMin, epsMax]
  have heps0_inc : eps 0 < epsNext 0 := by
    rw [heps0_val]
    norm_num [eps]
  have hrho0 : surrogateRhoLN 2 (vHat 0) (epsNext 0) u ≤ rhoStar := by
    rw [heps0_val, surrogateRhoLN_apply, rhoLN_def]
    norm_num [vHat, u, rhoStar]
  have hcd0 : cdNext 0 = c := by
    refine bgssStepCooldown_eq_of_increased 2 eps gHat phiHat rhoLNHat vHat cooldown u
      tauG tauPhi rhoStar epsMin epsMax B c ?_
    exact heps0_inc
  have heps1 : epsNext 1 = eps 1 :=
    bgssStepEps_eq_of_not_selected 2 eps gHat phiHat rhoLNHat vHat cooldown u
      tauG tauPhi rhoStar epsMin epsMax B hnot_sel1
  have hcd1 : cdNext 1 = cooldown 1 := by
    dsimp only [cdNext]
    simp only [bgssStepCooldown_apply, hnot_sel1, false_and, ↓reduceIte]
  have hdiag : diagL2Norm γ = 1 := by
    have hmat : Matrix.diagonal γ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [γ, Matrix.diagonal]
    rw [diagL2Norm_def, hmat, Matrix.l2OpNorm_one]
  have hnorm_x : ‖WithLp.toLp 2 x‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  have hpos_gx : 0 < diagL2Norm γ * ‖WithLp.toLp 2 x‖ := by
    rw [hdiag, hnorm_x, one_mul]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hρ_nonneg : ∀ k : Fin 2, 0 ≤ ρ k := by
    intro k
    fin_cases k <;> norm_num [ρ]
  have hstrict_score :
      frozenLayerRiskScore mEff attnCoeff γ x (epsNext 0) a_ln normXL ρ 0 <
        frozenLayerRiskScore mEff attnCoeff γ x (eps 0) a_ln normXL ρ 0 := by
    have heps0_pos : (0 : ℝ) < eps 0 := by norm_num [eps]
    have hepsNext0_pos : (0 : ℝ) < epsNext 0 := lt_trans heps0_pos heps0_inc
    exact strictAntiOn_frozenLayerRiskScore mEff attnCoeff γ x
      (by norm_num [a_ln]) hpos_gx (by norm_num [normXL]) hρ_nonneg 0
      heps0_pos hepsNext0_pos heps0_inc
  exact ⟨helig0, hact0, hsel0, heps0_inc, hrho0, hcd0, heps1, hcd1, hstrict_score⟩

end NonVacuityWitness

end Papers.arxiv_2510_21770
