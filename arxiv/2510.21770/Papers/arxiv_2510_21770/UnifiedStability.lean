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

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Papers.arxiv_2510_21770.NormsAndResidual
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Effective Remainder Closure and Unified Forward Stability

Closure of first-order floating-point remainder bounds across finite kernel families, downstream
residual amplification factors, linearized multi-layer error recursion bounds, and the unified
forward stability theorem for $L$-layer residual Transformer networks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_21770.effRemainderClosure`: finite-sum closure of first-order local error
  bounds $\|\Delta_{\ell,r}\| \le u b_{\ell,r} + O(u^2)$ (`Lemma` `\label{lem:eff-closure}`).
- `Papers.arxiv_2510_21770.attnFragilityCoeff`,
  `Papers.arxiv_2510_21770.localFragilityMag`: attention-side fragility coefficient $A_\ell$ and
  total local fragility magnitude $M_\ell = M^{\mathrm{eff}}_\ell + A_\ell + M^{\mathrm{LN}}_\ell$.
- `Papers.arxiv_2510_21770.downstreamTransport`,
  `Papers.arxiv_2510_21770.residual_error_recursion_bound`: downstream residual transport factor
  $\prod_{k=\ell+1}^L (1 + \rho_k)$ and linearized multi-layer perturbation bound without any
  small-gain restriction (`Appendix A.6`, Steps 1 & 3).
- `Papers.arxiv_2510_21770.unified_forward_stability`: layer-wise unified relative output
  error bound (`Theorem 5`).
- `Papers.arxiv_2510_21770.exists_nontrivial_unified_stability`: non-vacuity witness on a
  two-layer, two-dimensional residual network with nonzero Jacobians and kernel coefficients.

## Source correspondence

- `camera_ready.tex` (`arXiv:2510.21770v2`):
  - Section 3.5 (`\label{subsec:unified}`, lines 441–520): `attnFragilityCoeff`,
    `localFragilityMag`, and Theorem 5 (`\label{thm:unified}`, `unified_forward_stability`).
  - Lemma (`\label{lem:eff-closure}`, lines 1427–1471): `effRemainderClosure`.
  - Appendix A.6 (`\label{app:unified-proof}`, lines 2063–2164):
    `residual_error_recursion_bound` and proof of `unified_forward_stability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21770

open scoped Topology Filter

section RemainderClosure

/-- **Lemma (`lem:eff-closure`, Closure of local first-order coefficients)**:
If each kernel `r ∈ R` in a finite index set satisfies a first-order perturbation bound
`‖Δ r u‖ ≤ u * b r + |rem_r u|` with `rem_r u = O(u^2)` as `u → 0⁺`, then the summed perturbation
`∑ r ∈ R, Δ r u` satisfies the analogous bound with coefficient `∑ r ∈ R, b r`. -/
theorem effRemainderClosure {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (R : Finset ι) (Δ : ι → ℝ → E) (b : ι → ℝ)
    (hΔ : ∀ r ∈ R, ∃ rem_r : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ r u‖ ≤ u * b r + |rem_r u|) ∧
      rem_r =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2) :
    ∃ rem_tot : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖∑ r ∈ R, Δ r u‖ ≤ u * (∑ r ∈ R, b r) + |rem_tot u|) ∧
      rem_tot =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
  classical
  choose rem hrem_bound hrem_o using hΔ
  let term : ι → ℝ → ℝ := fun r u ↦ if hr : r ∈ R then |rem r hr u| else 0
  refine ⟨fun u ↦ ∑ r ∈ R, term r u, ?_, ?_⟩
  · intro u hu
    have hterm_eq : ∀ r (hr : r ∈ R), term r u = |rem r hr u| := by
      intro r hr
      dsimp [term]
      split_ifs
      rfl
    have hnonneg : 0 ≤ ∑ r ∈ R, term r u := by
      refine Finset.sum_nonneg fun r hr ↦ ?_
      rw [hterm_eq r hr]
      exact abs_nonneg _
    rw [abs_of_nonneg hnonneg, Finset.mul_sum]
    calc
      ‖∑ r ∈ R, Δ r u‖ ≤ ∑ r ∈ R, ‖Δ r u‖ := norm_sum_le R fun r ↦ Δ r u
      _ ≤ ∑ r ∈ R, (u * b r + term r u) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [hterm_eq r hr]
        exact hrem_bound r hr u hu
      _ = (∑ r ∈ R, u * b r) + ∑ r ∈ R, term r u := Finset.sum_add_distrib
  · have hsum : (∑ r ∈ R, term r) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      refine Asymptotics.IsBigO.sum fun r hr ↦ ?_
      have hcongr : term r = fun u ↦ |rem r hr u| := by
        ext u
        dsimp [term]
        split_ifs
        rfl
      rw [hcongr]
      exact (hrem_o r hr).abs_left
    have heq : (fun u ↦ ∑ r ∈ R, term r u) = ∑ r ∈ R, term r := by
      ext u
      simp
    rw [heq]
    exact hsum

end RemainderClosure

section LocalFragilityAndTransport

/-- Exact attention-side first-order fragility coefficient `A_ℓ` (`eq:attn-contrib`). -/
@[expose] def attnFragilityCoeff
    (c_smx kappa_smx c_gemm chi_score c'_gemm normP opNormV : ℝ) : ℝ :=
  (c_smx + kappa_smx + c_gemm * chi_score + c'_gemm) * normP * opNormV

/-- Definitional expansion of `attnFragilityCoeff`. -/
theorem attnFragilityCoeff_def :
    attnFragilityCoeff = fun c_smx kappa_smx c_gemm chi_score c'_gemm normP opNormV ↦
      (c_smx + kappa_smx + c_gemm * chi_score + c'_gemm) * normP * opNormV := rfl

/-- Applied evaluation of `attnFragilityCoeff`. -/
@[simp]
theorem attnFragilityCoeff_apply
    (c_smx kappa_smx c_gemm chi_score c'_gemm normP opNormV : ℝ) :
    attnFragilityCoeff c_smx kappa_smx c_gemm chi_score c'_gemm normP opNormV =
      (c_smx + kappa_smx + c_gemm * chi_score + c'_gemm) * normP * opNormV := rfl

/-- Nonnegativity of `attnFragilityCoeff` when all constituent constants and norms are
nonnegative. -/
theorem attnFragilityCoeff_nonneg
    {c_smx kappa_smx c_gemm chi_score c'_gemm normP opNormV : ℝ}
    (hc_smx : 0 ≤ c_smx) (hkappa : 0 ≤ kappa_smx) (hc_gemm : 0 ≤ c_gemm)
    (hchi : 0 ≤ chi_score) (hc'_gemm : 0 ≤ c'_gemm) (hP : 0 ≤ normP) (hV : 0 ≤ opNormV) :
    0 ≤ attnFragilityCoeff c_smx kappa_smx c_gemm chi_score c'_gemm normP opNormV := by
  rw [attnFragilityCoeff_apply]
  have h1 : 0 ≤ c_smx + kappa_smx + c_gemm * chi_score + c'_gemm := by positivity
  exact mul_nonneg (mul_nonneg h1 hP) hV

/-- Total local fragility magnitude `M_ℓ := M^{eff}_ℓ + A_ℓ + M^{LN}_ℓ` (`eq:local-coeff`). -/
@[expose] def localFragilityMag (mEff attnCoeff mLN : ℝ) : ℝ :=
  mEff + attnCoeff + mLN

/-- Definitional expansion of `localFragilityMag`. -/
theorem localFragilityMag_def :
    localFragilityMag = fun mEff attnCoeff mLN ↦ mEff + attnCoeff + mLN := rfl

/-- Applied evaluation of `localFragilityMag`. -/
@[simp]
theorem localFragilityMag_apply (mEff attnCoeff mLN : ℝ) :
    localFragilityMag mEff attnCoeff mLN = mEff + attnCoeff + mLN := rfl

/-- Nonnegativity of `localFragilityMag` when all three component magnitudes are nonnegative. -/
theorem localFragilityMag_nonneg {mEff attnCoeff mLN : ℝ}
    (hmEff : 0 ≤ mEff) (hattn : 0 ≤ attnCoeff) (hmLN : 0 ≤ mLN) :
    0 ≤ localFragilityMag mEff attnCoeff mLN := by
  rw [localFragilityMag_apply]
  linarith

/-- Downstream residual transport factor `∏_{k > ℓ} (1 + ρ_k)` across subsequent residual
blocks (`eq:unified`, `Appendix A.6 Step 3`). -/
@[expose] def downstreamTransport {L : ℕ} (ρ : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  ∏ k ∈ Finset.Ioi ℓ, (1 + ρ k)

/-- Definitional expansion of `downstreamTransport`. -/
theorem downstreamTransport_def {L : ℕ} :
    (downstreamTransport : (Fin L → ℝ) → Fin L → ℝ) =
      fun ρ ℓ ↦ ∏ k ∈ Finset.Ioi ℓ, (1 + ρ k) := rfl

/-- Applied evaluation of `downstreamTransport`. -/
@[simp]
theorem downstreamTransport_apply {L : ℕ} (ρ : Fin L → ℝ) (ℓ : Fin L) :
    downstreamTransport ρ ℓ = ∏ k ∈ Finset.Ioi ℓ, (1 + ρ k) := rfl

/-- Each downstream residual transport factor is nonnegative when `ρ k ≥ 0` for all `k`. -/
theorem downstreamTransport_nonneg {L : ℕ} {ρ : Fin L → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (ℓ : Fin L) :
    0 ≤ downstreamTransport ρ ℓ := by
  rw [downstreamTransport_apply]
  exact Finset.prod_nonneg fun k _ ↦ by linarith [hρ k]

/-- At the final layer `Fin.last L`, there are no downstream blocks, so `downstreamTransport`
equals `1`. -/
theorem downstreamTransport_last {L : ℕ} (ρ : Fin (L + 1) → ℝ) :
    downstreamTransport ρ (Fin.last L) = 1 := by
  rw [downstreamTransport_apply]
  have hempty : Finset.Ioi (Fin.last L) = ∅ := by
    ext k
    simp [Fin.le_last]
  rw [hempty, Finset.prod_empty]

/-- Splitting off the final block `Fin.last L` from `downstreamTransport ρ ℓ.castSucc`. -/
theorem downstreamTransport_castSucc {L : ℕ} (ρ : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    downstreamTransport ρ ℓ.castSucc =
      (1 + ρ (Fin.last L)) * downstreamTransport (fun k ↦ ρ k.castSucc) ℓ := by
  rw [downstreamTransport_apply, downstreamTransport_apply]
  have hmem : Fin.last L ∈ Finset.Ioi ℓ.castSucc := by
    simp [Fin.castSucc_lt_last]
  have herase :
      (Finset.Ioi ℓ.castSucc).erase (Fin.last L) =
        (Finset.Ioi ℓ).map Fin.castSuccEmb := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro j
      simp
  rw [← Finset.mul_prod_erase (Finset.Ioi ℓ.castSucc) (fun k ↦ 1 + ρ k) hmem,
    herase, Finset.prod_map]
  rfl

/-- **Linearized residual recursion bound (`Appendix A.6`, Steps 1 & 3)**:
For an `L`-layer residual error sequence satisfying `E 0 = 0` and
`E (ℓ + 1) = (I + F_ℓ) E_ℓ + Δ_ℓ + r_ℓ` with `‖F_ℓ‖₂ ≤ ρ_ℓ`, the final error norm is bounded by
`∑ ℓ, (‖Δ_ℓ‖ + ‖r_ℓ‖) * ∏_{k > ℓ} (1 + ρ_k)` without any small-gain restriction on `ρ_ℓ`. -/
theorem residual_error_recursion_bound {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {L : ℕ} (F : Fin L → Matrix d d ℝ) (ρ : Fin L → ℝ),
      (∀ k, 0 ≤ ρ k) →
      (∀ k, Matrix.l2OpNorm (F k) ≤ ρ k) →
      ∀ (Δ r : Fin L → EuclideanSpace ℝ d) (E : Fin (L + 1) → EuclideanSpace ℝ d),
        E 0 = 0 →
        (∀ ℓ : Fin L,
          E ℓ.succ = Matrix.toEuclideanRectCLM (1 + F ℓ) (E ℓ.castSucc) + Δ ℓ + r ℓ) →
        ‖E (Fin.last L)‖ ≤ ∑ ℓ : Fin L, (‖Δ ℓ‖ + ‖r ℓ‖) * downstreamTransport ρ ℓ
  | 0, _, _, _, _, _, _, E, hE0, _ => by
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, hE0, norm_zero]
    simp
  | L + 1, F, ρ, hρ, hF, Δ, r, E, hE0, hrec => by
    have hstep := hrec (Fin.last L)
    rw [Fin.succ_last] at hstep
    have hlin :
        ‖Matrix.toEuclideanRectCLM (1 + F (Fin.last L)) (E (Fin.last L).castSucc)‖ ≤
          (1 + ρ (Fin.last L)) * ‖E (Fin.last L).castSucc‖ := by
      have hop := (Matrix.toEuclideanRectCLM (1 + F (Fin.last L))).le_opNorm
        (E (Fin.last L).castSucc)
      rw [← Matrix.l2OpNorm_def] at hop
      have h1F : Matrix.l2OpNorm (1 + F (Fin.last L)) ≤ 1 + ρ (Fin.last L) :=
        (l2OpNorm_one_add_le (F (Fin.last L))).trans (by linarith [hF (Fin.last L)])
      exact hop.trans (mul_le_mul_of_nonneg_right h1F (norm_nonneg _))
    have hih := residual_error_recursion_bound
      (fun k : Fin L ↦ F k.castSucc)
      (fun k : Fin L ↦ ρ k.castSucc)
      (fun k ↦ hρ k.castSucc)
      (fun k ↦ hF k.castSucc)
      (fun k : Fin L ↦ Δ k.castSucc)
      (fun k : Fin L ↦ r k.castSucc)
      (fun j : Fin (L + 1) ↦ E j.castSucc)
      (by simpa [Fin.castSucc_zero] using hE0)
      (fun ℓ : Fin L ↦ by
        have h := hrec ℓ.castSucc
        simpa [Fin.castSucc_succ] using h)
    have h1ρ_nonneg : 0 ≤ 1 + ρ (Fin.last L) := by linarith [hρ (Fin.last L)]
    have hprod_sum :
        (1 + ρ (Fin.last L)) *
            ∑ ℓ : Fin L, (‖Δ ℓ.castSucc‖ + ‖r ℓ.castSucc‖) *
              downstreamTransport (fun k : Fin L ↦ ρ k.castSucc) ℓ =
          ∑ ℓ : Fin L, (‖Δ ℓ.castSucc‖ + ‖r ℓ.castSucc‖) *
            downstreamTransport ρ ℓ.castSucc := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [downstreamTransport_castSucc]
      ring
    calc
      ‖E (Fin.last (L + 1))‖
          = ‖Matrix.toEuclideanRectCLM (1 + F (Fin.last L)) (E (Fin.last L).castSucc) +
              Δ (Fin.last L) + r (Fin.last L)‖ := by rw [hstep]
      _ ≤ ‖Matrix.toEuclideanRectCLM (1 + F (Fin.last L)) (E (Fin.last L).castSucc) +
              Δ (Fin.last L)‖ + ‖r (Fin.last L)‖ := norm_add_le _ _
      _ ≤ ‖Matrix.toEuclideanRectCLM (1 + F (Fin.last L)) (E (Fin.last L).castSucc)‖ +
              ‖Δ (Fin.last L)‖ + ‖r (Fin.last L)‖ := by
        linarith [norm_add_le
          (Matrix.toEuclideanRectCLM (1 + F (Fin.last L)) (E (Fin.last L).castSucc))
          (Δ (Fin.last L))]
      _ ≤ (1 + ρ (Fin.last L)) * ‖E (Fin.last L).castSucc‖ +
              (‖Δ (Fin.last L)‖ + ‖r (Fin.last L)‖) := by linarith
      _ ≤ (1 + ρ (Fin.last L)) *
              (∑ ℓ : Fin L, (‖Δ ℓ.castSucc‖ + ‖r ℓ.castSucc‖) *
                downstreamTransport (fun k : Fin L ↦ ρ k.castSucc) ℓ) +
              (‖Δ (Fin.last L)‖ + ‖r (Fin.last L)‖) * downstreamTransport ρ (Fin.last L) := by
        rw [downstreamTransport_last, mul_one]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hih h1ρ_nonneg) _
      _ = (∑ ℓ : Fin L, (‖Δ ℓ.castSucc‖ + ‖r ℓ.castSucc‖) *
              downstreamTransport ρ ℓ.castSucc) +
            (‖Δ (Fin.last L)‖ + ‖r (Fin.last L)‖) * downstreamTransport ρ (Fin.last L) := by
        rw [hprod_sum]
      _ = ∑ ℓ : Fin (L + 1), (‖Δ ℓ‖ + ‖r ℓ‖) * downstreamTransport ρ ℓ :=
        (Fin.sum_univ_castSucc
          (fun ℓ : Fin (L + 1) ↦ (‖Δ ℓ‖ + ‖r ℓ‖) * downstreamTransport ρ ℓ)).symm

end LocalFragilityAndTransport

section UnifiedForwardStability

/-- **Theorem 5 (`thm:unified`, Unified forward stability)**:
For an `L`-layer residual network with exact final output `X_L` (`‖X_L‖ > 0`), residual Jacobian
bounds `‖F_ℓ‖₂ ≤ ρ_ℓ`, and layer-wise first-order error bounds for the non-attention/non-LN
kernels (`b_{ℓ,r}`), attention (`A_ℓ`), and LayerNorm (`M^{LN}_ℓ`), the relative output mismatch
satisfies
`‖X_tilde u (Fin.last L) - X_L‖ / ‖X_L‖ ≤ u * ∑ ℓ, (M_ℓ / ‖X_L‖) * ∏_{k > ℓ} (1 + ρ_k) + O(u^2)`
as `u → 0⁺`, where `M_ℓ = localFragilityMag (∑ r ∈ R_ℓ, b_{ℓ,r}) A_ℓ M^{LN}_ℓ`. -/
theorem unified_forward_stability {d : Type*} [Fintype d] [DecidableEq d] {ι : Type*}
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
          u * ∑ ℓ : Fin L, (M ℓ / ‖X_L‖) * downstreamTransport ρ ℓ + |rem u|) ∧
      rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
  intro M_eff M
  have heff_exists : ∀ ℓ : Fin L, ∃ rem_e : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_eff ℓ u‖ ≤ u * M_eff ℓ + |rem_e u|) ∧
      rem_e =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
    intro ℓ
    obtain ⟨rem_e, hb, ho⟩ := effRemainderClosure (R ℓ) (Δ_ker ℓ) (b ℓ) (hΔ_ker ℓ)
    refine ⟨rem_e, fun u hu ↦ ?_, ho⟩
    rw [hΔ_eff ℓ u]
    exact hb u hu
  choose rem_eff hrem_eff_bound hrem_eff_o using heff_exists
  choose rem_attn hrem_attn_bound hrem_attn_o using hΔ_attn
  choose rem_LN hrem_LN_bound hrem_LN_o using hΔ_LN
  let rem_layer : Fin L → ℝ → ℝ := fun ℓ u ↦
    |rem_eff ℓ u| + |rem_attn ℓ u| + |rem_LN ℓ u| + ‖r_higher ℓ u‖
  let rem : ℝ → ℝ := fun u ↦
    (∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ) / ‖X_L‖
  refine ⟨rem, ?_, ?_⟩
  · intro u hu
    have hrem_nonneg : 0 ≤ rem u := by
      refine div_nonneg ?_ hXL.le
      refine Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg ?_ (downstreamTransport_nonneg hρ ℓ)
      dsimp [rem_layer]
      positivity
    rw [abs_of_nonneg hrem_nonneg]
    have hrec_bound := residual_error_recursion_bound F ρ hρ hF
      (fun ℓ ↦ Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u)
      (fun ℓ ↦ r_higher ℓ u)
      (fun j ↦ X_tilde u j - X_exact j)
      (hE0 u hu)
      (hrec u hu)
    rw [hXL_eq] at hrec_bound
    have hlayer_bound : ∀ ℓ : Fin L,
        (‖Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u‖ + ‖r_higher ℓ u‖) * downstreamTransport ρ ℓ ≤
          u * (M ℓ * downstreamTransport ρ ℓ) + rem_layer ℓ u * downstreamTransport ρ ℓ := by
      intro ℓ
      have hΔ_sum : ‖Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u‖ ≤
          u * M ℓ + (|rem_eff ℓ u| + |rem_attn ℓ u| + |rem_LN ℓ u|) := by
        calc
          ‖Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u‖
              ≤ ‖Δ_eff ℓ u + Δ_attn ℓ u‖ + ‖Δ_LN ℓ u‖ := norm_add_le _ _
          _ ≤ ‖Δ_eff ℓ u‖ + ‖Δ_attn ℓ u‖ + ‖Δ_LN ℓ u‖ := by
            linarith [norm_add_le (Δ_eff ℓ u) (Δ_attn ℓ u)]
          _ ≤ (u * M_eff ℓ + |rem_eff ℓ u|) + (u * A ℓ + |rem_attn ℓ u|) +
                (u * M_LN ℓ + |rem_LN ℓ u|) := by
            linarith [hrem_eff_bound ℓ u hu, hrem_attn_bound ℓ u hu, hrem_LN_bound ℓ u hu]
          _ = u * M ℓ + (|rem_eff ℓ u| + |rem_attn ℓ u| + |rem_LN ℓ u|) := by
            dsimp [M]
            ring
      have htot : ‖Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u‖ + ‖r_higher ℓ u‖ ≤
          u * M ℓ + rem_layer ℓ u := by
        dsimp [rem_layer]
        linarith
      calc
        (‖Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u‖ + ‖r_higher ℓ u‖) * downstreamTransport ρ ℓ
            ≤ (u * M ℓ + rem_layer ℓ u) * downstreamTransport ρ ℓ :=
          mul_le_mul_of_nonneg_right htot (downstreamTransport_nonneg hρ ℓ)
        _ = u * (M ℓ * downstreamTransport ρ ℓ) + rem_layer ℓ u * downstreamTransport ρ ℓ := by
          ring
    have hsum_bound :
        ‖X_tilde u (Fin.last L) - X_L‖ ≤
          u * (∑ ℓ : Fin L, M ℓ * downstreamTransport ρ ℓ) +
            ∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ := by
      calc
        ‖X_tilde u (Fin.last L) - X_L‖
            ≤ ∑ ℓ : Fin L,
                (‖Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u‖ + ‖r_higher ℓ u‖) *
                  downstreamTransport ρ ℓ := hrec_bound
        _ ≤ ∑ ℓ : Fin L,
              (u * (M ℓ * downstreamTransport ρ ℓ) + rem_layer ℓ u * downstreamTransport ρ ℓ) :=
          Finset.sum_le_sum fun ℓ _ ↦ hlayer_bound ℓ
        _ = (∑ ℓ : Fin L, u * (M ℓ * downstreamTransport ρ ℓ)) +
              ∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ := Finset.sum_add_distrib
        _ = u * (∑ ℓ : Fin L, M ℓ * downstreamTransport ρ ℓ) +
              ∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ := by
          rw [← Finset.mul_sum]
    calc
      ‖X_tilde u (Fin.last L) - X_L‖ / ‖X_L‖
          ≤ (u * (∑ ℓ : Fin L, M ℓ * downstreamTransport ρ ℓ) +
              ∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ) / ‖X_L‖ :=
        div_le_div_of_nonneg_right hsum_bound hXL.le
      _ = u * ∑ ℓ : Fin L, (M ℓ / ‖X_L‖) * downstreamTransport ρ ℓ + rem u := by
        dsimp [rem]
        rw [add_div, mul_div_assoc, Finset.sum_div]
        congr 2
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
  · have hrem_eq :
        rem = fun u ↦
          ‖X_L‖⁻¹ * ∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ := by
      ext u
      dsimp [rem]
      rw [div_eq_inv_mul]
    rw [hrem_eq]
    refine Asymptotics.IsBigO.const_mul_left ?_ ‖X_L‖⁻¹
    have hsum :
        (∑ ℓ : Fin L, fun u ↦ rem_layer ℓ u * downstreamTransport ρ ℓ) =O[𝓝[≥] (0 : ℝ)]
          fun u ↦ u ^ 2 := by
      refine Asymptotics.IsBigO.sum fun ℓ _ ↦ ?_
      have hterm :
          (fun u ↦ downstreamTransport ρ ℓ * rem_layer ℓ u) =O[𝓝[≥] (0 : ℝ)]
            fun u ↦ u ^ 2 :=
        ((((hrem_eff_o ℓ).abs_left.add (hrem_attn_o ℓ).abs_left).add
          (hrem_LN_o ℓ).abs_left).add (hr_higher ℓ).norm_left).const_mul_left
          (downstreamTransport ρ ℓ)
      have hcomm :
          (fun u ↦ rem_layer ℓ u * downstreamTransport ρ ℓ) =
            fun u ↦ downstreamTransport ρ ℓ * rem_layer ℓ u := by
        ext u
        ring
      rwa [hcomm]
    have heq :
        (fun u ↦ ∑ ℓ : Fin L, rem_layer ℓ u * downstreamTransport ρ ℓ) =
          ∑ ℓ : Fin L, fun u ↦ rem_layer ℓ u * downstreamTransport ρ ℓ := by
      ext u
      simp
    rw [heq]
    exact hsum

private noncomputable def witnessErrorSeq
    (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (Δ_eff Δ_attn Δ_LN r_higher : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ =>
      Matrix.toEuclideanRectCLM (1 + F 0) 0 + (Δ_eff 0 u + Δ_attn 0 u + Δ_LN 0 u) + r_higher 0 u
  | ⟨2, _⟩ =>
      let e1 :=
        Matrix.toEuclideanRectCLM (1 + F 0) 0 + (Δ_eff 0 u + Δ_attn 0 u + Δ_LN 0 u) + r_higher 0 u
      Matrix.toEuclideanRectCLM (1 + F 1) e1 + (Δ_eff 1 u + Δ_attn 1 u + Δ_LN 1 u) + r_higher 1 u

/-- Concrete non-vacuity witness for `unified_forward_stability` with `L = 2`, `d = 2`,
nonzero residual Jacobians `F`, nonzero local coefficients `M_eff`, `A`, `M_LN`, and
`‖X_L‖ = 1`. -/
theorem exists_nontrivial_unified_stability :
    ∃ (X_L : EuclideanSpace ℝ (Fin 2))
      (X_tilde : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (X_exact : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (ρ : Fin 2 → ℝ)
      (R : Fin 2 → Finset (Fin 1))
      (Δ_ker : Fin 2 → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2))
      (b : Fin 2 → Fin 1 → ℝ)
      (Δ_attn : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (A : Fin 2 → ℝ)
      (Δ_LN : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (M_LN : Fin 2 → ℝ)
      (rem : ℝ → ℝ),
      ‖X_L‖ = 1 ∧
      X_exact (Fin.last 2) = X_L ∧
      (∀ u, 0 ≤ u → X_tilde u 0 - X_exact 0 = 0) ∧
      (∀ u, 0 ≤ u → ∀ ℓ : Fin 2,
        X_tilde u ℓ.succ - X_exact ℓ.succ =
          Matrix.toEuclideanRectCLM (1 + F ℓ) (X_tilde u ℓ.castSucc - X_exact ℓ.castSucc) +
            ((∑ r ∈ R ℓ, Δ_ker ℓ r u) + Δ_attn ℓ u + Δ_LN ℓ u) +
            EuclideanSpace.single 0 (u ^ 2)) ∧
      (∀ ℓ : Fin 2, F ℓ ≠ 0 ∧ A ℓ ≠ 0 ∧ M_LN ℓ ≠ 0 ∧ (∑ r ∈ R ℓ, b ℓ r) ≠ 0) ∧
      (∀ u, 0 ≤ u →
        ‖X_tilde u (Fin.last 2) - X_L‖ / ‖X_L‖ ≤
          u * ∑ ℓ : Fin 2,
            (localFragilityMag (∑ r ∈ R ℓ, b ℓ r) (A ℓ) (M_LN ℓ) / ‖X_L‖) *
              downstreamTransport ρ ℓ + |rem u|) ∧
      rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
  let X_L : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hXL_norm : ‖X_L‖ = 1 := by simp [X_L]
  let X_exact : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ X_L
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.single 0 1 (1 / 2)
  let ρ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let R : Fin 2 → Finset (Fin 1) := fun _ ↦ Finset.univ
  let Δ_ker : Fin 2 → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ u ↦ EuclideanSpace.single 0 u
  let b : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let Δ_eff : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun ℓ u ↦ ∑ r ∈ R ℓ, Δ_ker ℓ r u
  let Δ_attn : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ u ↦ EuclideanSpace.single 0 (2 * u)
  let A : Fin 2 → ℝ := fun _ ↦ 2
  let Δ_LN : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ u ↦ EuclideanSpace.single 0 (3 * u)
  let M_LN : Fin 2 → ℝ := fun _ ↦ 3
  let r_higher : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ u ↦ EuclideanSpace.single 0 (u ^ 2)
  let E_seq := witnessErrorSeq F Δ_eff Δ_attn Δ_LN r_higher
  let X_tilde : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun u j ↦ X_exact j + E_seq u j
  have hF_ne : ∀ ℓ : Fin 2, F ℓ ≠ 0 := by
    intro ℓ h0
    have := congr_fun (congr_fun h0 0) 1
    simp [F] at this
  have hF_norm : ∀ ℓ : Fin 2, Matrix.l2OpNorm (F ℓ) ≤ ρ ℓ := by
    intro ℓ
    dsimp [F, ρ]
    simp
  have hΔ_ker : ∀ ℓ : Fin 2, ∀ r ∈ R ℓ, ∃ rem_r : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_ker ℓ r u‖ ≤ u * b ℓ r + |rem_r u|) ∧
      rem_r =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
    intro ℓ r _
    refine ⟨fun _ ↦ 0, fun u hu ↦ ?_,
      Asymptotics.isBigO_zero (fun u : ℝ ↦ u ^ 2) (𝓝[≥] (0 : ℝ))⟩
    simp [Δ_ker, b, abs_of_nonneg hu]
  have hΔ_attn : ∀ ℓ : Fin 2, ∃ rem_a : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_attn ℓ u‖ ≤ u * A ℓ + |rem_a u|) ∧
      rem_a =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
    intro ℓ
    refine ⟨fun _ ↦ 0, fun u hu ↦ ?_,
      Asymptotics.isBigO_zero (fun u : ℝ ↦ u ^ 2) (𝓝[≥] (0 : ℝ))⟩
    simp [Δ_attn, A, abs_of_nonneg hu]
    linarith
  have hΔ_LN : ∀ ℓ : Fin 2, ∃ rem_l : ℝ → ℝ,
      (∀ u, 0 ≤ u → ‖Δ_LN ℓ u‖ ≤ u * M_LN ℓ + |rem_l u|) ∧
      rem_l =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
    intro ℓ
    refine ⟨fun _ ↦ 0, fun u hu ↦ ?_,
      Asymptotics.isBigO_zero (fun u : ℝ ↦ u ^ 2) (𝓝[≥] (0 : ℝ))⟩
    simp [Δ_LN, M_LN, abs_of_nonneg hu]
    linarith
  have hr_higher : ∀ ℓ : Fin 2, r_higher ℓ =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
    intro ℓ
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    simp [r_higher]
  have hE0_w : ∀ u, 0 ≤ u → X_tilde u 0 - X_exact 0 = 0 :=
    fun u _ ↦ by simp [X_tilde, E_seq, witnessErrorSeq]
  have hrec_w : ∀ u, 0 ≤ u → ∀ ℓ : Fin 2,
      X_tilde u ℓ.succ - X_exact ℓ.succ =
        Matrix.toEuclideanRectCLM (1 + F ℓ) (X_tilde u ℓ.castSucc - X_exact ℓ.castSucc) +
          (Δ_eff ℓ u + Δ_attn ℓ u + Δ_LN ℓ u) + r_higher ℓ u := by
    intro u _ ℓ
    fin_cases ℓ
    · simp [X_tilde, E_seq, witnessErrorSeq]
    · simp [X_tilde, E_seq, witnessErrorSeq]
  obtain ⟨rem, hbound, hrem⟩ := unified_forward_stability 2 X_L X_tilde X_exact rfl
    (by linarith) F ρ (fun _ ↦ by norm_num [ρ]) hF_norm R Δ_ker b Δ_eff
    (fun _ _ ↦ rfl) hΔ_ker Δ_attn A hΔ_attn Δ_LN M_LN hΔ_LN r_higher hr_higher
    hE0_w hrec_w
  refine ⟨X_L, X_tilde, X_exact, F, ρ, R, Δ_ker, b, Δ_attn, A, Δ_LN, M_LN, rem,
    hXL_norm, rfl, hE0_w, hrec_w, ?_, hbound, hrem⟩
  intro ℓ
  refine ⟨hF_ne ℓ, by norm_num [A], by norm_num [M_LN], ?_⟩
  simp [R, b]

end UnifiedForwardStability

end Papers.arxiv_2510_21770
