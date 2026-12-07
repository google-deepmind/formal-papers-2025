module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.LocalTruncation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Stability Analysis for the Deep Random Difference Method (`arXiv:2506.20308v2`)

This module formalizes Appendix A.2 (`Lemma 3`, `lem_priest`) of `arXiv:2506.20308v2` under
standard Lean axioms: the nonlinear operator difference bound (Eq. (132)), pointwise error
recursion (Eqs. (130)–(140)), Jensen + Fubini moment propagation
(Eqs. (143)–(145)), backward sum and discrete Gronwall estimates
(Eqs. (147)–(149)), and the full zero-stability bound
Eq. (120).

## Main declarations

- `Papers.arxiv_2506_20308.deltaV`, `deltaR`, `deltaV1`, `deltaV2`: error functions `\Delta v`,
  `\Delta R`, `\Delta V_1`, and `\Delta V_2`.
- `Papers.arxiv_2506_20308.quasilinearOp_sub_generalizedOp_le`: step `(i)` operator difference
  bound `|(\mathcal{D} - \hat{\mathcal{D}}) v| ≤ C_{\mathrm{nl}} |\Delta v|` (Eq. (132)).
- `Papers.arxiv_2506_20308.momentFunctional_deltaV2_le`: step `(iii)` Jensen + Fubini bound
  `\mathbb{M}_n^2[\Delta V_2] ≤ \mathbb{M}_{n+1}^2[\Delta v]` (Eq. (145)).
- `Papers.arxiv_2506_20308.backward_step_sum_le`, `backward_discrete_gronwall`: step `(iv)`
  discrete Gronwall estimates (Eq. (147), Eq. (149)).
- `Papers.arxiv_2506_20308.stability_moment_bound`, `stability_moment_bound_of_pos`: `Lemma 3`
  (`lem_priest`, Eq. (120)), guarded for linear PDEs (`C_{\mathrm{nl}} = C_f = 0`)
  and specialized for positive nonlinearity/Lipschitz constants.

## Source correspondence

- Assumption `assum_Lip` and `assum_em` (`manuscript_r1.tex:1727-1744`).
- Lemma 3 (`lem_priest`), equations `(eq_estMn2Delv)`–`(eq_Cst1)` (`manuscript_r1.tex:1759-1973`).

## Formalization Notes

In `manuscript_r1.tex:1764`, the step-size bound `0 < h ≤ min{1, (24 C_{\mathrm{nl}}^2 +
12 C_f^2)^{-1}}` would collapse to `h ≤ 0` under Lean's `0⁻¹ = 0` in the linear case
`C_{\mathrm{nl}} = C_f = 0`; `stability_moment_bound` states the equivalent multiplicative bound
`(24 C_{\mathrm{nl}}^2 + 12 C_f^2) * h ≤ 1` (`h ≤ 1`), while `stability_moment_bound_of_pos`
recovers the `min 1 (...)⁻¹` form when `0 < 24 C_{\mathrm{nl}}^2 + 12 C_f^2`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

/-! ### Error Functions and Difference API -/

section StabilityDefs

/-- Solution approximation error `\Delta v(t, x) := v(t, x) - \hat{v}(t, x)`
(Eq. (121)). -/
noncomputable def deltaV {d : ℕ} (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v t x - vHat t x

theorem deltaV_def {d : ℕ} (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    deltaV v vHat = fun t x ↦ v t x - vHat t x := by rfl

@[simp, grind =]
theorem deltaV_apply {d : ℕ} (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deltaV v vHat t x = v t x - vHat t x := by rfl

/-- Expected residual difference `\Delta R(t, x) := \mathbb{E}[R(t, x, \xi; v)] -
\mathbb{E}[R(t, x, \xi; \hat{v})]` (Eq. (122)). -/
noncomputable def deltaR {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (h : ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) - ∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P

theorem deltaR_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (h : ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    deltaR P ξ μ σ f h v vHat = fun t x ↦
      (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) -
        ∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P := by rfl

@[simp, grind =]
theorem deltaR_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (h : ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deltaR P ξ μ σ f h v vHat t x =
      (∫ ω, rdmResidual μ σ f h v t x (ξ ω) ∂P) -
        ∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P := by rfl

/-- Coefficient-mismatch error `\Delta V_1(t, x) := \mathbb{E}[v(t + h, x + \xi_h) -
v(t + h, x + \hat{\xi}_h)]` (Eq. (127)). -/
noncomputable def deltaV1 {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
    v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) ∂P

theorem deltaV1_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    deltaV1 P ξ μ σ v vHat h = fun t x ↦
      ∫ ω, (v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
        v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) ∂P := by rfl

@[simp, grind =]
theorem deltaV1_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deltaV1 P ξ μ σ v vHat h t x =
      ∫ ω, (v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
        v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) ∂P := by rfl

/-- Propagated approximation error
`\Delta V_2(t, x) := \mathbb{E}[\Delta v(t + h, x + \hat{\xi}_h)]` (Eq. (128)). -/
noncomputable def deltaV2 {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω)) ∂P

theorem deltaV2_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    deltaV2 P ξ μ σ v vHat h = fun t x ↦
      ∫ ω, deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω)) ∂P := by rfl

@[simp, grind =]
theorem deltaV2_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deltaV2 P ξ μ σ v vHat h t x =
      ∫ ω, deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω)) ∂P := by rfl

end StabilityDefs

/-! ### Algebraic, Matrix, Measurability, and Step `(i)`–`(ii)` Bounds -/

section StabilityHelpers

private lemma frobenius_norm_mul_le {d q r : ℕ} (A : Matrix (Fin d) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq]
  calc ∑ i : Fin d, ∑ j : Fin r, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin r,
          (∑ k : Fin q, (A i k) ^ 2) * (∑ k : Fin q, (B k j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simpa [Matrix.mul_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = (∑ i : Fin d, ∑ k : Fin q, (A i k) ^ 2) *
          (∑ k : Fin q, ∑ j : Fin r, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1; exact Finset.sum_comm

/-- Step `(i)` operator difference estimate
`|(\mathcal{D} - \hat{\mathcal{D}}) v(t, x)| ≤ C_{\mathrm{nl}} |\Delta v(t, x)|`
from Eq. (132). -/
theorem quasilinearOp_sub_generalizedOp_le {d q : ℕ}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cμ Cσ Cf Cnl : ℝ}
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    |quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x| ≤ Cnl * |deltaV v vHat t x| := by
  let μ₀ := μ t x (v t x)
  let μHat := μ t x (vHat t x)
  let σ₀ := σ t x (v t x)
  let σHat := σ t x (vHat t x)
  have hdiff : quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x =
      inner ℝ (μ₀ - μHat) (gradX v t x) +
        (1 / 2 : ℝ) * Matrix.trace ((σ₀ * σ₀.transpose - σHat * σHat.transpose) *
          hessianX v t x) := by
    rw [quasilinearOp_apply, generalizedOp_apply]
    rw [inner_sub_left, sub_mul, Matrix.trace_sub]
    ring
  have hmat_id : σ₀ * σ₀.transpose - σHat * σHat.transpose =
      (σ₀ - σHat) * σ₀.transpose + σHat * (σ₀ - σHat).transpose := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
  have hmat_norm : ‖σ₀ * σ₀.transpose - σHat * σHat.transpose‖ ≤
      (‖σ₀‖ + ‖σHat‖) * ‖σ₀ - σHat‖ := by
    rw [hmat_id]
    calc ‖(σ₀ - σHat) * σ₀.transpose + σHat * (σ₀ - σHat).transpose‖
        ≤ ‖(σ₀ - σHat) * σ₀.transpose‖ + ‖σHat * (σ₀ - σHat).transpose‖ := norm_add_le _ _
      _ ≤ ‖σ₀ - σHat‖ * ‖σ₀.transpose‖ + ‖σHat‖ * ‖(σ₀ - σHat).transpose‖ :=
          add_le_add (frobenius_norm_mul_le _ _) (frobenius_norm_mul_le _ _)
      _ = (‖σ₀‖ + ‖σHat‖) * ‖σ₀ - σHat‖ := by
          rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring
  have hμ_lip : ‖μ₀ - μHat‖ ≤ Cμ * |deltaV v vHat t x| := by
    simpa [μ₀, μHat, deltaV_apply] using hLip.lip_μ t ht x (v t x) (vHat t x)
  have hσ_lip : ‖σ₀ - σHat‖ ≤ Cσ * |deltaV v vHat t x| := by
    simpa [σ₀, σHat, deltaV_apply] using hLip.lip_σ t ht x (v t x) (vHat t x)
  have hnl1 := hLip.nonlin_bound t ht x (v t x)
  have hnl2 := hLip.nonlin_bound t ht x (vHat t x)
  have h1 : |inner ℝ (μ₀ - μHat) (gradX v t x)| ≤ Cμ * |deltaV v vHat t x| * ‖gradX v t x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hμ_lip (norm_nonneg _))
  have h2 : |(1 / 2 : ℝ) * Matrix.trace ((σ₀ * σ₀.transpose - σHat * σHat.transpose) *
        hessianX v t x)| ≤
      (1 / 2 : ℝ) * ((‖σ₀‖ + ‖σHat‖) * (Cσ * |deltaV v vHat t x|)) * ‖hessianX v t x‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htr := abs_trace_mul_le_frobenius (σ₀ * σ₀.transpose - σHat * σHat.transpose)
      (hessianX v t x)
    calc (1 / 2 : ℝ) * |Matrix.trace _|
        ≤ (1 / 2 : ℝ) * (‖σ₀ * σ₀.transpose - σHat * σHat.transpose‖ * ‖hessianX v t x‖) :=
          mul_le_mul_of_nonneg_left htr (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (((‖σ₀‖ + ‖σHat‖) * (Cσ * |deltaV v vHat t x|)) * ‖hessianX v t x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmat_norm.trans
            (mul_le_mul_of_nonneg_left hσ_lip (add_nonneg (norm_nonneg _) (norm_nonneg _))))
            (norm_nonneg _)) (by norm_num)
      _ = _ := by ring
  calc |quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x|
      ≤ |inner ℝ (μ₀ - μHat) (gradX v t x)| +
          |(1 / 2 : ℝ) * Matrix.trace ((σ₀ * σ₀.transpose - σHat * σHat.transpose) *
            hessianX v t x)| := hdiff ▸ abs_add_le _ _
    _ ≤ Cμ * |deltaV v vHat t x| * ‖gradX v t x‖ +
          (1 / 2 : ℝ) * ((‖σ₀‖ + ‖σHat‖) * (Cσ * |deltaV v vHat t x|)) * ‖hessianX v t x‖ :=
        add_le_add h1 h2
    _ = |deltaV v vHat t x| *
          ((1 / 2 : ℝ) * (Cμ * ‖gradX v t x‖ + Cσ * ‖σ₀‖ * ‖hessianX v t x‖) +
            (1 / 2 : ℝ) * (Cμ * ‖gradX v t x‖ + Cσ * ‖σHat‖ * ‖hessianX v t x‖)) := by ring
    _ ≤ |deltaV v vHat t x| * ((1 / 2 : ℝ) * Cnl + (1 / 2 : ℝ) * Cnl) := by gcongr
    _ = Cnl * |deltaV v vHat t x| := by ring

private lemma sq_add_le_one_add_h {a b h : ℝ} (hh : 0 < h) :
    (a + b) ^ 2 ≤ (1 + h) * a ^ 2 + (1 + h⁻¹) * b ^ 2 := by
  have hsq : 0 ≤ (h * a - b) ^ 2 := sq_nonneg _
  rw [← mul_le_mul_iff_right₀ hh]
  calc h * (a + b) ^ 2
      ≤ h * (a + b) ^ 2 + (h * a - b) ^ 2 := le_add_of_nonneg_right hsq
    _ = h * ((1 + h) * a ^ 2 + (1 + h⁻¹) * b ^ 2) := by field_simp [hh.ne']; ring

private lemma sq_add_three_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma one_add_h_div_one_sub_le {C0 h : ℝ} (hh0 : 0 ≤ h) (hC0 : 0 ≤ C0)
    (h2 : 2 * C0 * h ≤ 1) :
    1 / 2 ≤ 1 - C0 * h ∧ (1 + h) / (1 - C0 * h) ≤ 1 + (2 + 2 * C0) * h := by
  have hhalf : 1 / 2 ≤ 1 - C0 * h := by linarith
  have hpos : 0 < 1 - C0 * h := lt_of_lt_of_le (by norm_num) hhalf
  refine ⟨hhalf, (div_le_iff₀ hpos).mpr ?_⟩
  have h1C0 : 0 ≤ (1 + C0) * h := mul_nonneg (by linarith) hh0
  nlinarith

private lemma measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {d q : ℕ}
    {A : α → Matrix (Fin d) (Fin q) ℝ} {z : α → EuclideanSpace ℝ (Fin q)}
    (hA : ∀ i j, Measurable fun a ↦ A a i j) (hz : Measurable z) :
    Measurable fun a ↦ (A a).toEuclideanLin (z a) := by
  let ed := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  let eq := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin q ↦ ℝ
  have he : (fun a ↦ (A a).toEuclideanLin (z a)) =
      fun a ↦ ed fun i : Fin d ↦ ∑ j : Fin q, A a i j * (eq (z a)) j := by
    funext a
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).injective (funext fun i ↦ by
      simp [ed, eq])
  rw [he]
  exact ed.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (hA i j).mul ((measurable_pi_apply j).comp (eq.continuous.measurable.comp hz)))

private lemma measurable_emStep {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {N : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {barP CEM : ℝ}
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    (hvHat : Measurable (Function.uncurry vHat)) (h t : ℝ) :
    Measurable (Function.uncurry (emStep μ σ vHat h t)) := by
  have hpair : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      (t, p.1, vHat t p.1) :=
    measurable_const.prodMk (measurable_fst.prodMk
      (hvHat.comp (measurable_const.prodMk measurable_fst)))
  have hμ : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      h • μ t p.1 (vHat t p.1) := (hEM.measurable_μ.comp hpair).const_smul h
  have hσ : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      (σ t p.1 (vHat t p.1)).toEuclideanLin (Real.sqrt h • p.2) :=
    measurable_toEuclideanLin_apply (fun i j ↦ (hEM.measurable_σ i j).comp hpair)
      (measurable_snd.const_smul (Real.sqrt h))
  have heq : Function.uncurry (emStep μ σ vHat h t) = fun p ↦
      p.1 + (h • μ t p.1 (vHat t p.1) +
        (σ t p.1 (vHat t p.1)).toEuclideanLin (Real.sqrt h • p.2)) := by
    funext p; rw [Function.uncurry_apply_pair, emStep_apply, rdmShift_apply]
  rw [heq]
  exact measurable_fst.add (hμ.add hσ)

private lemma measurable_emPath {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {N : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {barP CEM : ℝ}
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    (hvHat : Measurable (Function.uncurry vHat)) (n : ℕ) :
    Measurable (emPath μ σ vHat T N X₀ ξSeq n) := by
  induction n with
  | zero =>
    rw [show emPath μ σ vHat T N X₀ ξSeq 0 = X₀ from funext fun ω ↦ emPath_zero ..]
    exact hEM.measurable_X₀
  | succ k ih =>
    have hstep := measurable_emStep hEM hvHat (T / (N : ℝ)) (timeGrid T N k)
    rw [show emPath μ σ vHat T N X₀ ξSeq (k + 1) = fun ω ↦
        emStep μ σ vHat (T / (N : ℝ)) (timeGrid T N k)
          (emPath μ σ vHat T N X₀ ξSeq k ω) (ξSeq (k + 1) ω) from
      funext fun ω ↦ emPath_succ ..]
    exact hstep.comp (ih.prodMk (hEM.measurable_ξSeq (k + 1)))

private lemma measurable_rdmResidual_pair {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {N : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {barP CEM : ℝ}
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    {t h : ℝ} (hf : Measurable (Function.uncurry (f t)))
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw1 : Measurable (w t)) (hw2 : Measurable (w (t + h))) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      rdmResidual μ σ f h w t p.1 p.2 := by
  have hpair : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      (t, p.1, w t p.1) :=
    measurable_const.prodMk (measurable_fst.prodMk (hw1.comp measurable_fst))
  have hshift : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      p.1 + (h • μ t p.1 (w t p.1) +
        (σ t p.1 (w t p.1)).toEuclideanLin (Real.sqrt h • p.2)) :=
    measurable_fst.add (((hEM.measurable_μ.comp hpair).const_smul h).add
      (measurable_toEuclideanLin_apply (fun i j ↦ (hEM.measurable_σ i j).comp hpair)
        (measurable_snd.const_smul (Real.sqrt h))))
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      rdmResidual μ σ f h w t p.1 p.2) = fun p ↦
        (w (t + h) (p.1 + (h • μ t p.1 (w t p.1) +
          (σ t p.1 (w t p.1)).toEuclideanLin (Real.sqrt h • p.2))) - w t p.1) / h -
          f t p.1 (w t p.1) := by ext p; simp [rdmResidual_apply, rdmShift_apply]
  rw [heq]
  exact (((hw2.comp hshift).sub (hw1.comp measurable_fst)).div_const h).sub
    (hf.comp (measurable_fst.prodMk (hw1.comp measurable_fst)))

private lemma deltaR_eq_of_integrable {Ωξ : Type*} [MeasurableSpace Ωξ] {d q : ℕ}
    {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hhT : h ≤ T - t)
    (x : EuclideanSpace ℝ (Fin d))
    (hvHat_int : Integrable
      (fun ω ↦ vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) Pξ) :
    deltaR Pξ ξ μ σ f h v vHat t x =
      (deltaV1 Pξ ξ μ σ v vHat h t x + deltaV2 Pξ ξ μ σ v vHat h t x - deltaV v vHat t x) / h -
        (f t x (v t x) - f t x (vHat t x)) ∧
    deltaV1 Pξ ξ μ σ v vHat h t x =
      h * (rdmOp Pξ ξ μ σ v h t x - generalizedRdmOp Pξ ξ μ σ vHat v h t x) := by
  have : IsProbabilityMeasure Pξ := hPoly.rdm_noise.isProb
  have hv_self := hPoly.integrable_shifted_v_self ht hh_pos hhT x
  have hv_hat := hPoly.integrable_shifted_v ht hh_pos hhT x
  have hrv : Integrable (fun ω ↦ rdmResidual μ σ f h v t x (ξ ω)) Pξ := by
    simp_rw [rdmResidual_apply]
    exact ((hv_self.sub (integrable_const _)).div_const h).sub (integrable_const _)
  have hrvHat : Integrable (fun ω ↦ rdmResidual μ σ f h vHat t x (ξ ω)) Pξ := by
    simp_rw [rdmResidual_apply]
    exact ((hvHat_int.sub (integrable_const _)).div_const h).sub (integrable_const _)
  have hdeltaV1 : deltaV1 Pξ ξ μ σ v vHat h t x =
      h * (rdmOp Pξ ξ μ σ v h t x - generalizedRdmOp Pξ ξ μ σ vHat v h t x) := by
    rw [deltaV1_apply, rdmOp_apply, generalizedRdmOp_apply,
      integral_sub hv_self hv_hat,
      integral_sub hv_self (integrable_const (v t x)),
      integral_sub hv_hat (integrable_const (v t x)),
      integral_const, probReal_univ, one_smul]
    field_simp [hh_pos.ne']; ring
  refine ⟨?_, hdeltaV1⟩
  have hsub : (fun ω ↦ rdmResidual μ σ f h v t x (ξ ω) - rdmResidual μ σ f h vHat t x (ξ ω)) =
      fun ω ↦ (((v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
          v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) +
          deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) -
          deltaV v vHat t x) / h - (f t x (v t x) - f t x (vHat t x)) := by
    ext ω; simp only [rdmResidual_apply, deltaV_apply]; ring
  have hsub1 : Integrable (fun ω ↦
      v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
        v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) Pξ :=
    hv_self.sub hv_hat
  have hdv_h : Integrable
      (fun ω ↦ deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) Pξ := by
    simp_rw [deltaV_apply]; exact hv_hat.sub hvHat_int
  have hadd : Integrable (fun ω ↦
      (v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
        v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) +
      deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) Pξ :=
    hsub1.add hdv_h
  have hnum : Integrable (fun ω ↦
      ((v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) -
          v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) +
        deltaV v vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) -
        deltaV v vHat t x) Pξ :=
    hadd.sub (integrable_const _)
  rw [deltaR_apply, ← integral_sub hrv hrvHat, hsub,
    integral_sub (hnum.div_const h) (integrable_const _),
    integral_div, integral_sub hadd (integrable_const _),
    integral_add hsub1 hdv_h,
    integral_const, probReal_univ, one_smul,
    integral_const, probReal_univ, one_smul]
  simp only [deltaV1_apply, deltaV2_apply, deltaV_apply]

private lemma pointwise_deltaV_sq_le {Ωξ : Type*} [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl : ℝ}
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * h ≤ 1)
    (x : EuclideanSpace ℝ (Fin d))
    (hvHat_int : Integrable
      (fun ω ↦ vHat (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) Pξ) :
    |deltaV v vHat t x| ^ 2 ≤ (1 + stabilityConst2 Cnl Cf * h) *
      (|deltaV2 Pξ ξ μ σ v vHat h t x| ^ 2 + 3 * h * |deltaR Pξ ξ μ σ f h v vHat t x| ^ 2 +
        96 * (localTruncConst d q Pξ ξ Cg pv) ^ 2 * h ^ 3 *
          (1 + ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ))) := by
  obtain ⟨hdR, hdV1⟩ := deltaR_eq_of_integrable (f := f) hPoly ht hh_pos hhT x hvHat_int
  let dv := deltaV v vHat t x
  let dV1 := deltaV1 Pξ ξ μ σ v vHat h t x
  let dV2 := deltaV2 Pξ ξ μ σ v vHat h t x
  let dR := deltaR Pξ ξ μ σ f h v vHat t x
  let df := f t x (v t x) - f t x (vHat t x)
  have hdv_eq : dv = dV2 + (dV1 + (-h * df) + (-h * dR)) := by
    have : dR = (dV1 + dV2 - dv) / h - df := hdR
    field_simp [hh_pos.ne'] at this ⊢; linarith
  have hbd_delv : |dv| ^ 2 ≤ (1 + h) * |dV2| ^ 2 + 3 * (1 + h⁻¹) * |dV1| ^ 2 +
      3 * (1 + h⁻¹) * h ^ 2 * (|dR| ^ 2 + |df| ^ 2) := by
    rw [sq_abs, sq_abs, sq_abs, sq_abs, sq_abs, hdv_eq]
    have h1 := sq_add_le_one_add_h (a := dV2) (b := dV1 + (-h * df) + (-h * dR)) hh_pos
    have h2 := sq_add_three_le (a := dV1) (b := -h * df) (c := -h * dR)
    have hpos : 0 ≤ 1 + h⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos]
  have hloc1 := generalizedRdmOp_sub_generalizedOp_le_of_le hd hPoly ht hh_pos
    (le_min hh1 hhT) x
  have hloc2 := rdmOp_sub_quasilinearOp_le_of_le hd hPoly ht hh_pos (le_min hh1 hhT) x
  have hnl := quasilinearOp_sub_generalizedOp_le (vHat := vHat) hLip ⟨ht.1, ht.2.le⟩ x
  let Cloc := localTruncConst d q Pξ ξ Cg pv
  let barP := growthExponentBarP pv pμ pσ
  have hdV1_bd : |dV1| ≤ Cnl * h * |dv| + 2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP) := by
    have hsub : rdmOp Pξ ξ μ σ v h t x - generalizedRdmOp Pξ ξ μ σ vHat v h t x =
        (rdmOp Pξ ξ μ σ v h t x - quasilinearOp μ σ v t x) +
          (quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x) -
          (generalizedRdmOp Pξ ξ μ σ vHat v h t x - generalizedOp μ σ vHat v t x) := by ring
    have htri : |rdmOp Pξ ξ μ σ v h t x - generalizedRdmOp Pξ ξ μ σ vHat v h t x| ≤
        Cnl * |dv| + 2 * Cloc * h * (1 + ‖x‖ ^ barP) := by
      rw [hsub]
      have h1 : |rdmOp Pξ ξ μ σ v h t x - quasilinearOp μ σ v t x +
          (quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x) -
          (generalizedRdmOp Pξ ξ μ σ vHat v h t x - generalizedOp μ σ vHat v t x)| ≤
          |rdmOp Pξ ξ μ σ v h t x - quasilinearOp μ σ v t x +
            (quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x)| +
          |generalizedRdmOp Pξ ξ μ σ vHat v h t x - generalizedOp μ σ vHat v t x| :=
        abs_sub _ _
      have h2 := abs_add_le (rdmOp Pξ ξ μ σ v h t x - quasilinearOp μ σ v t x)
        (quasilinearOp μ σ v t x - generalizedOp μ σ vHat v t x)
      linarith [h1, h2, hloc1, hloc2, hnl]
    rw [show dV1 = deltaV1 Pξ ξ μ σ v vHat h t x from rfl, hdV1, abs_mul, abs_of_pos hh_pos]
    calc h * |rdmOp Pξ ξ μ σ v h t x - generalizedRdmOp Pξ ξ μ σ vHat v h t x|
        ≤ h * (Cnl * |dv| + 2 * Cloc * h * (1 + ‖x‖ ^ barP)) :=
          mul_le_mul_of_nonneg_left htri hh_pos.le
      _ = Cnl * h * |dv| + 2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP) := by ring
  have h1h_mul : (1 + h⁻¹) * h ≤ 2 := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hh_pos.ne']; linarith
  have h3dV1 : 3 * (1 + h⁻¹) * |dV1| ^ 2 ≤ 12 * Cnl ^ 2 * h * |dv| ^ 2 +
      96 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP)) := by
    have h2bar : (1 + ‖x‖ ^ barP) ^ 2 ≤ 2 * (1 + ‖x‖ ^ (2 * barP)) := by
      have hpow : (‖x‖ ^ barP) ^ 2 = ‖x‖ ^ (2 * barP) := by
        rw [← Real.rpow_natCast (‖x‖ ^ barP) 2, ← Real.rpow_mul (norm_nonneg x)]
        congr 1; push_cast; ring
      nlinarith [sq_nonneg (1 - ‖x‖ ^ barP)]
    have hdV1_sq : |dV1| ^ 2 ≤ 2 * Cnl ^ 2 * h ^ 2 * |dv| ^ 2 +
        16 * Cloc ^ 2 * h ^ 4 * (1 + ‖x‖ ^ (2 * barP)) := by
      have hsq1 : |dV1| ^ 2 ≤ (Cnl * h * |dv| + 2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdV1_bd 2
      have hsq2 : (Cnl * h * |dv| + 2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP)) ^ 2 ≤
          2 * (Cnl * h * |dv|) ^ 2 + 2 * (2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP)) ^ 2 := by
        nlinarith [sq_nonneg (Cnl * h * |dv| - 2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP))]
      have hsub : 2 * (2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP)) ^ 2 ≤
          16 * Cloc ^ 2 * h ^ 4 * (1 + ‖x‖ ^ (2 * barP)) := by
        calc 2 * (2 * Cloc * h ^ 2 * (1 + ‖x‖ ^ barP)) ^ 2
            = 8 * Cloc ^ 2 * h ^ 4 * (1 + ‖x‖ ^ barP) ^ 2 := by ring
          _ ≤ 8 * Cloc ^ 2 * h ^ 4 * (2 * (1 + ‖x‖ ^ (2 * barP))) := by gcongr
          _ = 16 * Cloc ^ 2 * h ^ 4 * (1 + ‖x‖ ^ (2 * barP)) := by ring
      linarith [show 2 * (Cnl * h * |dv|) ^ 2 = 2 * Cnl ^ 2 * h ^ 2 * |dv| ^ 2 by ring]
    have hpos : 0 ≤ 3 * (1 + h⁻¹) := by positivity
    calc 3 * (1 + h⁻¹) * |dV1| ^ 2
        ≤ 3 * (1 + h⁻¹) * (2 * Cnl ^ 2 * h ^ 2 * |dv| ^ 2 +
            16 * Cloc ^ 2 * h ^ 4 * (1 + ‖x‖ ^ (2 * barP))) :=
          mul_le_mul_of_nonneg_left hdV1_sq hpos
      _ = 6 * ((1 + h⁻¹) * h) * Cnl ^ 2 * h * |dv| ^ 2 +
            48 * ((1 + h⁻¹) * h) * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP)) := by ring
      _ ≤ 6 * 2 * Cnl ^ 2 * h * |dv| ^ 2 +
            48 * 2 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP)) := by gcongr
      _ = 12 * Cnl ^ 2 * h * |dv| ^ 2 + 96 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP)) := by
          ring
  have hdf_bd : |df| ≤ Cf * |dv| := by
    simpa [df, dv, deltaV_apply] using hLip.lip_f t ⟨ht.1, ht.2.le⟩ x (v t x) (vHat t x)
  have h3df : 3 * (1 + h⁻¹) * h ^ 2 * |df| ^ 2 ≤ 6 * Cf ^ 2 * h * |dv| ^ 2 := by
    have hsq : |df| ^ 2 ≤ (Cf * |dv|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdf_bd 2
    calc 3 * (1 + h⁻¹) * h ^ 2 * |df| ^ 2
        ≤ 3 * ((1 + h⁻¹) * h) * h * (Cf * |dv|) ^ 2 := by
          calc 3 * (1 + h⁻¹) * h ^ 2 * |df| ^ 2
              = 3 * ((1 + h⁻¹) * h) * h * |df| ^ 2 := by ring
            _ ≤ 3 * ((1 + h⁻¹) * h) * h * (Cf * |dv|) ^ 2 := by gcongr
      _ ≤ 3 * 2 * h * (Cf * |dv|) ^ 2 := by gcongr
      _ = 6 * Cf ^ 2 * h * |dv| ^ 2 := by ring
  have h3dR : 3 * (1 + h⁻¹) * h ^ 2 * |dR| ^ 2 = (1 + h) * (3 * h * |dR| ^ 2) := by
    field_simp [hh_pos.ne']; ring
  let C0 := 12 * Cnl ^ 2 + 6 * Cf ^ 2
  let I3 := 3 * h * |dR| ^ 2 + 96 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP))
  have h96_le : 96 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP)) ≤
      (1 + h) * (96 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP))) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hrearr : (1 - C0 * h) * |dv| ^ 2 ≤ (1 + h) * (|dV2| ^ 2 + I3) := by
    have h0 : |dv| ^ 2 ≤ C0 * h * |dv| ^ 2 + (1 + h) * (|dV2| ^ 2 + I3) := by
      dsimp only [C0, I3]; linarith [hbd_delv, h3dV1, h3df, h3dR, h96_le]
    linarith
  have ⟨hhalf, hratio⟩ := one_add_h_div_one_sub_le (C0 := C0) hh_pos.le (by positivity)
    (by dsimp only [C0]; linarith)
  have hpos : 0 < 1 - C0 * h := lt_of_lt_of_le (by norm_num) hhalf
  calc |dv| ^ 2 ≤ (1 + h) * (|dV2| ^ 2 + I3) / (1 - C0 * h) := (le_div_iff₀' hpos).mpr hrearr
    _ = (1 + h) / (1 - C0 * h) * (|dV2| ^ 2 + I3) := by ring
    _ ≤ (1 + (2 + 2 * C0) * h) * (|dV2| ^ 2 + I3) :=
        mul_le_mul_of_nonneg_right hratio (by dsimp only [I3]; positivity)
    _ = (1 + stabilityConst2 Cnl Cf * h) * (|dV2| ^ 2 + I3) := by
        rw [stabilityConst2_apply]; dsimp only [C0]; ring_nf
    _ = (1 + stabilityConst2 Cnl Cf * h) * (|deltaV2 Pξ ξ μ σ v vHat h t x| ^ 2 +
          3 * h * |deltaR Pξ ξ μ σ f h v vHat t x| ^ 2 +
          96 * localTruncConst d q Pξ ξ Cg pv ^ 2 * h ^ 3 *
            (1 + ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ))) := by
        dsimp only [dV2, I3, Cloc, barP]; ring

end StabilityHelpers

/-! ### Step `(iii)`: Jensen + Fubini Moment Propagation -/

section JensenFubini

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg1 : Integrable g P)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂P := by
  set m := ∫ ω, g ω ∂P
  have hnn : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : ∫ ω, (g ω - m) ^ 2 ∂P = (∫ ω, (g ω) ^ 2 ∂P) - m ^ 2 := by
    have h12 : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * m * g ω) P := hg2.sub (hg1.const_mul (2 * m))
    rw [show (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ ((g ω) ^ 2 - 2 * m * g ω) + m ^ 2 by
        ext ω; ring,
      integral_add h12 (integrable_const _),
      integral_sub hg2 (hg1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, (g ω) ^ 2 ∂P) - 2 * m * m + m ^ 2 = _
    ring
  linarith

private lemma aemeasurable_to_int_eq {Ωξ : Type*} [MeasurableSpace Ωξ] {d q : ℕ}
    {P : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    (hξ : Measurable ξ) {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    (hξ_law : Measure.map ξ P = ξLaw) {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ωξ, Φ x (ξ ωξ) ∂P = ∫ z, Φ x z ∂ξLaw := by
  have hmx : Measurable (Φ x) := hΦ.comp (measurable_const.prodMk measurable_id)
  rw [← hξ_law, integral_map hξ.aemeasurable hmx.aestronglyMeasurable]

/-- Rewrites the density-weighted `L^2` moment functional `\mathbb{M}_n^2[\phi]` as an integral
against the pushforward measure `P.map (X n)`. -/
theorem momentFunctional_two_eq_integral_map {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {N n : ℕ} (hX_meas : Measurable (X n)) (hPDF : HasPDF (X n) P volume)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StronglyMeasurable fun x ↦ |φ (timeGrid T N n) x| ^ 2) :
    momentFunctional P X T N n 2 φ =
      ∫ x, |φ (timeGrid T N n) x| ^ 2 ∂(P.map (X n)) := by
  have : HasPDF (X n) P volume := hPDF
  have h1 : ∫ x, (MeasureTheory.pdf (X n) P volume x).toReal • |φ (timeGrid T N n) x| ^ 2 =
      ∫ ω, |φ (timeGrid T N n) (X n ω)| ^ 2 ∂P :=
    MeasureTheory.pdf.integral_pdf_smul hφ.aestronglyMeasurable
  rw [← integral_map hX_meas.aemeasurable hφ.aestronglyMeasurable] at h1
  rw [momentFunctional_def, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Step `(iii)` Jensen + Fubini estimate
`\mathbb{M}_n^2[\Delta V_2] ≤ \mathbb{M}_{n+1}^2[\Delta v]`
(Eqs. (143)–(145)), together with `P`-a.e. integrability of the shifted
pilot evaluation and `L^2`-integrability of `\Delta V_2(t_n, X_n)`. -/
theorem momentFunctional_deltaV2_le
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ}
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {Cg pμ pσ pv barP CEM : ℝ}
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    {n : ℕ} (hn : n < N)
    (hInt_next : Integrable (fun ω ↦
      |deltaV v vHat (timeGrid T N (n + 1)) (emPath μ σ vHat T N X₀ ξSeq (n + 1) ω)| ^ 2) P) :
    let X := emPath μ σ vHat T N X₀ ξSeq
    let h := T / (N : ℝ)
    let tn := timeGrid T N n
    (∀ᵐ x ∂(P.map (X n)), Integrable
      (fun ωξ ↦ vHat (tn + h) (x + rdmShift μ σ vHat h tn x (ξ ωξ))) Pξ) ∧
    Integrable (fun ω ↦ |deltaV2 Pξ ξ μ σ v vHat h tn (X n ω)| ^ 2) P ∧
    momentFunctional P X T N n 2 (fun t x ↦ deltaV2 Pξ ξ μ σ v vHat h t x) ≤
      momentFunctional P X T N (n + 1) 2 (deltaV v vHat) := by
  intro X h tn
  have : IsProbabilityMeasure P := hEM.isProb
  have : IsProbabilityMeasure Pξ := hPoly.rdm_noise.isProb
  have hξ_prob : IsProbabilityMeasure ξLaw := by rw [← hξ_law]; infer_instance
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  have htn_mem : tn ∈ Set.Ico 0 T := by
    refine ⟨?_, ?_⟩
    · dsimp only [tn]; rw [timeGrid_apply]; exact mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    · dsimp only [tn]; rw [timeGrid_apply]
      calc (n : ℝ) * (T / (N : ℝ)) < (N : ℝ) * (T / (N : ℝ)) :=
            mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hh_pos
        _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
  have hhT : h ≤ T - tn := by
    have hle : (n + 1 : ℕ) ≤ N := hn
    have hmul : ((n + 1 : ℕ) : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hh_pos.le
    rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'), Nat.cast_add, Nat.cast_one, add_mul,
      one_mul] at hmul
    dsimp only [tn, h] at *; rw [timeGrid_apply]; linarith
  have htn1_mem : tn + h ∈ Set.Icc 0 T := ⟨by linarith [htn_mem.1], by linarith⟩
  have htn1_eq : timeGrid T N (n + 1) = tn + h := timeGrid_succ T N n
  have hv_cont : Continuous (v (tn + h)) :=
    ((hPoly.reg_v.spatial_contDiff4 (tn + h) htn1_mem).of_le (m := 1) (by norm_num)).continuous
  have hvHat_meas : Measurable (vHat (tn + h)) :=
    hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
  have hdv_meas : Measurable (deltaV v vHat (tn + h)) := hv_cont.measurable.sub hvHat_meas
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ :=
    fun x z ↦ deltaV v vHat (tn + h) (emStep μ σ vHat h tn x z)
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    hdv_meas.comp (measurable_emStep hEM hPoly.measurable_vHat h tn)
  have hΦsq_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      |Function.uncurry Φ p| ^ 2) :=
    (continuous_abs.measurable.comp hΦ_meas).pow_const 2
  have hmap_prod : Measure.map (fun ω ↦ (X n ω, ξSeq (n + 1) ω)) P =
      (P.map (X n)).prod ξLaw := by
    rw [← hEM.law_ξSeq n hn]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable
      (hEM.measurable_ξSeq (n + 1)).aemeasurable).mp (hEM.indep_step n hn)
  have hInt_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦ |Function.uncurry Φ p| ^ 2)
      ((P.map (X n)).prod ξLaw) := by
    rw [← hmap_prod, integrable_map_measure hΦsq_meas.aestronglyMeasurable
      ((measurable_emPath hEM hPoly.measurable_vHat n).prodMk
        (hEM.measurable_ξSeq (n + 1))).aemeasurable]
    have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
        |Function.uncurry Φ p| ^ 2) ∘ (fun ω ↦ (X n ω, ξSeq (n + 1) ω)) =
        fun ω ↦ |deltaV v vHat (timeGrid T N (n + 1))
          (emPath μ σ vHat T N X₀ ξSeq (n + 1) ω)| ^ 2 := by
      ext ω; dsimp only [Function.comp_def, Function.uncurry_apply_pair, Φ, X, h, tn]
      rw [emPath_succ, htn1_eq]
    rw [hcomp]
    exact hInt_next
  have hae_sq : ∀ᵐ x ∂(P.map (X n)), Integrable (fun z ↦ |Φ x z| ^ 2) ξLaw :=
    hInt_prod.prod_right_ae
  have hae_vHat : ∀ᵐ x ∂(P.map (X n)), Integrable
      (fun ωξ ↦ vHat (tn + h) (x + rdmShift μ σ vHat h tn x (ξ ωξ))) Pξ := by
    filter_upwards [hae_sq] with x hx
    have hmx : Measurable (Φ x) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
    have hx1 : Integrable (fun z ↦ Φ x z) ξLaw := by
      refine ((integrable_const 1).add hx).mono' hmx.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change ‖Φ x z‖ ≤ 1 + |Φ x z| ^ 2
      rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|Φ x z| - 1)]
    have hx_Pξ : Integrable (fun ωξ ↦ Φ x (ξ ωξ)) Pξ := by
      rw [← hξ_law] at hx1
      exact (integrable_map_measure hmx.aestronglyMeasurable
        hPoly.rdm_noise.measurable_ξ.aemeasurable).mp hx1
    have hv_x := hPoly.integrable_shifted_v htn_mem hh_pos hhT x
    have heq : (fun ωξ ↦ vHat (tn + h) (x + rdmShift μ σ vHat h tn x (ξ ωξ))) =
        fun ωξ ↦ v (tn + h) (x + rdmShift μ σ vHat h tn x (ξ ωξ)) - Φ x (ξ ωξ) := by
      ext ωξ; simp [Φ, emStep_apply, deltaV_apply]
    rw [heq]; exact hv_x.sub hx_Pξ
  have hdV2_eq : ∀ x, deltaV2 Pξ ξ μ σ v vHat h tn x = ∫ z, Φ x z ∂ξLaw := fun x ↦ by
    rw [deltaV2_apply]
    simp_rw [← emStep_apply μ σ vHat h tn x]
    exact aemeasurable_to_int_eq hPoly.rdm_noise.measurable_ξ hξ_law hΦ_meas x
  have hdV2_sm : StronglyMeasurable fun x ↦ |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 := by
    have hsm : StronglyMeasurable fun x ↦ ∫ z, Φ x z ∂ξLaw :=
      hΦ_meas.stronglyMeasurable.integral_prod_right
    simp_rw [hdV2_eq]
    exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable hsm
  have hjensen : ∀ᵐ x ∂(P.map (X n)),
      |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 ≤ ∫ z, |Φ x z| ^ 2 ∂ξLaw := by
    filter_upwards [hae_sq] with x hx
    have hmx : Measurable (Φ x) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
    have hx1 : Integrable (fun z ↦ Φ x z) ξLaw := by
      refine ((integrable_const 1).add hx).mono' hmx.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change ‖Φ x z‖ ≤ 1 + |Φ x z| ^ 2
      rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|Φ x z| - 1)]
    have hsq_eq : (fun z ↦ (Φ x z) ^ 2) = fun z ↦ |Φ x z| ^ 2 := funext fun z ↦ by rw [sq_abs]
    rw [hdV2_eq, sq_abs, ← hsq_eq]
    exact sq_integral_le_integral_sq hx1 (hsq_eq ▸ hx)
  have hInt_dV2_map : Integrable (fun x ↦ |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2) (P.map (X n)) := by
    refine hInt_prod.integral_prod_left.mono' hdV2_sm.aestronglyMeasurable ?_
    filter_upwards [hjensen] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hInt_dV2_P : Integrable (fun ω ↦ |deltaV2 Pξ ξ μ σ v vHat h tn (X n ω)| ^ 2) P :=
    (integrable_map_measure hdV2_sm.aestronglyMeasurable
      (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable).mp hInt_dV2_map
  have hle_map : ∫ x, |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 ∂(P.map (X n)) ≤
      ∫ p, |Function.uncurry Φ p| ^ 2 ∂((P.map (X n)).prod ξLaw) := by
    calc ∫ x, |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 ∂(P.map (X n))
        ≤ ∫ x, (∫ z, |Φ x z| ^ 2 ∂ξLaw) ∂(P.map (X n)) :=
          integral_mono_ae hInt_dV2_map hInt_prod.integral_prod_left hjensen
      _ = ∫ p, |Function.uncurry Φ p| ^ 2 ∂((P.map (X n)).prod ξLaw) :=
          (integral_prod _ hInt_prod).symm
  have hnext_eq : ∫ p, |Function.uncurry Φ p| ^ 2 ∂((P.map (X n)).prod ξLaw) =
      momentFunctional P X T N (n + 1) 2 (deltaV v vHat) := by
    rw [← hmap_prod, integral_map ((measurable_emPath hEM hPoly.measurable_vHat n).prodMk
      (hEM.measurable_ξSeq (n + 1))).aemeasurable hΦsq_meas.aestronglyMeasurable]
    have heq_om : ∫ ω, |Function.uncurry Φ (X n ω, ξSeq (n + 1) ω)| ^ 2 ∂P =
        ∫ ω, |deltaV v vHat (timeGrid T N (n + 1)) (X (n + 1) ω)| ^ 2 ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Function.uncurry_apply_pair, Φ, X, h, tn]
        rw [emPath_succ, htn1_eq])
    have hmeas_sq : StronglyMeasurable fun x ↦ |deltaV v vHat (timeGrid T N (n + 1)) x| ^ 2 := by
      rw [htn1_eq]
      exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable
        hdv_meas.stronglyMeasurable
    rw [heq_om, ← integral_map (measurable_emPath hEM hPoly.measurable_vHat (n + 1)).aemeasurable
      hmeas_sq.aestronglyMeasurable,
      ← momentFunctional_two_eq_integral_map (measurable_emPath hEM hPoly.measurable_vHat (n + 1))
        (hEM.hasPDF_path (n + 1) hn) hmeas_sq]
  have hcur_eq : momentFunctional P X T N n 2 (fun t x ↦ deltaV2 Pξ ξ μ σ v vHat h t x) =
      ∫ x, |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 ∂(P.map (X n)) :=
    momentFunctional_two_eq_integral_map (measurable_emPath hEM hPoly.measurable_vHat n)
      (hEM.hasPDF_path n hn.le) hdV2_sm
  refine ⟨hae_vHat, hInt_dV2_P, ?_⟩
  linarith [hle_map, hnext_eq, hcur_eq]

end JensenFubini

/-! ### Step `(iv)`: Backward Sum and Discrete Gronwall Estimates -/

section DiscreteGronwall

/-- Step `(iv)` backward sum inequality (Eq. (147)): summing
`M_n ≤ (1 + C_{\mathrm{st2}} h) (M_{n+1} + I_{4,n})` from `k` to `N - 1` and canceling
`∑_{n=k+1}^{N-1} M_n`. -/
theorem backward_step_sum_le {N : ℕ} {M I4 : ℕ → ℝ} {Cst2 h : ℝ}
    (hCst2 : 0 ≤ Cst2) (hh : 0 ≤ h) (hI4 : ∀ n, 0 ≤ I4 n)
    (hstep : ∀ n < N, M n ≤ (1 + Cst2 * h) * (M (n + 1) + I4 n))
    {k : ℕ} (hk : k < N) :
    M k ≤ Cst2 * h * ∑ n ∈ Finset.Ico (k + 1) (N + 1), M n + M N +
      (1 + Cst2 * h) * ∑ n ∈ Finset.range N, I4 n := by
  have hsum : ∑ n ∈ Finset.Ico k N, M n ≤
      (1 + Cst2 * h) * (∑ n ∈ Finset.Ico k N, M (n + 1) + ∑ n ∈ Finset.Ico k N, I4 n) := by
    calc ∑ n ∈ Finset.Ico k N, M n
        ≤ ∑ n ∈ Finset.Ico k N, (1 + Cst2 * h) * (M (n + 1) + I4 n) :=
          Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_Ico.mp hn).2
      _ = (1 + Cst2 * h) * ∑ n ∈ Finset.Ico k N, (M (n + 1) + I4 n) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 + Cst2 * h) * (∑ n ∈ Finset.Ico k N, M (n + 1) + ∑ n ∈ Finset.Ico k N, I4 n) := by
          rw [Finset.sum_add_distrib]
  have hLHS : ∑ n ∈ Finset.Ico k N, M n = M k + ∑ n ∈ Finset.Ico (k + 1) N, M n :=
    Finset.sum_eq_sum_Ico_succ_bot hk M
  have hRHS1 : ∑ n ∈ Finset.Ico k N, M (n + 1) = ∑ n ∈ Finset.Ico (k + 1) (N + 1), M n := by
    rw [Finset.sum_Ico_add' M k N 1]
  have hRHS2 : ∑ n ∈ Finset.Ico (k + 1) (N + 1), M n =
      ∑ n ∈ Finset.Ico (k + 1) N, M n + M N := by
    rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ N) M]
  have hI4_le : ∑ n ∈ Finset.Ico k N, I4 n ≤ ∑ n ∈ Finset.range N, I4 n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2) (fun _ _ _ ↦ hI4 _)
  have hq : 0 ≤ 1 + Cst2 * h := by positivity
  have hcomb : M k + ∑ n ∈ Finset.Ico (k + 1) N, M n ≤
      (1 + Cst2 * h) * (∑ n ∈ Finset.Ico (k + 1) (N + 1), M n + ∑ n ∈ Finset.range N, I4 n) := by
    calc M k + ∑ n ∈ Finset.Ico (k + 1) N, M n = ∑ n ∈ Finset.Ico k N, M n := hLHS.symm
      _ ≤ (1 + Cst2 * h) * (∑ n ∈ Finset.Ico k N, M (n + 1) + ∑ n ∈ Finset.Ico k N, I4 n) :=
          hsum
      _ ≤ (1 + Cst2 * h) *
            (∑ n ∈ Finset.Ico (k + 1) (N + 1), M n + ∑ n ∈ Finset.range N, I4 n) := by
          rw [hRHS1]; gcongr
  linarith [hRHS2]

/-- Step `(iv)` backward discrete Gronwall inequality (Eq. (149)): proved directly
from `Real.add_one_le_exp` (`1 + x ≤ exp x`). -/
theorem backward_discrete_gronwall {N : ℕ} {M I4 : ℕ → ℝ} {Cst2 T h : ℝ}
    (hCst2 : 0 ≤ Cst2) (hT : 0 < T) (hN : 0 < N) (hh : h = T / (N : ℝ))
    (hMN : 0 ≤ M N) (hI4 : ∀ n, 0 ≤ I4 n)
    (hstep : ∀ n < N, M n ≤ (1 + Cst2 * h) * (M (n + 1) + I4 n))
    {k : ℕ} (hk : k < N) :
    M k ≤ Real.exp (Cst2 * T) *
      ((1 + Cst2 * h) * M N + (1 + Cst2 * h) * ∑ n ∈ Finset.range N, I4 n) := by
  have hh_nn : 0 ≤ h := hh ▸ div_nonneg hT.le (Nat.cast_nonneg N)
  let q := 1 + Cst2 * h
  have hq1 : 1 ≤ q := by dsimp only [q]; linarith [mul_nonneg hCst2 hh_nn]
  have hback : ∀ m : ℕ, m ≤ N →
      M (N - m) ≤ q ^ m * (M N + ∑ j ∈ Finset.Ico (N - m) N, I4 j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmN : m ≤ N := Nat.le_of_succ_le hm
      have hsub : N - (m + 1) < N := by omega
      have hsucc : N - (m + 1) + 1 = N - m := by omega
      have hqpow : 1 ≤ q ^ m := one_le_pow₀ hq1
      have hI4_sub : I4 (N - (m + 1)) ≤ q ^ m * I4 (N - (m + 1)) :=
        le_mul_of_one_le_left (hI4 _) hqpow
      have hsplit : ∑ j ∈ Finset.Ico (N - (m + 1)) N, I4 j =
          I4 (N - (m + 1)) + ∑ j ∈ Finset.Ico (N - m) N, I4 j := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hsub I4, hsucc]
      calc M (N - (m + 1))
          ≤ q * (M (N - (m + 1) + 1) + I4 (N - (m + 1))) := hstep _ hsub
        _ = q * (M (N - m) + I4 (N - (m + 1))) := by rw [hsucc]
        _ ≤ q * (q ^ m * (M N + ∑ j ∈ Finset.Ico (N - m) N, I4 j) +
              q ^ m * I4 (N - (m + 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add (ih hmN) hI4_sub) (by positivity)
        _ = q ^ (m + 1) * (M N + (I4 (N - (m + 1)) + ∑ j ∈ Finset.Ico (N - m) N, I4 j)) := by
            rw [pow_succ']; ring
        _ = q ^ (m + 1) * (M N + ∑ j ∈ Finset.Ico (N - (m + 1)) N, I4 j) := by rw [← hsplit]
  have hk_eq : N - (N - k) = k := Nat.sub_sub_self hk.le
  have hmk := hk_eq ▸ hback (N - k) (Nat.sub_le N k)
  have hIco_le : ∑ j ∈ Finset.Ico k N, I4 j ≤ ∑ j ∈ Finset.range N, I4 j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ ↦ hI4 _)
  have hqN : q ^ (N - k) ≤ q ^ N := pow_le_pow_right₀ hq1 (Nat.sub_le N k)
  have hexp : q ^ N ≤ Real.exp (Cst2 * T) := by
    have h1 : q ≤ Real.exp (Cst2 * h) := by simpa [q, add_comm] using Real.add_one_le_exp (Cst2 * h)
    calc q ^ N ≤ (Real.exp (Cst2 * h)) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp ((N : ℝ) * (Cst2 * h)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Cst2 * T) := by
          congr 1; rw [hh, mul_left_comm, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]
  have hsum_nn : 0 ≤ M N + ∑ j ∈ Finset.range N, I4 j :=
    add_nonneg hMN (Finset.sum_nonneg fun _ _ ↦ hI4 _)
  calc M k ≤ q ^ (N - k) * (M N + ∑ j ∈ Finset.Ico k N, I4 j) := hmk
    _ ≤ q ^ N * (M N + ∑ j ∈ Finset.range N, I4 j) :=
        mul_le_mul hqN (add_le_add le_rfl hIco_le) (add_nonneg hMN
          (Finset.sum_nonneg fun _ _ ↦ hI4 _)) (by positivity)
    _ ≤ Real.exp (Cst2 * T) * (M N + ∑ j ∈ Finset.range N, I4 j) :=
        mul_le_mul_of_nonneg_right hexp hsum_nn
    _ ≤ Real.exp (Cst2 * T) *
          (q * M N + q * ∑ j ∈ Finset.range N, I4 j) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hMN hq1)
          (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ hI4 _) hq1))
          (Real.exp_pos _).le

end DiscreteGronwall

/-! ### Main Theorem: Lemma 3 (`lem_priest`) -/

section MainStability

private lemma one_step_moment_and_integrable
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl CEM : ℝ}
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hInt_dR : ∀ n < N, Integrable (fun ω ↦
      |deltaR Pξ ξ μ σ f (T / (N : ℝ)) v vHat (timeGrid T N n)
        (emPath μ σ vHat T N X₀ ξSeq n ω)| ^ 2) P)
    (hh1 : T / (N : ℝ) ≤ 1)
    (hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * (T / (N : ℝ)) ≤ 1)
    {n : ℕ} (hn : n < N)
    (hInt_next : Integrable (fun ω ↦
      |deltaV v vHat (timeGrid T N (n + 1)) (emPath μ σ vHat T N X₀ ξSeq (n + 1) ω)| ^ 2) P) :
    let X := emPath μ σ vHat T N X₀ ξSeq
    let h := T / (N : ℝ)
    let Cloc := localTruncConst d q Pξ ξ Cg pv
    let Cst2 := stabilityConst2 Cnl Cf
    Integrable (fun ω ↦ |deltaV v vHat (timeGrid T N n) (X n ω)| ^ 2) P ∧
      momentFunctional P X T N n 2 (deltaV v vHat) ≤
        (1 + Cst2 * h) * (momentFunctional P X T N (n + 1) 2 (deltaV v vHat) +
          (3 * h * momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
            96 * Cloc ^ 2 * (1 + CEM) * h ^ 3)) := by
  intro X h Cloc Cst2
  have : IsProbabilityMeasure P := hEM.isProb
  have : IsProbabilityMeasure Pξ := hPoly.rdm_noise.isProb
  have : IsProbabilityMeasure ξLaw := by rw [← hξ_law]; infer_instance
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  let tn := timeGrid T N n
  have htn_mem : tn ∈ Set.Ico 0 T := by
    refine ⟨?_, ?_⟩
    · dsimp only [tn]; rw [timeGrid_apply]; exact mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    · dsimp only [tn]; rw [timeGrid_apply]
      calc (n : ℝ) * (T / (N : ℝ)) < (N : ℝ) * (T / (N : ℝ)) :=
            mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hh_pos
        _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
  have hhT : h ≤ T - tn := by
    have hmul : ((n + 1 : ℕ) : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh_pos.le
    rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'), Nat.cast_add, Nat.cast_one, add_mul,
      one_mul] at hmul
    dsimp only [tn, h] at *; rw [timeGrid_apply]; linarith
  have ⟨hae_vHat, hInt_dV2_P, hdV2_le⟩ :=
    momentFunctional_deltaV2_le hT hN hPoly hEM hξ_law hn hInt_next
  have htn1_mem : tn + h ∈ Set.Icc 0 T := ⟨by linarith [htn_mem.1], by linarith⟩
  have htn_icc : tn ∈ Set.Icc 0 T := ⟨htn_mem.1, htn_mem.2.le⟩
  have hv_tn : Measurable (v tn) :=
    ((hPoly.reg_v.spatial_contDiff4 tn htn_icc).of_le (m := 1) (by norm_num)).continuous.measurable
  have hv_tn1 : Measurable (v (tn + h)) :=
    ((hPoly.reg_v.spatial_contDiff4 (tn + h) htn1_mem).of_le (m := 1)
      (by norm_num)).continuous.measurable
  have hvHat_tn : Measurable (vHat tn) :=
    hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
  have hvHat_tn1 : Measurable (vHat (tn + h)) :=
    hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
  have hdv_meas : Measurable fun x ↦ |deltaV v vHat tn x| ^ 2 :=
    (continuous_abs.measurable.comp (hv_tn.sub hvHat_tn)).pow_const 2
  have hdR_sm : StronglyMeasurable fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 := by
    have hRv := measurable_rdmResidual_pair hEM (hf_meas tn htn_icc) hv_tn hv_tn1
    have hRvHat := measurable_rdmResidual_pair hEM (hf_meas tn htn_icc) hvHat_tn hvHat_tn1
    have h1 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ) =
        fun x ↦ ∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw :=
      funext fun x ↦ aemeasurable_to_int_eq hPoly.rdm_noise.measurable_ξ hξ_law hRv x
    have h2 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ) =
        fun x ↦ ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw :=
      funext fun x ↦ aemeasurable_to_int_eq hPoly.rdm_noise.measurable_ξ hξ_law hRvHat x
    have hsub : (fun x ↦ deltaR Pξ ξ μ σ f h v vHat tn x) = fun x ↦
        (∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw) -
          ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw := by
      ext x; rw [deltaR_apply]
      exact congr_arg₂ (· - ·) (congr_fun h1 x) (congr_fun h2 x)
    have hsm1 : StronglyMeasurable fun x ↦ ∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw :=
      hRv.stronglyMeasurable.integral_prod_right'
    have hsm2 : StronglyMeasurable fun x ↦ ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw :=
      hRvHat.stronglyMeasurable.integral_prod_right'
    rw [show (fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2) =
        fun x ↦ |(∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw) -
          ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw| ^ 2 by
        ext x; exact congr_arg (fun r ↦ |r| ^ 2) (congr_fun hsub x)]
    exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable (hsm1.sub hsm2)
  have hdR_map : Integrable (fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2) (P.map (X n)) :=
    (integrable_map_measure hdR_sm.aestronglyMeasurable
      (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable).mpr (hInt_dR n hn)
  have hdV2_sm : StronglyMeasurable fun x ↦ |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 := by
    let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ :=
      fun x z ↦ deltaV v vHat (tn + h) (emStep μ σ vHat h tn x z)
    have hΦ : Measurable (Function.uncurry Φ) :=
      (hv_tn1.sub hvHat_tn1).comp (measurable_emStep hEM hPoly.measurable_vHat h tn)
    have h1 : (fun x ↦ deltaV2 Pξ ξ μ σ v vHat h tn x) = fun x ↦ ∫ z, Φ x z ∂ξLaw :=
      funext fun x ↦ by
        rw [deltaV2_apply]; simp_rw [← emStep_apply μ σ vHat h tn x]
        exact aemeasurable_to_int_eq hPoly.rdm_noise.measurable_ξ hξ_law hΦ x
    have hsm : StronglyMeasurable fun x ↦ ∫ z, Φ x z ∂ξLaw :=
      hΦ.stronglyMeasurable.integral_prod_right
    simp_rw [h1]
    exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable hsm
  have hdV2_map : Integrable (fun x ↦ |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2) (P.map (X n)) :=
    (integrable_map_measure hdV2_sm.aestronglyMeasurable
      (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable).mpr hInt_dV2_P
  let barP := growthExponentBarP pv pμ pσ
  have hmom_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ (2 * barP)) :=
    measurable_const.add (continuous_norm.measurable.pow_const (2 * barP))
  have hmom_P : Integrable (fun ω ↦ 1 + ‖X n ω‖ ^ (2 * barP)) P :=
    (integrable_const 1).add (hEM.integrable_moment n hn.le)
  have hmom_map : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ (2 * barP))
      (P.map (X n)) :=
    (integrable_map_measure hmom_meas.aestronglyMeasurable
      (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable).mpr hmom_P
  let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (1 + Cst2 * h) * (|deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 +
      3 * h * |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 +
      96 * Cloc ^ 2 * h ^ 3 * (1 + ‖x‖ ^ (2 * barP)))
  have hrhs_map : Integrable rhs (P.map (X n)) :=
    ((hdV2_map.add (hdR_map.const_mul (3 * h))).add
      (hmom_map.const_mul (96 * Cloc ^ 2 * h ^ 3))).const_mul (1 + Cst2 * h)
  have hae_pt : ∀ᵐ x ∂(P.map (X n)), |deltaV v vHat tn x| ^ 2 ≤ rhs x := by
    filter_upwards [hae_vHat] with x hx
    exact pointwise_deltaV_sq_le hd hPoly hLip htn_mem hh_pos hh1 hhT hh_stab x hx
  have hdv_map : Integrable (fun x ↦ |deltaV v vHat tn x| ^ 2) (P.map (X n)) := by
    refine hrhs_map.mono' hdv_meas.aestronglyMeasurable ?_
    filter_upwards [hae_pt] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hdv_P : Integrable (fun ω ↦ |deltaV v vHat tn (X n ω)| ^ 2) P :=
    (integrable_map_measure hdv_meas.aestronglyMeasurable
      (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable).mp hdv_map
  have hmono : ∫ x, |deltaV v vHat tn x| ^ 2 ∂(P.map (X n)) ≤ ∫ x, rhs x ∂(P.map (X n)) :=
    integral_mono_ae hdv_map hrhs_map hae_pt
  have hrhs_eval : ∫ x, rhs x ∂(P.map (X n)) = (1 + Cst2 * h) *
      ((∫ x, |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 ∂(P.map (X n))) +
        3 * h * (∫ x, |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 ∂(P.map (X n))) +
        96 * Cloc ^ 2 * h ^ 3 * (∫ x, (1 + ‖x‖ ^ (2 * barP)) ∂(P.map (X n)))) := by
    have h12 : Integrable (fun x ↦ |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 +
        3 * h * |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2) (P.map (X n)) :=
      hdV2_map.add (hdR_map.const_mul _)
    dsimp only [rhs]
    rw [integral_const_mul, integral_add h12 (hmom_map.const_mul _),
      integral_add hdV2_map (hdR_map.const_mul _), integral_const_mul, integral_const_mul]
  have hmom_bd : ∫ x, (1 + ‖x‖ ^ (2 * barP)) ∂(P.map (X n)) ≤ 1 + CEM := by
    rw [integral_map (measurable_emPath hEM hPoly.measurable_vHat n).aemeasurable
        hmom_meas.aestronglyMeasurable,
      integral_add (integrable_const 1) (hEM.integrable_moment n hn.le),
      integral_const, probReal_univ, one_smul]
    linarith [hEM.moment_bound n hn.le]
  have hM_dv : momentFunctional P X T N n 2 (deltaV v vHat) =
      ∫ x, |deltaV v vHat tn x| ^ 2 ∂(P.map (X n)) :=
    momentFunctional_two_eq_integral_map (measurable_emPath hEM hPoly.measurable_vHat n)
      (hEM.hasPDF_path n hn.le) hdv_meas.stronglyMeasurable
  have hM_dV2 : momentFunctional P X T N n 2 (fun t x ↦ deltaV2 Pξ ξ μ σ v vHat h t x) =
      ∫ x, |deltaV2 Pξ ξ μ σ v vHat h tn x| ^ 2 ∂(P.map (X n)) :=
    momentFunctional_two_eq_integral_map (measurable_emPath hEM hPoly.measurable_vHat n)
      (hEM.hasPDF_path n hn.le) hdV2_sm
  have hM_dR : momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) =
      ∫ x, |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 ∂(P.map (X n)) :=
    momentFunctional_two_eq_integral_map (measurable_emPath hEM hPoly.measurable_vHat n)
      (hEM.hasPDF_path n hn.le) hdR_sm
  refine ⟨hdv_P, ?_⟩
  have hCst2_nn : 0 ≤ Cst2 := by dsimp only [Cst2]; rw [stabilityConst2_apply]; positivity
  calc momentFunctional P X T N n 2 (deltaV v vHat)
      = ∫ x, |deltaV v vHat tn x| ^ 2 ∂(P.map (X n)) := hM_dv
    _ ≤ ∫ x, rhs x ∂(P.map (X n)) := hmono
    _ = (1 + Cst2 * h) *
          (momentFunctional P X T N n 2 (fun t x ↦ deltaV2 Pξ ξ μ σ v vHat h t x) +
            3 * h * momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
            96 * Cloc ^ 2 * h ^ 3 * ∫ x, (1 + ‖x‖ ^ (2 * barP)) ∂(P.map (X n))) := by
        rw [hrhs_eval, hM_dV2, hM_dR]
    _ ≤ (1 + Cst2 * h) * (momentFunctional P X T N (n + 1) 2 (deltaV v vHat) +
          3 * h * momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
          96 * Cloc ^ 2 * (1 + CEM) * h ^ 3) := by
        have h96_prod : 96 * Cloc ^ 2 * h ^ 3 * ∫ x, (1 + ‖x‖ ^ (2 * barP)) ∂(P.map (X n)) ≤
            96 * Cloc ^ 2 * (1 + CEM) * h ^ 3 := by
          calc 96 * Cloc ^ 2 * h ^ 3 * ∫ x, (1 + ‖x‖ ^ (2 * barP)) ∂(P.map (X n))
              ≤ 96 * Cloc ^ 2 * h ^ 3 * (1 + CEM) := by gcongr
            _ = 96 * Cloc ^ 2 * (1 + CEM) * h ^ 3 := by ring
        gcongr
    _ = (1 + Cst2 * h) * (momentFunctional P X T N (n + 1) 2 (deltaV v vHat) +
          (3 * h * momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
            96 * Cloc ^ 2 * (1 + CEM) * h ^ 3)) := by ring

/-- **Lemma 3**: zero-stability of the RDM formulation Eq. (17) under
`PolyGrowthAssumptions`, `LipschitzNonlinearAssumptions`, and `EulerMaruyamaMomentAssumptions`.
States the step-size restriction in multiplicative form `(24 C_{\mathrm{nl}}^2 + 12 C_f^2) h ≤ 1`
(`h = T / N ≤ 1`), which also covers linear PDEs (`C_{\mathrm{nl}} = C_f = 0`). -/
theorem stability_moment_bound
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl CEM : ℝ}
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hInt_term : Integrable (fun ω ↦
      |v (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω) -
        vHat (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω)| ^ 2) P)
    (hInt_dR : ∀ n < N, Integrable (fun ω ↦
      |deltaR Pξ ξ μ σ f (T / (N : ℝ)) v vHat (timeGrid T N n)
        (emPath μ σ vHat T N X₀ ξSeq n ω)| ^ 2) P)
    (hh1 : T / (N : ℝ) ≤ 1)
    (hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * (T / (N : ℝ)) ≤ 1) :
    ∀ k ∈ Finset.range N,
      momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N k 2 (deltaV v vHat) ≤
        stabilityConst1 (localTruncConst d q Pξ ξ Cg pv) CEM Cnl Cf *
          Real.exp (stabilityConst2 Cnl Cf * T) *
          (momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N N 2 (deltaV v vHat) +
            (T / (N : ℝ)) * ∑ n ∈ Finset.range N,
              momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N n 2
                (deltaR Pξ ξ μ σ f (T / (N : ℝ)) v vHat) +
            T * (T / (N : ℝ)) ^ 2) := by
  let X := emPath μ σ vHat T N X₀ ξSeq
  let h := T / (N : ℝ)
  let Cloc := localTruncConst d q Pξ ξ Cg pv
  let Cst2 := stabilityConst2 Cnl Cf
  let Mfn : ℕ → ℝ := fun n ↦ momentFunctional P X T N n 2 (deltaV v vHat)
  let I4 : ℕ → ℝ := fun n ↦ 3 * h * momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
    96 * Cloc ^ 2 * (1 + CEM) * h ^ 3
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  have hCst2_nn : 0 ≤ Cst2 := by dsimp only [Cst2]; rw [stabilityConst2_apply]; positivity
  have hback_int : ∀ m ≤ N,
      Integrable (fun ω ↦ |deltaV v vHat (timeGrid T N (N - m)) (X (N - m) ω)| ^ 2) P := by
    intro m hm
    induction m with
    | zero => simpa [X] using hInt_term
    | succ m ih =>
      have hmN : m ≤ N := Nat.le_of_succ_le hm
      have hsub : N - (m + 1) < N := by omega
      have hsucc : N - (m + 1) + 1 = N - m := by omega
      have hnext := hsucc ▸ ih hmN
      exact (one_step_moment_and_integrable hd hT hN hPoly hLip hEM hξ_law hf_meas hInt_dR hh1
        hh_stab hsub hnext).1
  have hstep : ∀ n < N, Mfn n ≤ (1 + Cst2 * h) * (Mfn (n + 1) + I4 n) := fun n hn ↦ by
    have hn1_eq : N - (N - (n + 1)) = n + 1 := by omega
    have hnext : Integrable (fun ω ↦
        |deltaV v vHat (timeGrid T N (n + 1)) (X (n + 1) ω)| ^ 2) P :=
      hn1_eq ▸ hback_int (N - (n + 1)) (Nat.sub_le N (n + 1))
    exact (one_step_moment_and_integrable hd hT hN hPoly hLip hEM hξ_law hf_meas hInt_dR hh1
      hh_stab hn hnext).2
  have hMN : 0 ≤ Mfn N := by
    dsimp only [Mfn]; rw [momentFunctional_def]
    exact integral_nonneg fun x ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hI4_nn : ∀ n, 0 ≤ I4 n := fun n ↦ by
    have h1 : 0 ≤ momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) := by
      rw [momentFunctional_def]
      exact integral_nonneg fun x ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have hCEM : 0 ≤ 1 + CEM := by linarith [hEM.one_le_CEM]
    dsimp only [I4]; positivity
  intro k hk
  have hkN : k < N := Finset.mem_range.mp hk
  have hgron := backward_discrete_gronwall hCst2_nn hT hN rfl hMN hI4_nn hstep hkN
  have hsum_I4 : ∑ n ∈ Finset.range N, I4 n =
      3 * h * ∑ n ∈ Finset.range N, momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
        96 * Cloc ^ 2 * (1 + CEM) * T * h ^ 2 := by
    dsimp only [I4]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hNT : (N : ℝ) * h ^ 3 = T * h ^ 2 := by
      dsimp only [h]; rw [show h ^ 3 = h * h ^ 2 by ring, ← mul_assoc,
        mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]
    rw [show (N : ℝ) * (96 * Cloc ^ 2 * (1 + CEM) * h ^ 3) =
        96 * Cloc ^ 2 * (1 + CEM) * ((N : ℝ) * h ^ 3) by ring, hNT]
    ring
  have h1h : 1 + Cst2 * h ≤ 1 + Cst2 := by nlinarith [hh1, hCst2_nn]
  let Cst1 := stabilityConst1 Cloc CEM Cnl Cf
  have hC1 : 1 + Cst2 ≤ Cst1 := by
    dsimp only [Cst1, Cst2]; rw [stabilityConst1_def]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 3 * (1 + Cst2) ≤ Cst1 := by
    dsimp only [Cst1, Cst2]; rw [stabilityConst1_def]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : 96 * Cloc ^ 2 * (1 + CEM) * (1 + Cst2) ≤ Cst1 := by
    dsimp only [Cst1, Cst2]; rw [stabilityConst1_def]; exact le_max_right _ _
  have hsum_dR_nn : 0 ≤ ∑ n ∈ Finset.range N,
      momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) :=
    Finset.sum_nonneg fun n _ ↦ by
      rw [momentFunctional_def]
      exact integral_nonneg fun x ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hCEM : 0 ≤ 1 + CEM := by linarith [hEM.one_le_CEM]
  have hinner : (1 + Cst2 * h) * Mfn N + (1 + Cst2 * h) * ∑ n ∈ Finset.range N, I4 n ≤
      Cst1 * (Mfn N + h * ∑ n ∈ Finset.range N,
          momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) + T * h ^ 2) := by
    rw [hsum_I4]
    have ht1 : (1 + Cst2 * h) * Mfn N ≤ Cst1 * Mfn N :=
      mul_le_mul_of_nonneg_right (h1h.trans hC1) hMN
    have ht2 : (1 + Cst2 * h) * (3 * h * ∑ n ∈ Finset.range N,
        momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat)) ≤
        Cst1 * (h * ∑ n ∈ Finset.range N,
          momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat)) := by
      calc (1 + Cst2 * h) * (3 * h * ∑ n ∈ Finset.range N,
              momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat))
          ≤ (1 + Cst2) * (3 * h * ∑ n ∈ Finset.range N,
              momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat)) := by gcongr
        _ = 3 * (1 + Cst2) * (h * ∑ n ∈ Finset.range N,
              momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat)) := by ring
        _ ≤ Cst1 * (h * ∑ n ∈ Finset.range N,
              momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat)) := by gcongr
    have ht3 : (1 + Cst2 * h) * (96 * Cloc ^ 2 * (1 + CEM) * T * h ^ 2) ≤
        Cst1 * (T * h ^ 2) := by
      calc (1 + Cst2 * h) * (96 * Cloc ^ 2 * (1 + CEM) * T * h ^ 2)
          ≤ (1 + Cst2) * (96 * Cloc ^ 2 * (1 + CEM) * T * h ^ 2) := by gcongr
        _ = (96 * Cloc ^ 2 * (1 + CEM) * (1 + Cst2)) * (T * h ^ 2) := by ring
        _ ≤ Cst1 * (T * h ^ 2) := by gcongr
    linarith
  calc Mfn k ≤ Real.exp (Cst2 * T) *
          ((1 + Cst2 * h) * Mfn N + (1 + Cst2 * h) * ∑ n ∈ Finset.range N, I4 n) := hgron
    _ ≤ Real.exp (Cst2 * T) * (Cst1 * (Mfn N + h * ∑ n ∈ Finset.range N,
          momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) + T * h ^ 2)) :=
        mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
    _ = Cst1 * Real.exp (Cst2 * T) * (Mfn N + h * ∑ n ∈ Finset.range N,
          momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) + T * h ^ 2) := by ring

/-- **Lemma 3** (`min 1 (...)⁻¹` step-size corollary): recovers the literal
source condition `T / N ≤ min 1 (24 C_{\mathrm{nl}}^2 + 12 C_f^2)⁻¹` when
`0 < 24 C_{\mathrm{nl}}^2 + 12 C_f^2`. -/
theorem stability_moment_bound_of_pos
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl CEM : ℝ}
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hInt_term : Integrable (fun ω ↦
      |v (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω) -
        vHat (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω)| ^ 2) P)
    (hInt_dR : ∀ n < N, Integrable (fun ω ↦
      |deltaR Pξ ξ μ σ f (T / (N : ℝ)) v vHat (timeGrid T N n)
        (emPath μ σ vHat T N X₀ ξSeq n ω)| ^ 2) P)
    (hpos : 0 < 24 * Cnl ^ 2 + 12 * Cf ^ 2)
    (hh_le : T / (N : ℝ) ≤ min 1 (24 * Cnl ^ 2 + 12 * Cf ^ 2)⁻¹) :
    ∀ k ∈ Finset.range N,
      momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N k 2 (deltaV v vHat) ≤
        stabilityConst1 (localTruncConst d q Pξ ξ Cg pv) CEM Cnl Cf *
          Real.exp (stabilityConst2 Cnl Cf * T) *
          (momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N N 2 (deltaV v vHat) +
            (T / (N : ℝ)) * ∑ n ∈ Finset.range N,
              momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N n 2
                (deltaR Pξ ξ μ σ f (T / (N : ℝ)) v vHat) +
            T * (T / (N : ℝ)) ^ 2) := by
  have hh1 : T / (N : ℝ) ≤ 1 := hh_le.trans (min_le_left _ _)
  have hinv : T / (N : ℝ) ≤ (24 * Cnl ^ 2 + 12 * Cf ^ 2)⁻¹ := hh_le.trans (min_le_right _ _)
  have hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * (T / (N : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hinv hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')
  exact stability_moment_bound hd hT hN hPoly hLip hEM hξ_law hf_meas hInt_term hInt_dR hh1 hh_stab

end MainStability

end Papers.arxiv_2506_20308
