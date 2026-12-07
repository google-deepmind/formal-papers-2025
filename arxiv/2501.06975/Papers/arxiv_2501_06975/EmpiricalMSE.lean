module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06975.Defs
public import Papers.arxiv_2501_06975.GeneralizationGap
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2501_06975.CoveringBound
import Papers.arxiv_2501_06975.MultiMarginalDuality
import Papers.arxiv_2501_06975.MultiMarginalCharacterization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration

/-!
# Expected Empirical MSE Bounds for Monotone Curve Estimation

Formalization of the expected empirical mean squared error upper bounds (`Theorem \ref{main}`,
`MonotoneCurve.tex:648-651`, `supp_monotone.tex:95-182`) for *Monotone Curve Estimation via
Convex Duality* (`arXiv:2501.06975v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Explicit empirical MSE error constants `empErrConst m₂ lam k` and
  `empErrConstUncorr m₂ lam` matching `\eqref{empbound}` (`supp_monotone.tex:180-181`).
- Second-order Taylor upper and lower bounds for the quadratic lift $g_i(t) = f_i(t) + t^2 / 2$
  of functions $f_i \in \mathcal{C}_{\mathbf{m}}$ (`\eqref{2ndderivative}`).
- Global $1$-Lipschitzness of the monotone curve $\gamma_{\mathbf{f}} : \mathbb{R} \to
  \mathbb{R}^k$ under $c$-conjugacy (`norm_curveFromRealTuple_sub_le`).
- Expected empirical MSE bounds `expected_empiricalMSE_le` (general noise) and
  `expected_empiricalMSE_le_of_uncorrelated` (componentwise uncorrelated noise).

## Main declarations

- `Papers.arxiv_2501_06975.empErrConst`, `empErrConst_def`, `empErrConst_nonneg`,
  `empErrConst_pos`, `empErrConstUncorr`, `empErrConstUncorr_def`, `empErrConstUncorr_nonneg`,
  `empErrConstUncorr_pos`, `empErrConstUncorr_le_empErrConst`.
- `Papers.arxiv_2501_06975.add_quadHalf_le_of_mem_admissibleClass`,
  `le_add_quadHalf_of_mem_admissibleClass`, `norm_curveFromRealTuple_sub_le`.
- `Papers.arxiv_2501_06975.expected_empiricalMSE_le`,
  `expected_empiricalMSE_le_of_uncorrelated`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Empirical MSE constants -/

section EmpiricalConstants

/-- Explicit empirical MSE error constant
$C(m_2, \lambda, k) = \frac{(16\lambda + 4)k + 16\lambda + 2m_2 + 6}{2\lambda + 1}$
from `\eqref{empbound}` (`supp_monotone.tex:180`). -/
def empErrConst (m₂ lam : ℝ) (k : ℕ) : ℝ :=
  ((16 * lam + 4) * (k : ℝ) + 16 * lam + 2 * m₂ + 6) / (2 * lam + 1)

@[simp]
theorem empErrConst_def (m₂ lam : ℝ) (k : ℕ) :
    empErrConst m₂ lam k =
      ((16 * lam + 4) * (k : ℝ) + 16 * lam + 2 * m₂ + 6) / (2 * lam + 1) :=
  (rfl)

/-- `empErrConst m₂ lam k` is nonnegative whenever `m₂ ≥ 0` and `lam ≥ 0`. -/
theorem empErrConst_nonneg {m₂ lam : ℝ} (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ empErrConst m₂ lam k := by
  rw [empErrConst_def]; positivity

/-- `empErrConst m₂ lam k` is strictly positive whenever `m₂ ≥ 0` and `lam ≥ 0`. -/
theorem empErrConst_pos {m₂ lam : ℝ} (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam) (k : ℕ) :
    0 < empErrConst m₂ lam k := by
  rw [empErrConst_def]; positivity

/-- Explicit dimension-free empirical MSE error constant
$C_{\mathrm{uncorr}}(m_2, \lambda) = \frac{32\lambda + 2m_2 + 8}{2\lambda + 1}$
for uncorrelated noise from `\eqref{empbound}` (`supp_monotone.tex:181`). -/
def empErrConstUncorr (m₂ lam : ℝ) : ℝ :=
  (32 * lam + 2 * m₂ + 8) / (2 * lam + 1)

@[simp]
theorem empErrConstUncorr_def (m₂ lam : ℝ) :
    empErrConstUncorr m₂ lam = (32 * lam + 2 * m₂ + 8) / (2 * lam + 1) :=
  (rfl)

/-- `empErrConstUncorr m₂ lam` is nonnegative whenever `m₂ ≥ 0` and `lam ≥ 0`. -/
theorem empErrConstUncorr_nonneg {m₂ lam : ℝ} (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam) :
    0 ≤ empErrConstUncorr m₂ lam := by
  rw [empErrConstUncorr_def]; positivity

/-- `empErrConstUncorr m₂ lam` is strictly positive whenever `m₂ ≥ 0` and `lam ≥ 0`. -/
theorem empErrConstUncorr_pos {m₂ lam : ℝ} (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam) :
    0 < empErrConstUncorr m₂ lam := by
  rw [empErrConstUncorr_def]; positivity

/-- For `k ≥ 2` and `lam ≥ 0`, the uncorrelated empirical MSE constant is at most the general
empirical MSE constant. -/
theorem empErrConstUncorr_le_empErrConst {m₂ lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (hk : 2 ≤ k) :
    empErrConstUncorr m₂ lam ≤ empErrConst m₂ lam k := by
  rw [empErrConstUncorr_def, empErrConst_def]
  have hden : 0 < 2 * lam + 1 := by linarith
  have hmul : (16 * lam + 4) * 2 ≤ (16 * lam + 4) * (k : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by linarith)
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end EmpiricalConstants

/-! ### Part 2: Quadratic Taylor bounds and `1`-Lipschitzness of $\gamma_{\mathbf{f}}$ -/

section TaylorAndLipschitz

private lemma remainder_nonneg_of_deriv2_nonneg {h : ℝ → ℝ}
    (hd1 : Differentiable ℝ h) (hd2 : Differentiable ℝ (deriv h))
    (h2_nn : ∀ t : ℝ, 0 ≤ deriv (deriv h) t) (v u : ℝ) :
    h v + deriv h v * (u - v) ≤ h u := by
  let φ : ℝ → ℝ := fun t ↦ h t - (h v + deriv h v * (t - v))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (deriv h t - deriv h v) t := fun t ↦
    (hd1 t).hasDerivAt.sub
      (by simpa using (((hasDerivAt_id t).sub_const v).const_mul (deriv h v)).const_add (h v))
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hderiv_mono : Monotone (deriv h) := fun x y hxy ↦
    (monotoneOn_of_deriv_nonneg convex_univ hd2.continuous.continuousOn
      hd2.differentiableOn fun t _ ↦ h2_nn t) (Set.mem_univ x) (Set.mem_univ y) hxy
  have hφ_v : φ v = 0 := by simp [φ]
  have hφ_nn : 0 ≤ φ u := by
    rcases le_total v u with hvu | huv
    · refine hφ_v ▸ monotoneOn_of_deriv_nonneg (convex_Ici v) hφ_diff.continuous.continuousOn
        hφ_diff.differentiableOn (fun t ht ↦ ?_) Set.self_mem_Ici hvu hvu
      rw [(hφ_deriv t).deriv]
      exact sub_nonneg.mpr (hderiv_mono (by simpa [interior_Ici] using ht : v < t).le)
    · refine hφ_v ▸ antitoneOn_of_deriv_nonpos (convex_Iic v) hφ_diff.continuous.continuousOn
        hφ_diff.differentiableOn (fun t ht ↦ ?_) huv Set.self_mem_Iic huv
      rw [(hφ_deriv t).deriv]
      exact sub_nonpos.mpr (hderiv_mono (by simpa [interior_Iic] using ht : t < v).le)
  dsimp only [φ] at hφ_nn; linarith

private lemma hasDerivAt_quadHalf_local (t : ℝ) : HasDerivAt quadHalf t t := by
  have h : quadHalf = fun r : ℝ ↦ r ^ 2 / 2 := funext quadHalf_def
  rw [h]; convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring

/-- Second-order Taylor upper bound for the quadratic lift $g(t) = f(t) + t^2 / 2$ of any
$f \in \mathcal{C}_{\mathbf{m}}$ (`\eqref{2ndderivative}`). -/
theorem add_quadHalf_le_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (u v : ℝ) :
    f u + quadHalf u ≤
      f v + quadHalf v + (deriv f v + v) * (u - v) + (m₂ + 1) / 2 * (u - v) ^ 2 := by
  have hmem := mem_admissibleClass_iff.mp hf
  have hd1 : Differentiable ℝ f := hmem.1.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv f) := hmem.1.differentiable_deriv_two
  let h : ℝ → ℝ := fun t ↦ m₂ * quadHalf t - f t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (m₂ * t - deriv f t) t := fun t ↦
    ((hasDerivAt_quadHalf_local t).const_mul m₂).sub (hd1 t).hasDerivAt
  have hh_deriv_eq : deriv h = fun t ↦ m₂ * t - deriv f t := funext fun t ↦ (hh_deriv t).deriv
  have hh_deriv2 : ∀ t : ℝ, HasDerivAt (deriv h) (m₂ - deriv (deriv f) t) t := fun t ↦ by
    rw [hh_deriv_eq]
    have h1 : HasDerivAt (fun r : ℝ ↦ m₂ * r) m₂ t := by
      simpa using (hasDerivAt_id t).const_mul m₂
    exact h1.sub (hd2 t).hasDerivAt
  have hh2_nn : ∀ t : ℝ, 0 ≤ deriv (deriv h) t := fun t ↦ by
    have h2 : iteratedDeriv 2 f t = deriv (deriv f) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [(hh_deriv2 t).deriv]; linarith [h2, (hmem.2.2.2.1 t).2]
  have hrem := remainder_nonneg_of_deriv2_nonneg (fun t ↦ (hh_deriv t).differentiableAt)
    (fun t ↦ (hh_deriv2 t).differentiableAt) hh2_nn v u
  rw [(hh_deriv v).deriv] at hrem
  have hq_id : quadHalf u = quadHalf v + v * (u - v) + 1 / 2 * (u - v) ^ 2 := by
    simp only [quadHalf_def]; ring
  have hqm_id :
      m₂ * quadHalf u - m₂ * quadHalf v - m₂ * v * (u - v) = m₂ / 2 * (u - v) ^ 2 := by
    simp only [quadHalf_def]; ring
  dsimp only [h] at hrem; linarith

/-- Second-order Taylor lower bound for the quadratic lift $g(t) = f(t) + t^2 / 2$ of any
$f \in \mathcal{C}_{\mathbf{m}}$ (`\eqref{2ndderivative}`). -/
theorem le_add_quadHalf_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (u v : ℝ) :
    f v + quadHalf v + (deriv f v + v) * (u - v) + 1 / 2 * (u - v) ^ 2 ≤
      f u + quadHalf u := by
  have hmem := mem_admissibleClass_iff.mp hf
  have h2_nn : ∀ t : ℝ, 0 ≤ deriv (deriv f) t := fun t ↦ by
    have h2 : iteratedDeriv 2 f t = deriv (deriv f) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    linarith [h2, (hmem.2.2.2.1 t).1]
  have hrem := remainder_nonneg_of_deriv2_nonneg
    (hmem.1.differentiable (by decide)) hmem.1.differentiable_deriv_two h2_nn v u
  have hq_id : quadHalf u = quadHalf v + v * (u - v) + 1 / 2 * (u - v) ^ 2 := by
    simp only [quadHalf_def]; ring
  linarith

/-- Under $c$-conjugacy ($k \ge 1$), the parametrized curve $\gamma_{\mathbf{f}}$ is
$1$-Lipschitz on $\mathbb{R}$ (`supp_monotone.tex:129-133`). -/
theorem norm_curveFromRealTuple_sub_le {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ → ℝ}
    (hf : IsCConjugate (coeTuple f)) (s t : ℝ) :
    ‖curveFromRealTuple f s - curveFromRealTuple f t‖ ≤ |s - t| := by
  have hΓ := isCoordMonotone_zeroSetGamma hf.isInDuality
  have hs_mem := curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk hf s
  have ht_mem := curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk hf t
  have hs_sum := diagSum_curveFromTuple_eq_of_isCConjugate hk hf s
  have ht_sum := diagSum_curveFromTuple_eq_of_isCConjugate hk hf t
  have hs_eq : monotoneCurve (zeroSetGamma (coeTuple f)) s = curveFromRealTuple f s := by
    have h1 := monotoneCurve_diagSum_of_mem hΓ hs_mem
    rwa [hs_sum, ← curveFromRealTuple_def] at h1
  have ht_eq : monotoneCurve (zeroSetGamma (coeTuple f)) t = curveFromRealTuple f t := by
    have h1 := monotoneCurve_diagSum_of_mem hΓ ht_mem
    rwa [ht_sum, ← curveFromRealTuple_def] at h1
  rw [← hs_eq, ← ht_eq]
  exact norm_monotoneCurve_sub_le hΓ
    (by rw [mem_diagImage_iff]; exact ⟨_, hs_mem, hs_sum⟩)
    (by rw [mem_diagImage_iff]; exact ⟨_, ht_mem, ht_sum⟩)

end TaylorAndLipschitz

/-! ### Part 3: Pointwise quadratic bounds on `lossIntegrand` -/

section PointwiseBounds

private lemma norm_sq_eq_sum_sq {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    ‖y‖ ^ 2 = ∑ i : Fin k, (y.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma sq_diagSum_le_card_mul_norm_sq {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    (diagSum y) ^ 2 ≤ (k : ℝ) * ‖y‖ ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (y.ofLp i - y.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (y.ofLp i - y.ofLp j) ^ 2 =
      2 * ((k : ℝ) * ∑ i : Fin k, (y.ofLp i) ^ 2) - 2 * (∑ i : Fin k, y.ofLp i) ^ 2 := by
    have h1 : ∀ i j : Fin k,
        (y.ofLp i - y.ofLp j) ^ 2 = (y.ofLp i) ^ 2 - 2 * (y.ofLp i * y.ofLp j) + (y.ofLp j) ^ 2 :=
      fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    ring
  rw [diagSum_def, norm_sq_eq_sum_sq]; linarith

private lemma lossHReal_eq_sum_add_quadHalf_sub {k : ℕ} (f : Fin k → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    lossHReal f x =
      (∑ i : Fin k, f i (x.ofLp i)) + (∑ i : Fin k, quadHalf (x.ofLp i)) -
        quadHalf (diagSum x) := by
  rw [lossHReal_def, quadHalf_def]
  have h2 := two_mul_multiCost_eq x
  have hq : ∑ i : Fin k, quadHalf (x.ofLp i) = (∑ i : Fin k, (x.ofLp i) ^ 2) / 2 := by
    simp only [quadHalf_def, ← Finset.sum_div]
  rw [hq]; linarith

private lemma sum_add_quadHalf_eq_of_mem_zeroSetGamma {k : ℕ} {f : Fin k → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ zeroSetGamma (coeTuple f)) :
    (∑ i : Fin k, f i (x.ofLp i)) + (∑ i : Fin k, quadHalf (x.ofLp i)) =
      quadHalf (diagSum x) := by
  have h0 : lossH (coeTuple f) x = 0 := mem_zeroSetGamma_iff.mp hx
  rw [lossH_coeTuple, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
    lossHReal_eq_sum_add_quadHalf_sub] at h0
  linarith

private lemma deriv_add_proximalMap_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ admissibleClass m₀ m₁ m₂ m₃) (s : ℝ) :
    deriv φ (TauCeti.proximalMap (fun t ↦ (φ t : EReal)) 1 s) +
      TauCeti.proximalMap (fun t ↦ (φ t : EReal)) 1 s = s := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hφ
  set p := TauCeti.proximalMap (fun t ↦ (φ t : EReal)) 1 s
  have hsub := (mem_subdifferential_quadLift_iff hplc s p).mpr rfl
  rw [TauCeti.mem_subdifferential_iff] at hsub
  have hmin : IsLocalMin (fun t : ℝ ↦ (φ t + quadHalf t) - s * t) p :=
    Filter.Eventually.of_forall fun t ↦ by
      have h1 := hsub.2.2 t
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      dsimp only; linarith
  have hdiff : DifferentiableAt ℝ φ p :=
    ((mem_admissibleClass_iff.mp hφ).1.differentiable (by decide)) p
  have hd : HasDerivAt (fun t : ℝ ↦ (φ t + quadHalf t) - s * t) ((deriv φ p + p) - s) p :=
    (hdiff.hasDerivAt.add (hasDerivAt_quadHalf_local p)).sub
      (by simpa using (hasDerivAt_id p).const_mul s)
  linarith [hmin.hasDerivAt_eq_zero hd]

private lemma lossIntegrand_add_le_of_mem_zeroSetGamma {k : ℕ} (hk : 1 ≤ k)
    {m₀ m₁ m₂ m₃ lam : ℝ} (hlam : 0 ≤ lam) {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    (u r : EuclideanSpace ℝ (Fin k)) (hu : u ∈ zeroSetGamma (coeTuple f)) :
    lossIntegrand lam f (u + r) ≤
      (∑ i : Fin k, (deriv (f i) (u.ofLp i) + u.ofLp i) * r.ofLp i) -
        diagSum u * diagSum r + ((m₂ + 1) / 2 + 2 * lam) * ‖r‖ ^ 2 +
        (2 * lam - 1 / 2) * (diagSum r) ^ 2 := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    add_quadHalf_le_of_mem_admissibleClass (hf_adm i) ((u + r).ofLp i) (u.ofLp i)
  simp only [PiLp.add_apply, add_sub_cancel_left, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_add_quadHalf_eq_of_mem_zeroSetGamma hu, ← norm_sq_eq_sum_sq] at hsum
  have hdiag : quadHalf (diagSum (u + r)) =
      quadHalf (diagSum u) + diagSum u * diagSum r + 1 / 2 * (diagSum r) ^ 2 := by
    rw [diagSum_add]; simp only [quadHalf_def]; ring
  have hlossH : lossHReal f (u + r) ≤
      (∑ i : Fin k, (deriv (f i) (u.ofLp i) + u.ofLp i) * r.ofLp i) -
        diagSum u * diagSum r + (m₂ + 1) / 2 * ‖r‖ ^ 2 - 1 / 2 * (diagSum r) ^ 2 := by
    rw [lossHReal_eq_sum_add_quadHalf_sub]; simp only [PiLp.add_apply]; linarith
  have hu_eq : u = curveFromRealTuple f (diagSum u) := by
    rw [curveFromRealTuple_def]
    exact (lossH_eq_zero_iff_eq_curveFromTuple_of_isCConjugate hk hf_cconj u).mp
      (mem_zeroSetGamma_iff.mp hu)
  have hlip : ‖curveFromRealTuple f (diagSum u) - curveFromRealTuple f (diagSum (u + r))‖ ≤
      |diagSum r| := by
    have h1 := norm_curveFromRealTuple_sub_le hk hf_cconj (diagSum u) (diagSum (u + r))
    rwa [show diagSum u - diagSum (u + r) = -diagSum r by rw [diagSum_add]; ring, abs_neg] at h1
  have hnorm : ‖(u + r) - curveFromRealTuple f (diagSum (u + r))‖ ≤ |diagSum r| + ‖r‖ := by
    rw [show (u + r) - curveFromRealTuple f (diagSum (u + r)) =
        (curveFromRealTuple f (diagSum u) - curveFromRealTuple f (diagSum (u + r))) + r by
      nth_rw 1 [hu_eq]; abel]
    exact (norm_add_le _ _).trans (add_le_add hlip le_rfl)
  have hcurve_sq : ‖(u + r) - curveFromRealTuple f (diagSum (u + r))‖ ^ 2 ≤
      2 * (diagSum r) ^ 2 + 2 * ‖r‖ ^ 2 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_abs (diagSum r), sq_nonneg (|diagSum r| - ‖r‖)]
  have hlam_sq := mul_le_mul_of_nonneg_left hcurve_sq hlam
  rw [lossIntegrand_def]; linarith

private lemma le_lossIntegrand_of_admissible_cConj {k : ℕ} (hk : 1 ≤ k)
    {m₀ m₁ m₂ m₃ : ℝ} (lam : ℝ) {g : Fin k → ℝ → ℝ}
    (hg_adm : ∀ i : Fin k, g i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hg_cconj : IsCConjugate (coeTuple g)) (x : EuclideanSpace ℝ (Fin k)) :
    (1 / 2 + lam) * ‖x - curveFromRealTuple g (diagSum x)‖ ^ 2 ≤ lossIntegrand lam g x := by
  set s := diagSum x
  set γx := curveFromRealTuple g s
  have hγx_mem : γx ∈ zeroSetGamma (coeTuple g) := by
    dsimp only [γx]; rw [curveFromRealTuple_def]
    exact curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk hg_cconj s
  have hγx_sum : diagSum γx = s := by
    dsimp only [γx]; rw [curveFromRealTuple_def]
    exact diagSum_curveFromTuple_eq_of_isCConjugate hk hg_cconj s
  have hterm : ∀ i : Fin k,
      g i (γx.ofLp i) + quadHalf (γx.ofLp i) +
        s * (x.ofLp i - γx.ofLp i) + 1 / 2 * (x.ofLp i - γx.ofLp i) ^ 2 ≤
        g i (x.ofLp i) + quadHalf (x.ofLp i) := fun i ↦ by
    have h1 := le_add_quadHalf_of_mem_admissibleClass (hg_adm i) (x.ofLp i) (γx.ofLp i)
    have hd : deriv (g i) (γx.ofLp i) + γx.ofLp i = s := by
      have hcoe : coeTuple g i = fun t ↦ (g i t : EReal) := funext (coeTuple_apply g i)
      dsimp only [γx]; rw [curveFromRealTuple_apply_ofLp, hcoe]
      exact deriv_add_proximalMap_of_mem_admissibleClass (hg_adm i) s
    rwa [hd] at h1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hlin : ∑ i : Fin k, (x.ofLp i - γx.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, ← diagSum_def, ← diagSum_def, hγx_sum, sub_self]
  have hnorm : ∑ i : Fin k, (x.ofLp i - γx.ofLp i) ^ 2 = ‖x - γx‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]; rfl
  rw [sum_add_quadHalf_eq_of_mem_zeroSetGamma hγx_mem, hγx_sum, hlin, mul_zero, add_zero, hnorm]
    at hsum
  have hlossH : 1 / 2 * ‖x - γx‖ ^ 2 ≤ lossHReal g x := by
    rw [lossHReal_eq_sum_add_quadHalf_sub]; linarith
  rw [lossIntegrand_def]; linarith

private lemma norm_sq_sub_curve_ge_of_mem_zeroSetGamma {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → ℝ} (hf_cconj : IsCConjugate (coeTuple f))
    (u r : EuclideanSpace ℝ (Fin k)) (hu : u ∈ zeroSetGamma (coeTuple f))
    (γHat : ℝ → EuclideanSpace ℝ (Fin k)) :
    1 / 4 * ‖curveFromRealTuple f (diagSum (u + r)) - γHat (diagSum (u + r))‖ ^ 2 -
        (diagSum r) ^ 2 - ‖r‖ ^ 2 ≤
      1 / 2 * ‖(u + r) - γHat (diagSum (u + r))‖ ^ 2 := by
  set x := u + r
  set s := diagSum x
  set γ := curveFromRealTuple f
  have hu_eq : u = γ (diagSum u) := by
    dsimp only [γ]; rw [curveFromRealTuple_def]
    exact (lossH_eq_zero_iff_eq_curveFromTuple_of_isCConjugate hk hf_cconj u).mp
      (mem_zeroSetGamma_iff.mp hu)
  set a := γ s - γHat s
  set b := γ s - γ (s - diagSum r) - r
  have hab : a - b = x - γHat s := by
    have hs_sub : s - diagSum r = diagSum u := by dsimp only [s, x]; rw [diagSum_add]; ring
    dsimp only [a, b, x]; rw [hs_sub, ← hu_eq]; abel
  have ha_sq : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have hna : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa [sub_add_cancel] using norm_add_le (a - b) b
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hna 2
    nlinarith [sq_nonneg (‖a - b‖ - ‖b‖)]
  have hb_sq : ‖b‖ ^ 2 ≤ 2 * (diagSum r) ^ 2 + 2 * ‖r‖ ^ 2 := by
    have hlip : ‖γ s - γ (s - diagSum r)‖ ≤ |diagSum r| := by
      have h1 := norm_curveFromRealTuple_sub_le hk hf_cconj s (s - diagSum r)
      rwa [show s - (s - diagSum r) = diagSum r by ring] at h1
    have hnb : ‖b‖ ≤ |diagSum r| + ‖r‖ := (norm_sub_le _ _).trans (add_le_add hlip le_rfl)
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hnb 2
    nlinarith [sq_abs (diagSum r), sq_nonneg (|diagSum r| - ‖r‖)]
  rw [hab] at ha_sq; linarith

end PointwiseBounds

/-! ### Part 4: Measurability, $L^2$ integrability, and cross-term orthogonality -/

section IntegrabilityHelpers

private lemma integrable_sq_norm_sub_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {U R X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ ω, X ω = U ω + R ω) (hU_meas : Measurable U)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) (hR_sq : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := by
  refine Integrable.mono' ((hX_sq.const_mul 2).add (hR_sq.const_mul 2))
    (hU_meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  change ‖‖U ω‖ ^ 2‖ ≤ 2 * ‖X ω‖ ^ 2 + 2 * ‖R ω‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm : ‖U ω‖ ≤ ‖X ω‖ + ‖R ω‖ := by
    rw [show U ω = X ω - R ω by rw [hX_eq ω, add_sub_cancel_right]]; exact norm_sub_le _ _
  have h0 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg (‖X ω‖ - ‖R ω‖)]

private lemma integrable_sq_norm_snd_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {U R X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ ω, X ω = U ω + R ω) (hU_meas : Measurable U) (hR_meas : Measurable R)
    (hUR_indep : IndepFun U R P) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖R ω‖ ^ 2) P := by
  let S : ℕ → Set Ω := fun N ↦ U ⁻¹' {u : EuclideanSpace ℝ (Fin k) | ‖u‖ ≤ (N : ℝ)}
  have hS_meas : ∀ N : ℕ, MeasurableSet (S N) := fun N ↦
    (isClosed_le continuous_norm continuous_const).measurableSet.preimage hU_meas
  have hUnion : (⋃ N : ℕ, S N) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_preimage, Set.mem_ofPred_eq]
    exact exists_nat_ge ‖U ω‖
  have hpos_ex : ∃ N : ℕ, 0 < P (S N) := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ N : ℕ, P (S N) = 0 := fun N ↦ le_antisymm (hnone N) bot_le
    have hP_univ : P Set.univ = 0 := by
      rw [← hUnion]
      exact measure_iUnion_null h0
    simp at hP_univ
  obtain ⟨N, hN_pos⟩ := hpos_ex
  let f1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    ({u : EuclideanSpace ℝ (Fin k) | ‖u‖ ≤ (N : ℝ)}).indicator (fun _ ↦ 1)
  let f2 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (‖r‖ ^ 2)
  have hf1_meas : Measurable f1 :=
    measurable_const.indicator (isClosed_le continuous_norm continuous_const).measurableSet
  have hf2_meas : Measurable f2 := ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable
  have hind_f : IndepFun (f1 ∘ U) (f2 ∘ R) P := hUR_indep.comp hf1_meas hf2_meas
  have hlint_eq := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hf1_meas.comp hU_meas) (hf2_meas.comp hR_meas) hind_f
  have hleft_eq : (∫⁻ ω, (f1 ∘ U) ω ∂P) = P (S N) := by
    have h_ind : (f1 ∘ U) = (S N).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; simp [f1, S, Set.indicator_apply]
    rw [h_ind, lintegral_indicator (hS_meas N), lintegral_one, Measure.restrict_apply_univ]
  have hbound : ∀ ω, ((f1 ∘ U) * (f2 ∘ R)) ω ≤
      ENNReal.ofReal (2 * ‖X ω‖ ^ 2 + 2 * (N : ℝ) ^ 2) := fun ω ↦ by
    dsimp [f1, f2]
    by_cases hω : ‖U ω‖ ≤ (N : ℝ)
    · rw [Set.indicator_of_mem hω, one_mul]
      apply ENNReal.ofReal_le_ofReal
      have hR_eq : R ω = X ω - U ω := by rw [hX_eq ω, add_sub_cancel_left]
      have hnorm : ‖R ω‖ ≤ ‖X ω‖ + (N : ℝ) := by
        rw [hR_eq]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hω)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg (‖X ω‖ - (N : ℝ))]
    · rw [Set.indicator_of_notMem hω, zero_mul]
      exact bot_le
  have hint_top : Integrable (fun ω ↦ 2 * ‖X ω‖ ^ 2 + 2 * (N : ℝ) ^ 2) P :=
    (hX_sq.const_mul 2).add (integrable_const _)
  have hlint_fin : (∫⁻ ω, ENNReal.ofReal (2 * ‖X ω‖ ^ 2 + 2 * (N : ℝ) ^ 2) ∂P) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hint_top.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hprod_lt : P (S N) * (∫⁻ ω, (f2 ∘ R) ω ∂P) < ⊤ := by
    calc P (S N) * (∫⁻ ω, (f2 ∘ R) ω ∂P)
        = ∫⁻ ω, ((f1 ∘ U) * (f2 ∘ R)) ω ∂P := by rw [← hleft_eq, ← hlint_eq]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * ‖X ω‖ ^ 2 + 2 * (N : ℝ) ^ 2) ∂P := lintegral_mono hbound
      _ < ⊤ := hlint_fin
  have hR_lt : (∫⁻ ω, (f2 ∘ R) ω ∂P) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hN_pos.ne'] at hprod_lt
    exact (lt_irrefl ⊤) hprod_lt
  refine ⟨(hR_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hR_lt
  dsimp [f2]
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]

private lemma memLp_ofLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hY_meas : Measurable Y) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) (i : Fin k) :
    MemLp (fun ω ↦ (Y ω).ofLp i) 2 P := by
  have h_meas : Measurable (fun ω ↦ (Y ω).ofLp i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hY_meas
  refine (memLp_two_iff_integrable_sq h_meas.aestronglyMeasurable).mpr
    (Integrable.mono' hY_sq (h_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_eq_sum_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma integrable_diagSum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hY_meas : Measurable Y) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) :
    Integrable (fun ω ↦ (diagSum (Y ω)) ^ 2) P := by
  have h_meas := ((continuous_diagSum k).measurable.comp hY_meas).pow_const 2
  refine Integrable.mono' (hY_sq.const_mul (k : ℝ)) h_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_diagSum_le_card_mul_norm_sq (Y ω)

private lemma integrable_and_integral_zero_cross_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    (hm₂ : 0 ≤ m₂) {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    {U R : Ω → EuclideanSpace ℝ (Fin k)} (hU_meas : Measurable U) (hR_meas : Measurable R)
    (hUR_indep : IndepFun U R P) (hR_mean : ∀ i : Fin k, ∫ ω, (R ω).ofLp i ∂P = 0)
    (hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P) (hR_sq : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P)
    (i : Fin k) :
    Integrable (fun ω ↦ (deriv (f i) ((U ω).ofLp i) + (U ω).ofLp i) * (R ω).ofLp i) P ∧
      ∫ ω, (deriv (f i) ((U ω).ofLp i) + (U ω).ofLp i) * (R ω).ofLp i ∂P = 0 := by
  have hmem := mem_admissibleClass_iff.mp (hf_adm i)
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ deriv (f i) (u.ofLp i) + u.ofLp i
  let ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun r ↦ r.ofLp i
  have hφ_meas : Measurable φ :=
    ((hmem.1.continuous_deriv (by decide)).comp (EuclideanSpace.proj i).continuous |>.add
      (EuclideanSpace.proj i).continuous).measurable
  have hψ_meas : Measurable ψ := (EuclideanSpace.proj i).continuous.measurable
  have hφ_sq : Integrable (fun ω ↦ (φ (U ω)) ^ 2) P := by
    refine Integrable.mono'
      ((integrable_const (2 * m₁ ^ 2)).add (hU_sq.const_mul (2 * (m₂ + 1) ^ 2)))
      ((hφ_meas.comp hU_meas).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    change ‖(φ (U ω)) ^ 2‖ ≤ 2 * m₁ ^ 2 + 2 * (m₂ + 1) ^ 2 * ‖U ω‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hmem.1.differentiable_deriv_two x)
      (fun x _ ↦ by
        have h2 : iteratedDeriv 2 (f i) x = deriv (deriv (f i)) x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← h2, Real.norm_eq_abs, abs_of_nonneg (hmem.2.2.2.1 x).1]
        exact (hmem.2.2.2.1 x).2)
      convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((U ω).ofLp i))
    simp only [Real.norm_eq_abs, sub_zero] at hmv
    have hderiv_bd : |deriv (f i) ((U ω).ofLp i)| ≤ m₁ + m₂ * |(U ω).ofLp i| := by
      have htri := abs_add_le (deriv (f i) ((U ω).ofLp i) - deriv (f i) 0) (deriv (f i) 0)
      rw [sub_add_cancel] at htri; linarith [hmem.2.2.1]
    have hφ_abs : |φ (U ω)| ≤ m₁ + (m₂ + 1) * |(U ω).ofLp i| := by
      dsimp only [φ]
      exact (abs_add_le _ _).trans (by linarith)
    have hcoord_sq : ((U ω).ofLp i) ^ 2 ≤ ‖U ω‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsq1 : (φ (U ω)) ^ 2 ≤ (m₁ + (m₂ + 1) * |(U ω).ofLp i|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hφ_abs 2
    have hsq2 : (m₁ + (m₂ + 1) * |(U ω).ofLp i|) ^ 2 ≤
        2 * m₁ ^ 2 + 2 * (m₂ + 1) ^ 2 * ((U ω).ofLp i) ^ 2 := by
      nlinarith [sq_abs ((U ω).ofLp i), sq_nonneg (m₁ - (m₂ + 1) * |(U ω).ofLp i|)]
    have hmul_le : 2 * (m₂ + 1) ^ 2 * ((U ω).ofLp i) ^ 2 ≤ 2 * (m₂ + 1) ^ 2 * ‖U ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hcoord_sq (by positivity)
    linarith
  have hφ_memLp : MemLp (fun ω ↦ φ (U ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hφ_meas.comp hU_meas).aestronglyMeasurable).mpr hφ_sq
  have hψ_memLp : MemLp (fun ω ↦ ψ (R ω)) 2 P := memLp_ofLp_two hR_meas hR_sq i
  refine ⟨hφ_memLp.integrable_mul hψ_memLp, ?_⟩
  have heq := (hUR_indep.comp hφ_meas hψ_meas).integral_fun_mul_eq_mul_integral
    hφ_memLp.aestronglyMeasurable hψ_memLp.aestronglyMeasurable
  simp only [Function.comp_def, φ, ψ] at heq
  rw [heq, hR_mean i, mul_zero]

private lemma integrable_and_integral_zero_cross_diagSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {U R : Ω → EuclideanSpace ℝ (Fin k)} (hU_meas : Measurable U) (hR_meas : Measurable R)
    (hUR_indep : IndepFun U R P) (hR_mean : ∀ i : Fin k, ∫ ω, (R ω).ofLp i ∂P = 0)
    (hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P) (hR_sq : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P) :
    Integrable (fun ω ↦ diagSum (U ω) * diagSum (R ω)) P ∧
      ∫ ω, diagSum (U ω) * diagSum (R ω) ∂P = 0 := by
  have hdiag_meas : Measurable (diagSum (k := k)) := (continuous_diagSum k).measurable
  have hU_memLp : MemLp (fun ω ↦ diagSum (U ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hdiag_meas.comp hU_meas).aestronglyMeasurable).mpr
      (integrable_diagSum_sq hU_meas hU_sq)
  have hR_memLp : MemLp (fun ω ↦ diagSum (R ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hdiag_meas.comp hR_meas).aestronglyMeasurable).mpr
      (integrable_diagSum_sq hR_meas hR_sq)
  have hR_diag_mean : ∫ ω, diagSum (R ω) ∂P = 0 := by
    simp_rw [diagSum_def]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (memLp_ofLp_two hR_meas hR_sq i).integrable
      one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ hR_mean i
  refine ⟨hU_memLp.integrable_mul hR_memLp, ?_⟩
  have heq := (hUR_indep.comp hdiag_meas hdiag_meas).integral_fun_mul_eq_mul_integral
    hU_memLp.aestronglyMeasurable hR_memLp.aestronglyMeasurable
  simp only [Function.comp_def] at heq
  rw [heq, hR_diag_mean, mul_zero]

private lemma norm_sq_curveFromRealTuple_le {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {g : Fin k → ℝ → ℝ} (hg_adm : ∀ i : Fin k, g i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖curveFromRealTuple g (diagSum x)‖ ^ 2 ≤
      2 * (k : ℝ) * m₁ ^ 2 + 2 * (k : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  have hcoord : ∀ i : Fin k,
      ((curveFromRealTuple g (diagSum x)).ofLp i) ^ 2 ≤
        2 * m₁ ^ 2 + 2 * (k : ℝ) * ‖x‖ ^ 2 := fun i ↦ by
    rw [curveFromRealTuple_apply_ofLp]
    have hcoe : coeTuple g i = fun t ↦ (g i t : EReal) := funext (coeTuple_apply g i)
    have hbd : |TauCeti.proximalMap (coeTuple g i) 1 (diagSum x)| ≤ m₁ + |diagSum x| := by
      rw [hcoe]; exact abs_proximalMap_le_of_mem_admissibleClass (hg_adm i) (diagSum x)
    have hsq1 : (TauCeti.proximalMap (coeTuple g i) 1 (diagSum x)) ^ 2 ≤
        (m₁ + |diagSum x|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hsq2 : (m₁ + |diagSum x|) ^ 2 ≤ 2 * m₁ ^ 2 + 2 * (diagSum x) ^ 2 := by
      nlinarith [sq_abs (diagSum x), sq_nonneg (m₁ - |diagSum x|)]
    linarith [sq_diagSum_le_card_mul_norm_sq x]
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma norm_sub_curveFromRealTuple_sq_le {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {g : Fin k → ℝ → ℝ} (hg_adm : ∀ i : Fin k, g i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖x - curveFromRealTuple g (diagSum x)‖ ^ 2 ≤
      4 * (k : ℝ) * m₁ ^ 2 + (2 + 4 * (k : ℝ) ^ 2) * ‖x‖ ^ 2 := by
  have h0 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le x (curveFromRealTuple g (diagSum x))) 2
  have hsq2 := norm_sq_curveFromRealTuple_le hg_adm x
  nlinarith [sq_nonneg (‖x‖ - ‖curveFromRealTuple g (diagSum x)‖)]

private lemma integrable_lossIntegrand_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {m₀ m₁ m₂ m₃ lam : ℝ}
    (hm₁ : 0 ≤ m₁) (hlam : 0 ≤ lam)
    {f : Fin k → ℝ → ℝ} (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX_meas : Measurable X)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    Integrable (fun ω ↦ lossIntegrand lam f (X ω)) P := by
  have hcont_loss : Continuous (lossIntegrand lam f) := by
    have hH : Continuous (lossHReal f) := by
      rw [show lossHReal f = fun x ↦ (∑ i : Fin k, f i (EuclideanSpace.proj i x)) - multiCost x by
        ext x; exact lossHReal_apply f x]
      exact (continuous_finsetSum _ fun i _ ↦
        (mem_admissibleClass_iff.mp (hf_adm i)).1.continuous.comp
          (EuclideanSpace.proj i).continuous).sub (continuous_multiCost k)
    rw [show lossIntegrand lam f =
        fun x ↦ lossHReal f x + lam * ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2 by
      ext x; exact lossIntegrand_apply lam f x]
    exact hH.add (continuous_const.mul
      ((continuous_id.sub ((continuous_curveFromRealTuple hf_adm).comp
        (continuous_diagSum k))).norm.pow 2))
  let A : ℝ := (k : ℝ) * (m₀ + m₁) + 4 * lam * (k : ℝ) * m₁ ^ 2
  let B : ℝ := m₁ + (m₂ + 1) / 2 + 4 * lam + 4 * lam * (k : ℝ) ^ 2
  refine Integrable.mono' ((integrable_const A).add (hX_sq.const_mul B))
    (hcont_loss.measurable.comp hX_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  change ‖lossIntegrand lam f (X ω)‖ ≤ A + B * ‖X ω‖ ^ 2
  set x := X ω
  have hnonneg : 0 ≤ lossIntegrand lam f x := by
    rw [lossIntegrand_def]
    have hdual := ((isInDuality_def (coeTuple f)).mp hf_cconj.isInDuality).2 x
    rw [lossH_coeTuple, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hdual
    exact add_nonneg hdual (mul_nonneg hlam (sq_nonneg _))
  rw [Real.norm_of_nonneg hnonneg, lossIntegrand_def, lossHReal_def]
  have hterm : ∀ i : Fin k, f i (x.ofLp i) ≤
      (m₀ + m₁) + (m₁ + m₂ / 2) * (x.ofLp i) ^ 2 := fun i ↦ by
    have hmem := mem_admissibleClass_iff.mp (hf_adm i)
    have h1 := add_quadHalf_le_of_mem_admissibleClass (hf_adm i) (x.ofLp i) 0
    simp only [quadHalf_def, sub_zero, add_zero] at h1
    have hf0 : f i 0 ≤ m₀ := (abs_le.mp hmem.2.1).2
    have hmul : deriv (f i) 0 * x.ofLp i ≤ m₁ * |x.ofLp i| :=
      (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hmem.2.2.1 (abs_nonneg _))
    have hd0 : deriv (f i) 0 * x.ofLp i ≤ m₁ * (1 + (x.ofLp i) ^ 2) :=
      hmul.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs (x.ofLp i), sq_nonneg (|x.ofLp i| - 1)]) hm₁)
    linarith
  have hsum_f : ∑ i : Fin k, f i (x.ofLp i) ≤
      (k : ℝ) * (m₀ + m₁) + (m₁ + m₂ / 2) * ‖x‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← norm_sq_eq_sum_sq]; ring)
  have hneg_cost : -multiCost x ≤ 1 / 2 * ‖x‖ ^ 2 := by
    have h2 := two_mul_multiCost_eq x
    rw [← norm_sq_eq_sum_sq] at h2
    nlinarith [sq_nonneg (diagSum x)]
  have hlam_curve := mul_le_mul_of_nonneg_left (norm_sub_curveFromRealTuple_sq_le hf_adm x) hlam
  dsimp only [A, B]; nlinarith

private lemma integrable_norm_sq_sub_curve_hat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX_meas : Measurable X)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    {fHat : Ω → Fin k → ℝ → ℝ}
    (hfHat_adm : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hγHatX_meas : AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (X ω))) P) :
    Integrable (fun ω ↦ ‖X ω - curveFromRealTuple (fHat ω) (diagSum (X ω))‖ ^ 2) P := by
  refine Integrable.mono'
    ((integrable_const (4 * (k : ℝ) * m₁ ^ 2)).add (hX_sq.const_mul (2 + 4 * (k : ℝ) ^ 2)))
    ((hX_meas.aestronglyMeasurable.sub hγHatX_meas).norm.pow 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sub_curveFromRealTuple_sq_le (hfHat_adm ω) (X ω)

private lemma integrable_norm_sq_curve_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {f : Fin k → ℝ → ℝ} (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX_meas : Measurable X)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    {fHat : Ω → Fin k → ℝ → ℝ}
    (hfHat_adm : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hγHatX_meas : AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (X ω))) P) :
    Integrable (fun ω ↦
      ‖curveFromRealTuple f (diagSum (X ω)) -
        curveFromRealTuple (fHat ω) (diagSum (X ω))‖ ^ 2) P := by
  have hγ_meas : AEStronglyMeasurable (fun ω ↦ curveFromRealTuple f (diagSum (X ω))) P :=
    (((continuous_curveFromRealTuple hf_adm).comp (continuous_diagSum k)).measurable.comp
      hX_meas).aestronglyMeasurable
  refine Integrable.mono'
    ((integrable_const (8 * (k : ℝ) * m₁ ^ 2)).add (hX_sq.const_mul (8 * (k : ℝ) ^ 2)))
    ((hγ_meas.sub hγHatX_meas).norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h0 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (curveFromRealTuple f (diagSum (X ω)))
      (curveFromRealTuple (fHat ω) (diagSum (X ω)))) 2
  have h1 := norm_sq_curveFromRealTuple_le hf_adm (X ω)
  have h2 := norm_sq_curveFromRealTuple_le (hfHat_adm ω) (X ω)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖curveFromRealTuple f (diagSum (X ω))‖ -
    ‖curveFromRealTuple (fHat ω) (diagSum (X ω))‖)]

private lemma integral_diagSum_sq_eq_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {R : Ω → EuclideanSpace ℝ (Fin k)}
    (hR_meas : Measurable R) (hR_sq : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P)
    (hR_uncorr : ∀ i j : Fin k, i ≠ j → ∫ ω, (R ω).ofLp i * (R ω).ofLp j ∂P = 0) :
    ∫ ω, (diagSum (R ω)) ^ 2 ∂P = ∫ ω, ‖R ω‖ ^ 2 ∂P := by
  have hint_prod : ∀ i j : Fin k, Integrable (fun ω ↦ (R ω).ofLp i * (R ω).ofLp j) P :=
    fun i j ↦ (memLp_ofLp_two hR_meas hR_sq i).integrable_mul (memLp_ofLp_two hR_meas hR_sq j)
  have hexp : (fun ω ↦ (diagSum (R ω)) ^ 2) =
      fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, (R ω).ofLp i * (R ω).ofLp j := by
    ext ω; rw [diagSum_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  have hrow : ∀ i : Fin k,
      (∫ ω, ∑ j : Fin k, (R ω).ofLp i * (R ω).ofLp j ∂P) = ∫ ω, ((R ω).ofLp i) ^ 2 ∂P := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        (∫ ω, (R ω).ofLp i * (R ω).ofLp j ∂P) =
          if j = i then ∫ ω, ((R ω).ofLp i) ^ 2 ∂P else 0 := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp [sq]
      · simp [hji, hR_uncorr i j (Ne.symm hji)]
    rw [Finset.sum_congr rfl hsingle,
      Finset.sum_ite_eq' Finset.univ i (fun _ ↦ ∫ ω, ((R ω).ofLp i) ^ 2 ∂P)]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ by simpa only [sq] using hint_prod i i)]
  congr 1; ext ω; exact (norm_sq_eq_sum_sq (R ω)).symm

end IntegrabilityHelpers

/-! ### Part 5: Main Theorems (`Theorem \ref{main}`) -/

section MainTheorems

private lemma expected_empiricalMSE_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {m₀ m₁ m₂ m₃ lam : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam)
    {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    {U R X : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {R₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ m ω, X m ω = U m ω + R m ω)
    (hU_meas : ∀ m, Measurable (U m)) (hR_meas : ∀ m, Measurable (R m))
    (hU_mem : ∀ m, ∀ᵐ ω ∂P, U m ω ∈ zeroSetGamma (coeTuple f))
    (hUR_indep : ∀ m, IndepFun (U m) (R m) P)
    (hR_mean : ∀ m, ∀ i : Fin k, ∫ ω, (R m ω).ofLp i ∂P = 0)
    (hR_ident : ∀ m, ∫ ω, ‖R m ω‖ ^ 2 ∂P = ∫ ω, ‖R₀ ω‖ ^ 2 ∂P)
    (hX_sq : ∀ m, Integrable (fun ω ↦ ‖X m ω‖ ^ 2) P)
    (hR_sq : ∀ m, Integrable (fun ω ↦ ‖R m ω‖ ^ 2) P)
    {fHat : Ω → Fin k → ℝ → ℝ}
    (hfHat_adm : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hfHat_cconj : ∀ ω, IsCConjugate (coeTuple (fHat ω)))
    (hfHat_min : ∀ ω,
      (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fHat ω) (X m ω) ≤
        (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam f (X m ω))
    (hγHatX_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (X m ω))) P) :
    (2 * lam + 1) / 4 * empiricalMSE P X f fHat ≤
      (m₂ / 2 + 4 * lam + 3 / 2) * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) +
        (4 * lam + 1 / 2) * ((n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
    rw [show X m = fun ω ↦ U m ω + R m ω from funext (hX_eq m)]
    exact (hU_meas m).add (hR_meas m)
  have hU_sq : ∀ m, Integrable (fun ω ↦ ‖U m ω‖ ^ 2) P := fun m ↦
    integrable_sq_norm_sub_of_sq (hX_eq m) (hU_meas m) (hX_sq m) (hR_sq m)
  have hR_diag_sq : ∀ m, Integrable (fun ω ↦ (diagSum (R m ω)) ^ 2) P := fun m ↦
    integrable_diagSum_sq (hR_meas m) (hR_sq m)
  have hint_rhs : ∀ m, Integrable (fun ω ↦ lossIntegrand lam f (X m ω)) P := fun m ↦
    integrable_lossIntegrand_comp hm₁ hlam hf_adm hf_cconj (hX_meas m) (hX_sq m)
  have hint_lhs : ∀ m,
      Integrable (fun ω ↦ ‖X m ω - curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2) P :=
    fun m ↦ integrable_norm_sq_sub_curve_hat (hX_meas m) (hX_sq m) hfHat_adm (hγHatX_meas m)
  have hint_mse : ∀ m,
      Integrable (fun ω ↦
        ‖curveFromRealTuple f (diagSum (X m ω)) -
          curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2) P :=
    fun m ↦ integrable_norm_sq_curve_sub hf_adm (hX_meas m) (hX_sq m) hfHat_adm (hγHatX_meas m)
  let LHS : Ω → ℝ := fun ω ↦
    (1 / 2 + lam) * ((n : ℝ)⁻¹ * ∑ m : Fin n,
      ‖X m ω - curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2)
  let RHS : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam f (X m ω)
  have h_chain : ∫ ω, LHS ω ∂P ≤ ∫ ω, RHS ω ∂P := by
    refine integral_mono
      (((integrable_finsetSum Finset.univ fun m _ ↦ hint_lhs m).const_mul _).const_mul _)
      ((integrable_finsetSum Finset.univ fun m _ ↦ hint_rhs m).const_mul _) fun ω ↦ ?_
    have h1 : LHS ω ≤ (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fHat ω) (X m ω) := by
      dsimp only [LHS]; rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦
        le_lossIntegrand_of_admissible_cConj hk lam (hfHat_adm ω) (hfHat_cconj ω) (X m ω)
    exact h1.trans (hfHat_min ω)
  have h_upper_m : ∀ m : Fin n, ∫ ω, lossIntegrand lam f (X m ω) ∂P ≤
      ((m₂ + 1) / 2 + 2 * lam) * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) +
        (2 * lam - 1 / 2) * ∫ ω, (diagSum (R m ω)) ^ 2 ∂P := fun m ↦ by
    have hcross_i := fun i ↦ integrable_and_integral_zero_cross_coord hm₂ hf_adm
      (hU_meas m) (hR_meas m) (hUR_indep m) (hR_mean m) (hU_sq m) (hR_sq m) i
    have hcross_diag := integrable_and_integral_zero_cross_diagSum (hU_meas m) (hR_meas m)
      (hUR_indep m) (hR_mean m) (hU_sq m) (hR_sq m)
    let f1 : Ω → ℝ := fun ω ↦
      ∑ i : Fin k, (deriv (f i) ((U m ω).ofLp i) + (U m ω).ofLp i) * (R m ω).ofLp i
    let f2 : Ω → ℝ := fun ω ↦ diagSum (U m ω) * diagSum (R m ω)
    let f3 : Ω → ℝ := fun ω ↦ ((m₂ + 1) / 2 + 2 * lam) * ‖R m ω‖ ^ 2
    let f4 : Ω → ℝ := fun ω ↦ (2 * lam - 1 / 2) * (diagSum (R m ω)) ^ 2
    have hI1 : Integrable f1 P := integrable_finsetSum Finset.univ fun i _ ↦ (hcross_i i).1
    have hI3 : Integrable f3 P := (hR_sq m).const_mul _
    have hI4 : Integrable f4 P := (hR_diag_sq m).const_mul _
    have hU12 : Integrable (f1 - f2) P := hI1.sub hcross_diag.1
    have hU123 : Integrable (f1 - f2 + f3) P := hU12.add hI3
    have hint_le := integral_mono_ae (hint_rhs m) (hU123.add hI4) (by
      filter_upwards [hU_mem m] with ω hUω
      change lossIntegrand lam f (X m ω) ≤ f1 ω - f2 ω + f3 ω + f4 ω
      dsimp only [f1, f2, f3, f4]; rw [hX_eq m ω]
      exact lossIntegrand_add_le_of_mem_zeroSetGamma hk hlam hf_adm hf_cconj
        (U m ω) (R m ω) hUω)
    refine hint_le.trans_eq ?_
    have hU12' : Integrable (fun x ↦ f1 x - f2 x) P := hU12
    have hU123' : Integrable (fun x ↦ f1 x - f2 x + f3 x) P := hU123
    rw [show (fun x ↦ (f1 - f2 + f3 + f4) x) = fun x ↦ (f1 x - f2 x + f3 x) + f4 x from rfl]
    rw [integral_add hU123' hI4, integral_add hU12' hI3, integral_sub hI1 hcross_diag.1]
    dsimp only [f1, f2, f3, f4]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hcross_i i).1,
      integral_const_mul, integral_const_mul, hR_ident m,
      Finset.sum_eq_zero fun i _ ↦ (hcross_i i).2, hcross_diag.2, sub_zero, zero_add]
  have h_upper : ∫ ω, RHS ω ∂P ≤
      ((m₂ + 1) / 2 + 2 * lam) * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) +
        (2 * lam - 1 / 2) * ((n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P) := by
    dsimp only [RHS]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_rhs m]
    have hsum_le : (∑ m : Fin n, ∫ ω, lossIntegrand lam f (X m ω) ∂P) ≤
        (n : ℝ) * (((m₂ + 1) / 2 + 2 * lam) * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P)) +
          (2 * lam - 1 / 2) * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P :=
      (Finset.sum_le_sum fun m _ ↦ h_upper_m m).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum])
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    refine hmul.trans_eq ?_; field_simp [hn_pos.ne']
  have h_lower_m : ∀ m : Fin n,
      1 / 4 * (∫ ω, ‖curveFromRealTuple f (diagSum (X m ω)) -
        curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 ∂P) -
        (∫ ω, (diagSum (R m ω)) ^ 2 ∂P) - (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) ≤
        1 / 2 * ∫ ω, ‖X m ω - curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 ∂P := fun m ↦ by
    let g1 : Ω → ℝ := fun ω ↦
      1 / 4 * ‖curveFromRealTuple f (diagSum (X m ω)) -
        curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2
    let g2 : Ω → ℝ := fun ω ↦ (diagSum (R m ω)) ^ 2
    let g3 : Ω → ℝ := fun ω ↦ ‖R m ω‖ ^ 2
    have hL1 : Integrable g1 P := (hint_mse m).const_mul _
    have hL3 : Integrable g3 P := hR_sq m
    have hL12 : Integrable (g1 - g2) P := hL1.sub (hR_diag_sq m)
    have hint_ge := integral_mono_ae (hL12.sub hL3) ((hint_lhs m).const_mul _) (by
      filter_upwards [hU_mem m] with ω hUω
      change g1 ω - g2 ω - g3 ω ≤
        1 / 2 * ‖X m ω - curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2
      dsimp only [g1, g2, g3]; rw [hX_eq m ω]
      exact norm_sq_sub_curve_ge_of_mem_zeroSetGamma hk hf_cconj (U m ω) (R m ω) hUω
        (curveFromRealTuple (fHat ω)))
    rw [integral_const_mul] at hint_ge
    refine le_trans (le_of_eq ?_) hint_ge
    have hL12' : Integrable (fun x ↦ g1 x - g2 x) P := hL12
    rw [show (fun x ↦ (g1 - g2 - g3) x) = fun x ↦ (g1 x - g2 x) - g3 x from rfl]
    rw [integral_sub hL12' hL3, integral_sub hL1 (hR_diag_sq m)]
    dsimp only [g1, g2, g3]; rw [integral_const_mul, hR_ident m]
  have h_emp_eq : empiricalMSE P X f fHat =
      (n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω,
        ‖curveFromRealTuple f (diagSum (X m ω)) -
          curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 ∂P := by
    rw [empiricalMSE_def, integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_mse m]
  have h_lower :
      (2 * lam + 1) / 4 * empiricalMSE P X f fHat -
        (2 * lam + 1) * ((n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P) -
        (2 * lam + 1) * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) ≤ ∫ ω, LHS ω ∂P := by
    have hLHS_eq : ∫ ω, LHS ω ∂P =
        (2 * lam + 1) * ((n : ℝ)⁻¹ * ∑ m : Fin n,
          1 / 2 * ∫ ω, ‖X m ω - curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 ∂P) := by
      dsimp only [LHS]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun m _ ↦ hint_lhs m, ← Finset.mul_sum]; ring
    have hsum_ge := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ h_lower_m m
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    rw [← Finset.mul_sum] at hsum_ge
    have havg_ge :
        1 / 4 * empiricalMSE P X f fHat -
          ((n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P) -
          (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) ≤
          (n : ℝ)⁻¹ * ∑ m : Fin n, 1 / 2 * ∫ ω,
            ‖X m ω - curveFromRealTuple (fHat ω) (diagSum (X m ω))‖ ^ 2 ∂P := by
      rw [h_emp_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
      refine le_trans (le_of_eq ?_) hmul; field_simp [hn_pos.ne']
    have hmul2 := mul_le_mul_of_nonneg_left havg_ge (by linarith : 0 ≤ 2 * lam + 1)
    rw [hLHS_eq]; linarith
  linarith [h_lower.trans (h_chain.trans h_upper)]

/-- **Theorem `main` (general noise)** (`MonotoneCurve.tex:648-651`, `supp_monotone.tex:95-180`):
under the additive monotone curve model $\mathbf{X}_m = \mathbf{U}_m + \mathbf{R}_m$ with
$\mathbf{U}_m \in \Gamma_{\mathbf{f}}$ a.s., $\mathbf{U}_m \perp \mathbf{R}_m$,
$\mathbb{E}[\mathbf{R}_m] = \mathbf{0}$, $\mathbb{E}[\|\mathbf{R}_m\|^2] =
\mathbb{E}[\|\mathbf{R}_0\|^2]$,
and $c$-conjugate admissible empirical minimizer $\widehat{\mathbf{f}}$, the expected empirical MSE
satisfies $E_n^{\mathrm{emp}} \le C(m_2, \lambda, k) \, \mathbb{E}[\|\mathbf{R}_0\|^2]$. -/
theorem expected_empiricalMSE_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {m₀ m₁ m₂ m₃ lam : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam)
    {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    {U R X : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {R₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ m ω, X m ω = U m ω + R m ω)
    (hU_meas : ∀ m, Measurable (U m)) (hR_meas : ∀ m, Measurable (R m))
    (hU_mem : ∀ m, ∀ᵐ ω ∂P, U m ω ∈ zeroSetGamma (coeTuple f))
    (hUR_indep : ∀ m, IndepFun (U m) (R m) P)
    (hR_mean : ∀ m, ∀ i : Fin k, ∫ ω, (R m ω).ofLp i ∂P = 0)
    (hR_ident : ∀ m, ∫ ω, ‖R m ω‖ ^ 2 ∂P = ∫ ω, ‖R₀ ω‖ ^ 2 ∂P)
    (hX_sq : ∀ m, Integrable (fun ω ↦ ‖X m ω‖ ^ 2) P)
    {fHat : Ω → Fin k → ℝ → ℝ}
    (hfHat_adm : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hfHat_cconj : ∀ ω, IsCConjugate (coeTuple (fHat ω)))
    (hfHat_min : ∀ ω,
      (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fHat ω) (X m ω) ≤
        (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam f (X m ω))
    (hγHatX_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (X m ω))) P) :
    empiricalMSE P X f fHat ≤ empErrConst m₂ lam k * ∫ ω, ‖R₀ ω‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_sq : ∀ m, Integrable (fun ω ↦ ‖R m ω‖ ^ 2) P := fun m ↦
    integrable_sq_norm_snd_of_indepFun (hX_eq m) (hU_meas m) (hR_meas m) (hUR_indep m) (hX_sq m)
  have hcore := expected_empiricalMSE_core (by omega : 1 ≤ k) hn hm₁ hm₂ hlam hf_adm hf_cconj
    hX_eq hU_meas hR_meas hU_mem hUR_indep hR_mean hR_ident hX_sq hR_sq
    hfHat_adm hfHat_cconj hfHat_min hγHatX_meas
  set ER : ℝ := ∫ ω, ‖R₀ ω‖ ^ 2 ∂P
  have hER_nn : 0 ≤ ER := integral_nonneg fun ω ↦ sq_nonneg _
  have hES_le : (n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P ≤ (k : ℝ) * ER := by
    have hm_le : ∀ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P ≤ (k : ℝ) * ER := fun m ↦ by
      have h1 := integral_mono (integrable_diagSum_sq (hR_meas m) (hR_sq m))
        ((hR_sq m).const_mul (k : ℝ)) fun ω ↦ sq_diagSum_le_card_mul_norm_sq (R m ω)
      rwa [integral_const_mul, hR_ident m] at h1
    have hsum_le : (∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P) ≤ (n : ℝ) * ((k : ℝ) * ER) :=
      (Finset.sum_le_sum fun m _ ↦ hm_le m).trans_eq (by simp)
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    rwa [inv_mul_cancel_left₀ hn_pos.ne'] at hmul
  have hterm_le : (4 * lam + 1 / 2) * ((n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P) ≤
      (4 * lam + 1) * (k : ℝ) * ER := by
    have h1 := mul_le_mul_of_nonneg_left hES_le (by linarith : 0 ≤ 4 * lam + 1 / 2)
    have h2 : (4 * lam + 1 / 2) * ((k : ℝ) * ER) ≤ (4 * lam + 1) * (k : ℝ) * ER := by
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hER_nn]
    exact h1.trans h2
  have hscaled : (2 * lam + 1) / 4 * empiricalMSE P X f fHat ≤
      ((m₂ / 2 + 4 * lam + 3 / 2) + (4 * lam + 1) * (k : ℝ)) * ER :=
    hcore.trans (by linarith)
  have hdiv := (le_div_iff₀' (by linarith : 0 < (2 * lam + 1) / 4)).mpr hscaled
  refine hdiv.trans_eq ?_
  rw [empErrConst_def]
  have hne : 2 * lam + 1 ≠ 0 := by linarith
  field_simp; ring

/-- **Theorem `main` (uncorrelated noise)** (`MonotoneCurve.tex:650-651`,
`supp_monotone.tex:181`): when the noise coordinates are mutually uncorrelated
($\mathbb{E}[R_{m,i} R_{m,j}] = 0$ for $i \ne j$), the empirical MSE constant improves to the
dimension-free constant $C_{\mathrm{uncorr}}(m_2, \lambda)$. -/
theorem expected_empiricalMSE_le_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {m₀ m₁ m₂ m₃ lam : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam)
    {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    {U R X : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {R₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ m ω, X m ω = U m ω + R m ω)
    (hU_meas : ∀ m, Measurable (U m)) (hR_meas : ∀ m, Measurable (R m))
    (hU_mem : ∀ m, ∀ᵐ ω ∂P, U m ω ∈ zeroSetGamma (coeTuple f))
    (hUR_indep : ∀ m, IndepFun (U m) (R m) P)
    (hR_mean : ∀ m, ∀ i : Fin k, ∫ ω, (R m ω).ofLp i ∂P = 0)
    (hR_ident : ∀ m, ∫ ω, ‖R m ω‖ ^ 2 ∂P = ∫ ω, ‖R₀ ω‖ ^ 2 ∂P)
    (hX_sq : ∀ m, Integrable (fun ω ↦ ‖X m ω‖ ^ 2) P)
    {fHat : Ω → Fin k → ℝ → ℝ}
    (hfHat_adm : ∀ ω, ∀ i : Fin k, fHat ω i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hfHat_cconj : ∀ ω, IsCConjugate (coeTuple (fHat ω)))
    (hfHat_min : ∀ ω,
      (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fHat ω) (X m ω) ≤
        (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam f (X m ω))
    (hγHatX_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fHat ω) (diagSum (X m ω))) P)
    (hR_uncorr : ∀ m, ∀ i j : Fin k, i ≠ j →
      ∫ ω, (R m ω).ofLp i * (R m ω).ofLp j ∂P = 0) :
    empiricalMSE P X f fHat ≤ empErrConstUncorr m₂ lam * ∫ ω, ‖R₀ ω‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_sq : ∀ m, Integrable (fun ω ↦ ‖R m ω‖ ^ 2) P := fun m ↦
    integrable_sq_norm_snd_of_indepFun (hX_eq m) (hU_meas m) (hR_meas m) (hUR_indep m) (hX_sq m)
  have hcore := expected_empiricalMSE_core (by omega : 1 ≤ k) hn hm₁ hm₂ hlam hf_adm hf_cconj
    hX_eq hU_meas hR_meas hU_mem hUR_indep hR_mean hR_ident hX_sq hR_sq
    hfHat_adm hfHat_cconj hfHat_min hγHatX_meas
  set ER : ℝ := ∫ ω, ‖R₀ ω‖ ^ 2 ∂P
  have hES_eq : (n : ℝ)⁻¹ * ∑ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P = ER := by
    have hm_eq : ∀ m : Fin n, ∫ ω, (diagSum (R m ω)) ^ 2 ∂P = ER := fun m ↦
      (integral_diagSum_sq_eq_of_uncorrelated (hR_meas m) (hR_sq m) (hR_uncorr m)).trans
        (hR_ident m)
    simp_rw [hm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  rw [hES_eq] at hcore
  have hscaled : (2 * lam + 1) / 4 * empiricalMSE P X f fHat ≤
      (m₂ / 2 + 8 * lam + 2) * ER :=
    hcore.trans (le_of_eq (by ring))
  have hdiv := (le_div_iff₀' (by linarith : 0 < (2 * lam + 1) / 4)).mpr hscaled
  refine hdiv.trans_eq ?_
  rw [empErrConstUncorr_def]
  have hne : 2 * lam + 1 ≠ 0 := by linarith
  field_simp; ring

/-- **Theorem `cor:gen_error` (combined generalized MSE bound)** (`MonotoneCurve.tex:656-663`):
combining the empirical MSE bound (`Theorem \ref{main}`) and the generalization gap bound yields
$E_n^{\mathrm{gen}} \le C(m_2, \lambda, k)\,\mathbb{E}[\|\mathbf{R}_0\|^2] +
C'(m_1, \kappa)\,k\,n^{-1/3}$. -/
theorem generalizedMSE_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {m₀ m₁ m₂ m₃ lam κ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    {U R X : Fin n → Ω → EuclideanSpace ℝ (Fin k)}
    {R₀ Y₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ m ω, X m ω = U m ω + R m ω)
    (hU_meas : ∀ m, Measurable (U m)) (hR_meas : ∀ m, Measurable (R m))
    (hY₀_meas : Measurable Y₀)
    (hU_mem : ∀ m, ∀ᵐ ω ∂P, U m ω ∈ zeroSetGamma (coeTuple f))
    (hUR_indep : ∀ m, IndepFun (U m) (R m) P)
    (hR_mean : ∀ m, ∀ i : Fin k, ∫ ω, (R m ω).ofLp i ∂P = 0)
    (hR_ident : ∀ m, ∫ ω, ‖R m ω‖ ^ 2 ∂P = ∫ ω, ‖R₀ ω‖ ^ 2 ∂P)
    (hX_sq : ∀ m, Integrable (fun ω ↦ ‖X m ω‖ ^ 2) P)
    (hX_indep : iIndepFun X P)
    (hXY₀_ident : ∀ m, IdentDistrib (X m) Y₀ P P)
    (hY₀_supp : ∀ᵐ ω ∂P, diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ)
    {fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hfHat_cconj : ∀ ω, IsCConjugate (coeTuple (fun i ↦ (fHat ω i).1)))
    (hfHat_min : ∀ ω,
      (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fun i ↦ (fHat ω i).1) (X m ω) ≤
        (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam f (X m ω))
    (hfHat_meas : Measurable fHat)
    (hfHat_indep : IndepFun fHat Y₀ P) :
    generalizedMSE P Y₀ f (fun ω i ↦ (fHat ω i).1) ≤
      empErrConst m₂ lam k * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) +
        genErrConst m₁ κ * (k : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
    rw [show X m = U m + R m from funext (hX_eq m)]; exact (hU_meas m).add (hR_meas m)
  have hγHatX_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (X m ω))) P := fun m ↦
    (measurable_curveFromRealTuple_comp _ hfHat_meas (X m) (hX_meas m)).aestronglyMeasurable
  have hemp := expected_empiricalMSE_le hk hn hm₁ hm₂ hlam hf_adm hf_cconj
    hX_eq hU_meas hR_meas hU_mem hUR_indep hR_mean hR_ident hX_sq
    (fun ω i ↦ (fHat ω i).2) hfHat_cconj hfHat_min hγHatX_meas
  have hgap := abs_generalizedMSE_sub_empiricalMSE_le hn hm₁ hκ hf_adm
    hX_meas hY₀_meas hX_indep hXY₀_ident hY₀_supp hfHat_meas hfHat_indep
  linarith [(abs_le.mp hgap).2]

/-- **Theorem `cor:gen_error` (uncorrelated noise)** (`MonotoneCurve.tex:656-663`):
combining the uncorrelated empirical MSE bound and the generalization gap bound yields the
dimension-free noise coefficient $C_{\mathrm{uncorr}}(m_2, \lambda)$. -/
theorem generalizedMSE_le_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {m₀ m₁ m₂ m₃ lam κ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    {f : Fin k → ℝ → ℝ}
    (hf_adm : ∀ i : Fin k, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hf_cconj : IsCConjugate (coeTuple f))
    {U R X : Fin n → Ω → EuclideanSpace ℝ (Fin k)}
    {R₀ Y₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hX_eq : ∀ m ω, X m ω = U m ω + R m ω)
    (hU_meas : ∀ m, Measurable (U m)) (hR_meas : ∀ m, Measurable (R m))
    (hY₀_meas : Measurable Y₀)
    (hU_mem : ∀ m, ∀ᵐ ω ∂P, U m ω ∈ zeroSetGamma (coeTuple f))
    (hUR_indep : ∀ m, IndepFun (U m) (R m) P)
    (hR_mean : ∀ m, ∀ i : Fin k, ∫ ω, (R m ω).ofLp i ∂P = 0)
    (hR_ident : ∀ m, ∫ ω, ‖R m ω‖ ^ 2 ∂P = ∫ ω, ‖R₀ ω‖ ^ 2 ∂P)
    (hX_sq : ∀ m, Integrable (fun ω ↦ ‖X m ω‖ ^ 2) P)
    (hX_indep : iIndepFun X P)
    (hXY₀_ident : ∀ m, IdentDistrib (X m) Y₀ P P)
    (hY₀_supp : ∀ᵐ ω ∂P, diagSum (Y₀ ω) ∈ Set.Icc (-κ) κ)
    {fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hfHat_cconj : ∀ ω, IsCConjugate (coeTuple (fun i ↦ (fHat ω i).1)))
    (hfHat_min : ∀ ω,
      (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fun i ↦ (fHat ω i).1) (X m ω) ≤
        (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam f (X m ω))
    (hfHat_meas : Measurable fHat)
    (hfHat_indep : IndepFun fHat Y₀ P)
    (hR_uncorr : ∀ m, ∀ i j : Fin k, i ≠ j →
      ∫ ω, (R m ω).ofLp i * (R m ω).ofLp j ∂P = 0) :
    generalizedMSE P Y₀ f (fun ω i ↦ (fHat ω i).1) ≤
      empErrConstUncorr m₂ lam * (∫ ω, ‖R₀ ω‖ ^ 2 ∂P) +
        genErrConst m₁ κ * (k : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
    rw [show X m = U m + R m from funext (hX_eq m)]; exact (hU_meas m).add (hR_meas m)
  have hγHatX_meas : ∀ m, AEStronglyMeasurable
      (fun ω ↦ curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (X m ω))) P := fun m ↦
    (measurable_curveFromRealTuple_comp _ hfHat_meas (X m) (hX_meas m)).aestronglyMeasurable
  have hemp := expected_empiricalMSE_le_of_uncorrelated hk hn hm₁ hm₂ hlam hf_adm hf_cconj
    hX_eq hU_meas hR_meas hU_mem hUR_indep hR_mean hR_ident hX_sq
    (fun ω i ↦ (fHat ω i).2) hfHat_cconj hfHat_min hγHatX_meas hR_uncorr
  have hgap := abs_generalizedMSE_sub_empiricalMSE_le hn hm₁ hκ hf_adm
    hX_meas hY₀_meas hX_indep hXY₀_ident hY₀_supp hfHat_meas hfHat_indep
  linarith [(abs_le.mp hgap).2]

end MainTheorems

end Papers.arxiv_2501_06975

end
end
