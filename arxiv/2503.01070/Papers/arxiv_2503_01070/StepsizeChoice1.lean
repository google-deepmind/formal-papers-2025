module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.Defs
public import Papers.arxiv_2503_01070.StepsizeChoice1Roots
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2503_01070.StepAnalysis

/-!
# Adaptive Forward-Backward-Forward Splitting: Stepsize Choice 1 and Convergence

Formalization of Subsections 4.2 and 4.2.1 of Chorobura, Necoara, and Pesquet
(`arXiv:2503.01070v1`), proved under standard Lean axioms:
- **Stepsize Choice 1**: root `afbfBarGamma1`, predicate `IsStepsizeChoice1`, basic bounds, and
  canonical realizations (`isStepsizeChoice1_exact`, `isStepsizeChoice1_clamp`,
  `isStepsizeChoice1_min`).
- **Step inequality & upper bound**: forward-difference bound, sharp bound $\gamma_k \le \eta$
  with strictness criteria, boundary counterexample `stepsize1_boundary_eta_counterexample`, and
  closed-form QCQP quartic / fractional cubic specializations.
- **Asymptotic, weak Minty & sublinear convergence**: dimension-free Fejér monotonicity and
  square-summability on complete real inner product spaces, strong convergence and finite-window
  $O(1/\sqrt{k})$ rates on proper and Euclidean spaces under $0$-weak Minty, pseudo-monotonicity,
  and $\rho$-weak Minty with bounded domain, plus weak Minty counterexamples.

## Main declarations

- `afbfBarGamma1`, `IsStepsizeChoice1`, `isStepsizeChoice1_exact`, `isStepsizeChoice1_clamp`,
  `isStepsizeChoice1_min`, `IsStepsizeChoice1.mul_sq_norm_forward_diff_le`,
  `IsStepsizeChoice1.gamma_le_stepsizeEta`, `IsStepsizeChoice1.gamma_lt_stepsizeEta_of_α_lt`,
  `IsStepsizeChoice1.gamma_lt_stepsizeEta_of_pos_coeff`,
  `IsStepsizeChoice1.gamma_lt_stepsizeEta_of_lt_barGamma`,
  `stepsize1_boundary_eta_counterexample`.
- `afbfBarGamma1_qcqp_eq`, `afbfBarGamma1_qcqp_zero_eq`, `afbfBarGamma1_quadFrac_iff_cubic`,
  `existsUnique_pos_afbfBarGamma1_quadFrac_cubic`, `afbfBarGamma1_quadFrac_eq_sqrt`.
- `isFejerMonotone_afbfIter_of_weakMinty_zero_stepsize1`, `isFejerMonotone_afbfIter_stepsize1`,
  `summable_afbfIter_sub_afbfPSeq_sq_of_weakMinty_zero_stepsize1`,
  `summable_afbfZSeq_sub_afbfQSeq_sq_of_weakMinty_zero_stepsize1`,
  `summable_afbfStepsize1_sq_of_nonempty`, `exists_stepsize1MinBound_of_weakMinty_zero`,
  `afbfStepsize1_convergence_of_weakMinty_zero`, `afbfStepsize1_convergence`,
  `afbfStepsize1_convergence_euclideanSpace`.
- `weakMinty_exponent_omission_counterexample`, `weakMinty_alphaMin_margin_counterexample`,
  `norm_afbfIter_succ_sub_sq_le_of_weakMinty_stepsize1`,
  `isFejerMonotone_and_summable_of_weakMinty_stepsize1`,
  `exists_pos_domain_envelope_bounds_of_isBounded`, `afbfStepsize1_weakMinty_convergence`,
  `exists_weakMinty_convergence_of_isBounded`,
  `afbfStepsize1_weakMinty_convergence_euclideanSpace`.
- `window_rate_of_weakMinty_zero_stepsize1`, `afbfStepsize1_sublinear_rate_explicit`,
  `afbfStepsize1_sublinear_rate_of_weakMinty_zero`, `afbfStepsize1_sublinear_rate`,
  `afbfStepsize1_sublinear_rate_euclideanSpace`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Subsection 4.2, Eq. (38), Remark 3 (lines 928–981): `afbfBarGamma1`,
  `IsStepsizeChoice1`, `isStepsizeChoice1_exact`, `isStepsizeChoice1_clamp`,
  `isStepsizeChoice1_min`.
- Lemma 1, Eq. (40) (lines 983–1037):
  `IsStepsizeChoice1.mul_sq_norm_forward_diff_le`, `IsStepsizeChoice1.gamma_le_stepsizeEta`,
  `IsStepsizeChoice1.gamma_lt_stepsizeEta_of_α_lt`,
  `IsStepsizeChoice1.gamma_lt_stepsizeEta_of_pos_coeff`,
  `stepsize1_boundary_eta_counterexample`.
- Eq. (44) and fractional cubic reduction (lines 1039–1071): `afbfBarGamma1_qcqp_eq`,
  `afbfBarGamma1_qcqp_zero_eq`, `afbfBarGamma1_quadFrac_iff_cubic`,
  `existsUnique_pos_afbfBarGamma1_quadFrac_cubic`, `afbfBarGamma1_quadFrac_eq_sqrt`.
- Theorem 1 (lines 1089–1261): `isFejerMonotone_afbfIter_stepsize1`,
  `summable_afbfStepsize1_sq_of_nonempty`, `exists_stepsize1MinBound_of_weakMinty_zero`,
  `afbfStepsize1_convergence`, `afbfStepsize1_convergence_euclideanSpace`.
- Definition 5 (Eq. (59)), Remark 4(ii), Eq. (63) (lines 1267–1338):
  `afbfStepsize1_convergence_of_weakMinty_zero`,
  `weakMinty_exponent_omission_counterexample`, `weakMinty_alphaMin_margin_counterexample`,
  `norm_afbfIter_succ_sub_sq_le_of_weakMinty_stepsize1`,
  `isFejerMonotone_and_summable_of_weakMinty_stepsize1`,
  `exists_pos_domain_envelope_bounds_of_isBounded`, `afbfStepsize1_weakMinty_convergence`,
  `exists_weakMinty_convergence_of_isBounded`,
  `afbfStepsize1_weakMinty_convergence_euclideanSpace`.
- Theorem 2 (lines 1341–1391): `window_rate_of_weakMinty_zero_stepsize1`,
  `afbfStepsize1_sublinear_rate_explicit`, `afbfStepsize1_sublinear_rate_of_weakMinty_zero`,
  `afbfStepsize1_sublinear_rate`, `afbfStepsize1_sublinear_rate_euclideanSpace`.

## Formalization Notes

- **Boundary equality in Lemma 1, Eq. (40) (lines 993, 1036)**: Step 2(a) permits
  $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$ and the generalized Lipschitz condition permits
  $a = b = c = 0$, so at $\alpha_k = \alpha_{\max}$ the exact root attains $\gamma_0 = \eta$.
  `stepsize1_boundary_eta_counterexample` constructs an operator-level instance on
  `EuclideanSpace ℝ (Fin 1)` satisfying all standing hypotheses with $\gamma_0 = \eta = 1/2$; we
  prove $\gamma_k \le \eta$ unconditionally and $\gamma_k < \eta$ under each sharp condition.
- **Envelope exponents and contraction margin in Weak Minty Remark (lines 1290, 1323, 1330)**:
  Eq. (60) writes $b(z) d(z) \le R_b$ and $c(z) d(z) \le R_c$ without the exponents
  $\theta - 2$ and $\beta - 2$ needed on line 1323; `weakMinty_exponent_omission_counterexample`
  exhibits a bounded-domain instance on `EuclideanSpace ℝ (Fin 1)` satisfying Eq. (60)
  where $\bar{\gamma}_0$ falls strictly below the line-1323 radical. Line 1330 also writes
  $1 - \alpha_{\min}$ instead of $1 - \alpha_{\max}$, refuted in
  `weakMinty_alphaMin_margin_counterexample` and repaired in
  `afbfStepsize1_weakMinty_convergence`.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Stepsize Choice 1 Specification and Canonical Realizations -/

section StepsizeChoice1Spec

/-- State-dependent stepsize root $\bar{\gamma}(x)$ solving
$b(x) d(x)^{\theta - 2} \gamma^\theta + c(x) d(x)^{\beta - 2} \gamma^\beta +
(L_B^2 + a(x)) \gamma^2 = \alpha / 2$ with $d(x) = \zeta \|A(x) + B(x)\| + \tau$. -/
noncomputable def afbfBarGamma1 {H : Type*} [NormedAddCommGroup H] (A B : H → H) (LB ζ τ : ℝ)
    (a b c : H → ℝ) (θ β α : ℝ) (x : H) : ℝ :=
  stepsize1Root LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) θ β α

/-- Definitional unfolding of `afbfBarGamma1`. -/
theorem afbfBarGamma1_def {H : Type*} [NormedAddCommGroup H] (A B : H → H) (LB ζ τ : ℝ)
    (a b c : H → ℝ) (θ β α : ℝ) :
    afbfBarGamma1 A B LB ζ τ a b c θ β α =
      fun x ↦ stepsize1Root LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) θ β α := by rfl

@[simp, grind =] theorem afbfBarGamma1_apply {H : Type*} [NormedAddCommGroup H] (A B : H → H)
    (LB ζ τ : ℝ) (a b c : H → ℝ) (θ β α : ℝ) (x : H) :
    afbfBarGamma1 A B LB ζ τ a b c θ β α x =
      stepsize1Root LB (a x) (b x) (c x) (afbfDirBound A B ζ τ x) θ β α := by rfl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Adaptive stepsize selection rule for $\mu = 2$: tolerances $0 < \alpha_{\min} \le
\alpha_{\max} < 1$, safeguard $\sigma > 0$, $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$, and
$\gamma_k \in [\sigma, \bar{\gamma}_k]$ when $\sigma \le \bar{\gamma}_k$, otherwise
$\gamma_k = \bar{\gamma}_k$. -/
structure IsStepsizeChoice1 (A B : H → H) (C : H → Set H) (LB ζ τ θ β : ℝ) (a b c : H → ℝ)
    (αMin αMax σ : ℝ) (α γ : ℕ → ℝ) (x₀ : H) : Prop where
  /-- The lower tolerance bound $\alpha_{\min}$ is strictly positive. -/
  pos_αMin : 0 < αMin
  /-- The tolerance bounds satisfy $\alpha_{\min} \le \alpha_{\max}$. -/
  αMin_le_αMax : αMin ≤ αMax
  /-- The upper tolerance bound satisfies $\alpha_{\max} < 1$. -/
  αMax_lt_one : αMax < 1
  /-- The stepsize safeguard parameter $\sigma$ is strictly positive. -/
  pos_σ : 0 < σ
  /-- At each step $k$, $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$. -/
  α_mem : ∀ k, αMin ≤ α k ∧ α k ≤ αMax
  /-- At each step $k$, $\gamma_k \in [\sigma, \bar{\gamma}_k]$ if $\sigma \le \bar{\gamma}_k$,
  and $\gamma_k = \bar{\gamma}_k$ otherwise. -/
  gamma_rule : ∀ k,
    let γBar := afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)
    if σ ≤ γBar then σ ≤ γ k ∧ γ k ≤ γBar else γ k = γBar

/-- Strict positivity $\alpha_k > 0$ along any trajectory satisfying `IsStepsizeChoice1`. -/
theorem IsStepsizeChoice1.α_pos {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ} {a b c : H → ℝ}
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    0 < α k :=
  h.pos_αMin.trans_le (h.α_mem k).1

/-- Strict upper bound $\alpha_k < 1$ along any trajectory satisfying `IsStepsizeChoice1`. -/
theorem IsStepsizeChoice1.α_lt_one {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    α k < 1 :=
  (h.α_mem k).2.trans_lt h.αMax_lt_one

/-- Every stepsize chosen by `IsStepsizeChoice1` satisfies $\gamma_k \le \bar{\gamma}_k$. -/
theorem IsStepsizeChoice1.gamma_le_barGamma {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    γ k ≤ afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k) := by
  have hk := h.gamma_rule k; dsimp only at hk
  split_ifs at hk with hσ
  · exact hk.2
  · exact hk.le

/-- Every stepsize chosen by `IsStepsizeChoice1` satisfies $\min(\sigma, \bar{\gamma}_k) \le
\gamma_k$. -/
theorem IsStepsizeChoice1.min_sigma_barGamma_le_gamma {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (h : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    min σ (afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) ≤ γ k := by
  have hk := h.gamma_rule k; dsimp only at hk
  split_ifs at hk with hσ
  · exact (min_le_left _ _).trans hk.1
  · exact (min_le_right _ _).trans hk.symm.le

/-- Canonical exact-root adaptive trajectory $\gamma_k = \bar{\gamma}_k$ satisfies
`IsStepsizeChoice1` for any valid $(\alpha_{\min}, \alpha_{\max}, \sigma, \alpha)$. -/
theorem isStepsizeChoice1_exact (A B : H → H) (C : H → Set H) (LB ζ τ θ β : ℝ) (a b c : H → ℝ)
    {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) (hαMax : αMax < 1)
    (hσ : 0 < σ) {α : ℕ → ℝ} (hα : ∀ k, αMin ≤ α k ∧ α k ≤ αMax) (x₀ : H) :
    IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α
      (afbfAdaptiveGamma A B C (fun k x ↦ afbfBarGamma1 A B LB ζ τ a b c θ β (α k) x) x₀) x₀ :=
  { pos_αMin := hαMin, αMin_le_αMax := hαLe, αMax_lt_one := hαMax, pos_σ := hσ, α_mem := hα
    gamma_rule := fun k ↦ by
      have hfix := afbfAdaptiveGamma_eq_stepGamma A B C
        (fun k x ↦ afbfBarGamma1 A B LB ζ τ a b c θ β (α k) x) x₀ k
      dsimp only; split_ifs with hσk
      · exact ⟨hfix ▸ hσk, hfix.le⟩
      · exact hfix }

/-- Clamping any candidate selector `cand : ℕ → H → ℝ` into $[\sigma, \bar{\gamma}_k]$ when
$\sigma \le \bar{\gamma}_k$ and $\bar{\gamma}_k$ otherwise satisfies `IsStepsizeChoice1`. -/
theorem isStepsizeChoice1_clamp (A B : H → H) (C : H → Set H) (LB ζ τ θ β : ℝ) (a b c : H → ℝ)
    (cand : ℕ → H → ℝ) {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax)
    (hαMax : αMax < 1) (hσ : 0 < σ) {α : ℕ → ℝ} (hα : ∀ k, αMin ≤ α k ∧ α k ≤ αMax) (x₀ : H) :
    IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α
      (afbfAdaptiveGamma A B C (fun k x ↦
        let γBar := afbfBarGamma1 A B LB ζ τ a b c θ β (α k) x
        if σ ≤ γBar then min γBar (max σ (cand k x)) else γBar) x₀) x₀ :=
  { pos_αMin := hαMin, αMin_le_αMax := hαLe, αMax_lt_one := hαMax, pos_σ := hσ, α_mem := hα
    gamma_rule := fun k ↦ by
      have hfix := afbfAdaptiveGamma_eq_stepGamma A B C (fun k x ↦
        let γBar := afbfBarGamma1 A B LB ζ τ a b c θ β (α k) x
        if σ ≤ γBar then min γBar (max σ (cand k x)) else γBar) x₀ k
      dsimp only at hfix ⊢; rw [hfix]; split_ifs with hσk
      · exact ⟨le_min hσk (le_max_left _ _), min_le_left _ _⟩
      · rfl }

/-- Choosing $\gamma_k = \min(\sigma', \bar{\gamma}_k)$ with $\sigma \le \sigma'$ satisfies
`IsStepsizeChoice1`. -/
theorem isStepsizeChoice1_min (A B : H → H) (C : H → Set H) (LB ζ τ θ β : ℝ) (a b c : H → ℝ)
    {αMin αMax σ σ' : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) (hαMax : αMax < 1)
    (hσ : 0 < σ) (hσ' : σ ≤ σ') {α : ℕ → ℝ} (hα : ∀ k, αMin ≤ α k ∧ α k ≤ αMax) (x₀ : H) :
    IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α
      (afbfAdaptiveGamma A B C
        (fun k x ↦ min σ' (afbfBarGamma1 A B LB ζ τ a b c θ β (α k) x)) x₀) x₀ :=
  { pos_αMin := hαMin, αMin_le_αMax := hαLe, αMax_lt_one := hαMax, pos_σ := hσ, α_mem := hα
    gamma_rule := fun k ↦ by
      have hfix := afbfAdaptiveGamma_eq_stepGamma A B C
        (fun k x ↦ min σ' (afbfBarGamma1 A B LB ζ τ a b c θ β (α k) x)) x₀ k
      dsimp only at hfix ⊢; rw [hfix]; split_ifs with hσk
      · exact ⟨le_min hσ' hσk, min_le_right _ _⟩
      · exact min_eq_right ((not_le.mp hσk).le.trans hσ') }

end StepsizeChoice1Spec

section StepsizeChoice1InnerBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strict positivity $\bar{\gamma}_k > 0$ of the root stepsize along any `IsStepsizeChoice1`
trajectory under `IsAFBFBaseSplitting`. -/
theorem IsStepsizeChoice1.barGamma_pos {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    0 < afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k) := by
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_pos hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _).le hBase.two_le_θ hBase.two_le_β (hstep.α_pos k)

/-- Strict positivity $\gamma_k > 0$ along any `IsStepsizeChoice1` trajectory under
`IsAFBFBaseSplitting`. -/
theorem IsStepsizeChoice1.gamma_pos {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    0 < γ k := by
  have hk := hstep.gamma_rule k; dsimp only at hk
  split_ifs at hk with hσ
  · exact hstep.pos_σ.trans_le hk.1
  · rw [hk]; exact hstep.barGamma_pos hBase k

/-- Nonpositivity of `stepsize1AuxFun` at $\gamma_k$ along any `IsStepsizeChoice1` trajectory
under `IsAFBFBaseSplitting`. -/
theorem IsStepsizeChoice1.stepsize1AuxFun_gamma_nonpos {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    stepsize1AuxFun LB (a (afbfIter A B C γ x₀ k)) (b (afbfIter A B C γ x₀ k))
      (c (afbfIter A B C γ x₀ k)) (afbfDirBound A B ζ τ (afbfIter A B C γ x₀ k)) θ β (α k)
      (γ k) ≤ 0 := by
  set x := afbfIter A B C γ x₀ k
  have hle := (stepsize1AuxFun_nonpos_iff hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg x)
    (hBase.gen_lipschitz_A.b_nonneg x) (hBase.gen_lipschitz_A.c_nonneg x)
    (hBase.afbfDirBound_pos x).le hBase.two_le_θ hBase.two_le_β (hstep.α_pos k)
    (hstep.gamma_pos hBase k).le).mpr
  exact hle (by simpa only [afbfBarGamma1_apply] using hstep.gamma_le_barGamma k)

/-- Unconditional sharp upper bound $\gamma_k \le \eta = \sqrt{\alpha_{\max} / (2 L_B^2)}$ along
any `IsStepsizeChoice1` trajectory under `IsAFBFBaseSplitting`. -/
theorem IsStepsizeChoice1.gamma_le_stepsizeEta {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    γ k ≤ stepsizeEta LB αMax := by
  refine (hstep.gamma_le_barGamma k).trans ?_
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_le_stepsizeEta hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _).le hBase.two_le_θ hBase.two_le_β (hstep.α_pos k)
    (hstep.α_mem k).2

/-- Strict upper bound $\gamma_k < \eta$ whenever $\alpha_k < \alpha_{\max}$. -/
theorem IsStepsizeChoice1.gamma_lt_stepsizeEta_of_α_lt {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) {k : ℕ}
    (hlt : α k < αMax) : γ k < stepsizeEta LB αMax := by
  refine (hstep.gamma_le_barGamma k).trans_lt ?_
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_lt_stepsizeEta_of_lt hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _).le hBase.two_le_θ hBase.two_le_β (hstep.α_pos k) hlt

/-- Strict upper bound $\gamma_k < \eta$ whenever $a(x_k) + b(x_k) + c(x_k) > 0$. -/
theorem IsStepsizeChoice1.gamma_lt_stepsizeEta_of_pos_coeff {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) {k : ℕ}
    (hpos : 0 < a (afbfIter A B C γ x₀ k) + b (afbfIter A B C γ x₀ k) +
      c (afbfIter A B C γ x₀ k)) : γ k < stepsizeEta LB αMax := by
  refine (hstep.gamma_le_barGamma k).trans_lt ?_
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_lt_stepsizeEta_of_pos_coeff hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _) hBase.two_le_θ hBase.two_le_β (hstep.α_pos k) hpos
    (hstep.α_mem k).2

/-- Strict upper bound $\gamma_k < \eta$ whenever $\gamma_k < \bar{\gamma}_k$. -/
theorem IsStepsizeChoice1.gamma_lt_stepsizeEta_of_lt_barGamma {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ} {x₀ : H}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) {k : ℕ}
    (hlt : γ k < afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) :
    γ k < stepsizeEta LB αMax := by
  refine hlt.trans_le ?_
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_le_stepsizeEta hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _)
    (hBase.gen_lipschitz_A.b_nonneg _) (hBase.gen_lipschitz_A.c_nonneg _)
    (hBase.afbfDirBound_pos _).le hBase.two_le_θ hBase.two_le_β (hstep.α_pos k)
    (hstep.α_mem k).2

end StepsizeChoice1InnerBounds

/-! ### Lipschitz-Type Step Inequality and Boundary Counterexample -/

section Lemma1AndDiscrepancy2

/-- Exact Lipschitz-type step inequality along any `IsStepsizeChoice1` trajectory under
`IsAFBFBaseSplitting` with $\mu = 2$:
$\gamma_k^2 \|A(x_k) + B(x_k) - A(p_k) - B(p_k)\|^2 \le \alpha_k \|x_k - p_k\|^2$. -/
theorem IsStepsizeChoice1.mul_sq_norm_forward_diff_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    γ k ^ 2 * ‖A (afbfIter A B C γ x₀ k) + B (afbfIter A B C γ x₀ k) -
        A (afbfPSeq A B C γ x₀ k) - B (afbfPSeq A B C γ x₀ k)‖ ^ 2 ≤
      α k * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 := by
  set x := afbfIter A B C γ x₀ k; set p := afbfPSeq A B C γ x₀ k; set d := afbfDirBound A B ζ τ x
  have hx := afbfIter_mem_effectiveDomain A B hBase.dom_closed hBase.dom_convex γ hx₀ k
  have hγ : 0 < γ k := hstep.gamma_pos hBase k
  have hfd := hBase.mul_sq_norm_forward_diff_le hx hγ
  have hθ := hBase.mul_sq_afbfBackward_rpow_le hx hγ hBase.two_le_θ
  have hβ := hBase.mul_sq_afbfBackward_rpow_le hx hγ hBase.two_le_β
  rw [← afbfPSeq_apply] at hfd hθ hβ
  have haux := stepsize1AuxFun_nonpos_iff_le.mp (hstep.stepsize1AuxFun_gamma_nonpos hBase k)
  have hbt : 2 * γ k ^ 2 * b x * ‖x - p‖ ^ θ ≤ 2 * b x * d ^ (θ - 2) * γ k ^ θ * ‖x - p‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hθ
      (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.b_nonneg x))
    linarith
  have hct : 2 * γ k ^ 2 * c x * ‖x - p‖ ^ β ≤ 2 * c x * d ^ (β - 2) * γ k ^ β * ‖x - p‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hβ
      (mul_nonneg zero_le_two (hBase.gen_lipschitz_A.c_nonneg x))
    linarith
  rw [Real.rpow_two ‖x - p‖] at hfd
  have hcomb : γ k ^ 2 * ‖A x + B x - A p - B p‖ ^ 2 ≤
      2 * (LB ^ 2 * γ k ^ 2 + a x * γ k ^ 2 + b x * d ^ (θ - 2) * γ k ^ θ +
        c x * d ^ (β - 2) * γ k ^ β) * ‖x - p‖ ^ 2 := by linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right haux (sq_nonneg _))

/-- Boundary counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the strict inequality
$\gamma_k < \eta$: with $A = 0$, $B = \mathrm{id}$, $C = \{0\}$, $L_B = 1$, $\alpha_{\min} =
\alpha_{\max} = \alpha_k = 1/2$, $a = b = c = 0$, and $\gamma_k = \bar{\gamma}_k$, all standing
splitting and stepsize assumptions hold while $\gamma_0 = \eta = 1/2$. -/
theorem stepsize1_boundary_eta_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let A : E → E := 0; let B : E → E := id; let C : E → Set E := ofFun 0
    let a : E → ℝ := fun _ ↦ 0; let b : E → ℝ := fun _ ↦ 0; let c : E → ℝ := fun _ ↦ 0
    let α : ℕ → ℝ := fun _ ↦ 1 / 2; let x₀ : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let γ : ℕ → ℝ :=
      afbfAdaptiveGamma A B C (fun k x ↦ afbfBarGamma1 A B 1 1 1 a b c 2 2 (α k) x) x₀
    IsAFBFStandingSplitting A B C 1 1 1 2 2 2 a b c ∧ x₀ ∈ effectiveDomain C ∧
      IsStepsizeChoice1 A B C 1 1 1 2 2 a b c (1 / 2) (1 / 2) 1 α γ x₀ ∧
      γ 0 = stepsizeEta 1 (1 / 2) ∧ stepsizeEta 1 (1 / 2) = 1 / 2 ∧
      ¬ γ 0 < stepsizeEta 1 (1 / 2) := by
  intro E A B C a b c α x₀ γ
  have hC_max : IsMaximalMonotone C := isMaximalMonotone_zero
  have hdom : effectiveDomain C = Set.univ := effectiveDomain_ofFun 0
  have hres : HasResolventProjGrowth C 1 1 := by
    rw [hasResolventProjGrowth_iff]; intro u w t ht_pos
    set q := Metric.nearestPointProj (effectiveDomain C) w
    have hres_eq : resolvent C t (q - t • u) = q - t • u := by
      symm; rw [hC_max.eq_resolvent_iff ht_pos]; simp only [C, mem_ofFun_iff, Pi.zero_apply]
      exact ⟨0, rfl, by rw [smul_zero, add_zero]⟩
    rw [hres_eq, sub_sub_self, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) ht_pos.le
  have hbase : IsAFBFBaseSplitting A B C 1 1 1 2 2 2 a b c :=
    { dom_nonempty := by rw [hdom]; exact Set.univ_nonempty
      dom_closed := by rw [hdom]; exact isClosed_univ
      dom_convex := by rw [hdom]; exact convex_univ
      maximalMonotone_C := hC_max, continuousOn_A := continuous_const.continuousOn
      pos_LB := zero_lt_one
      lipschitz_B := fun x _ y _ ↦ by simp only [B, id_eq, one_mul, le_refl]
      pos_ζ := zero_lt_one, pos_τ := zero_lt_one, resolvent_growth := hres
      pos_μ := zero_lt_two, μ_le_two := le_rfl, two_le_θ := le_rfl, two_le_β := le_rfl
      gen_lipschitz_A := by
        rw [isGeneralizedLipschitzOn_iff]
        refine ⟨continuous_const, continuous_const, continuous_const,
          fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun z₁ _ z₂ _ ↦ ?_⟩
        simp only [A, Pi.zero_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, a, b, c, zero_mul, add_zero, le_refl] }
  have hstand : IsAFBFStandingSplitting A B C 1 1 1 2 2 2 a b c :=
    { toIsAFBFBaseSplitting := hbase
      pseudoMonotone_sum := isSetPseudoMonotone_threeOpSum_of_isSetMonotone
        (fun _ _ ↦ by simp [A]) (fun _ _ ↦ by simp only [B, id_eq]; exact real_inner_self_nonneg)
        hC_max.isSetMonotone }
  have hstep : IsStepsizeChoice1 A B C 1 1 1 2 2 a b c (1 / 2) (1 / 2) 1 α γ x₀ :=
    isStepsizeChoice1_exact A B C 1 1 1 2 2 a b c (by norm_num) le_rfl (by norm_num)
      zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀
  have hγ0 : γ 0 = stepsizeEta 1 (1 / 2) := by
    have hfix := afbfAdaptiveGamma_eq_stepGamma A B C
      (fun k x ↦ afbfBarGamma1 A B 1 1 1 a b c 2 2 (α k) x) x₀ 0
    change γ 0 = afbfBarGamma1 A B 1 1 1 a b c 2 2 (α 0) (afbfIter A B C γ x₀ 0) at hfix
    rw [hfix, afbfBarGamma1_apply]
    exact stepsize1Root_eq_stepsizeEta_of_zero_coeffs _ 2 2 zero_lt_one (by norm_num)
  have hη : stepsizeEta 1 (1 / 2) = 1 / 2 := by
    rw [stepsizeEta_def, show (1 / 2 : ℝ) / (2 * 1 ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hstand, by rw [hdom]; trivial, hstep, hγ0, hη, ?_⟩
  rw [hγ0]; exact lt_irrefl _

end Lemma1AndDiscrepancy2

/-! ### QCQP and Fractional Stepsize Specializations -/

section ConcreteStepsizeFormulas
variable {H : Type*} [NormedAddCommGroup H]

/-- Closed-form quartic expression for `afbfBarGamma1` on quadratically constrained quadratic
programs ($c = 0$, $\theta = 4$, $b(x) > 0$). -/
theorem afbfBarGamma1_qcqp_eq {A B : H → H} {LB ζ τ : ℝ} {a b : H → ℝ} {β α : ℝ} {x : H}
    (hLB : 0 < LB) (hζ : 0 ≤ ζ) (hτ : 0 < τ) (ha : 0 ≤ a x) (hb : 0 < b x) (hα : 0 < α) :
    afbfBarGamma1 A B LB ζ τ a b 0 4 β α x =
      Real.sqrt ((Real.sqrt ((LB ^ 2 + a x) ^ 2 +
          2 * b x * afbfDirBound A B ζ τ x ^ 2 * α) - (LB ^ 2 + a x)) /
        (2 * b x * afbfDirBound A B ζ τ x ^ 2)) := by
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_qcqp_eq hLB ha hb (afbfDirBound_pos hζ hτ x) hα

/-- Degenerate QCQP closed-form expression for `afbfBarGamma1` when $b(x) = 0$ and $c(x) = 0$. -/
theorem afbfBarGamma1_qcqp_zero_eq {A B : H → H} {LB ζ τ : ℝ} {a : H → ℝ} {β α : ℝ} {x : H}
    (hLB : 0 < LB) (ha : 0 ≤ a x) (hα : 0 < α) :
    afbfBarGamma1 A B LB ζ τ a 0 0 4 β α x = Real.sqrt (α / (2 * (LB ^ 2 + a x))) := by
  rw [afbfBarGamma1_apply]; exact stepsize1Root_qcqp_zero_eq hLB ha hα

/-- Cubic characterization of `afbfBarGamma1` for quadratic-over-linear fractional programs
($\theta = 4$, $\beta = 6$). -/
theorem afbfBarGamma1_quadFrac_iff_cubic {A B : H → H} {LB ζ τ : ℝ} {a b c : H → ℝ} {α γ' : ℝ}
    {x : H} (hLB : 0 < LB) (hζ : 0 ≤ ζ) (hτ : 0 ≤ τ) (ha : 0 ≤ a x) (hb : 0 ≤ b x)
    (hc : 0 ≤ c x) (hα : 0 < α) :
    γ' = afbfBarGamma1 A B LB ζ τ a b c 4 6 α x ↔
      0 < γ' ∧ c x * afbfDirBound A B ζ τ x ^ 4 * (γ' ^ 2) ^ 3 +
        b x * afbfDirBound A B ζ τ x ^ 2 * (γ' ^ 2) ^ 2 +
        (a x + LB ^ 2) * γ' ^ 2 - α / 2 = 0 := by
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_quadFrac_iff_cubic hLB ha hb hc (afbfDirBound_nonneg hζ hτ x) hα

/-- Existence and uniqueness of the positive root $\eta > 0$ of the reduced cubic associated with
`afbfBarGamma1` for quadratic-over-linear fractional programs ($\theta = 4$, $\beta = 6$). -/
theorem existsUnique_pos_afbfBarGamma1_quadFrac_cubic {A B : H → H} {LB ζ τ : ℝ} {a b c : H → ℝ}
    {α : ℝ} {x : H} (hLB : 0 < LB) (hζ : 0 ≤ ζ) (hτ : 0 ≤ τ) (ha : 0 ≤ a x) (hb : 0 ≤ b x)
    (hc : 0 ≤ c x) (hα : 0 < α) :
    ∃! η : ℝ, 0 < η ∧
      c x * afbfDirBound A B ζ τ x ^ 4 * η ^ 3 +
        b x * afbfDirBound A B ζ τ x ^ 2 * η ^ 2 + (a x + LB ^ 2) * η - α / 2 = 0 :=
  existsUnique_pos_quadFrac_cubic hLB ha hb hc (afbfDirBound_nonneg hζ hτ x) hα

/-- Recovery of `afbfBarGamma1` as $\sqrt{\eta}$ from the positive root $\eta > 0$ of the reduced
cubic for quadratic-over-linear fractional programs ($\theta = 4$, $\beta = 6$). -/
theorem afbfBarGamma1_quadFrac_eq_sqrt {A B : H → H} {LB ζ τ : ℝ} {a b c : H → ℝ} {α η : ℝ}
    {x : H} (hLB : 0 < LB) (hζ : 0 ≤ ζ) (hτ : 0 ≤ τ) (ha : 0 ≤ a x) (hb : 0 ≤ b x)
    (hc : 0 ≤ c x) (hα : 0 < α) (hη : 0 < η)
    (hcub : c x * afbfDirBound A B ζ τ x ^ 4 * η ^ 3 +
      b x * afbfDirBound A B ζ τ x ^ 2 * η ^ 2 + (a x + LB ^ 2) * η - α / 2 = 0) :
    afbfBarGamma1 A B LB ζ τ a b c 4 6 α x = Real.sqrt η := by
  rw [afbfBarGamma1_apply]
  exact stepsize1Root_quadFrac_eq_sqrt hLB ha hb hc (afbfDirBound_nonneg hζ hτ x) hα hη hcub

end ConcreteStepsizeFormulas

/-! ### Private Convergence Helpers -/

section ConvergenceHelpers

private lemma dist_le_zero_of_fejer {X : Type*} [PseudoMetricSpace X] {S : Set X} {x : ℕ → X}
    (hx : Metric.IsFejerMonotone S x) {z : X} (hz : z ∈ S) : ∀ k, dist (x k) z ≤ dist (x 0) z
  | 0 => le_rfl
  | k + 1 => (hx z hz k).trans (dist_le_zero_of_fejer hx hz k)

private lemma tendsto_of_strictMono_subseq_tendsto_of_fejer {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : ℕ → X} (hx : Metric.IsFejerMonotone S x) {zBar : X} (hzBar : zBar ∈ S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hsub : Tendsto (x ∘ φ) atTop (𝓝 zBar)) :
    Tendsto x atTop (𝓝 zBar) := by
  obtain ⟨l, -, hl⟩ := hx.exists_tendsto_dist hzBar
  have hcomp : Tendsto (fun k ↦ dist (x (φ k)) zBar) atTop (𝓝 l) := hl.comp hφ.tendsto_atTop
  have hzero : Tendsto (fun k ↦ dist (x (φ k)) zBar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hsub
  exact tendsto_iff_dist_tendsto_zero.mpr ((tendsto_nhds_unique hcomp hzero) ▸ hl)

private lemma exists_pos_envelope_bounds_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B : H → H} {C : H → Set H} {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_sub : K ⊆ effectiveDomain C) :
    ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧ ∀ x ∈ K, a x ≤ R₁ ∧
      b x * afbfDirBound A B ζ τ x ^ (θ - 2) ≤ R₂ ∧
      c x * afbfDirBound A B ζ τ x ^ (β - 2) ≤ R₃ := by
  have hd_cont : ContinuousOn (afbfDirBound A B ζ τ) K :=
    hBase.continuousOn_afbfDirBound.mono hK_sub
  have hd_nz : ∀ x ∈ K, afbfDirBound A B ζ τ x ≠ 0 :=
    fun x _ ↦ (hBase.afbfDirBound_pos x).ne'
  obtain ⟨m₁, _, hm₁⟩ :=
    hK_comp.exists_isMaxOn hK_ne hBase.gen_lipschitz_A.continuous_a.continuousOn
  obtain ⟨m₂, _, hm₂⟩ := hK_comp.exists_isMaxOn hK_ne
    (hBase.gen_lipschitz_A.continuous_b.continuousOn.mul
      (hd_cont.rpow_const fun x hx ↦ Or.inl (hd_nz x hx)))
  obtain ⟨m₃, _, hm₃⟩ := hK_comp.exists_isMaxOn hK_ne
    (hBase.gen_lipschitz_A.continuous_c.continuousOn.mul
      (hd_cont.rpow_const fun x hx ↦ Or.inl (hd_nz x hx)))
  exact ⟨max 1 (a m₁), max 1 (b m₂ * afbfDirBound A B ζ τ m₂ ^ (θ - 2)),
    max 1 (c m₃ * afbfDirBound A B ζ τ m₃ ^ (β - 2)), by positivity, by positivity, by positivity,
    fun x hx ↦ ⟨(hm₁ hx).trans (le_max_right _ _),
      (hm₂ hx).trans (le_max_right _ _), (hm₃ hx).trans (le_max_right _ _)⟩⟩

private lemma exists_mem_zeroSet_tendsto_of_fejer_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {α γ : ℕ → ℝ} {x₀ : H}
    (hFejer : Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀))
    (hsumm : Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2))
    (hγ_pos : ∀ k, 0 < γ k) {γMin : ℝ} (hγMin_pos : 0 < γMin) (hγ_lb : ∀ k, γMin ≤ γ k)
    (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ 1)
    (hlip : ∀ k, γ k ^ 2 * ‖A (afbfIter A B C γ x₀ k) + B (afbfIter A B C γ x₀ k) -
        A (afbfPSeq A B C γ x₀ k) - B (afbfPSeq A B C γ x₀ k)‖ ^ 2 ≤
      α k * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) :
    ∃ zBar ∈ zeroSet (threeOpSum A B C),
      Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
      Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
      Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) := by
  set x := afbfIter A B C γ x₀
  set p := afbfPSeq A B C γ x₀
  set u := afbfResidualSeq A B C γ x₀
  have hxp_sq_lim : Tendsto (fun k ↦ ‖x k - p k‖ ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  have hxp_norm_lim : Tendsto (fun k ↦ ‖x k - p k‖) atTop (𝓝 0) := by
    have hsqrt : (fun k ↦ ‖x k - p k‖) = fun k ↦ Real.sqrt (‖x k - p k‖ ^ 2) := by
      ext k; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hsqrt]
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hxp_sq_lim
  have hxp_lim : Tendsto (fun k ↦ x k - p k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hxp_norm_lim
  have hu_bound : ∀ k, ‖u k‖ ≤ 2 * γMin⁻¹ * ‖x k - p k‖ := fun k ↦ by
    have hlip_k : γ k ^ 2 * ‖A (x k) + B (x k) - A (afbfBackward A B C (γ k) (x k)) -
        B (afbfBackward A B C (γ k) (x k))‖ ^ 2 ≤
        α k * ‖x k - afbfBackward A B C (γ k) (x k)‖ ^ 2 := by
      simpa only [x, p, afbfPSeq_apply] using hlip k
    have hres := norm_afbfResidual_le_two_mul (hγ_pos k) (hα_nn k) (hα_le k) hlip_k
    have hinv : (γ k)⁻¹ ≤ γMin⁻¹ := inv_anti₀ hγMin_pos (hγ_lb k)
    dsimp only [u, p, x]; rw [afbfResidualSeq_apply, afbfPSeq_apply]
    exact hres.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hu_bound <| by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * γMin⁻¹)).mul hxp_norm_lim
  obtain ⟨z₀, hz₀⟩ := hne
  have hball_mem : ∀ k, x k ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ := fun k ↦ by
    simpa only [Metric.mem_closedBall, dist_eq_norm, x, afbfIter_zero] using
      dist_le_zero_of_fejer hFejer hz₀ k
  obtain ⟨zBar, -, φ, hφ_mono, hxφ⟩ :=
    (isCompact_closedBall z₀ ‖x₀ - z₀‖).tendsto_subseq hball_mem
  have hpφ : Tendsto (fun m ↦ p (φ m)) atTop (𝓝 zBar) := by
    have heq : (fun m ↦ p (φ m)) = fun m ↦ x (φ m) - (x (φ m) - p (φ m)) := by ext m; abel
    rw [heq]
    simpa only [sub_zero, Function.comp_def] using hxφ.sub (hxp_lim.comp hφ_mono.tendsto_atTop)
  have hzBar : zBar ∈ zeroSet (threeOpSum A B C) :=
    mem_zeroSet_threeOpSum_of_tendsto hBase.dom_closed hBase.maximalMonotone_C
      hBase.continuousOn_A hBase.continuousOn_B
      (fun m ↦ afbfPSeq_mem_effectiveDomain A B hBase.maximalMonotone_C x₀ (hγ_pos (φ m)))
      (fun m ↦ afbfResidualSeq_mem_threeOpSum A B hBase.maximalMonotone_C x₀ (hγ_pos (φ m)))
      hpφ (hu_lim.comp hφ_mono.tendsto_atTop)
  have hx_lim : Tendsto x atTop (𝓝 zBar) :=
    tendsto_of_strictMono_subseq_tendsto_of_fejer hFejer hzBar hφ_mono hxφ
  have hp_lim : Tendsto p atTop (𝓝 zBar) := by
    have heq : p = fun k ↦ x k - (x k - p k) := by ext k; abel
    rw [heq]; simpa only [sub_zero] using hx_lim.sub hxp_lim
  exact ⟨zBar, hzBar, hx_lim, hp_lim, hu_lim⟩

end ConvergenceHelpers

/-! ### Convergence Under Zero Weak Minty and Pseudo-Monotonicity -/

section Theorem1AndRemark4i

section HilbertZeroWeakMinty
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric Fejér monotonicity of `afbfIter` with respect to `zeroSet (threeOpSum A B C)` under
the $0$-weak Minty condition and `IsStepsizeChoice1`. -/
theorem isFejerMonotone_afbfIter_of_weakMinty_zero_stepsize1 {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) :=
  isFejerMonotone_afbfIter_of_weakMinty_zero hBase.dom_closed hBase.dom_convex
    hBase.maximalMonotone_C hwm (hstep.gamma_pos hBase) x₀
    fun k ↦ ⟨α k, (hstep.α_lt_one k).le, hstep.mul_sq_norm_forward_diff_le hBase hx₀ k⟩

/-- Metric Fejér monotonicity of `afbfIter` with respect to `zeroSet (threeOpSum A B C)` under
set-valued pseudo-monotonicity (`IsAFBFStandingSplitting`) and `IsStepsizeChoice1`. -/
theorem isFejerMonotone_afbfIter_stepsize1 {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hStand : IsAFBFStandingSplitting A B C LB ζ τ 2 θ β a b c)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) :=
  isFejerMonotone_afbfIter_of_weakMinty_zero_stepsize1 hStand.toIsAFBFBaseSplitting
    hStand.satisfiesWeakMintyOn_zero hx₀ hstep

/-- Square-summability and explicit series bound $\sum_{k=0}^\infty \|x_k - p_k\|^2 \le
\|x_0 - \bar{z}\|^2 / (1 - \alpha_{\max})$ under the $0$-weak Minty condition and
`IsStepsizeChoice1`. -/
theorem summable_afbfIter_sub_afbfPSeq_sq_of_weakMinty_zero_stepsize1 {A B : H → H}
    {C : H → Set H} {LB ζ τ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      ∑' k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 ≤
        ‖x₀ - zBar‖ ^ 2 / (1 - αMax) := by
  have h1m : 0 < 1 - αMax := sub_pos.mpr hstep.αMax_lt_one
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n,
      ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 ≤ ‖x₀ - zBar‖ ^ 2 / (1 - αMax) := by
    intro n
    have hwin := sum_Ico_norm_afbfIter_sub_afbfPSeq_sq_le hBase.dom_closed hBase.dom_convex
      hBase.maximalMonotone_C hwm hzBar x₀ 0 n (fun j _ ↦ hstep.gamma_pos hBase j)
      fun j _ ↦ (hstep.mul_sq_norm_forward_diff_le hBase hx₀ j).trans
        (mul_le_mul_of_nonneg_right (hstep.α_mem j).2 (sq_nonneg _))
    rw [zero_add, Nat.Ico_zero_eq_range, afbfIter_zero] at hwin
    exact (le_div_iff₀' h1m).mpr hwin
  have hsumm := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum
  exact ⟨hsumm, le_of_tendsto' hsumm.hasSum.tendsto_sum_nat hsum⟩

/-- Square-summability and explicit series bound $\sum_{k=0}^\infty \|z_k - q_k\|^2 \le
(1 + \sqrt{\alpha_{\max}})^2 \|x_0 - \bar{z}\|^2 / (1 - \alpha_{\max})$ under the $0$-weak Minty
condition and `IsStepsizeChoice1`. -/
theorem summable_afbfZSeq_sub_afbfQSeq_sq_of_weakMinty_zero_stepsize1 {A B : H → H}
    {C : H → Set H} {LB ζ τ θ β : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
      ∑' k, ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2 ≤
        (1 + Real.sqrt αMax) ^ 2 * ‖x₀ - zBar‖ ^ 2 / (1 - αMax) := by
  obtain ⟨hsumm_xp, htsum_xp⟩ :=
    summable_afbfIter_sub_afbfPSeq_sq_of_weakMinty_zero_stepsize1 hBase hwm hzBar hx₀ hstep
  have hαMax_nn : 0 ≤ αMax := hstep.pos_αMin.le.trans hstep.αMin_le_αMax
  have hpoint : ∀ k, ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2 ≤
      (1 + Real.sqrt αMax) ^ 2 * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 :=
    fun k ↦ by
      have hmul_k := hstep.mul_sq_norm_forward_diff_le hBase hx₀ k
      rw [afbfPSeq_apply] at hmul_k
      rw [afbfZSeq_apply, afbfQSeq_apply, afbfPSeq_apply]
      exact norm_afbfForward_sub_afbfExtragrad_sq_le hαMax_nn
        (hmul_k.trans (mul_le_mul_of_nonneg_right (hstep.α_mem k).2 (sq_nonneg _)))
  have hmul_summ := hsumm_xp.mul_left ((1 + Real.sqrt αMax) ^ 2)
  have hsumm_zq := hmul_summ.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpoint
  refine ⟨hsumm_zq, ?_⟩
  calc ∑' k, ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2
      ≤ ∑' k, (1 + Real.sqrt αMax) ^ 2 * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 :=
        hsumm_zq.tsum_le_tsum hpoint hmul_summ
    _ = (1 + Real.sqrt αMax) ^ 2 * ∑' k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 :=
        tsum_mul_left
    _ ≤ (1 + Real.sqrt αMax) ^ 2 * (‖x₀ - zBar‖ ^ 2 / (1 - αMax)) :=
        mul_le_mul_of_nonneg_left htsum_xp (sq_nonneg _)
    _ = (1 + Real.sqrt αMax) ^ 2 * ‖x₀ - zBar‖ ^ 2 / (1 - αMax) := by ring

/-- Square-summability of $\|x_k - p_k\|^2$ and $\|z_k - q_k\|^2$ under set-valued
pseudo-monotonicity (`IsAFBFStandingSplitting`) and `IsStepsizeChoice1` on arbitrary complete
real inner product spaces. -/
theorem summable_afbfStepsize1_sq_of_nonempty {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hStand : IsAFBFStandingSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) := by
  obtain ⟨zBar, hzBar⟩ := hne
  exact ⟨(summable_afbfIter_sub_afbfPSeq_sq_of_weakMinty_zero_stepsize1
      hStand.toIsAFBFBaseSplitting hStand.satisfiesWeakMintyOn_zero hzBar hx₀ hstep).1,
    (summable_afbfZSeq_sub_afbfQSeq_sq_of_weakMinty_zero_stepsize1
      hStand.toIsAFBFBaseSplitting hStand.satisfiesWeakMintyOn_zero hzBar hx₀ hstep).1⟩

end HilbertZeroWeakMinty

section ProperZeroWeakMinty
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Existence of positive trajectory envelope bounds $(R_1, R_2, R_3) \in (0, \infty)^3$,
positive stepsize lower bound $\gamma_{\min} \le \gamma_k$, and residual bound
$\|u_k\| \le 2 \gamma_{\min}^{-1} \|x_k - p_k\|$ under $0$-weak Minty and `IsStepsizeChoice1`. -/
theorem exists_stepsize1MinBound_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
      (∀ k, a (afbfIter A B C γ x₀ k) ≤ R₁ ∧
        b (afbfIter A B C γ x₀ k) * afbfDirBound A B ζ τ (afbfIter A B C γ x₀ k) ^ (θ - 2) ≤
          R₂ ∧
        c (afbfIter A B C γ x₀ k) * afbfDirBound A B ζ τ (afbfIter A B C γ x₀ k) ^ (β - 2) ≤
          R₃) ∧
      (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
      0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
        ∀ k, ‖afbfResidualSeq A B C γ x₀ k‖ ≤
          2 * γMin⁻¹ * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hFejer := isFejerMonotone_afbfIter_of_weakMinty_zero_stepsize1 hBase hwm hx₀ hstep
  set K : Set H := Metric.closedBall z₀ ‖x₀ - z₀‖ ∩ effectiveDomain C
  have hK_ne : K.Nonempty :=
    ⟨x₀, by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl], hx₀⟩
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ ‖x₀ - z₀‖).inter_right hBase.dom_closed
  obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, hR_bd⟩ :=
    exists_pos_envelope_bounds_of_isCompact hBase hK_ne hK_comp Set.inter_subset_right
  have hx_mem : ∀ k, afbfIter A B C γ x₀ k ∈ K := fun k ↦
    ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm, afbfIter_zero] using
        dist_le_zero_of_fejer hFejer hz₀ k,
      afbfIter_mem_effectiveDomain A B hBase.dom_closed hBase.dom_convex γ hx₀ k⟩
  set γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
  have hγMin_pos : 0 < γMin :=
    stepsize1MinBound_pos hBase.pos_LB hstep.pos_αMin hstep.pos_σ hR₁.le hR₂.le hR₃.le
  have hγ_lb : ∀ k, γMin ≤ γ k := fun k ↦ by
    have hbd := hR_bd _ (hx_mem k)
    have hroot := stepsize1MinBound_le_stepsize1Root_min_sigma
      (σ := σ) (θ := θ) (β := β) (αMax := αMax) (α := α k)
      hBase.pos_LB (hBase.gen_lipschitz_A.a_nonneg _) (hBase.gen_lipschitz_A.b_nonneg _)
      (hBase.gen_lipschitz_A.c_nonneg _) (hBase.afbfDirBound_pos _).le
      hBase.two_le_θ hBase.two_le_β hstep.pos_αMin (hstep.α_mem k).1 (hstep.α_mem k).2
      hbd.1 hbd.2.1 hbd.2.2
    rw [← afbfBarGamma1_apply] at hroot; exact hroot.trans (hstep.min_sigma_barGamma_le_gamma k)
  have hu_bd : ∀ k, ‖afbfResidualSeq A B C γ x₀ k‖ ≤
      2 * γMin⁻¹ * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ := fun k ↦ by
    have hlip := hstep.mul_sq_norm_forward_diff_le hBase hx₀ k
    rw [afbfPSeq_apply] at hlip
    have hres := norm_afbfResidual_le_two_mul (hstep.gamma_pos hBase k)
      (hstep.α_pos k).le (hstep.α_lt_one k).le hlip
    have hinv : (γ k)⁻¹ ≤ γMin⁻¹ := inv_anti₀ hγMin_pos (hγ_lb k)
    rw [afbfResidualSeq_apply, afbfPSeq_apply]
    exact hres.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, fun k ↦ hR_bd _ (hx_mem k), hγMin_pos, hγ_lb, hu_bd⟩

/-- Master convergence result under the $0$-weak Minty condition and `IsStepsizeChoice1` on a
proper real inner product space: Fejér monotonicity, square-summability of $\|x_k - p_k\|^2$ and
$\|z_k - q_k\|^2$, and strong convergence $x_k \to \bar{z} \in \mathrm{zer}(A + B + C)$,
$p_k \to \bar{z}$, and $u_k \to 0$. -/
theorem afbfStepsize1_convergence_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
      Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
      ∃ zBar ∈ zeroSet (threeOpSum A B C),
        Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) := by
  have hFejer := isFejerMonotone_afbfIter_of_weakMinty_zero_stepsize1 hBase hwm hx₀ hstep
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨hsumm_xp, _⟩ :=
    summable_afbfIter_sub_afbfPSeq_sq_of_weakMinty_zero_stepsize1 hBase hwm hz₀ hx₀ hstep
  obtain ⟨hsumm_zq, _⟩ :=
    summable_afbfZSeq_sub_afbfQSeq_sq_of_weakMinty_zero_stepsize1 hBase hwm hz₀ hx₀ hstep
  obtain ⟨_, _, _, _, _, _, _, hγMin_pos, hγ_lb, _⟩ :=
    exists_stepsize1MinBound_of_weakMinty_zero hBase hwm ⟨z₀, hz₀⟩ hx₀ hstep
  exact ⟨hFejer, hsumm_xp, hsumm_zq, exists_mem_zeroSet_tendsto_of_fejer_summable hBase ⟨z₀, hz₀⟩
    hFejer hsumm_xp (hstep.gamma_pos hBase) hγMin_pos hγ_lb (fun k ↦ (hstep.α_pos k).le)
    (fun k ↦ (hstep.α_lt_one k).le) (hstep.mul_sq_norm_forward_diff_le hBase hx₀)⟩

/-- Full convergence under set-valued pseudo-monotonicity (`IsAFBFStandingSplitting`) and
`IsStepsizeChoice1` on a proper real inner product space: Fejér monotonicity, square-summability
of $\|x_k - p_k\|^2$ and $\|z_k - q_k\|^2$, and strong convergence $x_k \to \bar{z} \in
\mathrm{zer}(A + B + C)$, $p_k \to \bar{z}$, and $u_k \to 0$. -/
theorem afbfStepsize1_convergence {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ} {a b c : H → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
      Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
      ∃ zBar ∈ zeroSet (threeOpSum A B C),
        Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) :=
  afbfStepsize1_convergence_of_weakMinty_zero hStand.toIsAFBFBaseSplitting
    hStand.satisfiesWeakMintyOn_zero hne hx₀ hstep

end ProperZeroWeakMinty

/-- Specialization of full convergence under `IsAFBFStandingSplitting` and `IsStepsizeChoice1`
to finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_convergence_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
      Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
      ∃ zBar ∈ zeroSet (threeOpSum A B C),
        Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) :=
  afbfStepsize1_convergence hStand hne hx₀ hstep

end Theorem1AndRemark4i

/-! ### Weak Minty Convergence Analysis and Remark Counterexamples -/

section WeakMintyAnalysis

/-- Concrete bounded-domain counterexample on `EuclideanSpace ℝ (Fin 1)` demonstrating that
bounding $b(z) d(z) \le R_b$ and $c(z) d(z) \le R_c$ without the exponents $\theta - 2$ and
$\beta - 2$ does not guarantee $\gamma_k \ge \sqrt{\alpha_{\min} / (2 (L_B^2 + R_a +
R_b \eta^{\theta - 2} + R_c \eta^{\beta - 2}))}$: for $D = \overline{B}(0, 1)$, $C = N_D$,
$A = 0$, $B = \mathrm{id}$, $L_B = 1$, $\zeta = 1$, $\tau = 4$, $\theta = \beta = 4$,
$\alpha_{\min} = \alpha_{\max} = 1/2$, $R_a = 1/16$, $R_b = 5$, $R_c = 1/16$, $\rho = 1/100$,
and $\gamma_k = \bar{\gamma}_k$, every weak Minty hypothesis with those linear bounds holds while
$\bar{\gamma}_0$ lies strictly below the claimed radical. -/
theorem weakMinty_exponent_omission_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let D : Set E := Metric.closedBall 0 1
    let A : E → E := 0
    let B : E → E := id
    let C : E → Set E := VariationalAnalysis.convexNormalCone D
    let a : E → ℝ := fun _ ↦ 0
    let b : E → ℝ := fun _ ↦ 1
    let c : E → ℝ := fun _ ↦ 0
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let x₀ : E := 0
    let γ : ℕ → ℝ :=
      afbfAdaptiveGamma A B C (fun k x ↦ afbfBarGamma1 A B 1 1 4 a b c 4 4 (α k) x) x₀
    let Rₐ : ℝ := 1 / 16
    let R_b : ℝ := 5
    let R_c : ℝ := 1 / 16
    let ρ : ℝ := 1 / 100
    IsAFBFBaseSplitting A B C 1 1 4 2 4 4 a b c ∧
      Bornology.IsBounded (effectiveDomain C) ∧
      (zeroSet (threeOpSum A B C)).Nonempty ∧
      x₀ ∈ effectiveDomain C ∧
      IsStepsizeChoice1 A B C 1 1 4 4 4 a b c (1 / 2) (1 / 2) 1 α γ x₀ ∧
      0 < Rₐ ∧ 0 < R_b ∧ 0 < R_c ∧
      (∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧ b z * afbfDirBound A B 1 4 z ≤ R_b ∧
        c z * afbfDirBound A B 1 4 z ≤ R_c) ∧
      0 < ρ ∧ ρ < weakMintyRhoMax 1 (1 / 2) (1 / 2) Rₐ R_b R_c 4 4 ∧
      SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C) ∧
      (∀ k, γ k = afbfBarGamma1 A B 1 1 4 a b c 4 4 (α k) (afbfIter A B C γ x₀ k)) ∧
      γ 0 < Real.sqrt ((1 / 2) / (2 * (1 ^ 2 + Rₐ +
        R_b * stepsizeEta 1 (1 / 2) ^ ((4 : ℝ) - 2) +
        R_c * stepsizeEta 1 (1 / 2) ^ ((4 : ℝ) - 2)))) := by
  intro E D A B C a b c α x₀ γ Rₐ R_b R_c ρ
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall 0 1
  have hdom : effectiveDomain C = D := effectiveDomain_convexNormalCone D
  have hC_max : IsMaximalMonotone C := isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv
  have hbase : IsAFBFBaseSplitting A B C 1 1 4 2 4 4 a b c :=
    { dom_nonempty := by rw [hdom]; exact hD_ne
      dom_closed := by rw [hdom]; exact hD_closed
      dom_convex := by rw [hdom]; exact hD_conv
      maximalMonotone_C := hC_max, continuousOn_A := continuous_const.continuousOn
      pos_LB := zero_lt_one
      lipschitz_B := fun x _ y _ ↦ by simp only [B, id_eq, one_mul, le_refl]
      pos_ζ := zero_lt_one, pos_τ := by norm_num
      resolvent_growth := hasResolventProjGrowth_convexNormalCone hD_ne hD_closed hD_conv
        le_rfl (by norm_num)
      pos_μ := zero_lt_two, μ_le_two := le_rfl, two_le_θ := by norm_num, two_le_β := by norm_num
      gen_lipschitz_A := by
        rw [isGeneralizedLipschitzOn_iff]
        refine ⟨continuous_const, continuous_const, continuous_const,
          fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun z₁ _ z₂ _ ↦ ?_⟩
        simp only [A, Pi.zero_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, a, b, c, zero_mul, one_mul, zero_add, add_zero]
        exact Real.rpow_nonneg (norm_nonneg _) 4 }
  have hbdd : Bornology.IsBounded (effectiveDomain C) := by
    rw [hdom]; exact Metric.isBounded_closedBall
  have hz₀ : x₀ ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]
    simp only [A, B, Pi.zero_apply, id_eq, x₀, zero_add, neg_zero]
    exact VariationalAnalysis.zero_mem_convexNormalCone (Metric.mem_closedBall_self zero_le_one)
  have hx₀ : x₀ ∈ effectiveDomain C := by rw [hdom]; exact Metric.mem_closedBall_self zero_le_one
  have hstep : IsStepsizeChoice1 A B C 1 1 4 4 4 a b c (1 / 2) (1 / 2) 1 α γ x₀ :=
    isStepsizeChoice1_exact A B C 1 1 4 4 4 a b c (by norm_num) le_rfl (by norm_num)
      zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀
  have hbound : ∀ z ∈ effectiveDomain C,
      a z ≤ Rₐ ∧ b z * afbfDirBound A B 1 4 z ≤ R_b ∧ c z * afbfDirBound A B 1 4 z ≤ R_c := by
    intro z hz; rw [hdom, Metric.mem_closedBall, dist_zero_right] at hz
    have hd_le : afbfDirBound A B 1 4 z ≤ 5 := by
      simp only [afbfDirBound_apply, A, B, Pi.zero_apply, id_eq, zero_add, one_mul]; linarith
    exact ⟨by norm_num [a, Rₐ], by simpa only [b, one_mul] using hd_le, by norm_num [c, R_c]⟩
  have hwm : SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C) :=
    (isSetMonotone_threeOpSum (fun _ _ ↦ by simp [A])
      (fun _ _ ↦ by simp only [B, id_eq]; exact real_inner_self_nonneg)
      hC_max.isSetMonotone).satisfiesWeakMintyOn_zeroSet.mono_rho (by norm_num [ρ])
  have hη : stepsizeEta 1 (1 / 2) = 1 / 2 := by
    rw [stepsizeEta_def, show (1 / 2 : ℝ) / (2 * 1 ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hρ_lt : ρ < weakMintyRhoMax 1 (1 / 2) (1 / 2) Rₐ R_b R_c 4 4 := by
    rw [weakMintyRhoMax_def, hη, show (1 / 2 : ℝ) ^ ((4 : ℝ) - 2) = 1 / 4 by norm_num,
      show (1 : ℝ) ^ 2 + Rₐ + R_b * (1 / 4) + R_c * (1 / 4) = 149 / 64 by
        dsimp [Rₐ, R_b, R_c]; norm_num]
    have hsqrt_half : Real.sqrt (1 / 2) < 3 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt_den : Real.sqrt (149 / 64) < 13 / 8 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2pow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (1 / 2) = 1 / 4 := by
      have h1 : Real.sqrt (1 / 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      rw [h1, ← Real.rpow_add zero_lt_two,
        show -(3 / 2 : ℝ) + -(1 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg zero_le_two]; norm_num
    rw [h2pow]
    have hden_pos : 0 < (1 + Real.sqrt (1 / 2)) * Real.sqrt (149 / 64) := by positivity
    have hden_lt : (1 + Real.sqrt (1 / 2)) * Real.sqrt (149 / 64) < (7 / 4) * (13 / 8) := by
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sqrt_nonneg (149 / 64 : ℝ)]
    have hdiv_gt : (1 / 16 : ℝ) / ((7 / 4) * (13 / 8)) <
        ((1 / 4 : ℝ) * (1 - Real.sqrt (1 / 2))) /
          ((1 + Real.sqrt (1 / 2)) * Real.sqrt (149 / 64)) := by
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]; nlinarith
    linarith [show ρ = 1 / 100 by rfl,
      show (1 / 100 : ℝ) < (1 / 16 : ℝ) / ((7 / 4) * (13 / 8)) by norm_num]
  have hfix_all : ∀ k, γ k = afbfBarGamma1 A B 1 1 4 a b c 4 4 (α k) (afbfIter A B C γ x₀ k) :=
    fun k ↦ afbfAdaptiveGamma_eq_stepGamma A B C
      (fun j x ↦ afbfBarGamma1 A B 1 1 4 a b c 4 4 (α j) x) x₀ k
  have hlt_rad : γ 0 < Real.sqrt ((1 / 2) / (2 * (1 ^ 2 + Rₐ +
      R_b * stepsizeEta 1 (1 / 2) ^ ((4 : ℝ) - 2) +
      R_c * stepsizeEta 1 (1 / 2) ^ ((4 : ℝ) - 2)))) := by
    rw [hη, show (1 / 2 : ℝ) ^ ((4 : ℝ) - 2) = 1 / 4 by norm_num,
      show (1 / 2 : ℝ) / (2 * (1 ^ 2 + Rₐ + R_b * (1 / 4) + R_c * (1 / 4))) = 16 / 149 by
        dsimp only [Rₐ, R_b, R_c]; norm_num,
      hfix_all 0, afbfIter_zero, afbfBarGamma1_apply,
      show afbfDirBound A B 1 4 x₀ = 4 by
        simp only [afbfDirBound_apply, A, B, Pi.zero_apply, id_eq, x₀, zero_add, norm_zero,
          mul_zero]]
    have hmono := strictMonoOn_stepsize1AuxFun (LB := 1) (a := a x₀) (b := b x₀) (c := c x₀)
      (d := 4) (θ := 4) (β := 4) (α := α 0) zero_lt_one (by norm_num [a]) (by norm_num [b])
      (by norm_num [c]) (by norm_num) (by norm_num) (by norm_num)
    have hbar_pos := stepsize1Root_pos (LB := 1) (a := a x₀) (b := b x₀) (c := c x₀)
      (d := 4) (θ := 4) (β := 4) (α := α 0) zero_lt_one (by norm_num [a]) (by norm_num [b])
      (by norm_num [c]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [α])
    have hbar_root := stepsize1AuxFun_stepsize1Root (LB := 1) (a := a x₀) (b := b x₀) (c := c x₀)
      (d := 4) (θ := 4) (β := 4) (α := α 0) zero_lt_one (by norm_num [a]) (by norm_num [b])
      (by norm_num [c]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [α])
    have hw_val : 0 < stepsize1AuxFun 1 (a x₀) (b x₀) (c x₀) 4 4 4 (α 0)
        (Real.sqrt (16 / 149)) := by
      rw [stepsize1AuxFun_apply]
      have hsq : Real.sqrt (16 / 149) ^ 2 = 16 / 149 := Real.sq_sqrt (by norm_num)
      have h4 : Real.sqrt (16 / 149) ^ (4 : ℝ) = (16 / 149) ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show Real.sqrt (16 / 149) ^ 4 = (Real.sqrt (16 / 149) ^ 2) ^ 2 by ring, hsq]
      rw [h4, hsq, show (4 : ℝ) ^ ((4 : ℝ) - 2) = 16 by norm_num]
      simp only [a, b, c, α]; norm_num
    by_contra! hle
    have := hmono.monotoneOn (mem_Ici.mpr (Real.sqrt_nonneg _)) (mem_Ici.mpr hbar_pos.le) hle
    linarith
  exact ⟨hbase, hbdd, ⟨x₀, hz₀⟩, hx₀, hstep, by norm_num [Rₐ], by norm_num [R_b],
    by norm_num [R_c], hbound, by norm_num [ρ], hρ_lt, hwm, hfix_all, hlt_rad⟩

/-- Reversal witness for the lower-bound claim using $\alpha_{\min}$ in the Weak Minty Remark:
whenever $0 \le \rho < \rho_{\max}$ and $\alpha_{\min} < \alpha_k$,
$(1 - \rho / \rho_{\max}) (1 - \alpha_k) < (1 - \rho / \rho_{\max}) (1 - \alpha_{\min})$, along
with an explicit numerical witness. -/
theorem weakMinty_alphaMin_margin_counterexample :
    (∀ {ρ ρMax αMin αk : ℝ}, 0 ≤ ρ → ρ < ρMax → αMin < αk →
      (1 - ρ / ρMax) * (1 - αk) < (1 - ρ / ρMax) * (1 - αMin)) ∧
      ((1 - (1 / 10 : ℝ) / 1) * (1 - (1 / 2 : ℝ)) <
        (1 - (1 / 10 : ℝ) / 1) * (1 - (1 / 4 : ℝ))) := by
  refine ⟨fun {ρ ρMax αMin αk} hρ hlt hα ↦ ?_, by norm_num⟩
  exact mul_lt_mul_of_pos_left (by linarith)
    (sub_pos.mpr ((div_lt_one (hρ.trans_lt hlt)).mpr hlt))

section WeakMintyHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step weak Minty inequality along `afbfIter` under `IsStepsizeChoice1`:
$\|x_{k+1} - \bar{z}\|^2 \le \|x_k - \bar{z}\|^2 - (1 - \alpha_k - 2 \gamma_k^{-1} \rho
(1 + \sqrt{\alpha_k})^2) \|x_k - p_k\|^2$. -/
theorem norm_afbfIter_succ_sub_sq_le_of_weakMinty_stepsize1 {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β ρ : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hρ : 0 ≤ ρ)
    (hwm : SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) (k : ℕ) :
    ‖afbfIter A B C γ x₀ (k + 1) - zBar‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 -
        (1 - α k - 2 * (γ k)⁻¹ * ρ * (1 + Real.sqrt (α k)) ^ 2) *
          ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 := by
  set x := afbfIter A B C γ x₀ k
  have hγ : 0 < γ k := hstep.gamma_pos hBase k
  have hlip := hstep.mul_sq_norm_forward_diff_le hBase hx₀ k
  rw [afbfPSeq_apply] at hlip
  have hwm_step := norm_afbfStep_sub_sq_le_of_weakMinty hBase.dom_closed hBase.dom_convex
    hBase.maximalMonotone_C hwm hzBar hγ hlip
  have hres_sq : ‖afbfResidual A B C (γ k) x‖ ^ 2 ≤
      ((γ k)⁻¹ * (1 + Real.sqrt (α k)) * ‖x - afbfBackward A B C (γ k) x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_afbfResidual_le hγ (hstep.α_pos k).le hlip) 2
  have hterm : 2 * γ k * ρ * ‖afbfResidual A B C (γ k) x‖ ^ 2 ≤
      2 * (γ k)⁻¹ * ρ * (1 + Real.sqrt (α k)) ^ 2 * ‖x - afbfBackward A B C (γ k) x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hres_sq (by positivity : 0 ≤ 2 * γ k * ρ)
    have heq : 2 * γ k * ρ *
        ((γ k)⁻¹ * (1 + Real.sqrt (α k)) * ‖x - afbfBackward A B C (γ k) x‖) ^ 2 =
        2 * (γ k)⁻¹ * ρ * (1 + Real.sqrt (α k)) ^ 2 *
          ‖x - afbfBackward A B C (γ k) x‖ ^ 2 := by
      have hγ_ne : γ k ≠ 0 := hγ.ne'; field_simp
    exact hmul.trans_eq heq
  rw [afbfIter_succ, afbfPSeq_apply]; linarith

private lemma gamma_stepsize1_ge_rad_of_weakMinty {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {Rₐ R_b R_c : ℝ}
    (hbound : ∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧
      b z * afbfDirBound A B ζ τ z ^ (θ - 2) ≤ R_b ∧
      c z * afbfDirBound A B ζ τ z ^ (β - 2) ≤ R_c)
    (hcond : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ σ ∨
      ∀ k, γ k = afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) (k : ℕ) :
    Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ γ k := by
  have hx := afbfIter_mem_effectiveDomain A B hBase.dom_closed hBase.dom_convex γ hx₀ k
  have hbd := hbound _ hx
  have hrad_le_bar := sqrt_div_le_stepsize1Root (α := α k) hBase.pos_LB
    (hBase.gen_lipschitz_A.a_nonneg _) (hBase.gen_lipschitz_A.b_nonneg _)
    (hBase.gen_lipschitz_A.c_nonneg _) (hBase.afbfDirBound_pos _).le hBase.two_le_θ
    hBase.two_le_β hstep.pos_αMin (hstep.α_mem k).1 (hstep.α_mem k).2 hbd.1 hbd.2.1 hbd.2.2
  rw [← afbfBarGamma1_apply] at hrad_le_bar
  rcases hcond with hσ | hbar
  · exact (le_min hσ hrad_le_bar).trans (hstep.min_sigma_barGamma_le_gamma k)
  · exact hrad_le_bar.trans (hbar k).symm.le

/-- Fejér monotonicity and square-summability of $\|x_k - p_k\|^2$ and $\|z_k - q_k\|^2$ under
the $\rho$-weak Minty condition ($0 \le \rho < \rho_{\max}$) and repaired exponent bounds on
$\mathrm{dom}(C)$ over arbitrary complete real inner product spaces. -/
theorem isFejerMonotone_and_summable_of_weakMinty_stepsize1 {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β ρ : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {Rₐ R_b R_c : ℝ} (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c)
    (hbound : ∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧
      b z * afbfDirBound A B ζ τ z ^ (θ - 2) ≤ R_b ∧
      c z * afbfDirBound A B ζ τ z ^ (β - 2) ≤ R_c)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β)
    (hwm : SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hcond : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ σ ∨
      ∀ k, γ k = afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
      Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) := by
  set ρMax := weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β
  set cMargin := (1 - ρ / ρMax) * (1 - αMax)
  have hαMax₀ : 0 ≤ αMax := hstep.pos_αMin.le.trans hstep.αMin_le_αMax
  have hρMax_pos : 0 < ρMax :=
    weakMintyRhoMax_pos θ β hBase.pos_LB hstep.pos_αMin hαMax₀ hstep.αMax_lt_one hRₐ hRb hRc
  have hcMargin_pos : 0 < cMargin :=
    mul_pos (sub_pos.mpr ((div_lt_one hρMax_pos).mpr hρ₁)) (sub_pos.mpr hstep.αMax_lt_one)
  have hdec : ∀ zBar ∈ zeroSet (threeOpSum A B C), ∀ k : ℕ,
      ‖afbfIter A B C γ x₀ (k + 1) - zBar‖ ^ 2 ≤ ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 -
        cMargin * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 := fun zBar hzBar k ↦ by
    have hstep_wm := norm_afbfIter_succ_sub_sq_le_of_weakMinty_stepsize1 hBase hρ₀ hwm hzBar hx₀
      hstep k
    have hγ_rad := gamma_stepsize1_ge_rad_of_weakMinty hBase hx₀ hstep hbound hcond k
    have hmargin := weakMinty_contraction_margin_alphaMax_le hBase.pos_LB hstep.pos_αMin
      (hstep.α_pos k).le (hstep.α_mem k).2 hstep.αMax_lt_one hRₐ hRb hRc hρ₀ hρ₁.le hγ_rad
    have := mul_le_mul_of_nonneg_right hmargin
      (sq_nonneg ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖)
    linarith
  have hFejer : Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) := by
    rw [Metric.isFejerMonotone_iff]
    intro zBar hzBar k
    have hsq : ‖afbfIter A B C γ x₀ (k + 1) - zBar‖ ^ 2 ≤
        ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 := by
      linarith [hdec zBar hzBar k, mul_nonneg hcMargin_pos.le
        (sq_nonneg ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖)]
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (afbfIter A B C γ x₀ (k + 1) - zBar),
      norm_nonneg (afbfIter A B C γ x₀ k - zBar)]
  obtain ⟨z₀, hz₀⟩ := hne
  have hsum_bd : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 ≤ ‖x₀ - z₀‖ ^ 2 / cMargin := fun n ↦ by
    have htel := Finset.sum_range_sub' (fun k ↦ ‖afbfIter A B C γ x₀ k - z₀‖ ^ 2) n
    rw [afbfIter_zero] at htel
    have hle : cMargin * ∑ k ∈ Finset.range n,
        ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 ≤ ‖x₀ - z₀‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range n, cMargin * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2
          ≤ ∑ k ∈ Finset.range n,
              (‖afbfIter A B C γ x₀ k - z₀‖ ^ 2 - ‖afbfIter A B C γ x₀ (k + 1) - z₀‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hdec z₀ hz₀ k]
        _ = ‖x₀ - z₀‖ ^ 2 - ‖afbfIter A B C γ x₀ n - z₀‖ ^ 2 := htel
        _ ≤ ‖x₀ - z₀‖ ^ 2 := by linarith [sq_nonneg ‖afbfIter A B C γ x₀ n - z₀‖]
    exact (le_div_iff₀' hcMargin_pos).mpr hle
  have hsumm_xp := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_bd
  have hpoint_zq : ∀ k, ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2 ≤
      (1 + Real.sqrt αMax) ^ 2 * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 :=
    fun k ↦ by
      have hmul_k := hstep.mul_sq_norm_forward_diff_le hBase hx₀ k
      rw [afbfPSeq_apply] at hmul_k
      rw [afbfZSeq_apply, afbfQSeq_apply, afbfPSeq_apply]
      exact norm_afbfForward_sub_afbfExtragrad_sq_le hαMax₀
        (hmul_k.trans (mul_le_mul_of_nonneg_right (hstep.α_mem k).2 (sq_nonneg _)))
  exact ⟨hFejer, hsumm_xp, (hsumm_xp.mul_left ((1 + Real.sqrt αMax) ^ 2)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) hpoint_zq⟩

end WeakMintyHilbert

section WeakMintyProper
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Existence of positive domain-wide envelope bounds $(R_a, R_b, R_c) \in (0, \infty)^3$ under
`IsAFBFBaseSplitting` when $\mathrm{dom}(C)$ is bounded on a proper real inner product space. -/
theorem exists_pos_domain_envelope_bounds_of_isBounded {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    (hdom_bdd : Bornology.IsBounded (effectiveDomain C)) :
    ∃ Rₐ R_b R_c : ℝ, 0 < Rₐ ∧ 0 < R_b ∧ 0 < R_c ∧
      ∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧
        b z * afbfDirBound A B ζ τ z ^ (θ - 2) ≤ R_b ∧
        c z * afbfDirBound A B ζ τ z ^ (β - 2) ≤ R_c :=
  exists_pos_envelope_bounds_of_isCompact hBase hBase.dom_nonempty
    (Metric.isCompact_of_isClosed_isBounded hBase.dom_closed hdom_bdd) Subset.rfl

/-- Weak Minty convergence theorem on a proper real inner product space: given positive or
nonnegative exponent bounds $(R_a, R_b, R_c)$ on $\mathrm{dom}(C)$,
$0 \le \rho < \rho_{\max}$, and the weak Minty stepsize condition, $(x_k)$ is Fejér monotone,
$\|x_k - p_k\|^2$ and $\|z_k - q_k\|^2$ are summable, and $x_k \to \bar{z} \in
\mathrm{zer}(A + B + C)$, $p_k \to \bar{z}$, and $u_k \to 0$. -/
theorem afbfStepsize1_weakMinty_convergence {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β ρ : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {Rₐ R_b R_c : ℝ} (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c)
    (hbound : ∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧
      b z * afbfDirBound A B ζ τ z ^ (θ - 2) ≤ R_b ∧
      c z * afbfDirBound A B ζ τ z ^ (β - 2) ≤ R_c)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β)
    (hwm : SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hcond : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ σ ∨
      ∀ k, γ k = afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
      Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
      ∃ zBar ∈ zeroSet (threeOpSum A B C),
        Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) := by
  obtain ⟨hFejer, hsumm_xp, hsumm_zq⟩ :=
    isFejerMonotone_and_summable_of_weakMinty_stepsize1 hBase hne hx₀ hstep hRₐ hRb hRc hbound
      hρ₀ hρ₁ hwm hcond
  have h1 : 0 ≤ R_b * stepsizeEta LB αMax ^ (θ - 2) :=
    mul_nonneg hRb (Real.rpow_nonneg (stepsizeEta_nonneg LB αMax) _)
  have h2 : 0 ≤ R_c * stepsizeEta LB αMax ^ (β - 2) :=
    mul_nonneg hRc (Real.rpow_nonneg (stepsizeEta_nonneg LB αMax) _)
  have hLB_pos := hBase.pos_LB
  have hαMin_pos := hstep.pos_αMin
  have hγMin_pos : 0 < Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ +
      R_b * stepsizeEta LB αMax ^ (θ - 2) + R_c * stepsizeEta LB αMax ^ (β - 2)))) :=
    Real.sqrt_pos.mpr (div_pos hαMin_pos (by positivity))
  exact ⟨hFejer, hsumm_xp, hsumm_zq, exists_mem_zeroSet_tendsto_of_fejer_summable hBase hne hFejer
    hsumm_xp (hstep.gamma_pos hBase) hγMin_pos
    (gamma_stepsize1_ge_rad_of_weakMinty hBase hx₀ hstep hbound hcond)
    (fun k ↦ (hstep.α_pos k).le) (fun k ↦ (hstep.α_lt_one k).le)
    (hstep.mul_sq_norm_forward_diff_le hBase hx₀)⟩

/-- Bounded-domain weak Minty convergence theorem on a proper real inner product space:
from boundedness of $\mathrm{dom}(C)$ alone, constructs positive envelope bounds
$(R_a, R_b, R_c) \in (0, \infty)^3$ such that for every $0 \le \rho < \rho_{\max}$ satisfying the
weak Minty condition and stepsize condition, $(x_k)$ is Fejér monotone, $\|x_k - p_k\|^2$ and
$\|z_k - q_k\|^2$ are summable, and $x_k \to \bar{z} \in \mathrm{zer}(A + B + C)$,
$p_k \to \bar{z}$, and $u_k \to 0$. -/
theorem exists_weakMinty_convergence_of_isBounded {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hdom_bdd : Bornology.IsBounded (effectiveDomain C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃ Rₐ R_b R_c : ℝ, 0 < Rₐ ∧ 0 < R_b ∧ 0 < R_c ∧
      (∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧
        b z * afbfDirBound A B ζ τ z ^ (θ - 2) ≤ R_b ∧
        c z * afbfDirBound A B ζ τ z ^ (β - 2) ≤ R_c) ∧
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β →
        SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C) →
        (Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
            R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ σ ∨
          ∀ k, γ k = afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) →
        Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
          Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
          Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
          ∃ zBar ∈ zeroSet (threeOpSum A B C),
            Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
            Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
            Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) := by
  obtain ⟨Rₐ, R_b, R_c, hRₐ, hRb, hRc, hbound⟩ :=
    exists_pos_domain_envelope_bounds_of_isBounded hBase hdom_bdd
  exact ⟨Rₐ, R_b, R_c, hRₐ, hRb, hRc, hbound, fun hρ₀ hρ₁ hwm hcond ↦
    afbfStepsize1_weakMinty_convergence hBase hne hx₀ hstep hRₐ.le hRb.le hRc.le hbound
      hρ₀ hρ₁ hwm hcond⟩

end WeakMintyProper

/-- Specialization of repaired weak Minty convergence to `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_weakMinty_convergence_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β ρ : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {Rₐ R_b R_c : ℝ} (hRₐ : 0 ≤ Rₐ) (hRb : 0 ≤ R_b) (hRc : 0 ≤ R_c)
    (hbound : ∀ z ∈ effectiveDomain C, a z ≤ Rₐ ∧
      b z * afbfDirBound A B ζ τ z ^ (θ - 2) ≤ R_b ∧
      c z * afbfDirBound A B ζ τ z ^ (β - 2) ≤ R_c)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < weakMintyRhoMax LB αMin αMax Rₐ R_b R_c θ β)
    (hwm : SatisfiesWeakMintyOn ρ (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hcond : Real.sqrt (αMin / (2 * (LB ^ 2 + Rₐ + R_b * stepsizeEta LB αMax ^ (θ - 2) +
      R_c * stepsizeEta LB αMax ^ (β - 2)))) ≤ σ ∨
      ∀ k, γ k = afbfBarGamma1 A B LB ζ τ a b c θ β (α k) (afbfIter A B C γ x₀ k)) :
    Metric.IsFejerMonotone (zeroSet (threeOpSum A B C)) (afbfIter A B C γ x₀) ∧
      Summable (fun k ↦ ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2) ∧
      Summable (fun k ↦ ‖afbfZSeq A B C γ x₀ k - afbfQSeq A B C γ x₀ k‖ ^ 2) ∧
      ∃ zBar ∈ zeroSet (threeOpSum A B C),
        Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfPSeq A B C γ x₀) atTop (𝓝 zBar) ∧
        Tendsto (afbfResidualSeq A B C γ x₀) atTop (𝓝 0) :=
  afbfStepsize1_weakMinty_convergence hBase hne hx₀ hstep hRₐ hRb hRc hbound hρ₀ hρ₁ hwm hcond

end WeakMintyAnalysis

/-! ### Sublinear Convergence Rate -/

section SublinearRate

section HilbertWindowRate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Dimension-free finite-window $O(1/\sqrt{k})$ sublinear rate bound over $j \in [k_0, k_0 + k)$
for any uniform stepsize lower bound $\gamma_{\min} > 0$ and limit zero $\bar{z} \in
\mathrm{zer}(A + B + C)$ under $0$-weak Minty and `IsStepsizeChoice1`. -/
theorem window_rate_of_weakMinty_zero_stepsize1 {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin : ℝ} (hγMin_pos : 0 < γMin) (hγ_lb : ∀ j, γMin ≤ γ j)
    (k₀ : ℕ) {k : ℕ} (hk : 0 < k) :
    (let s := Finset.Ico k₀ (k₀ + k)
    let hs : s.Nonempty := Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hk)
    γMin * s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖) ≤
        s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ∧
      s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ≤
        (1 + Real.sqrt αMax) *
          s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ∧
      s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
        (‖afbfIter A B C γ x₀ k₀ - zBar‖ / Real.sqrt (1 - αMax)) / Real.sqrt k ∧
      (1 + Real.sqrt αMax) * s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
        ((1 + Real.sqrt αMax) / Real.sqrt (1 - αMax) * ‖afbfIter A B C γ x₀ k₀ - zBar‖) /
          Real.sqrt k) := by
  intro s hs
  have hαMax_nn : 0 ≤ αMax := hstep.pos_αMin.le.trans hstep.αMin_le_αMax
  have h1m_pos : 0 < 1 - αMax := sub_pos.mpr hstep.αMax_lt_one
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpt1 : ∀ j, γMin * ‖afbfResidualSeq A B C γ x₀ j‖ ≤
      ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖ := fun j ↦ by
    rw [afbfHatSeq_apply, afbfResidualSeq_apply, norm_sub_afbfShadow_eq (hstep.gamma_pos hBase j)]
    exact mul_le_mul_of_nonneg_right (hγ_lb j) (norm_nonneg _)
  have hpt2 : ∀ j, ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖ ≤
      (1 + Real.sqrt αMax) * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ := fun j ↦ by
    have hmul_j := hstep.mul_sq_norm_forward_diff_le hBase hx₀ j
    rw [afbfPSeq_apply] at hmul_j
    rw [afbfHatSeq_apply, afbfPSeq_apply]
    exact norm_sub_afbfShadow_le hαMax_nn
      (hmul_j.trans (mul_le_mul_of_nonneg_right (hstep.α_mem j).2 (sq_nonneg _)))
  have hinf1 : γMin * s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖) ≤
      s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) :=
    Finset.le_inf' hs _ fun j hj ↦
      (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hγMin_pos.le).trans (hpt1 j)
  have hinf2 : s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ≤
      (1 + Real.sqrt αMax) *
        s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) := by
    obtain ⟨j₀, hj₀, hmin⟩ := s.exists_min_image
      (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) hs
    have hle_j0 := (Finset.inf'_le
      (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) hj₀).trans (hpt2 j₀)
    have hj0_eq : ‖afbfIter A B C γ x₀ j₀ - afbfPSeq A B C γ x₀ j₀‖ ≤
        s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) :=
      Finset.le_inf' hs _ fun j hj ↦ hmin j hj
    exact hle_j0.trans (mul_le_mul_of_nonneg_left hj0_eq (by positivity))
  set m := s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖)
  have hm_nn : 0 ≤ m := Finset.le_inf' hs _ fun _ _ ↦ norm_nonneg _
  have hm_sq : (k : ℝ) * m ^ 2 ≤
      ∑ j ∈ s, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 := by
    have hcard : (s.card : ℝ) = k := by simp only [s, Nat.card_Ico, Nat.add_sub_cancel_left]
    calc (k : ℝ) * m ^ 2 = ∑ _ ∈ s, m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ s, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ hm_nn (Finset.inf'_le _ hj) 2
  have hwin := sum_Ico_norm_afbfIter_sub_afbfPSeq_sq_le hBase.dom_closed hBase.dom_convex
    hBase.maximalMonotone_C hwm hzBar x₀ k₀ k (fun j _ ↦ hstep.gamma_pos hBase j)
    fun j _ ↦ (hstep.mul_sq_norm_forward_diff_le hBase hx₀ j).trans
      (mul_le_mul_of_nonneg_right (hstep.α_mem j).2 (sq_nonneg _))
  have hm_sq_le : m ^ 2 ≤ ‖afbfIter A B C γ x₀ k₀ - zBar‖ ^ 2 / ((1 - αMax) * k) := by
    rw [le_div_iff₀ (mul_pos h1m_pos hk_pos)]
    linarith [(mul_le_mul_of_nonneg_left hm_sq h1m_pos.le).trans hwin]
  have hm_le : m ≤ (‖afbfIter A B C γ x₀ k₀ - zBar‖ / Real.sqrt (1 - αMax)) / Real.sqrt k := by
    have hsqrt_le := Real.sqrt_le_sqrt hm_sq_le
    rw [Real.sqrt_sq hm_nn, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul h1m_pos.le, ← div_div] at hsqrt_le
    exact hsqrt_le
  have hscaled : (1 + Real.sqrt αMax) * m ≤
      ((1 + Real.sqrt αMax) / Real.sqrt (1 - αMax) * ‖afbfIter A B C γ x₀ k₀ - zBar‖) /
        Real.sqrt k :=
    (mul_le_mul_of_nonneg_left hm_le (by positivity : 0 ≤ 1 + Real.sqrt αMax)).trans_eq (by ring)
  exact ⟨hinf1, hinf2, hm_le, hscaled⟩

end HilbertWindowRate

section ProperSublinearRate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Explicit sublinear rate under the $0$-weak Minty condition and `IsStepsizeChoice1` on a proper
real inner product space, exposing the limit zero $\bar{z} \in \mathrm{zer}(A + B + C)$,
stepsize lower bound $\gamma_{\min}$, and explicit window rate bounds. -/
theorem afbfStepsize1_sublinear_rate_explicit {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
      ∃ zBar ∈ zeroSet (threeOpSum A B C), Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        0 < γMin ∧ (∀ j, γMin ≤ γ j) ∧ ∀ (k₀ : ℕ) {k : ℕ} (hk : 0 < k),
          let s := Finset.Ico k₀ (k₀ + k)
          let hs : s.Nonempty := Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hk)
          γMin * s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖) ≤
              s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ∧
            s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ≤
              (1 + Real.sqrt αMax) *
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ∧
            s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
              (‖afbfIter A B C γ x₀ k₀ - zBar‖ / Real.sqrt (1 - αMax)) / Real.sqrt k ∧
            (1 + Real.sqrt αMax) *
              s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
              ((1 + Real.sqrt αMax) / Real.sqrt (1 - αMax) *
                ‖afbfIter A B C γ x₀ k₀ - zBar‖) / Real.sqrt k) := by
  obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, _, hγMin_pos, hγ_lb, _⟩ :=
    exists_stepsize1MinBound_of_weakMinty_zero hBase hwm hne hx₀ hstep
  obtain ⟨_, _, _, zBar, hzBar, hx_lim, _, _⟩ :=
    afbfStepsize1_convergence_of_weakMinty_zero hBase hwm hne hx₀ hstep
  exact ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, zBar, hzBar, hx_lim, hγMin_pos, hγ_lb,
    fun k₀ _ hk ↦ window_rate_of_weakMinty_zero_stepsize1 hBase hwm hzBar hx₀ hstep
      hγMin_pos hγ_lb k₀ hk⟩

/-- Sublinear convergence rate under the $0$-weak Minty condition and `IsStepsizeChoice1` on a
proper real inner product space, yielding $\varepsilon_{k_0} \to 0$ with
$\gamma_{\min} \min \|u_j\| \le \min \|x_j - \hat{x}_j\| \le (1 + \sqrt{\alpha_{\max}}) \min
\|x_j - p_j\| \le \varepsilon_{k_0} / \sqrt{k}$. -/
theorem afbfStepsize1_sublinear_rate_of_weakMinty_zero {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
      (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
      0 < γMin ∧ (∀ j, γMin ≤ γ j) ∧
        ∃ ε : ℕ → ℝ, (∀ k₀, 0 ≤ ε k₀) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ (k₀ : ℕ) {k : ℕ} (hk : 0 < k),
            let s := Finset.Ico k₀ (k₀ + k)
            let hs : s.Nonempty := Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hk)
            γMin * s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖) ≤
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ∧
              s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ≤
                (1 + Real.sqrt αMax) *
                  s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ∧
              (1 + Real.sqrt αMax) *
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
                ε k₀ / Real.sqrt k) := by
  obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, zBar, _, hx_lim, hγMin_pos, hγ_lb, hwin⟩ :=
    afbfStepsize1_sublinear_rate_explicit hBase hwm hne hx₀ hstep
  set ε : ℕ → ℝ := fun k₀ ↦
    (1 + Real.sqrt αMax) / Real.sqrt (1 - αMax) * ‖afbfIter A B C γ x₀ k₀ - zBar‖
  have hε_nn : ∀ k₀, 0 ≤ ε k₀ := fun k₀ ↦ mul_nonneg (by positivity) (norm_nonneg _)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using (tendsto_const_nhds
      (x := (1 + Real.sqrt αMax) / Real.sqrt (1 - αMax))).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim)
  refine ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, hγMin_pos, hγ_lb, ε, hε_nn, hε_lim, fun k₀ _ hk ↦ ?_⟩
  obtain ⟨h1, h2, _, h4⟩ := hwin k₀ hk
  exact ⟨h1, h2, h4⟩

/-- Sublinear convergence rate under set-valued pseudo-monotonicity (`IsAFBFStandingSplitting`)
and `IsStepsizeChoice1` on a proper real inner product space. -/
theorem afbfStepsize1_sublinear_rate {A B : H → H} {C : H → Set H} {LB ζ τ θ β : ℝ}
    {a b c : H → ℝ} (hStand : IsAFBFStandingSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
      (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
      0 < γMin ∧ (∀ j, γMin ≤ γ j) ∧
        ∃ ε : ℕ → ℝ, (∀ k₀, 0 ≤ ε k₀) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ (k₀ : ℕ) {k : ℕ} (hk : 0 < k),
            let s := Finset.Ico k₀ (k₀ + k)
            let hs : s.Nonempty := Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hk)
            γMin * s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖) ≤
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ∧
              s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ≤
                (1 + Real.sqrt αMax) *
                  s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ∧
              (1 + Real.sqrt αMax) *
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
                ε k₀ / Real.sqrt k) :=
  afbfStepsize1_sublinear_rate_of_weakMinty_zero hStand.toIsAFBFBaseSplitting
    hStand.satisfiesWeakMintyOn_zero hne hx₀ hstep

end ProperSublinearRate

/-- Specialization of the sublinear convergence rate under `IsAFBFStandingSplitting` and
`IsStepsizeChoice1` to `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_sublinear_rate_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hStand : IsAFBFStandingSplitting A B C LB ζ τ 2 θ β a b c)
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
      (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
      0 < γMin ∧ (∀ j, γMin ≤ γ j) ∧
        ∃ ε : ℕ → ℝ, (∀ k₀, 0 ≤ ε k₀) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ (k₀ : ℕ) {k : ℕ} (hk : 0 < k),
            let s := Finset.Ico k₀ (k₀ + k)
            let hs : s.Nonempty := Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hk)
            γMin * s.inf' hs (fun j ↦ ‖afbfResidualSeq A B C γ x₀ j‖) ≤
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ∧
              s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfHatSeq A B C γ x₀ j‖) ≤
                (1 + Real.sqrt αMax) *
                  s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ∧
              (1 + Real.sqrt αMax) *
                s.inf' hs (fun j ↦ ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖) ≤
                ε k₀ / Real.sqrt k) :=
  afbfStepsize1_sublinear_rate hStand hne hx₀ hstep

end SublinearRate

end Papers.arxiv_2503_01070
