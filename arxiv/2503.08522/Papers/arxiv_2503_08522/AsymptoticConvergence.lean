module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence analysis of linearized $\ell_q$ penalty methods for nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.08522v2, https://arxiv.org/abs/2503.08522.
   Original paper copyright (c) 2025 Lahcen El Bourkhissi, Ion Necoara, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_08522.AdaptiveRegularization
public import Papers.arxiv_2503_08522.PenaltyModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Lyapunov Boundedness, Penalty Gradient Bounds, and Global Asymptotic Convergence

Lyapunov two-sided boundedness, post-step gradient bounds for the $\ell_q$ penalty function,
square-summability of iterate step lengths, and global asymptotic convergence of cluster points to
critical points and $(0, \epsilon)$-first-order solutions for the linearized $\ell_q$ penalty (qLP)
algorithm:

1. **Lyapunov sequence boundedness**: uniform upper bound `lyapunovSeq_le_barP`, global infimum
   lower bounds `penaltyInf_self_le_lyapunovSeq` and `penaltyInf_le_lyapunovSeq`, and combined
   two-sided enclosure `lyapunovSeq_mem_Icc` on arbitrary iterate sets.
2. **Penalty gradient upper bounds and uniform $\Gamma$-bound**: explicit constants
   `gradBoundConst`, `gradBoundGamma`, and `barGamma`, uniform supremum estimate
   `gradBoundGamma_le_barGamma` and `sSup_gradBoundGamma_le_barGamma`, and segment-based post-step
   gradient bound `norm_gradient_penaltyFun_succ_le` (with convex-set specialization
   `norm_gradient_penaltyFun_succ_le_of_convex`).
3. **Global asymptotic convergence on arbitrary compact sets**: telescoping step-square sums
   `sum_half_beta_mul_stepDiff_sq_le` and `sum_quarter_beta_mul_stepDiff_sq_le`, summability
   `summable_quarter_beta_mul_stepDiff_sq`, asymptotic step vanishing `tendsto_norm_stepDiff_zero`,
   cluster-point existence `exists_mapClusterPt_mem`, limit-point criticality
   `isCriticalPoint_of_mapClusterPt` without convexity of $S$, universal $(0, \epsilon)$-first-order
   optimality `limitPoint_isApproxFirstOrderSolWith`, `global_asymptotic_convergence`, backtracking
   corollary `global_asymptotic_convergence_of_backtracking`, and monotonicity of the penalty
   scaling threshold $c_\rho / \epsilon^{q - 1}$ in $q \in (1, 2]$.

## Main declarations

- `Papers.arxiv_2503_08522.lyapunovSeq_le_barP`,
  `Papers.arxiv_2503_08522.penaltyInf_self_le_lyapunovSeq`,
  `Papers.arxiv_2503_08522.penaltyInf_le_lyapunovSeq`,
  `Papers.arxiv_2503_08522.lyapunovSeq_mem_Icc`.
- `Papers.arxiv_2503_08522.gradBoundConst`, `Papers.arxiv_2503_08522.gradBoundGamma`,
  `Papers.arxiv_2503_08522.barGamma`, `Papers.arxiv_2503_08522.gradBoundGamma_le_barGamma`,
  `Papers.arxiv_2503_08522.sSup_gradBoundGamma_le_barGamma`,
  `Papers.arxiv_2503_08522.norm_gradient_penaltyFun_succ_le`,
  `Papers.arxiv_2503_08522.norm_gradient_penaltyFun_succ_le_of_convex`.
- `Papers.arxiv_2503_08522.sum_quarter_beta_mul_stepDiff_sq_le`,
  `Papers.arxiv_2503_08522.summable_quarter_beta_mul_stepDiff_sq`,
  `Papers.arxiv_2503_08522.tendsto_norm_stepDiff_zero`,
  `Papers.arxiv_2503_08522.exists_mapClusterPt_mem`,
  `Papers.arxiv_2503_08522.isCriticalPoint_of_mapClusterPt`,
  `Papers.arxiv_2503_08522.limitPoint_isApproxFirstOrderSolWith`,
  `Papers.arxiv_2503_08522.global_asymptotic_convergence`,
  `Papers.arxiv_2503_08522.global_asymptotic_convergence_of_backtracking`,
  `Papers.arxiv_2503_08522.strictMonoOn_penaltyThreshold_of_lt_one`.

## Source correspondence

Anchored to `TemplBULL.tex` (`arXiv:2503.08522v2`, Section 4, lines
466–601; Appendix, lines 1308–1473):
- Lemma 4.1 (`\label{bbound}`, lines 468–482; Appendix lines 1308–1336): `lyapunovSeq_le_barP`,
  `penaltyInf_self_le_lyapunovSeq`, `penaltyInf_le_lyapunovSeq`, `lyapunovSeq_mem_Icc`.
- Lemma 4.2 (`\label{bounded_gradient}`, lines 500–512; Appendix lines 1412–1473) and uniform
  $\Gamma$-bound (17) (`\label{boundgam}`, lines 520–524): `gradBoundConst`, `gradBoundGamma`,
  `barGamma`, `gradBoundGamma_le_barGamma`, `sSup_gradBoundGamma_le_barGamma`,
  `norm_gradient_penaltyFun_succ_le`, `norm_gradient_penaltyFun_succ_le_of_convex`.
- Theorem 4.1 (`\label{unused_lemma}`, lines 531–597) and Remark 4.1 (`\label{remark_impo}`,
  lines 598–600): `sum_quarter_beta_mul_stepDiff_sq_le`, `summable_quarter_beta_mul_stepDiff_sq`,
  `tendsto_norm_stepDiff_zero`, `exists_mapClusterPt_mem`, `isCriticalPoint_of_mapClusterPt`,
  `limitPoint_isApproxFirstOrderSolWith`, `global_asymptotic_convergence`,
  `global_asymptotic_convergence_of_backtracking`, `strictMonoOn_penaltyThreshold_of_lt_one`.

## Formalization Notes

In `arXiv:2503.08522v2` (Lemma 4.2, lines 501–509, and Appendix proof line 1455), the Taylor
remainder bound $\|F(x_{k+1}) - l_F(x_{k+1}; x_k)\| \le \frac{L_F}{2} \|\Delta x_{k+1}\|^2$ requires
the line segment `segment ℝ (x k) (x (k + 1))` (for instance when `Convex ℝ S`) to lie inside the
set $S$ on which the Jacobian Lipschitz constant $L_F$ holds, rather than merely $\{x_k\} \subseteq
S$ for a disconnected compact set $S$; see `norm_gradient_penaltyFun_succ_le` and
`exists_counterexample_nonconvex_compact_set_lemma4_2` in
`Papers.arxiv_2503_08522.Counterexamples`. By contrast, Lemma 4.1 and Theorem 4.1 hold on
arbitrary compact sets $S$ without convexity or segment containment, by passing directly to the
limit in the subproblem optimality condition along convergent subsequences
(`isCriticalPoint_of_mapClusterPt`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2503_08522

/-! ### 1. Lyapunov Sequence Two-Sided Boundedness -/

section LyapunovBounds

variable {n m : ℕ}

/-- Uniform upper bound $P_k \le \bar{P} = \bar{\alpha} + c_0$ along any qLP sequence for
$q \in (1, 2]$ under unit-violation boundedness and initial violation control. -/
theorem lyapunovSeq_le_barP {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hbnd : BoundedOnUnitViolation f F αBar)
    (hinit : InitViolationBound F q ρ c₀ (x 0))
    (hqlp : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    lyapunovSeq f F q ρ x k ≤ barP αBar c₀ := by
  refine (hqlp.antitone_lyapunovSeq hq.1 (Nat.zero_le k)).trans ?_
  rw [lyapunovSeq_apply]
  exact penaltyFun_le_barP_of_initViolationBound hq hqlp.rho_pos hbnd hinit

/-- Same-parameter global penalty-infimum lower bound $\underline{P}_\rho \le P_k$ under compact
objective sublevel sets when $q > 0$ and $\rho \ge 0$. -/
theorem penaltyInf_self_le_lyapunovSeq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ : ℝ}
    (hq : 0 < q) (hρ : 0 ≤ ρ) (hsub : HasCompactSublevels f)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    penaltyInf f F q ρ ≤ lyapunovSeq f F q ρ x k := by
  rw [lyapunovSeq_apply]
  exact penaltyInf_le hsub hρ hq (x k)

/-- Reference-parameter global penalty-infimum lower bound $\underline{P}_{\rho_0} \le P_k$ for
$q \in (1, 2]$ under compact objective sublevel sets and `PenaltyLowerBound q ρ₀ ρ`. -/
theorem penaltyInf_le_lyapunovSeq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) {q ρ₀ ρ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hρ : PenaltyLowerBound q ρ₀ ρ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    penaltyInf f F q ρ₀ ≤ lyapunovSeq f F q ρ x k := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  exact (penaltyInf_mono_rho hρ.rho0_nonneg (hρ.rho0_le hq_pos.le) hq_pos hsub).trans
    (penaltyInf_self_le_lyapunovSeq F hq_pos hρ.pos.le hsub x k)

/-- Two-sided Lyapunov boundedness $\underline{P}_{\rho_0} \le P_k \le \bar{P}$ for all $k \ge 0$
along any qLP sequence when $q \in (1, 2]$. -/
theorem lyapunovSeq_mem_Icc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ₀ ρ αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hρ : PenaltyLowerBound q ρ₀ ρ)
    (hinit : InitViolationBound F q ρ c₀ (x 0))
    (hqlp : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    penaltyInf f F q ρ₀ ≤ lyapunovSeq f F q ρ x k ∧
      lyapunovSeq f F q ρ x k ≤ barP αBar c₀ :=
  ⟨penaltyInf_le_lyapunovSeq F hq hsub hρ x k, lyapunovSeq_le_barP hq hbnd hinit hqlp k⟩

end LyapunovBounds

/-! ### 2. Penalty Gradient Upper Bounds and Segment Counterexample -/

section GradientBounds

variable {n m : ℕ}

/-- Higher-order step-error coefficient
$C = \frac{3 m^{(2 - q) / 2} \rho M_F L_F^{q - 1}}{2^{q - 1}}$ in the post-step penalty gradient
bound. -/
noncomputable def gradBoundConst (m : ℕ) (q ρ MF LF : ℝ) : ℝ :=
  3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF * LF ^ (q - 1) / 2 ^ (q - 1)

theorem gradBoundConst_def (m : ℕ) (q ρ MF LF : ℝ) :
    gradBoundConst m q ρ MF LF =
      3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF * LF ^ (q - 1) / 2 ^ (q - 1) := rfl

@[simp, grind =] theorem gradBoundConst_apply (m : ℕ) (q ρ MF LF : ℝ) :
    gradBoundConst m q ρ MF LF =
      3 * (m : ℝ) ^ ((2 - q) / 2) * ρ * MF * LF ^ (q - 1) / 2 ^ (q - 1) := rfl

theorem gradBoundConst_nonneg (m : ℕ) (q : ℝ) {ρ MF LF : ℝ}
    (hρ : 0 ≤ ρ) (hMF : 0 ≤ MF) (hLF : 0 ≤ LF) :
    0 ≤ gradBoundConst m q ρ MF LF := by
  rw [gradBoundConst_apply]
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hρ) hMF)
      (Real.rpow_nonneg hLF _))
    (Real.rpow_nonneg zero_le_two _)

/-- Per-iteration linear step-error coefficient
$\Gamma_{k+1} = L_f + m^{(2 - q) / 2} q^{(q - 1) / q} L_F \rho^{1 / q}
(\mathcal{P}^q_\rho(x_k) - \bar{f})^{(q - 1) / q} + \beta_{k+1}$. -/
noncomputable def gradBoundGamma (m : ℕ) (q ρ Lf LF gap βNext : ℝ) : ℝ :=
  Lf + (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) * gap ^ ((q - 1) / q) +
    βNext

theorem gradBoundGamma_def (m : ℕ) (q ρ Lf LF gap βNext : ℝ) :
    gradBoundGamma m q ρ Lf LF gap βNext =
      Lf + (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) * gap ^ ((q - 1) / q) +
        βNext := rfl

@[simp, grind =] theorem gradBoundGamma_apply (m : ℕ) (q ρ Lf LF gap βNext : ℝ) :
    gradBoundGamma m q ρ Lf LF gap βNext =
      Lf + (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) * gap ^ ((q - 1) / q) +
        βNext := rfl

/-- Uniform upper bound constant
$\bar{\Gamma} = L_f + m^{(2 - q) / 2} q^{(q - 1) / q} L_F \rho^{1 / q}
(\bar{P} - \bar{f})^{(q - 1) / q} + \bar{\beta}$ for the sequence $\{\Gamma_{k+1}\}_{k \ge 0}$. -/
noncomputable def barGamma (m : ℕ) (q ρ Lf LF gapBar βBar : ℝ) : ℝ :=
  Lf + (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) * gapBar ^ ((q - 1) / q) +
    βBar

theorem barGamma_def (m : ℕ) (q ρ Lf LF gapBar βBar : ℝ) :
    barGamma m q ρ Lf LF gapBar βBar =
      Lf +
        (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) * gapBar ^ ((q - 1) / q) +
        βBar := rfl

@[simp, grind =] theorem barGamma_apply (m : ℕ) (q ρ Lf LF gapBar βBar : ℝ) :
    barGamma m q ρ Lf LF gapBar βBar =
      Lf +
        (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) * gapBar ^ ((q - 1) / q) +
        βBar := rfl

theorem gradBoundGamma_mono (m : ℕ) {q ρ Lf LF gap₁ gap₂ β₁ β₂ : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hρ : 0 ≤ ρ) (hLF : 0 ≤ LF)
    (hgap₁ : 0 ≤ gap₁) (hgap : gap₁ ≤ gap₂) (hβ : β₁ ≤ β₂) :
    gradBoundGamma m q ρ Lf LF gap₁ β₁ ≤ barGamma m q ρ Lf LF gap₂ β₂ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hexp_nn : 0 ≤ (q - 1) / q := div_nonneg (sub_nonneg.mpr hq.1.le) hq_pos.le
  have hcoef_nn :
      0 ≤ (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg hq_pos.le _)) hLF)
      (Real.rpow_nonneg hρ _)
  rw [gradBoundGamma_apply, barGamma_apply]
  exact add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgap₁ hgap hexp_nn) hcoef_nn))
    hβ

/-- Uniform upper bound $\Gamma_{k+1} \le \bar{\Gamma}$ along any qLP sequence with bounded
regularization parameters $\{\beta_{k+1}\}_{k \ge 0}$. -/
theorem gradBoundGamma_le_barGamma (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ Lf LF αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hLF : 0 ≤ LF) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hinit : InitViolationBound F q ρ c₀ (x 0))
    (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hβ_bdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) (k : ℕ) :
    gradBoundGamma m q ρ Lf LF (penaltyFun f F q ρ (x k) - objInf f) (β (k + 1)) ≤
      barGamma m q ρ Lf LF (barP αBar c₀ - objInf f) (barBeta β) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hgap_nn : 0 ≤ penaltyFun f F q ρ (x k) - objInf f :=
    sub_nonneg.mpr ((objInf_le hsub (x k)).trans (le_penaltyFun f F (x k) hqlp.rho_pos.le hq_pos))
  have hgap_le : penaltyFun f F q ρ (x k) - objInf f ≤ barP αBar c₀ - objInf f := by
    have hpk := lyapunovSeq_le_barP hq hbnd hinit hqlp k
    rw [lyapunovSeq_apply] at hpk
    linarith
  exact gradBoundGamma_mono m hq hqlp.rho_pos.le hLF hgap_nn hgap_le (le_barBeta hβ_bdd k)

/-- Supremum form $\sup_{k \ge 0} \Gamma_{k+1} \le \bar{\Gamma}$ along any qLP sequence with
bounded regularization parameters. -/
theorem sSup_gradBoundGamma_le_barGamma (m : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ Lf LF αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hLF : 0 ≤ LF) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hinit : InitViolationBound F q ρ c₀ (x 0))
    (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hβ_bdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1))) :
    sSup (Set.range fun k : ℕ ↦
        gradBoundGamma m q ρ Lf LF (penaltyFun f F q ρ (x k) - objInf f) (β (k + 1))) ≤
      barGamma m q ρ Lf LF (barP αBar c₀ - objInf f) (barBeta β) :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨k, rfl⟩
    exact gradBoundGamma_le_barGamma m hq hLF hsub hbnd hinit hqlp hβ_bdd k)

/-- Post-step penalty gradient upper bound
$\|\nabla \mathcal{P}^q_\rho(x_{k+1})\| \le C \|\Delta x_{k+1}\|^{2(q - 1)} +
\Gamma_{k+1} \|\Delta x_{k+1}\|$ whenever `segment ℝ (x k) (x (k + 1)) ⊆ S`. -/
theorem norm_gradient_penaltyFun_succ_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {q ρ Mf MF Lf LF βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hsub : HasCompactSublevels f) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hqlp : IsQLPSequence f F q ρ βUnder x β) (k : ℕ)
    (hseg : segment ℝ (x k) (x (k + 1)) ⊆ S) :
    ‖gradient (penaltyFun f F q ρ) (x (k + 1))‖ ≤
      gradBoundConst m q ρ MF LF * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1)) +
        gradBoundGamma m q ρ Lf LF (penaltyFun f F q ρ (x k) - objInf f) (β (k + 1)) *
          ‖stepDiff x (k + 1)‖ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hq1_nn : 0 ≤ q - 1 := sub_nonneg.mpr hq.1.le
  have hρ_pos : 0 < ρ := hqlp.rho_pos
  have hxk : x k ∈ S := hseg (left_mem_segment ℝ (x k) (x (k + 1)))
  have hxk1 : x (k + 1) ∈ S := hseg (right_mem_segment ℝ (x k) (x (k + 1)))
  obtain ⟨_, hMF_pos, _, hLF_pos, _, hLip_f, hBound_F, hLip_F, _⟩ :=
    (hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2
  have hopt := hqlp.gradient_eq_zero hq.1 k
  have hgrad := gradient_penaltyFun hq.1 ρ (hf (x (k + 1))) (hF (x (k + 1)))
  let s1 : EuclideanSpace ℝ (Fin m) := signedPowVec (q - 1) (F (x (k + 1)))
  let sLin : EuclideanSpace ℝ (Fin m) := signedPowVec (q - 1) (linCon F (x (k + 1)) (x k))
  have hdecomp : gradient (penaltyFun f F q ρ) (x (k + 1)) =
      (gradient f (x (k + 1)) - gradient f (x k)) - β (k + 1) • stepDiff x (k + 1) +
        (fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1) +
        (fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin)) := by
    rw [hgrad, stepDiff_succ]
    have hadj_sub : (fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1) =
        (fderiv ℝ F (x (k + 1))).adjoint (ρ • s1) - (fderiv ℝ F (x k)).adjoint (ρ • s1) := by
      rw [map_sub, sub_apply]
    have hadj_s : (fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin)) =
        (fderiv ℝ F (x k)).adjoint (ρ • s1) - (fderiv ℝ F (x k)).adjoint (ρ • sLin) := by
      rw [smul_sub, map_sub]
    rw [hadj_sub, hadj_s]
    dsimp only [s1, sLin]
    calc gradient f (x (k + 1)) + (fderiv ℝ F (x (k + 1))).adjoint
            (ρ • signedPowVec (q - 1) (F (x (k + 1))))
        = gradient f (x (k + 1)) + (fderiv ℝ F (x (k + 1))).adjoint
            (ρ • signedPowVec (q - 1) (F (x (k + 1)))) -
          (gradient f (x k) + (fderiv ℝ F (x k)).adjoint
            (ρ • signedPowVec (q - 1) (linCon F (x (k + 1)) (x k))) +
            β (k + 1) • (x (k + 1) - x k)) := by rw [hopt, sub_zero]
      _ = _ := by abel
  have ht1 : ‖gradient f (x (k + 1)) - gradient f (x k)‖ ≤ Lf * ‖stepDiff x (k + 1)‖ := by
    simpa only [stepDiff_succ] using hLip_f (x (k + 1)) hxk1 (x k) hxk
  have ht2 : ‖β (k + 1) • stepDiff x (k + 1)‖ = β (k + 1) * ‖stepDiff x (k + 1)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hqlp.beta_pos k).le]
  have hrho_lq :
      ρ * lqNorm q (F (x (k + 1))) ^ (q - 1) ≤
        q ^ ((q - 1) / q) * ρ ^ (1 / q) *
          (penaltyFun f F q ρ (x k) - objInf f) ^ ((q - 1) / q) := by
    have hexp_nn : 0 ≤ (q - 1) / q := div_nonneg hq1_nn hq_pos.le
    have hpen_le : penaltyFun f F q ρ (x (k + 1)) ≤ penaltyFun f F q ρ (x k) :=
      hqlp.antitone_penaltyFun hq.1 (Nat.le_succ k)
    have hf_le : objInf f ≤ f (x (k + 1)) := objInf_le hsub (x (k + 1))
    have hprod_le :
        ρ * lqNormPow q (F (x (k + 1))) ≤ q * (penaltyFun f F q ρ (x k) - objInf f) := by
      have hdiv :
          (ρ / q) * lqNormPow q (F (x (k + 1))) ≤ penaltyFun f F q ρ (x k) - objInf f := by
        linarith [penaltyFun_apply f F q ρ (x (k + 1))]
      have hmul := mul_le_mul_of_nonneg_left hdiv hq_pos.le
      have hsimpl : q * ((ρ / q) * lqNormPow q (F (x (k + 1)))) =
          ρ * lqNormPow q (F (x (k + 1))) := by field_simp [hq_pos.ne']
      linarith
    have hgap_nn : 0 ≤ penaltyFun f F q ρ (x k) - objInf f := by
      linarith [mul_nonneg hρ_pos.le (lqNormPow_nonneg q (F (x (k + 1)))),
        le_penaltyFun f F (x k) hρ_pos.le hq_pos, objInf_le hsub (x k)]
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg hρ_pos.le (lqNormPow_nonneg q (F (x (k + 1))))) hprod_le hexp_nn
    rw [Real.mul_rpow hρ_pos.le (lqNormPow_nonneg q (F (x (k + 1)))),
      Real.mul_rpow hq_pos.le hgap_nn] at hrpow
    have hlq_eq : lqNorm q (F (x (k + 1))) ^ (q - 1) =
        lqNormPow q (F (x (k + 1))) ^ ((q - 1) / q) := by
      rw [lqNorm_apply, ← Real.rpow_mul (lqNormPow_nonneg q _), one_div_mul_eq_div]
    have hρ_split : ρ = ρ ^ (1 / q) * ρ ^ ((q - 1) / q) := by
      rw [← Real.rpow_add hρ_pos, show 1 / q + (q - 1) / q = 1 by field_simp [hq_pos.ne']; ring,
        Real.rpow_one]
    calc ρ * lqNorm q (F (x (k + 1))) ^ (q - 1)
        = ρ ^ (1 / q) * (ρ ^ ((q - 1) / q) * lqNormPow q (F (x (k + 1))) ^ ((q - 1) / q)) := by
            rw [hlq_eq, ← mul_assoc, ← hρ_split]
      _ ≤ ρ ^ (1 / q) *
            (q ^ ((q - 1) / q) * (penaltyFun f F q ρ (x k) - objInf f) ^ ((q - 1) / q)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hρ_pos.le _)
      _ = q ^ ((q - 1) / q) * ρ ^ (1 / q) *
            (penaltyFun f F q ρ (x k) - objInf f) ^ ((q - 1) / q) := by ring
  have ht3 : ‖(fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1)‖ ≤
      (m : ℝ) ^ ((2 - q) / 2) * q ^ ((q - 1) / q) * LF * ρ ^ (1 / q) *
        (penaltyFun f F q ρ (x k) - objInf f) ^ ((q - 1) / q) * ‖stepDiff x (k + 1)‖ := by
    have hadj_lip : ‖(fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint‖ ≤
        LF * ‖stepDiff x (k + 1)‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map, stepDiff_succ]
      exact hLip_F (x (k + 1)) hxk1 (x k) hxk
    have hs1 : ‖ρ • s1‖ ≤
        (m : ℝ) ^ ((2 - q) / 2) *
          (q ^ ((q - 1) / q) * ρ ^ (1 / q) *
            (penaltyFun f F q ρ (x k) - objInf f) ^ ((q - 1) / q)) := by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      have h1 := mul_le_mul_of_nonneg_left
        (norm_signedPowVec_le_mul_lqNorm_rpow hq (F (x (k + 1)))) hρ_pos.le
      have h2 := mul_le_mul_of_nonneg_left hrho_lq
        (Real.rpow_nonneg (Nat.cast_nonneg m) ((2 - q) / 2))
      dsimp only [s1]
      linarith [show ρ * ((m : ℝ) ^ ((2 - q) / 2) * lqNorm q (F (x (k + 1))) ^ (q - 1)) =
        (m : ℝ) ^ ((2 - q) / 2) * (ρ * lqNorm q (F (x (k + 1))) ^ (q - 1)) by ring]
    calc ‖(fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1)‖
        ≤ ‖(fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint‖ * ‖ρ • s1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (LF * ‖stepDiff x (k + 1)‖) *
            ((m : ℝ) ^ ((2 - q) / 2) *
              (q ^ ((q - 1) / q) * ρ ^ (1 / q) *
                (penaltyFun f F q ρ (x k) - objInf f) ^ ((q - 1) / q))) :=
          mul_le_mul hadj_lip hs1 (norm_nonneg _) (mul_nonneg hLF_pos.le (norm_nonneg _))
      _ = _ := by ring
  have ht4 : ‖(fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin))‖ ≤
      gradBoundConst m q ρ MF LF * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1)) := by
    have hadj_bnd : ‖(fderiv ℝ F (x k)).adjoint‖ ≤ MF := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hBound_F (x k) hxk
    have hrem : ‖F (x (k + 1)) - linCon F (x (k + 1)) (x k)‖ ≤
        (LF / 2) * ‖stepDiff x (k + 1)‖ ^ 2 := by
      simpa only [stepDiff_succ] using norm_sub_linCon_le_of_segment_subset hA2 hF hseg
    have hrem_rpow : ‖F (x (k + 1)) - linCon F (x (k + 1)) (x k)‖ ^ (q - 1) ≤
        (LF ^ (q - 1) / 2 ^ (q - 1)) * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1)) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hrem hq1_nn).trans_eq ?_
      rw [Real.mul_rpow (div_nonneg hLF_pos.le zero_le_two) (sq_nonneg _),
        Real.div_rpow hLF_pos.le zero_le_two, ← Real.rpow_two ‖stepDiff x (k + 1)‖,
        ← Real.rpow_mul (norm_nonneg _)]
    have hs_diff : ‖s1 - sLin‖ ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) *
        ((LF ^ (q - 1) / 2 ^ (q - 1)) * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1))) :=
      (norm_signedPowVec_sub_le hq _ _).trans <|
        mul_le_mul_of_nonneg_left hrem_rpow
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
    calc ‖(fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin))‖
        ≤ ‖(fderiv ℝ F (x k)).adjoint‖ * (ρ * ‖s1 - sLin‖) := by
            simpa only [norm_smul, Real.norm_of_nonneg hρ_pos.le] using
              ContinuousLinearMap.le_opNorm (fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin))
      _ ≤ MF * (ρ * (3 * (m : ℝ) ^ ((2 - q) / 2) *
            ((LF ^ (q - 1) / 2 ^ (q - 1)) * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1))))) :=
          mul_le_mul hadj_bnd (mul_le_mul_of_nonneg_left hs_diff hρ_pos.le)
            (mul_nonneg hρ_pos.le (norm_nonneg _)) hMF_pos.le
      _ = gradBoundConst m q ρ MF LF * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1)) := by
          rw [gradBoundConst_apply]; ring
  rw [hdecomp]
  have htri : ‖(gradient f (x (k + 1)) - gradient f (x k)) - β (k + 1) • stepDiff x (k + 1) +
        (fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1) +
        (fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin))‖ ≤
      ‖gradient f (x (k + 1)) - gradient f (x k)‖ + ‖β (k + 1) • stepDiff x (k + 1)‖ +
        ‖(fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1)‖ +
        ‖(fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin))‖ := by
    linarith [norm_add_le
        ((gradient f (x (k + 1)) - gradient f (x k)) - β (k + 1) • stepDiff x (k + 1) +
          (fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1))
        ((fderiv ℝ F (x k)).adjoint (ρ • (s1 - sLin))),
      norm_add_le
        ((gradient f (x (k + 1)) - gradient f (x k)) - β (k + 1) • stepDiff x (k + 1))
        ((fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (ρ • s1)),
      norm_sub_le (gradient f (x (k + 1)) - gradient f (x k)) (β (k + 1) • stepDiff x (k + 1))]
  rw [gradBoundGamma_apply]
  linarith

/-- Convex-set corollary of `norm_gradient_penaltyFun_succ_le`: if $S$ is convex and
$x_k, x_{k+1} \in S$, the post-step penalty gradient bound holds. -/
theorem norm_gradient_penaltyFun_succ_le_of_convex {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {q ρ Mf MF Lf LF βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hsub : HasCompactSublevels f) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF)
    (hconv : Convex ℝ S) (hqlp : IsQLPSequence f F q ρ βUnder x β) (k : ℕ)
    (hxk : x k ∈ S) (hxk1 : x (k + 1) ∈ S) :
    ‖gradient (penaltyFun f F q ρ) (x (k + 1))‖ ≤
      gradBoundConst m q ρ MF LF * ‖stepDiff x (k + 1)‖ ^ (2 * (q - 1)) +
        gradBoundGamma m q ρ Lf LF (penaltyFun f F q ρ (x k) - objInf f) (β (k + 1)) *
          ‖stepDiff x (k + 1)‖ :=
  norm_gradient_penaltyFun_succ_le hq hf hF hsub hA2 hqlp k (hconv.segment_subset hxk hxk1)

end GradientBounds

/-! ### 3. Global Asymptotic Convergence on Arbitrary Compact Sets -/

section GlobalAsymptoticConvergence

variable {n m : ℕ}

private lemma sum_half_beta_mul_stepDiff_sq_le_sub {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : 1 < q) (hqlp : IsQLPSequence f F q ρ βUnder x β) (N : ℕ) :
    ∑ i ∈ Finset.range N, (β (i + 1) / 2) * ‖stepDiff x (i + 1)‖ ^ 2 ≤
      lyapunovSeq f F q ρ x 0 - lyapunovSeq f F q ρ x N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hqlp.lyapunovSeq_succ_le hq k]

/-- Sharp finite-horizon step-energy telescoping bound
$\sum_{i=0}^k \frac{\beta_{i+1}}{2} \|\Delta x_{i+1}\|^2 \le \bar{P} - \underline{P}_{\rho_0}$
along any qLP sequence for $q \in (1, 2]$. -/
theorem sum_half_beta_mul_stepDiff_sq_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ₀ ρ αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hρ : PenaltyLowerBound q ρ₀ ρ)
    (hinit : InitViolationBound F q ρ c₀ (x 0))
    (hqlp : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (β (i + 1) / 2) * ‖stepDiff x (i + 1)‖ ^ 2 ≤
      barP αBar c₀ - penaltyInf f F q ρ₀ := by
  have htel := sum_half_beta_mul_stepDiff_sq_le_sub hq.1 hqlp (k + 1)
  have htop := lyapunovSeq_le_barP hq hbnd hinit hqlp 0
  have hbot := penaltyInf_le_lyapunovSeq F hq hsub hρ x (k + 1)
  linarith

/-- Finite-horizon quarter-step-energy bound
$\sum_{i=0}^k \frac{\beta_{i+1}}{4} \|\Delta x_{i+1}\|^2 \le \bar{P} - \underline{P}_{\rho_0}$
along any qLP sequence for $q \in (1, 2]$. -/
theorem sum_quarter_beta_mul_stepDiff_sq_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ₀ ρ αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hbnd : BoundedOnUnitViolation f F αBar) (hρ : PenaltyLowerBound q ρ₀ ρ)
    (hinit : InitViolationBound F q ρ c₀ (x 0))
    (hqlp : IsQLPSequence f F q ρ βUnder x β) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (β (i + 1) / 4) * ‖stepDiff x (i + 1)‖ ^ 2 ≤
      barP αBar c₀ - penaltyInf f F q ρ₀ := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (sum_half_beta_mul_stepDiff_sq_le hq hsub hbnd hρ hinit hqlp k)
  exact mul_le_mul_of_nonneg_right (by linarith [hqlp.beta_pos i]) (sq_nonneg _)

/-- Summability $\sum_{i=0}^\infty \frac{\beta_{i+1}}{2} \|\Delta x_{i+1}\|^2 < \infty$ under
compact sublevel sets when $q > 1$. -/
theorem summable_half_beta_mul_stepDiff_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : 1 < q) (hsub : HasCompactSublevels f)
    (hqlp : IsQLPSequence f F q ρ βUnder x β) :
    Summable (fun i : ℕ ↦ (β (i + 1) / 2) * ‖stepDiff x (i + 1)‖ ^ 2) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  refine summable_of_sum_range_le (c := lyapunovSeq f F q ρ x 0 - penaltyInf f F q ρ)
    (fun i ↦ mul_nonneg (div_nonneg (hqlp.beta_pos i).le zero_le_two) (sq_nonneg _)) fun N ↦ ?_
  have htel := sum_half_beta_mul_stepDiff_sq_le_sub hq hqlp N
  have hbot := penaltyInf_self_le_lyapunovSeq F hq_pos hqlp.rho_pos.le hsub x N
  linarith

/-- Summability $\sum_{i=0}^\infty \frac{\beta_{i+1}}{4} \|\Delta x_{i+1}\|^2 < \infty$ under
compact sublevel sets when $q \in (1, 2]$. -/
theorem summable_quarter_beta_mul_stepDiff_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hqlp : IsQLPSequence f F q ρ βUnder x β) :
    Summable (fun i : ℕ ↦ (β (i + 1) / 4) * ‖stepDiff x (i + 1)‖ ^ 2) :=
  (summable_half_beta_mul_stepDiff_sq hq.1 hsub hqlp).of_nonneg_of_le
    (fun i ↦ mul_nonneg (by linarith [hqlp.beta_pos i]) (sq_nonneg _))
    fun i ↦ mul_le_mul_of_nonneg_right (by linarith [hqlp.beta_pos i]) (sq_nonneg _)

/-- Asymptotic step-norm vanishing $\lim_{k \to \infty} \|\Delta x_{k+1}\| = 0$ along any qLP
sequence under compact objective sublevel sets when $q \in (1, 2]$. -/
theorem tendsto_norm_stepDiff_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hqlp : IsQLPSequence f F q ρ βUnder x β) :
    Tendsto (fun k : ℕ ↦ ‖stepDiff x (k + 1)‖) atTop (𝓝 0) := by
  have hsum_sq : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ‖stepDiff x (k + 1)‖ ^ 2) :=
    (summable_half_beta_mul_stepDiff_sq hq.1 hsub hqlp).of_nonneg_of_le
      (fun k ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      fun k ↦ mul_le_mul_of_nonneg_right (by linarith [hqlp.one_le_beta k]) (sq_nonneg _)
  have hsq_zero : Tendsto (fun k : ℕ ↦ ‖stepDiff x (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hsum_sq.tendsto_atTop_zero.const_mul 2
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_zero] using hmul
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (stepDiff x (k + 1)))

/-- Unshifted step-norm vanishing $\lim_{k \to \infty} \|\Delta x_k\| = 0$. -/
theorem tendsto_norm_stepDiff_atTop_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hsub : HasCompactSublevels f)
    (hqlp : IsQLPSequence f F q ρ βUnder x β) :
    Tendsto (fun k : ℕ ↦ ‖stepDiff x k‖) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_norm_stepDiff_zero hq hsub hqlp)

/-- Existence of a cluster point in $S$ for any sequence contained in a compact set $S$. -/
theorem exists_mapClusterPt_mem {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hS : IsCompact S) (hxS : ∀ k : ℕ, x k ∈ S) :
    ∃ xStar ∈ S, MapClusterPt xStar atTop x :=
  hS (tendsto_principal.mpr (Eventually.of_forall hxS))

private lemma continuous_signedPowVec {q : ℝ} (hq : q ∈ Set.Ioc 1 2) :
    Continuous (signedPowVec (q - 1) : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq.1
  let C : ℝ := 3 * (m : ℝ) ^ ((2 - q) / 2) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) zero_lt_one
  refine ⟨(ε / C) ^ (1 / (q - 1)), Real.rpow_pos_of_pos (div_pos hε hC_pos) _, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz ⊢
  have hrpow : ‖z - y‖ ^ (q - 1) < ε / C := by
    refine (Real.rpow_lt_rpow (norm_nonneg _) hz hq1_pos).trans_eq ?_
    rw [← Real.rpow_mul (div_nonneg hε.le hC_pos.le), one_div_mul_cancel hq1_pos.ne',
      Real.rpow_one]
  calc ‖signedPowVec (q - 1) z - signedPowVec (q - 1) y‖
      ≤ 3 * (m : ℝ) ^ ((2 - q) / 2) * ‖z - y‖ ^ (q - 1) := norm_signedPowVec_sub_le hq z y
    _ ≤ C * ‖z - y‖ ^ (q - 1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hrpow hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Limit-point stationarity on an arbitrary compact set $S$ (without requiring convexity of $S$):
every cluster point $x_\rho^*$ of a qLP sequence in $S$ with bounded regularization parameters
belongs to $S$ and satisfies $\nabla \mathcal{P}^q_\rho(x_\rho^*) = 0$. -/
theorem isCriticalPoint_of_mapClusterPt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {q ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Set.Ioc 1 2) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hsub : HasCompactSublevels f) (hS : IsCompact S) (hxS : ∀ k : ℕ, x k ∈ S)
    (hqlp : IsQLPSequence f F q ρ βUnder x β)
    (hβ_bdd : BddAbove (Set.range fun k : ℕ ↦ β (k + 1)))
    (hclus : MapClusterPt xStar atTop x) :
    xStar ∈ S ∧ IsCriticalPoint (penaltyFun f F q ρ) xStar ∧
      gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • signedPowVec (q - 1) (F xStar)) = 0 := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclus.tendsto_subseq
  have hxStar_mem : xStar ∈ S :=
    hS.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun j ↦ hxS (φ j))
  have hstep_sub : Tendsto (fun j : ℕ ↦ ‖stepDiff x (φ j + 1)‖) atTop (𝓝 0) :=
    (tendsto_norm_stepDiff_zero hq hsub hqlp).comp hφ_mono.tendsto_atTop
  have hdiff_zero : Tendsto (fun j : ℕ ↦ x (φ j + 1) - x (φ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [stepDiff_succ] using hstep_sub)
  have hgrad_f_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hgrad_f_lim : Tendsto (fun j : ℕ ↦ gradient f (x (φ j))) atTop (𝓝 (gradient f xStar)) :=
    (hgrad_f_cont.tendsto xStar).comp hφ_lim
  have hfderiv_F_lim : Tendsto (fun j : ℕ ↦ fderiv ℝ F (x (φ j))) atTop (𝓝 (fderiv ℝ F xStar)) :=
    ((hF.continuous_fderiv one_ne_zero).tendsto xStar).comp hφ_lim
  have hlinCon_lim :
      Tendsto (fun j : ℕ ↦ linCon F (x (φ j + 1)) (x (φ j))) atTop (𝓝 (F xStar)) := by
    have hF_lim : Tendsto (fun j : ℕ ↦ F (x (φ j))) atTop (𝓝 (F xStar)) :=
      (hF.continuous.tendsto xStar).comp hφ_lim
    have hJ_step :
        Tendsto (fun j : ℕ ↦ fderiv ℝ F (x (φ j)) (x (φ j + 1) - x (φ j))) atTop
          (𝓝 (fderiv ℝ F xStar 0)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ F xStar, 0)).comp
        (hfderiv_F_lim.prodMk_nhds hdiff_zero)
    rw [map_zero] at hJ_step
    simpa only [linCon_apply, add_zero] using hF_lim.add hJ_step
  have hadj_lim :
      Tendsto (fun j : ℕ ↦
          (fderiv ℝ F (x (φ j))).adjoint
            (ρ • signedPowVec (q - 1) (linCon F (x (φ j + 1)) (x (φ j))))) atTop
        (𝓝 ((fderiv ℝ F xStar).adjoint (ρ • signedPowVec (q - 1) (F xStar)))) := by
    have hadj_op :
        Tendsto (fun j : ℕ ↦ (fderiv ℝ F (x (φ j))).adjoint) atTop
          (𝓝 (fderiv ℝ F xStar).adjoint) :=
      (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hfderiv_F_lim
    have hsmul_cont :
        Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ ρ • signedPowVec (q - 1) y) :=
      (continuous_signedPowVec hq).const_smul ρ
    have hvec_lim :
        Tendsto (fun j : ℕ ↦ ρ • signedPowVec (q - 1) (linCon F (x (φ j + 1)) (x (φ j)))) atTop
          (𝓝 (ρ • signedPowVec (q - 1) (F xStar))) := by
      simpa only [Function.comp_def] using (hsmul_cont.tendsto (F xStar)).comp hlinCon_lim
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hadj_op.prodMk_nhds hvec_lim)
  have hreg_lim : Tendsto (fun j : ℕ ↦ β (φ j + 1) • (x (φ j + 1) - x (φ j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j : ℕ ↦ barBeta β * ‖stepDiff x (φ j + 1)‖) (fun j ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (hqlp.beta_pos (φ j)).le, ← stepDiff_succ]
      exact mul_le_mul_of_nonneg_right (le_barBeta hβ_bdd (φ j)) (norm_nonneg _)
    · simpa only [mul_zero] using hstep_sub.const_mul (barBeta β)
  have hsum_lim :
      Tendsto (fun j : ℕ ↦
          gradient f (x (φ j)) +
            (fderiv ℝ F (x (φ j))).adjoint
              (ρ • signedPowVec (q - 1) (linCon F (x (φ j + 1)) (x (φ j)))) +
            β (φ j + 1) • (x (φ j + 1) - x (φ j))) atTop
        (𝓝 (gradient f xStar +
          (fderiv ℝ F xStar).adjoint (ρ • signedPowVec (q - 1) (F xStar)))) := by
    simpa only [add_zero] using (hgrad_f_lim.add hadj_lim).add hreg_lim
  have hzero_seq :
      Tendsto (fun j : ℕ ↦
          gradient f (x (φ j)) +
            (fderiv ℝ F (x (φ j))).adjoint
              (ρ • signedPowVec (q - 1) (linCon F (x (φ j + 1)) (x (φ j)))) +
            β (φ j + 1) • (x (φ j + 1) - x (φ j))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun j ↦ (hqlp.gradient_eq_zero hq.1 (φ j)).symm
  have hstat :
      gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • signedPowVec (q - 1) (F xStar)) = 0 :=
    tendsto_nhds_unique hsum_lim hzero_seq
  have hcrit : IsCriticalPoint (penaltyFun f F q ρ) xStar := by
    rw [isCriticalPoint_iff,
      gradient_penaltyFun hq.1 ρ (hf.differentiable one_ne_zero xStar)
        (hF.differentiable one_ne_zero xStar)]
    exact hstat
  exact ⟨hxStar_mem, hcrit, hstat⟩

/-- Universal $(0, \epsilon)$-first-order optimality of limit points: given $C^1$ problem data and
`HasLocalSmoothLICQOn` on a compact set $S$ (not necessarily convex) and any scaling constant
$c_\rho > 0$, there exists $\kappa_2 > 0$ depending only on $(f, F, S, M_f, q, c_\rho)$ such that
for every $\epsilon > 0$, every $\rho \ge c_\rho / \epsilon^{q - 1}$, and every qLP sequence in $S$
with bounded $\{\beta_{k+1}\}$, every cluster point $x_\rho^*$ satisfies $\|F(x_\rho^*)\| \le
\kappa_2 \epsilon$ and is a $(0, \epsilon)$-first-order solution. -/
theorem limitPoint_isApproxFirstOrderSolWith {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q Mf MF Lf LF cRho : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hS : IsCompact S) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hcRho : 0 < cRho) :
    ∃ κ₂ > 0, ∀ {ε ρ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ}
      {xStar : EuclideanSpace ℝ (Fin n)},
      0 < ε → cRho / ε ^ (q - 1) ≤ ρ → HasCompactSublevels f → (∀ k : ℕ, x k ∈ S) →
      IsQLPSequence f F q ρ βUnder x β → BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) →
      MapClusterPt xStar atTop x →
      xStar ∈ S ∧ IsCriticalPoint (penaltyFun f F q ρ) xStar ∧
        ‖F xStar‖ ≤ κ₂ * ε ∧ IsApproxFirstOrderSolWith f F 1 κ₂ 0 ε xStar := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq.1
  obtain ⟨hMf_pos, _, _, _, hBound_f, _, _, _, hlicq⟩ :=
    (hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2
  obtain ⟨σ, hσ_pos, hσ_le⟩ := exists_pos_adjoint_lower_bound_of_hasLICQ hS hF hlicq
  let κ₂ : ℝ := ((Mf / σ) / cRho) ^ (1 / (q - 1))
  have hκ₂_pos : 0 < κ₂ :=
    Real.rpow_pos_of_pos (div_pos (div_pos hMf_pos hσ_pos) hcRho) (1 / (q - 1))
  refine ⟨κ₂, hκ₂_pos, fun {ε ρ βUnder x β xStar} hε hρ hsub hxS hqlp hβ_bdd hclus ↦ ?_⟩
  obtain ⟨hxStar_mem, hcrit, hstat⟩ :=
    isCriticalPoint_of_mapClusterPt hq hf hF hsub hS hxS hqlp hβ_bdd hclus
  let lamStar : EuclideanSpace ℝ (Fin m) := ρ • signedPowVec (q - 1) (F xStar)
  have hadj_eq : (fderiv ℝ F xStar).adjoint lamStar = -gradient f xStar :=
    eq_neg_of_add_eq_zero_right hstat
  have hlam_le : ‖lamStar‖ ≤ Mf / σ := by
    have h1 : σ * ‖lamStar‖ ≤ Mf := by
      calc σ * ‖lamStar‖ ≤ ‖(fderiv ℝ F xStar).adjoint lamStar‖ := hσ_le xStar hxStar_mem lamStar
        _ = ‖gradient f xStar‖ := by rw [hadj_eq, norm_neg]
        _ ≤ Mf := hBound_f xStar hxStar_mem
    exact (le_div_iff₀' hσ_pos).mpr h1
  have hε_pow_pos : 0 < ε ^ (q - 1) := Real.rpow_pos_of_pos hε (q - 1)
  have hdiv_le : ‖lamStar‖ / ρ ≤ ((Mf / σ) / cRho) * ε ^ (q - 1) := by
    calc ‖lamStar‖ / ρ
        ≤ (Mf / σ) / (cRho / ε ^ (q - 1)) :=
          div_le_div₀ (div_pos hMf_pos hσ_pos).le hlam_le (div_pos hcRho hε_pow_pos) hρ
      _ = ((Mf / σ) / cRho) * ε ^ (q - 1) := by
          field_simp [hcRho.ne', hε_pow_pos.ne']
  have hF_le : ‖F xStar‖ ≤ κ₂ * ε := by
    refine ((norm_le_div_rpow_of_eq_smul_signedPowVec hq hqlp.rho_pos rfl).1).trans ?_
    refine (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hqlp.rho_pos.le) hdiv_le
      (one_div_nonneg.mpr hq1_pos.le)).trans_eq ?_
    rw [Real.mul_rpow (div_nonneg (div_nonneg hMf_pos.le hσ_pos.le) hcRho.le) hε_pow_pos.le,
      ← Real.rpow_mul hε.le, mul_one_div_cancel hq1_pos.ne', Real.rpow_one]
  have happrox : IsApproxFirstOrderSolWith f F 1 κ₂ 0 ε xStar := by
    rw [isApproxFirstOrderSolWith_iff]
    exact ⟨zero_lt_one, hκ₂_pos, lamStar, by rw [hstat, norm_zero, mul_zero], hF_le⟩
  exact ⟨hxStar_mem, hcrit, hF_le, happrox⟩

/-- Combined global asymptotic convergence theorem on an arbitrary compact set $S$: under
compact sublevel sets, local smooth LICQ on $S$, unit-violation boundedness, initial violation
control, and bounded $\{\beta_{k+1}\}$, a cluster point in $S$ exists and every cluster point
$x_\rho^*$ satisfies $\underline{P}_{\rho_0} \le \mathcal{P}^q_\rho(x_\rho^*) \le \bar{P}$,
$\nabla \mathcal{P}^q_\rho(x_\rho^*) = 0$, and $(0, \epsilon)$-first-order optimality whenever
$\rho \ge c_\rho / \epsilon^{q - 1}$. -/
theorem global_asymptotic_convergence {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q Mf MF Lf LF cRho : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hS : IsCompact S) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hcRho : 0 < cRho) :
    ∃ κ₂ > 0, ∀ {ε ρ₀ ρ αBar c₀ βUnder : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ},
      0 < ε → PenaltyLowerBound q ρ₀ ρ → cRho / ε ^ (q - 1) ≤ ρ →
      HasCompactSublevels f → BoundedOnUnitViolation f F αBar →
      InitViolationBound F q ρ c₀ (x 0) → (∀ k : ℕ, x k ∈ S) →
      IsQLPSequence f F q ρ βUnder x β → BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) →
      (∃ xStar ∈ S, MapClusterPt xStar atTop x) ∧
        ∀ xStar, MapClusterPt xStar atTop x →
          xStar ∈ S ∧ penaltyInf f F q ρ₀ ≤ penaltyFun f F q ρ xStar ∧
            penaltyFun f F q ρ xStar ≤ barP αBar c₀ ∧
            IsCriticalPoint (penaltyFun f F q ρ) xStar ∧
            ‖F xStar‖ ≤ κ₂ * ε ∧ IsApproxFirstOrderSolWith f F 1 κ₂ 0 ε xStar := by
  obtain ⟨κ₂, hκ₂_pos, hlim⟩ := limitPoint_isApproxFirstOrderSolWith hq hf hF hS hA2 hcRho
  refine ⟨κ₂, hκ₂_pos, fun {ε ρ₀ ρ αBar c₀ βUnder x β} hε hρ_lb hρ hsub hbnd hinit hxS hqlp hβ ↦
    ⟨exists_mapClusterPt_mem hS hxS, fun xStar hclus ↦ ?_⟩⟩
  obtain ⟨hxStar_mem, hcrit, hF_le, happrox⟩ := hlim hε hρ hsub hxS hqlp hβ hclus
  obtain ⟨φ, _, hφ_lim⟩ := hclus.tendsto_subseq
  have hpen_cont : Continuous (penaltyFun f F q ρ) := by
    rw [penaltyFun_def]
    exact hf.continuous.add
      (continuous_const.mul ((continuous_lqNormPow (zero_lt_one.trans hq.1).le).comp hF.continuous))
  have hpen_lim :
      Tendsto (fun j : ℕ ↦ lyapunovSeq f F q ρ x (φ j)) atTop (𝓝 (penaltyFun f F q ρ xStar)) := by
    simpa only [Function.comp_def, lyapunovSeq_apply] using (hpen_cont.tendsto xStar).comp hφ_lim
  have hlow : penaltyInf f F q ρ₀ ≤ penaltyFun f F q ρ xStar :=
    ge_of_tendsto hpen_lim
      (Eventually.of_forall fun j ↦ penaltyInf_le_lyapunovSeq F hq hsub hρ_lb x (φ j))
  have hhigh : penaltyFun f F q ρ xStar ≤ barP αBar c₀ :=
    le_of_tendsto hpen_lim
      (Eventually.of_forall fun j ↦ lyapunovSeq_le_barP hq hbnd hinit hqlp (φ j))
  exact ⟨hxStar_mem, hlow, hhigh, hcrit, hF_le, happrox⟩

/-- Global asymptotic convergence under adaptive geometric backtracking: when each regularization
parameter $\beta_{k+1}$ satisfies the adaptive backtracking bound
$\beta_{k+1} \le \max\{\underline{\beta}, \mathrm{repairedBarBetaBound}(m, q, \rho, \mu, L_f, L_F,
\mathcal{P}^q_\rho(x_k), \bar{f})\}$ with $\mu \ge 0$, upper boundedness of $\{\beta_{k+1}\}$ holds
automatically, so a cluster point in $S$ exists and every cluster point is a critical point of
$\mathcal{P}^q_\rho$ and a $(0, \epsilon)$-first-order solution. -/
theorem global_asymptotic_convergence_of_backtracking {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {q Mf MF Lf LF cRho : ℝ}
    (hq : q ∈ Set.Ioc 1 2) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hS : IsCompact S) (hA2 : HasLocalSmoothLICQOn f F S Mf MF Lf LF) (hcRho : 0 < cRho) :
    ∃ κ₂ > 0, ∀ {ε ρ₀ ρ αBar c₀ βUnder μ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ},
      0 < ε → PenaltyLowerBound q ρ₀ ρ → cRho / ε ^ (q - 1) ≤ ρ → 0 ≤ μ →
      HasCompactSublevels f → BoundedOnUnitViolation f F αBar →
      InitViolationBound F q ρ c₀ (x 0) → (∀ k : ℕ, x k ∈ S) →
      IsQLPSequence f F q ρ βUnder x β →
      (∀ k, β (k + 1) ≤ max βUnder
        (repairedBarBetaBound m q ρ μ Lf LF (penaltyFun f F q ρ (x k)) (objInf f))) →
      (∃ xStar ∈ S, MapClusterPt xStar atTop x) ∧
        ∀ xStar, MapClusterPt xStar atTop x →
          xStar ∈ S ∧ penaltyInf f F q ρ₀ ≤ penaltyFun f F q ρ xStar ∧
            penaltyFun f F q ρ xStar ≤ barP αBar c₀ ∧
            IsCriticalPoint (penaltyFun f F q ρ) xStar ∧
            ‖F xStar‖ ≤ κ₂ * ε ∧ IsApproxFirstOrderSolWith f F 1 κ₂ 0 ε xStar := by
  have hLF_pos : 0 < LF := ((hasLocalSmoothLICQOn_iff f F S Mf MF Lf LF).mp hA2).2.2.2.1
  obtain ⟨κ₂, hκ₂_pos, hconv⟩ := global_asymptotic_convergence hq hf hF hS hA2 hcRho
  refine ⟨κ₂, hκ₂_pos,
    fun {ε ρ₀ ρ αBar c₀ βUnder μ x β} hε hρ_lb hρ hμ hsub hbnd hinit hxS hqlp hbt ↦
      hconv hε hρ_lb hρ hsub hbnd hinit hxS hqlp
        (barBeta_le_max_repairedBarBetaBound hq hμ hLF_pos.le hsub hbnd hinit hqlp hbt).1⟩

/-- Strict monotonicity of the penalty threshold $q \mapsto c_\rho / \epsilon^{q - 1}$ on
$[1, \infty)$ for $\epsilon \in (0, 1)$ and $c_\rho > 0$: smaller exponents $q$ close to $1$
require strictly smaller penalty parameters $\rho$. -/
theorem strictMonoOn_penaltyThreshold_of_lt_one {cRho ε : ℝ} (hcRho : 0 < cRho)
    (hε : ε ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun q : ℝ ↦ cRho / ε ^ (q - 1)) (Set.Ici 1) := by
  intro q₁ _ q₂ _ hlt
  have hpow_lt : ε ^ (q₂ - 1) < ε ^ (q₁ - 1) :=
    Real.rpow_lt_rpow_of_exponent_gt hε.1 hε.2 (by linarith)
  exact div_lt_div_of_pos_left hcRho (Real.rpow_pos_of_pos hε.1 (q₂ - 1)) hpow_lt

/-- Right-hand limit $\lim_{q \to 1^+} c_\rho / \epsilon^{q - 1} = c_\rho$ for $\epsilon > 0$. -/
theorem tendsto_penaltyThreshold_right_one {cRho ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun q : ℝ ↦ cRho / ε ^ (q - 1)) (𝓝[>] 1) (𝓝 cRho) := by
  have hcont : Continuous (fun q : ℝ ↦ cRho / ε ^ (q - 1)) :=
    continuous_const.div
      (continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hε.ne')
      fun q ↦ (Real.rpow_pos_of_pos hε (q - 1)).ne'
  have hat : cRho / ε ^ ((1 : ℝ) - 1) = cRho := by rw [sub_self, Real.rpow_zero, div_one]
  conv_rhs => rw [← hat]
  exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

end GlobalAsymptoticConvergence

end Papers.arxiv_2503_08522
