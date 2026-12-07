module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_19965.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Formalization Notes Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formalizes the three genuine source discrepancy counterexamples and non-degenerate intended-domain
joint satisfiability witnesses for the nonuniform $L1$-sESAV and $L2$-$1_\sigma$-sESAV schemes on
the periodic grid `ZMod 2 × ZMod 2 → ℝ`:

1. **Erratum 1 (`Cover:L1_tau` equality failure)**: constructs an explicit odd $C^1$ reaction
   `erratumReaction` satisfying `IsPotentialMonotone Set.univ erratumReaction 1` and
   $|f'(u)| \le 1$ on $[-1, 1]$ with $f(u) = u$ on $[-1/8, 1/8]$, and proves that at the equality
   threshold $\tau_1 = (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$ the contraction factor equals $1$
   (`erratum_cover_L1_tau_contraction_factor_one`) and every constant grid function in
   $[-1/8, 1/8]$ solves the nonlinear predictor equation `IsL1PredSolution`
   (`erratum_cover_L1_tau_equality_nonunique`), refuting uniqueness under non-strict $\le$.
2. **Erratum 2 (`lem:L21_DC` part (i) step-index discrepancy)**: establishes directly on the uniform
   grid $t_j = j$ with $\alpha = 1 / 2$, $n = 4$, and $k = 1$ that all mesh ratios satisfy
   $r_j \ge 4 / 7$ yet $B_3^{(4)} < 4 / (11 \Gamma(2 - \alpha) \tau_4^\alpha)$
   (`erratum_l21_dc_part1_counterexample`).
3. **Erratum 3 (Remark 6 / Eq. (4.11) history-sum sign)**: shows at $n = 2$ on the
   uniform grid $t_j = j$ with $\alpha = 1 / 2$ that moving the history sum
   $B_1^{(2)} \nabla_\tau \phi^1$ to the right-hand side of Eq. (4.6) carries a minus
   sign (`IsL21UniformForm`), whereas the printed `+` sign in Eq. (4.11) disagrees with
   Eq. (4.6) on non-constant temporal increments (`erratum_sch_L21_3_sign_mismatch`).
4. **Intended-domain joint non-vacuity witnesses**: proves an explicit derivative bound on
   $[-\beta, \beta]$ for the Flory–Huggins reaction (`floryHugginsf_deriv_bound`), exhibits the
   checkerboard eigenmode of `periodicLaplacian2DMatrix 2 h`
   (`periodicLaplacian2DMatrix_checkerboard`), defines a strictly nonuniform geometric temporal
   grid `geomGrid` with constant step ratio $r = 6 / 5 \ge 4 / 7$, and proves that all hypotheses
   of the $L1$-sESAV, balanced $L2$-$1_\sigma$-sESAV, and unbalanced $L2$-$1_\sigma$-sESAV theorems
   are jointly satisfiable on non-degenerate domain data for both the double-well potential
   (`doubleWell_joint_hypotheses_inhabited`) and the Flory–Huggins potential
   (`floryHuggins_joint_hypotheses_inhabited`).

## Main declarations

- `Papers.arxiv_2508_19965.erratumReaction`,
  `Papers.arxiv_2508_19965.contDiff_erratumReaction`,
  `Papers.arxiv_2508_19965.erratumReaction_isPotentialMonotone`,
  `Papers.arxiv_2508_19965.erratumReaction_deriv_bound`,
  `Papers.arxiv_2508_19965.erratum_cover_L1_tau_contraction_factor_one`,
  `Papers.arxiv_2508_19965.erratum_cover_L1_tau_equality_nonunique`.
- `Papers.arxiv_2508_19965.erratum_l21_dc_part1_counterexample`,
  `Papers.arxiv_2508_19965.erratum_sch_L21_3_sign_mismatch`.
- `Papers.arxiv_2508_19965.floryHugginsf_deriv_bound`,
  `Papers.arxiv_2508_19965.witnessCheckerboard`,
  `Papers.arxiv_2508_19965.witnessPhi0`,
  `Papers.arxiv_2508_19965.periodicLaplacian2DMatrix_checkerboard`,
  `Papers.arxiv_2508_19965.geomGrid`,
  `Papers.arxiv_2508_19965.doubleWell_joint_hypotheses_inhabited`,
  `Papers.arxiv_2508_19965.floryHuggins_joint_hypotheses_inhabited`.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Theorem 2.5 / Eq. (2.19) (L605–616, L660):
    `erratumReaction`, `erratum_cover_L1_tau_contraction_factor_one`,
    `erratum_cover_L1_tau_equality_nonunique`.
  - Lemma 4.1 part (i) (L1399–1417): `erratum_l21_dc_part1_counterexample`.
  - Remark 6 / Eq. (4.11) (L1491–1498): `erratum_sch_L21_3_sign_mismatch`.
  - Potentials Eqs. (2.2)–(2.3), auxiliary functional Eq. (3.1), and
    time-step conditions Eq. (2.19), Eq. (4.9), Eq. (4.10), Eq. (4.17), Eq. (4.29):
    `floryHugginsf_deriv_bound`, `witnessCheckerboard`, `witnessPhi0`,
    `periodicLaplacian2DMatrix_checkerboard`, `geomGrid`,
    `doubleWell_joint_hypotheses_inhabited`, `floryHuggins_joint_hypotheses_inhabited`.

## Formalization Notes

Formalizes all three verified source discrepancies under standard Lean axioms; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_19965

open Filter Matrix NumericalAnalysis Real Set
open scoped ContDiff Topology

/-! ### 1. Erratum 1: Equality Non-Uniqueness Counterexample for Eq. (2.19) -/

section ErratumCoverL1Tau

/-- Explicit odd $C^1$ reaction function equal to $u$ on $[-1/8, 1/8]$, joining smoothly via a
quadratic transition on $(1/8, 3/8]$ to the affine tail $(1 - u) / 3$ on $(3/8, \infty)$. -/
noncomputable def erratumReaction (u : ℝ) : ℝ :=
  if 0 ≤ u then
    if u ≤ 1 / 8 then u
    else if u ≤ 3 / 8 then u - (8 / 3) * (u - 1 / 8) ^ 2
    else (1 - u) / 3
  else
    -(if -u ≤ 1 / 8 then -u
      else if -u ≤ 3 / 8 then -u - (8 / 3) * (-u - 1 / 8) ^ 2
      else (1 - -u) / 3)

/-- Unfolding identity for `erratumReaction`. -/
lemma erratumReaction_def (u : ℝ) :
    erratumReaction u =
      if 0 ≤ u then
        if u ≤ 1 / 8 then u
        else if u ≤ 3 / 8 then u - (8 / 3) * (u - 1 / 8) ^ 2
        else (1 - u) / 3
      else
        -(if -u ≤ 1 / 8 then -u
          else if -u ≤ 3 / 8 then -u - (8 / 3) * (-u - 1 / 8) ^ 2
          else (1 - -u) / 3) := (rfl)

/-- Odd symmetry `erratumReaction (-u) = -erratumReaction u`. -/
theorem erratumReaction_neg (u : ℝ) : erratumReaction (-u) = -erratumReaction u := by
  rw [erratumReaction_def, erratumReaction_def]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hnu : 0 ≤ -u := by linarith
    have hnot : ¬ (0 ≤ u) := not_le.mpr hu
    simp only [hnu, hnot, ↓reduceIte, neg_neg]
  · simp
  · have hnu : ¬ (0 ≤ -u) := by linarith
    simp only [hu.le, hnu, ↓reduceIte, neg_neg]

private lemma erratumReaction_Icc_mid {u : ℝ} (h1 : -(1 / 8 : ℝ) ≤ u) (h2 : u ≤ 1 / 8) :
    erratumReaction u = u := by
  rw [erratumReaction_def]
  split_ifs <;> linarith

/-- On $[-1/8, 1/8]$, `erratumReaction` coincides with the identity map $u \mapsto u$. -/
theorem erratumReaction_eq_self {c : ℝ} (hc : c ∈ Icc (-(1 / 8 : ℝ)) (1 / 8)) :
    erratumReaction c = c :=
  erratumReaction_Icc_mid hc.1 hc.2

private lemma erratumReaction_Icc_quad {u : ℝ} (h1 : 1 / 8 ≤ u) (h2 : u ≤ 3 / 8) :
    erratumReaction u = u - (8 / 3) * (u - 1 / 8) ^ 2 := by
  have h0 : 0 ≤ u := by linarith
  rw [erratumReaction_def]
  simp only [h0, ↓reduceIte]
  split_ifs
  · have hu : u = 1 / 8 := by linarith
    rw [hu]; norm_num
  · rfl

private lemma erratumReaction_ge_tail {u : ℝ} (h : 3 / 8 ≤ u) :
    erratumReaction u = (1 - u) / 3 := by
  have h0 : 0 ≤ u := by linarith
  rw [erratumReaction_def]
  simp only [h0, ↓reduceIte]
  split_ifs
  · linarith
  · have hu : u = 3 / 8 := by linarith
    rw [hu]; norm_num
  · rfl

private noncomputable def erratumReactionDeriv (u : ℝ) : ℝ :=
  max (-(1 / 3 : ℝ)) (min 1 (5 / 3 - (16 / 3) * |u|))

private lemma erratumReactionDeriv_neg (u : ℝ) :
    erratumReactionDeriv (-u) = erratumReactionDeriv u := by
  simp [erratumReactionDeriv]

private lemma erratumReactionDeriv_eq_one {u : ℝ} (h : |u| ≤ 1 / 8) :
    erratumReactionDeriv u = 1 := by
  rw [erratumReactionDeriv, min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma erratumReactionDeriv_eq_mid {u : ℝ} (h1 : 1 / 8 ≤ |u|) (h2 : |u| ≤ 3 / 8) :
    erratumReactionDeriv u = 5 / 3 - (16 / 3) * |u| := by
  rw [erratumReactionDeriv, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma erratumReactionDeriv_eq_tail {u : ℝ} (h : 3 / 8 ≤ |u|) :
    erratumReactionDeriv u = -(1 / 3) := by
  rw [erratumReactionDeriv, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma erratumReactionDeriv_abs_le (u : ℝ) : |erratumReactionDeriv u| ≤ 1 := by
  rw [erratumReactionDeriv, abs_le]
  exact ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (min_le_left _ _)⟩

private lemma hasDerivAt_of_eq_left_right {f g₁ g₂ : ℝ → ℝ} {b a c L : ℝ}
    (hba : b < a) (hac : a < c)
    (hg₁ : ∀ x ∈ Ioc b a, f x = g₁ x) (hg₂ : ∀ x ∈ Ico a c, f x = g₂ x)
    (hd₁ : HasDerivAt g₁ L a) (hd₂ : HasDerivAt g₂ L a) :
    HasDerivAt f L a := by
  have hleft : HasDerivWithinAt f L (Iic a) a := by
    refine hd₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg₁ a ⟨hba, le_rfl⟩)
    filter_upwards [inter_mem_nhdsWithin (Iic a) (Ioo_mem_nhds hba hac)] with x hx
    exact hg₁ x ⟨hx.2.1, hx.1⟩
  have hright : HasDerivWithinAt f L (Ici a) a := by
    refine hd₂.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg₂ a ⟨le_rfl, hac⟩)
    filter_upwards [inter_mem_nhdsWithin (Ici a) (Ioo_mem_nhds hba hac)] with x hx
    exact hg₂ x ⟨hx.1, hx.2.2⟩
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hleft.union hright

private lemma hasDerivAt_quadPiece (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x - (8 / 3) * (x - 1 / 8) ^ 2) (5 / 3 - (16 / 3) * u) u := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - 1 / 8) ^ 2) (2 * (u - 1 / 8)) u :=
    (((hasDerivAt_id' u).sub_const (1 / 8)).pow 2).congr_deriv (by ring)
  exact ((hasDerivAt_id' u).sub (hsq.const_mul (8 / 3))).congr_deriv (by ring)

private lemma hasDerivAt_tailPiece (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) / 3) (-(1 / 3)) u :=
  (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).div_const 3).congr_deriv (by ring)

private lemma hasDerivAt_erratumReaction_nonneg {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt erratumReaction (erratumReactionDeriv u) u := by
  rcases lt_trichotomy u (1 / 8) with hlt | rfl | hgt
  · rw [erratumReactionDeriv_eq_one (by rw [abs_of_nonneg hu]; exact hlt.le)]
    refine (hasDerivAt_id' u).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -(1 / 8 : ℝ) < u) hlt] with x hx
    exact erratumReaction_Icc_mid hx.1.le hx.2.le
  · rw [erratumReactionDeriv_eq_one (by norm_num)]
    exact hasDerivAt_of_eq_left_right (b := -(1 / 8)) (c := 3 / 8) (by norm_num) (by norm_num)
      (fun x hx ↦ erratumReaction_Icc_mid hx.1.le hx.2)
      (fun x hx ↦ erratumReaction_Icc_quad hx.1 hx.2.le)
      (hasDerivAt_id' (1 / 8)) ((hasDerivAt_quadPiece (1 / 8)).congr_deriv (by norm_num))
  · rcases lt_trichotomy u (3 / 8) with hlt2 | rfl | hgt2
    · rw [erratumReactionDeriv_eq_mid (by rw [abs_of_nonneg hu]; exact hgt.le)
        (by rw [abs_of_nonneg hu]; exact hlt2.le), abs_of_nonneg hu]
      refine (hasDerivAt_quadPiece u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
      exact erratumReaction_Icc_quad hx.1.le hx.2.le
    · rw [erratumReactionDeriv_eq_tail (by norm_num)]
      exact hasDerivAt_of_eq_left_right (b := 1 / 8) (c := 1) (by norm_num) (by norm_num)
        (fun x hx ↦ erratumReaction_Icc_quad hx.1.le hx.2)
        (fun x hx ↦ erratumReaction_ge_tail hx.1)
        ((hasDerivAt_quadPiece (3 / 8)).congr_deriv (by norm_num)) (hasDerivAt_tailPiece (3 / 8))
    · rw [erratumReactionDeriv_eq_tail (by rw [abs_of_nonneg hu]; exact hgt2.le)]
      refine (hasDerivAt_tailPiece u).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with x (hx : 3 / 8 < x)
      exact erratumReaction_ge_tail hx.le

private lemma hasDerivAt_erratumReaction (u : ℝ) :
    HasDerivAt erratumReaction (erratumReactionDeriv u) u := by
  rcases le_or_gt 0 u with hu | hu
  · exact hasDerivAt_erratumReaction_nonneg hu
  · have hpos : 0 ≤ -u := by linarith
    have hcomp := ((hasDerivAt_erratumReaction_nonneg hpos).comp u (hasDerivAt_neg u)).neg
    have hfun : (-erratumReaction ∘ Neg.neg) = erratumReaction := by
      ext x
      simp [Function.comp, erratumReaction_neg]
    rw [hfun, erratumReactionDeriv_neg] at hcomp
    exact hcomp.congr_deriv (by ring)

/-- Global $C^1$ regularity of `erratumReaction`. -/
theorem contDiff_erratumReaction : ContDiff ℝ 1 erratumReaction := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_erratumReaction u).differentiableAt, ?_⟩
  have hderiv : deriv erratumReaction = erratumReactionDeriv :=
    funext fun u ↦ (hasDerivAt_erratumReaction u).deriv
  rw [hderiv]
  exact continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_abs)))

/-- `erratumReaction` satisfies the standing potential sign condition `IsPotentialMonotone` on
$\mathbb{R}$ with equilibrium bound $\beta = 1$. -/
theorem erratumReaction_isPotentialMonotone :
    IsPotentialMonotone Set.univ erratumReaction 1 := by
  rw [isPotentialMonotone_iff]
  refine ⟨zero_lt_one, mem_univ _, mem_univ _, ?_, ?_, fun u _ hu ↦ ?_, fun u _ hu ↦ ?_⟩
  · rw [erratumReaction_ge_tail (by norm_num)]; norm_num
  · rw [erratumReaction_neg, erratumReaction_ge_tail (by norm_num)]; norm_num
  · have hneg : erratumReaction (-u) = (1 - -u) / 3 := erratumReaction_ge_tail (by linarith)
    rw [erratumReaction_neg] at hneg
    linarith
  · rw [erratumReaction_ge_tail (by linarith)]
    linarith

/-- On $[-1, 1]$ (indeed on all of $\mathbb{R}$), $|f'(u)| \le 1$ for `erratumReaction`. -/
theorem erratumReaction_deriv_bound {u : ℝ} (_hu : u ∈ Icc (-1 : ℝ) 1) :
    |deriv erratumReaction u| ≤ 1 := by
  rw [(hasDerivAt_erratumReaction u).deriv]
  exact erratumReactionDeriv_abs_le u

private lemma erratum_tau_pos :
    0 < (1 * 1 * Real.Gamma (2 - (1 / 2 : ℝ))) ^ (-(1 / (1 / 2 : ℝ))) := by
  have hΓ : 0 < Real.Gamma (2 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  exact Real.rpow_pos_of_pos (by linarith) _

private lemma erratum_l1Kernel_eq_one :
    let τ₁ : ℝ := (1 * 1 * Real.Gamma (2 - (1 / 2 : ℝ))) ^ (-(1 / (1 / 2 : ℝ)))
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ₁
    l1Kernel (1 / 2) t 1 1 = 1 := by
  intro τ₁ t
  have hτ₁ : 0 < τ₁ := erratum_tau_pos
  have ht : StrictMono t := fun i j hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hτ₁
  have hstep : gridStep t 1 = τ₁ := by
    rw [gridStep_def]; simp [t]
  have hΓ : 0 < Real.Gamma (2 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  rw [l1Kernel_diag (by norm_num) ht le_rfl, hstep]
  have hpow : τ₁ ^ (-(1 / 2 : ℝ)) = Real.Gamma (2 - (1 / 2 : ℝ)) := by
    dsimp only [τ₁]
    rw [one_mul, one_mul, ← Real.rpow_mul hΓ.le]
    norm_num
  rw [hpow, div_self hΓ.ne']

/-- **Erratum 1 contraction-factor witness (Eq. (2.19) equality)**: when
$\alpha = 1 / 2$, $m = 1$, $\kappa = 1$, and
$\tau_1 = (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$, the diagonal L1 weight satisfies
$A_0^{(1)} = 1 = \kappa m$, so the contraction factor $\ell_{\mathcal{T}} = 2 \kappa m /
(A_0^{(1)} + \kappa m)$ equals $1$ rather than $< 1$. -/
theorem erratum_cover_L1_tau_contraction_factor_one :
    let α : ℝ := 1 / 2
    let m : ℝ := 1
    let κ : ℝ := 1
    let τ₁ : ℝ := (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α))
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ₁
    gridStep t 1 = τ₁ ∧ l1Kernel α t 1 1 = 1 ∧
      2 * κ * m / (l1Kernel α t 1 1 + κ * m) = 1 := by
  intro α m κ τ₁ t
  have hstep : gridStep t 1 = τ₁ := by rw [gridStep_def]; simp [t]
  have hk : l1Kernel α t 1 1 = 1 := erratum_l1Kernel_eq_one
  refine ⟨hstep, hk, ?_⟩
  rw [hk]; norm_num [κ, m]

/-- **Erratum 1 counterexample (Eq. (2.19) equality non-uniqueness)**: at the equality
threshold $\tau_1 = (\kappa m \Gamma(2 - \alpha))^{-1/\alpha}$ with $\alpha = 1/2$, $m = 1$,
$\varepsilon = 1$, $h = 1$, $\kappa = 1$, $\beta = 1$, $\phi^0 = 0$, and $t_k = k \tau_1$, the
reaction `erratumReaction` satisfies all standing regularity, monotonicity, and derivative-bound
hypotheses, yet every constant grid function $p \mapsto c$ ($c \in [-1/8, 1/8]$) lies in the
closed ball $\|v\|_\infty \le 1$, is a fixed point of `l1PredIterMap`, and solves
`IsL1PredSolution`, refuting uniqueness under non-strict $\le$ in Eq. (2.19). -/
theorem erratum_cover_L1_tau_equality_nonunique :
    let τ₁ : ℝ := (1 * 1 * Real.Gamma (2 - (1 / 2 : ℝ))) ^ (-(1 / (1 / 2 : ℝ)))
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ₁
    StrictMono t ∧
      gridStep t 1 = τ₁ ∧
      ContDiff ℝ 1 erratumReaction ∧
      IsPotentialMonotone Set.univ erratumReaction 1 ∧
      (∀ u ∈ Icc (-1 : ℝ) 1,
        HasDerivAt erratumReaction (deriv erratumReaction u) u ∧
          |deriv erratumReaction u| ≤ 1) ∧
      gridSupNorm 2 (0 : ZMod 2 × ZMod 2 → ℝ) ≤ 1 ∧
      (∀ c ∈ Icc (-(1 / 8 : ℝ)) (1 / 8),
        gridSupNorm 2 (fun _ : ZMod 2 × ZMod 2 ↦ c) ≤ 1 ∧
          IsL1PredSolution 2 (1 / 2) 1 1 1 t erratumReaction 0 (fun _ ↦ c) ∧
          l1PredIterMap 2 (1 / 2) 1 1 1 1 t erratumReaction 0 (fun _ ↦ c) = fun _ ↦ c) ∧
      (∃ ψ₁ ψ₂ : ZMod 2 × ZMod 2 → ℝ, ψ₁ ≠ ψ₂ ∧
        gridSupNorm 2 ψ₁ ≤ 1 ∧ gridSupNorm 2 ψ₂ ≤ 1 ∧
        IsL1PredSolution 2 (1 / 2) 1 1 1 t erratumReaction 0 ψ₁ ∧
        IsL1PredSolution 2 (1 / 2) 1 1 1 t erratumReaction 0 ψ₂) := by
  intro τ₁ t
  have hτ₁ : 0 < τ₁ := erratum_tau_pos
  have ht : StrictMono t := fun i j hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hτ₁
  have hstep : gridStep t 1 = τ₁ := by rw [gridStep_def]; simp [t]
  have hk : l1Kernel (1 / 2) t 1 1 = 1 := erratum_l1Kernel_eq_one
  have hlap_const : ∀ c : ℝ,
      periodicLaplacian2DMatrix 2 1 *ᵥ (fun _ : ZMod 2 × ZMod 2 ↦ c) = 0 := fun c ↦ by
    ext ⟨i, j⟩
    rw [periodicLaplacian2DMatrix_mulVec]
    simp only [Pi.zero_apply]
    ring
  have hconst_sol : ∀ c ∈ Icc (-(1 / 8 : ℝ)) (1 / 8),
      gridSupNorm 2 (fun _ : ZMod 2 × ZMod 2 ↦ c) ≤ 1 ∧
        IsL1PredSolution 2 (1 / 2) 1 1 1 t erratumReaction 0 (fun _ ↦ c) ∧
        l1PredIterMap 2 (1 / 2) 1 1 1 1 t erratumReaction 0 (fun _ ↦ c) = fun _ ↦ c := by
    intro c hc
    have hnorm : gridSupNorm 2 (fun _ : ZMod 2 × ZMod 2 ↦ c) ≤ 1 := by
      rw [gridSupNorm_le_iff]
      intro _
      rw [abs_le]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hfc : erratumReaction c = c := erratumReaction_eq_self hc
    have hpred : IsL1PredSolution 2 (1 / 2) 1 1 1 t erratumReaction 0 (fun _ ↦ c) := by
      rw [isL1PredSolution_iff, hk, hlap_const c]
      ext p
      simp [hfc]
    have hfix : l1PredIterMap 2 (1 / 2) 1 1 1 1 t erratumReaction 0 (fun _ ↦ c) =
        fun _ ↦ c := by
      have hlam : 0 < l1Kernel (1 / 2) t 1 1 + (1 : ℝ) * 1 := by rw [hk]; norm_num
      have hunit := isUnit_scalar_sub_smul_periodicLaplacian2DMatrix 2 hlam
        (c := (1 : ℝ) * 1 ^ 2) (by norm_num) one_ne_zero
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
      have hmul :
          ((l1Kernel (1 / 2) t 1 1 + (1 : ℝ) * 1) •
              (1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ) -
            ((1 : ℝ) * 1 ^ 2) • periodicLaplacian2DMatrix 2 1) *ᵥ (fun _ ↦ c) =
          l1Kernel (1 / 2) t 1 1 • (0 : ZMod 2 × ZMod 2 → ℝ) +
            (1 : ℝ) • ((1 : ℝ) • (fun _ ↦ c) + fun _ ↦ erratumReaction c) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hlap_const c, smul_zero, sub_zero, hk]
        ext p
        simp [hfc]
        ring
      rw [l1PredIterMap_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
    exact ⟨hnorm, hpred, hfix⟩
  refine ⟨ht, hstep, contDiff_erratumReaction, erratumReaction_isPotentialMonotone,
    fun u hu ↦ ⟨(hasDerivAt_erratumReaction u).congr_deriv
      (hasDerivAt_erratumReaction u).deriv.symm, erratumReaction_deriv_bound hu⟩,
    by rw [gridSupNorm_zero]; norm_num, hconst_sol, ?_⟩
  refine ⟨fun _ ↦ (0 : ℝ), fun _ ↦ (1 / 8 : ℝ), ?_,
    (hconst_sol 0 (by norm_num)).1, (hconst_sol (1 / 8) (by norm_num)).1,
    (hconst_sol 0 (by norm_num)).2.1, (hconst_sol (1 / 8) (by norm_num)).2.1⟩
  intro heq
  have h0 := congrFun heq (0, 0)
  norm_num at h0

end ErratumCoverL1Tau

/-! ### 2. Erratum 2: Off-Diagonal Step-Index Counterexample for Lemma 4.1(i) -/

section ErratumL21DCPart1

/-- **Erratum 2 counterexample (`lem:L21_DC` part (i), index `k` vs `n`)**: on the uniform grid
$t_j = j$ with $\alpha = 1 / 2$, $n = 4$, and $k = 1$, all adjacent mesh ratios satisfy
$r_j = 1 \ge 4 / 7$, yet
$B_3^{(4)} < \frac{4}{11 \Gamma(2 - \alpha) \tau_4^\alpha} = \frac{4}{11} A_0^{(4)}$,
showing that the lower bound for $k < n$ must reference the local step index $k$ (i.e.,
$\frac{4}{11} A_{n-k}^{(n)}$) rather than the diagonal scale $\tau_n^{-\alpha}$. -/
theorem erratum_l21_dc_part1_counterexample :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ)
    StrictMono t ∧
      (∀ j, 2 ≤ j → j ≤ 4 → 4 / 7 ≤ gridRatio t j) ∧
      l21Kernel (1 / 2) t 4 1 <
        4 / (11 * Real.Gamma (2 - 1 / 2) * gridStep t 4 ^ (1 / 2 : ℝ)) ∧
      l21Kernel (1 / 2) t 4 1 <
        (4 / 11) * ((∫ s in t 3..t 4, rlKernel (1 - 1 / 2) (t 4 - s)) / gridStep t 4) := by
  intro t
  have ht : StrictMono t := fun i j hij ↦ Nat.cast_lt.mpr hij
  have hr : ∀ j, 2 ≤ j → j ≤ 4 → 4 / 7 ≤ gridRatio t j := fun j hj2 _ ↦ by
    have hstep : ∀ m, 1 ≤ m → gridStep t m = 1 := fun m hm ↦ by
      rw [gridStep_def]
      dsimp only [t]
      rw [Nat.cast_sub hm]
      push_cast; ring
    rw [gridRatio_def, hstep j (by omega), hstep (j - 1) (by omega)]
    norm_num
  have hdiag := l21Kernel_uniform_offdiag_lt_four_elevenths_diag
  have hstep4 : gridStep t 4 = 1 := by rw [gridStep_def]; norm_num [t]
  have hbound1 :
      (4 / 11 : ℝ) * (gridStep t 4 ^ (-(1 / 2 : ℝ)) / Real.Gamma (2 - 1 / 2)) =
        4 / (11 * Real.Gamma (2 - 1 / 2) * gridStep t 4 ^ (1 / 2 : ℝ)) := by
    rw [hstep4, Real.one_rpow, Real.one_rpow]
    ring
  have hbound2 :
      l1Kernel (1 / 2) t 4 4 =
        (∫ s in t 3..t 4, rlKernel (1 - 1 / 2) (t 4 - s)) / gridStep t 4 :=
    l1Kernel_eq_integral (by norm_num) t 4 4
  exact ⟨ht, hr, hbound1 ▸ hdiag.1, hbound2 ▸ hdiag.2⟩

end ErratumL21DCPart1

/-! ### 3. Erratum 3: History-Sum Sign Discrepancy in Remark 6 (Eq. (4.11)) -/

section ErratumSchL21Sign

/-- **Erratum 3 counterexample (Remark 6 / Eq. (4.11) sign discrepancy)**: on the uniform
grid $t_j = j$ with $\alpha = 1 / 2$, $M = 2$, $h = 1$, $m = 1$, $\varepsilon = 1$, $\kappa = 0$,
$\beta = 1$, $F(z) = 0$, $f(u) = 0$, $V(z) = 0$, and $R \equiv 1$, choosing $\phi^0 = 0$,
$\phi^1 \equiv 1$, and choosing $\phi^2$ to solve `IsL21UniformForm` (so `IsL21StepN` holds at
$n = 2$), the kernel $B_1^{(2)}$ is strictly positive and moving the history sum
$\sum_{k=1}^{1} B_{2-k}^{(2)} \nabla_\tau \phi^k = B_1^{(2)} (\phi^1 - \phi^0)$ to the
right-hand side of Eq. (4.6) yields $- B_1^{(2)} (\phi^1 - \phi^0)$ rather than the
printed $+ B_1^{(2)} (\phi^1 - \phi^0)$ in Eq. (4.11), which differs pointwise at $(0, 0)$
by $2 B_1^{(2)} > 0$. -/
theorem erratum_sch_L21_3_sign_mismatch :
    let α : ℝ := 1 / 2
    let σ : ℝ := l21Sigma α
    let t : ℕ → ℝ := fun j ↦ (j : ℝ)
    let b0 : ℝ := l21Kernel α t 2 2
    let b1 : ℝ := l21Kernel α t 2 1
    let φ : ℕ → ZMod 2 × ZMod 2 → ℝ := fun k _ ↦
      if k = 0 then 0 else if k = 1 then 1 else 1 - b1 / b0
    let φhat : ℕ → ZMod 2 × ZMod 2 → ℝ := fun k ↦
      if k = 2 then cutOffExtrap (gridRatio t 2) 1 (φ 1) (φ 0) else 0
    let R : ℕ → ℝ := fun _ ↦ 1
    StrictMono t ∧ 0 < b1 ∧
      IsL21StepN 2 α 1 1 1 0 1 t (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ φhat R 2 ∧
      IsL21UniformForm 2 α 1 1 1 0 t (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ φhat R 2 ∧
      ((b0 • (1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ) -
          ((1 - σ) * 1 * 1 ^ 2) • periodicLaplacian2DMatrix 2 1) *ᵥ φ 2) (0, 0) ≠
        (((b0 • (1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ) +
            (σ * 1 * 1 ^ 2) • periodicLaplacian2DMatrix 2 1) *ᵥ φ 1) (0, 0) +
          b1 * (φ 1 (0, 0) - φ 0 (0, 0))) := by
  intro α σ t b0 b1 φ φhat R
  have ht : StrictMono t := fun i j hij ↦ Nat.cast_lt.mpr hij
  have hb0 : 0 < b0 := l21Kernel_pos (by norm_num) (by norm_num) ht (by norm_num) le_rfl
  have hb1 : 0 < b1 := l21Kernel_pos (by norm_num) (by norm_num) ht (by norm_num) (by norm_num)
  have hlap : ∀ c : ℝ,
      periodicLaplacian2DMatrix 2 1 *ᵥ (fun _ : ZMod 2 × ZMod 2 ↦ c) = 0 := fun c ↦ by
    ext ⟨i, j⟩
    rw [periodicLaplacian2DMatrix_mulVec]
    simp only [Pi.zero_apply]
    ring
  have hcap2 : ∀ p, l21Caputo α t (fun k ↦ φ k p) 2 = 0 := fun p ↦ by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [l21Caputo_def, hIcc, Finset.sum_pair (by decide)]
    change b1 * (φ 1 p - φ 0 p) + b0 * (φ 2 p - φ 1 p) = 0
    simp only [φ]
    have h01 : (1 : ℕ) ≠ 0 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [↓reduceIte, h01, h20, h21]
    field_simp [hb0.ne']
    ring
  have hw2 : l21WeightGrid α φ 2 = fun _ ↦ (1 - σ) * (1 - b1 / b0) + σ * 1 := by
    rw [l21WeightGrid_eq_smul]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ, σ]
    norm_num
  have hstepN : IsL21StepN 2 α 1 1 1 0 1 t (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ φhat R 2 := by
    rw [isL21StepN_iff]
    refine ⟨rfl, fun p ↦ ?_, ?_⟩
    · rw [hcap2 p, hw2, hlap]
      simp
    · simp only [R, sub_self, zero_div, zero_mul, add_zero, neg_zero]
  have huni : IsL21UniformForm 2 α 1 1 1 0 t (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) φ φhat R 2 := by
    rw [isL21UniformForm_iff]
    refine ⟨?_, ?_⟩
    · ext p
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        show φ 2 = fun _ ↦ 1 - b1 / b0 from rfl,
        show φ 1 = fun _ ↦ 1 from rfl,
        hlap, hlap]
      have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
      simp only [hIcc, Finset.sum_singleton, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, sub_zero, add_zero, zero_mul, smul_zero, mul_zero,
        show φ 1 p = 1 from rfl, show φ 0 p = 0 from rfl]
      change b0 * (1 - b1 / b0) = b0 * 1 - b1 * 1
      field_simp [hb0.ne']
    · simp [R]
  refine ⟨ht, hb1, hstepN, huni, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    show φ 2 = fun _ ↦ 1 - b1 / b0 from rfl,
    show φ 1 = fun _ ↦ 1 from rfl,
    hlap, hlap]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    sub_zero, add_zero, smul_zero, show φ 0 (0, 0) = 0 from rfl]
  intro heq
  have hmul : b0 * (1 - b1 / b0) = b0 - b1 := by field_simp [hb0.ne']
  linarith

end ErratumSchL21Sign

/-! ### 4. Flory–Huggins Derivative Bound, Checkerboard Eigenmode, and Joint Witnesses -/

section NonVacuityWitnesses

/-- Explicit derivative bound on $[-\beta, \beta]$ for the Flory–Huggins reaction function
`floryHugginsf θ θc` ($0 < \theta < \theta_c$, $\beta =$ `floryHugginsBeta θ θc hθ hθc`): every
$u \in [-\beta, \beta]$ lies in $(-1, 1)$, is differentiable with derivative
$\theta_c - \theta / (1 - u^2)$, and satisfies
$|f'(u)| \le \max(\theta_c - \theta, \theta / (1 - \beta^2) - \theta_c)$. -/
theorem floryHugginsf_deriv_bound {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) {u : ℝ}
    (hu : u ∈ Icc (-floryHugginsBeta θ θc hθ hθc) (floryHugginsBeta θ θc hθ hθc)) :
    u ∈ Ioo (-1 : ℝ) 1 ∧
      HasDerivAt (floryHugginsf θ θc) (deriv (floryHugginsf θ θc) u) u ∧
      |deriv (floryHugginsf θ θc) u| ≤
        max (θc - θ) (θ / (1 - floryHugginsBeta θ θc hθ hθc ^ 2) - θc) := by
  let β := floryHugginsBeta θ θc hθ hθc
  have hβ_pos : 0 < β := floryHugginsBeta_pos hθ hθc
  have hβ_lt : β < 1 := floryHugginsBeta_lt_one hθ hθc
  have hu_ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hhas : HasDerivAt (floryHugginsf θ θc) (deriv (floryHugginsf θ θc) u) u := by
    rw [deriv_floryHugginsf θ θc hu_ioo]
    exact hasDerivAt_floryHugginsf θ θc hu_ioo
  have hsq : u ^ 2 ≤ β ^ 2 := by nlinarith [hu.1, hu.2]
  have h1mβ : 0 < 1 - β ^ 2 := by nlinarith
  have h1mu : 0 < 1 - u ^ 2 := by linarith
  have h1mu_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have hdiv_ge : θ ≤ θ / (1 - u ^ 2) := by
    rw [le_div_iff₀ h1mu]
    nlinarith
  have hdiv_le : θ / (1 - u ^ 2) ≤ θ / (1 - β ^ 2) :=
    div_le_div_of_nonneg_left hθ.le h1mβ (by linarith)
  refine ⟨hu_ioo, hhas, ?_⟩
  rw [deriv_floryHugginsf θ θc hu_ioo, abs_le]
  exact ⟨by linarith [le_max_right (θc - θ) (θ / (1 - β ^ 2) - θc)],
    by linarith [le_max_left (θc - θ) (θ / (1 - β ^ 2) - θc)]⟩

/-- Checkerboard mode on `ZMod 2 × ZMod 2`: $+1$ on the diagonal and $-1$ off the diagonal. -/
def witnessCheckerboard : ZMod 2 × ZMod 2 → ℝ :=
  fun p ↦ if p.1 = p.2 then 1 else -1

/-- Unfolding identity for `witnessCheckerboard`. -/
lemma witnessCheckerboard_def :
    witnessCheckerboard = fun p : ZMod 2 × ZMod 2 ↦ if p.1 = p.2 then (1 : ℝ) else -1 := (rfl)

/-- Pointwise evaluation formula for `witnessCheckerboard`. -/
@[simp, grind =] theorem witnessCheckerboard_apply (p : ZMod 2 × ZMod 2) :
    witnessCheckerboard p = if p.1 = p.2 then 1 else -1 := (rfl)

/-- Exact discrete Laplacian eigenmode identity on `ZMod 2 × ZMod 2`:
$\Delta_h (a \chi) = (-8 a / h^2) \chi$ for `witnessCheckerboard`. -/
theorem periodicLaplacian2DMatrix_checkerboard (h a : ℝ) :
    periodicLaplacian2DMatrix 2 h *ᵥ (a • witnessCheckerboard) =
      (-8 * a / h ^ 2) • witnessCheckerboard := by
  have hadd1 : ∀ i j : ZMod 2, (i + 1 = j) ↔ i ≠ j := by decide
  have hsub1 : ∀ i j : ZMod 2, (i - 1 = j) ↔ i ≠ j := by decide
  have hadd2 : ∀ i j : ZMod 2, (i = j + 1) ↔ i ≠ j := by decide
  have hsub2 : ∀ i j : ZMod 2, (i = j - 1) ↔ i ≠ j := by decide
  ext ⟨i, j⟩
  rw [periodicLaplacian2DMatrix_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, witnessCheckerboard_apply, hadd1, hsub1, hadd2, hsub2]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Non-constant periodic grid initial datum on `ZMod 2 × ZMod 2` taking values $\pm 1 / 2$. -/
noncomputable def witnessPhi0 : ZMod 2 × ZMod 2 → ℝ :=
  fun p ↦ if p.1 = p.2 then 1 / 2 else -(1 / 2)

/-- Unfolding identity for `witnessPhi0`. -/
lemma witnessPhi0_def :
    witnessPhi0 = fun p : ZMod 2 × ZMod 2 ↦ if p.1 = p.2 then (1 / 2 : ℝ) else -(1 / 2) := (rfl)

/-- Pointwise evaluation formula for `witnessPhi0`. -/
@[simp, grind =] theorem witnessPhi0_apply (p : ZMod 2 × ZMod 2) :
    witnessPhi0 p = if p.1 = p.2 then 1 / 2 else -(1 / 2) := (rfl)

/-- Scaling relation `witnessPhi0 = (1 / 2) • witnessCheckerboard`. -/
theorem witnessPhi0_eq_smul : witnessPhi0 = (1 / 2 : ℝ) • witnessCheckerboard := by
  ext p
  simp only [witnessPhi0_apply, Pi.smul_apply, smul_eq_mul, witnessCheckerboard_apply]
  split_ifs <;> norm_num

/-- Non-constancy of `witnessPhi0` on `ZMod 2 × ZMod 2`. -/
theorem witnessPhi0_nonconst : witnessPhi0 (0, 0) ≠ witnessPhi0 (0, 1) := by
  have h01 : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
  simp only [witnessPhi0_apply, h01, ↓reduceIte]
  norm_num

/-- Exact discrete supremum norm `gridSupNorm 2 witnessPhi0 = 1 / 2`. -/
theorem gridSupNorm_witnessPhi0 : gridSupNorm 2 witnessPhi0 = 1 / 2 := by
  apply le_antisymm
  · rw [gridSupNorm_le_iff]
    intro p
    rw [witnessPhi0_apply]
    split_ifs <;> norm_num
  · have h := abs_le_gridSupNorm 2 witnessPhi0 (0, 0)
    simpa [witnessPhi0] using h

/-- Geometric nonuniform temporal grid $t_k = \tau_0 \frac{r^k - 1}{r - 1}$ with initial step
$\tau_0$ and constant adjacent step ratio $r$ ($r \neq 1$). -/
noncomputable def geomGrid (τ₀ r : ℝ) (k : ℕ) : ℝ :=
  τ₀ * (r ^ k - 1) / (r - 1)

/-- Unfolding identity for `geomGrid`. -/
lemma geomGrid_def (τ₀ r : ℝ) (k : ℕ) :
    geomGrid τ₀ r k = τ₀ * (r ^ k - 1) / (r - 1) := (rfl)

/-- Pointwise evaluation formula for `geomGrid`. -/
@[simp, grind =] theorem geomGrid_apply (τ₀ r : ℝ) (k : ℕ) :
    geomGrid τ₀ r k = τ₀ * (r ^ k - 1) / (r - 1) := (rfl)

/-- Initial node `geomGrid τ₀ r 0 = 0`. -/
theorem geomGrid_zero (τ₀ r : ℝ) : geomGrid τ₀ r 0 = 0 := by
  simp [geomGrid]

/-- Step-size formula `gridStep (geomGrid τ₀ r) k = τ₀ * r ^ (k - 1)` for `1 ≤ k` and `r ≠ 1`. -/
theorem gridStep_geomGrid {τ₀ r : ℝ} (hr : r ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    gridStep (geomGrid τ₀ r) k = τ₀ * r ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [gridStep_def, Nat.add_sub_cancel, geomGrid_apply, geomGrid_apply, pow_succ]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  field_simp [hr1]
  ring

/-- Constant adjacent step-ratio identity `gridRatio (geomGrid τ₀ r) k = r` for `2 ≤ k`,
`τ₀ ≠ 0`, `r ≠ 0`, `r ≠ 1`. -/
theorem gridRatio_geomGrid {τ₀ r : ℝ} (hτ : τ₀ ≠ 0) (hr0 : r ≠ 0) (hr1 : r ≠ 1) {k : ℕ}
    (hk : 2 ≤ k) : gridRatio (geomGrid τ₀ r) k = r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [gridRatio_def, gridStep_geomGrid hr1 (by omega), gridStep_geomGrid hr1 (by omega)]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1, Nat.add_sub_cancel, pow_succ]
  have hpow : r ^ m ≠ 0 := pow_ne_zero m hr0
  field_simp [hτ, hpow]

/-- Strict monotonicity of `geomGrid τ₀ r` for `0 < τ₀` and `1 < r`. -/
theorem strictMono_geomGrid {τ₀ r : ℝ} (hτ : 0 < τ₀) (hr : 1 < r) :
    StrictMono (geomGrid τ₀ r) := by
  intro i j hij
  rw [geomGrid_apply, geomGrid_apply]
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hpow : r ^ i < r ^ j := pow_lt_pow_right₀ hr hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hpow 1) hτ) hr1

private lemma geomGrid_step_le_base {κ : ℝ} (hκ : 0 < κ) :
    let α : ℝ := 1 / 2
    let τ₀ : ℝ := (1 / 2) * (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2
    let t : ℕ → ℝ := geomGrid τ₀ (6 / 5)
    0 < τ₀ ∧ StrictMono t ∧
      (∀ k, 2 ≤ k → 4 / 7 ≤ gridRatio t k ∧ gridRatio t k ≠ 1) ∧
      (∀ n, 1 ≤ n → n ≤ 4 →
        gridStep t n ≤ (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2) := by
  intro α τ₀ t
  have hΓ : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by norm_num [α])
  have hD : 0 < 11 * (16 + κ) * Real.Gamma (2 - α) := by positivity
  have hbase_pos : 0 < 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) := div_pos (by norm_num) hD
  have hτ₀ : 0 < τ₀ := mul_pos (by norm_num) (sq_pos_of_pos hbase_pos)
  refine ⟨hτ₀, strictMono_geomGrid hτ₀ (by norm_num), fun k hk ↦ ?_, fun n hn1 hn4 ↦ ?_⟩
  · rw [gridRatio_geomGrid hτ₀.ne' (by norm_num) (by norm_num) hk]
    exact ⟨by norm_num, by norm_num⟩
  · rw [gridStep_geomGrid (by norm_num) hn1]
    have hpow_le : (6 / 5 : ℝ) ^ (n - 1) ≤ 2 := by
      have h1 : (6 / 5 : ℝ) ^ (n - 1) ≤ (6 / 5 : ℝ) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h1 ⊢
      linarith
    have h2 : τ₀ * (6 / 5 : ℝ) ^ (n - 1) ≤ τ₀ * 2 :=
      mul_le_mul_of_nonneg_left hpow_le hτ₀.le
    dsimp only [τ₀] at h2 ⊢
    linarith

private lemma geomGrid_l1_pred_bounds {κ : ℝ} (hκ : 0 < κ) :
    let α : ℝ := 1 / 2
    let h : ℝ := 1 / 2
    let m : ℝ := 1
    let ε : ℝ := 1
    let τ₀ : ℝ := (1 / 2) * (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2
    let t : ℕ → ℝ := geomGrid τ₀ (6 / 5)
    gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)) ∧
      gridStep t 1 ≤
        (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α) ∧
      gridStep t 1 ≤
        (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α) := by
  intro α h m ε τ₀ t
  obtain ⟨_, _, _, hstep_le⟩ := geomGrid_step_le_base hκ
  have hΓ : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by norm_num [α])
  have hD : 0 < 11 * (16 + κ) * Real.Gamma (2 - α) := by positivity
  have hbase_pos : 0 < 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) := div_pos (by norm_num) hD
  have hexp : (1 / α : ℝ) = (2 : ℕ) := by norm_num [α]
  have hσ : l21Sigma α = 1 / 4 := by rw [l21Sigma_def]; norm_num [α]
  have h4eh : 4 * ε ^ 2 / h ^ 2 = 16 := by norm_num [ε, h]
  refine ⟨?_, ?_, ?_⟩
  · have hneg_exp : -(1 / α : ℝ) = -(2 : ℝ) := by norm_num [α]
    rw [hneg_exp, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← inv_pow]
    have hlt_base : 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) <
        (κ * m * Real.Gamma (2 - α))⁻¹ := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hD (by positivity)]
      dsimp only [m]
      nlinarith [hΓ, hκ]
    calc gridStep t 1
        ≤ (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2 := hstep_le 1 le_rfl (by omega)
      _ < ((κ * m * Real.Gamma (2 - α))⁻¹) ^ 2 :=
          sq_lt_sq' (by linarith [hbase_pos, inv_pos.mpr (show 0 < κ * m * Real.Gamma (2 - α) by
            positivity)]) hlt_base
  · rw [hexp, Real.rpow_natCast]
    have hdiv : 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) ≤
        4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by rw [hσ]; positivity) ?_
      rw [hσ, h4eh]
      exact mul_le_mul_of_nonneg_right (by dsimp only [m]; linarith) hΓ.le
    exact (hstep_le 1 le_rfl (by omega)).trans (pow_le_pow_left₀ hbase_pos.le hdiv 2)
  · rw [hexp, Real.rpow_natCast]
    have hdiv : 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) ≤
        4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by rw [hσ]; positivity) ?_
      rw [hσ]
      exact mul_le_mul_of_nonneg_right (by dsimp only [m]; linarith) hΓ.le
    exact (hstep_le 1 le_rfl (by omega)).trans (pow_le_pow_left₀ hbase_pos.le hdiv 2)

private lemma geomGrid_l21_mbp_bound {κ : ℝ} (hκ : 0 < κ) :
    let α : ℝ := 1 / 2
    let h : ℝ := 1 / 2
    let m : ℝ := 1
    let ε : ℝ := 1
    let τ₀ : ℝ := (1 / 2) * (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2
    let t : ℕ → ℝ := geomGrid τ₀ (6 / 5)
    ∀ n, 1 ≤ n → n ≤ 4 →
      gridStep t n ≤
        (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
          Real.Gamma (2 - α))) ^ (1 / α) := by
  intro α h m ε τ₀ t n hn1 hn4
  obtain ⟨_, _, _, hstep_le⟩ := geomGrid_step_le_base hκ
  have hΓ : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by norm_num [α])
  have hD : 0 < 11 * (16 + κ) * Real.Gamma (2 - α) := by positivity
  have hbase_pos : 0 < 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) := div_pos (by norm_num) hD
  have hexp : (1 / α : ℝ) = (2 : ℕ) := by norm_num [α]
  have hσ : l21Sigma α = 1 / 4 := by rw [l21Sigma_def]; norm_num [α]
  have h4eh : 4 * ε ^ 2 / h ^ 2 = 16 := by norm_num [ε, h]
  rw [hexp, Real.rpow_natCast]
  have hdiv : 4 / (11 * (16 + κ) * Real.Gamma (2 - α)) ≤
      4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) * Real.Gamma (2 - α)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by rw [hσ]; positivity) ?_
    rw [hσ, h4eh]
    exact mul_le_mul_of_nonneg_right (by dsimp only [m]; linarith) hΓ.le
  exact (hstep_le n hn1 hn4).trans (pow_le_pow_left₀ hbase_pos.le hdiv 2)

/-- **Joint intended-domain non-vacuity witness for the double-well potential**: exhibits
non-degenerate grid, potential, auxiliary functional, non-constant initial datum `witnessPhi0`,
and strictly nonuniform geometric temporal grid `geomGrid τ₀ (6 / 5)` satisfying every hypothesis
of the $L1$-sESAV, balanced $L2$-$1_\sigma$-sESAV, and unbalanced $L2$-$1_\sigma$-sESAV theorems
simultaneously. -/
theorem doubleWell_joint_hypotheses_inhabited :
    let α : ℝ := 1 / 2
    let h : ℝ := 1 / 2
    let m : ℝ := 1
    let ε : ℝ := 1
    let κ : ℝ := 2
    let β : ℝ := 1
    let τ₀ : ℝ := (1 / 2) * (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2
    let t : ℕ → ℝ := geomGrid τ₀ (6 / 5)
    0 < α ∧ α < 1 ∧ 0 < h ∧ 0 < m ∧ 0 < ε ∧ 0 < κ ∧
      IsPotentialMonotone Set.univ doubleWellf β ∧
      IsAuxFunctional cutOffAuxFunctional (49 / 24) 1 ∧
      (∀ ξ ∈ Icc (-β) β,
        HasDerivAt doubleWellf (deriv doubleWellf ξ) ξ ∧ |deriv doubleWellf ξ| ≤ κ) ∧
      gridSupNorm 2 witnessPhi0 ≤ β ∧
      witnessPhi0 (0, 0) ≠ witnessPhi0 (0, 1) ∧
      periodicLaplacian2DMatrix 2 h *ᵥ witnessPhi0 ≠ 0 ∧
      StrictMono t ∧
      (∀ k, 2 ≤ k → 4 / 7 ≤ gridRatio t k ∧ gridRatio t k ≠ 1) ∧
      gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)) ∧
      gridStep t 1 ≤
        (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α) ∧
      gridStep t 1 ≤
        (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α) ∧
      (∀ n, 1 ≤ n → n ≤ 4 →
        gridStep t n ≤
          (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * 1) *
            Real.Gamma (2 - α))) ^ (1 / α)) ∧
      (∀ n, 1 ≤ n → n ≤ 4 →
        gridStep t n ≤
          (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
            Real.Gamma (2 - α))) ^ (1 / α)) := by
  intro α h m ε κ β τ₀ t
  obtain ⟨_, ht, hr, _⟩ := geomGrid_step_le_base (κ := κ) (by norm_num)
  obtain ⟨hL1, hInner, hCov21⟩ := geomGrid_l1_pred_bounds (κ := κ) (by norm_num)
  have hUn21 := geomGrid_l21_mbp_bound (κ := κ) (by norm_num)
  have hlap_ne : periodicLaplacian2DMatrix 2 h *ᵥ witnessPhi0 ≠ 0 := by
    rw [witnessPhi0_eq_smul, periodicLaplacian2DMatrix_checkerboard]
    intro heq
    have h0 := congrFun heq (0, 0)
    simp [witnessCheckerboard, h] at h0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    doubleWell_isPotentialMonotone, cutOffAuxFunctional_isAuxFunctional,
    fun ξ hξ ↦ ⟨(hasDerivAt_doubleWellf ξ).congr_deriv (deriv_doubleWellf ξ).symm,
      doubleWellf_deriv_bound hξ⟩,
    by rw [gridSupNorm_witnessPhi0]; norm_num, witnessPhi0_nonconst, hlap_ne,
    ht, hr, hL1, hInner, hCov21,
    fun n hn1 hn4 ↦ by rw [mul_one κ]; exact hUn21 n hn1 hn4, hUn21⟩

/-- **Joint intended-domain non-vacuity witness for the Flory–Huggins potential** ($\theta = 1 / 2$,
$\theta_c = 1$): exhibits the equilibrium bound $\beta =$ `floryHugginsBeta`, explicit derivative
bound $\kappa$, auxiliary functional `cutOffAuxFunctional`, non-constant initial datum
$(\beta / 2) \cdot \chi$, and strictly nonuniform geometric temporal grid satisfying every
hypothesis of the $L1$-sESAV, balanced $L2$-$1_\sigma$-sESAV, and unbalanced
$L2$-$1_\sigma$-sESAV theorems simultaneously. -/
theorem floryHuggins_joint_hypotheses_inhabited :
    let hθ : (0 : ℝ) < 1 / 2 := by norm_num
    let hθc : (1 / 2 : ℝ) < 1 := by norm_num
    let α : ℝ := 1 / 2
    let h : ℝ := 1 / 2
    let m : ℝ := 1
    let ε : ℝ := 1
    let β : ℝ := floryHugginsBeta (1 / 2) 1 hθ hθc
    let κ : ℝ := max (1 - (1 / 2 : ℝ)) ((1 / 2 : ℝ) / (1 - β ^ 2) - 1)
    let φ₀ : ZMod 2 × ZMod 2 → ℝ := (β / 2) • witnessCheckerboard
    let τ₀ : ℝ := (1 / 2) * (4 / (11 * (16 + κ) * Real.Gamma (2 - α))) ^ 2
    let t : ℕ → ℝ := geomGrid τ₀ (6 / 5)
    0 < α ∧ α < 1 ∧ 0 < h ∧ 0 < m ∧ 0 < ε ∧ 0 < κ ∧
      IsPotentialMonotone (Ioo (-1 : ℝ) 1) (floryHugginsf (1 / 2) 1) β ∧
      IsAuxFunctional cutOffAuxFunctional (49 / 24) 1 ∧
      (∀ ξ ∈ Icc (-β) β,
        HasDerivAt (floryHugginsf (1 / 2) 1) (deriv (floryHugginsf (1 / 2) 1) ξ) ξ ∧
          |deriv (floryHugginsf (1 / 2) 1) ξ| ≤ κ) ∧
      gridSupNorm 2 φ₀ ≤ β ∧
      φ₀ (0, 0) ≠ φ₀ (0, 1) ∧
      periodicLaplacian2DMatrix 2 h *ᵥ φ₀ ≠ 0 ∧
      StrictMono t ∧
      (∀ k, 2 ≤ k → 4 / 7 ≤ gridRatio t k ∧ gridRatio t k ≠ 1) ∧
      gridStep t 1 < (κ * m * Real.Gamma (2 - α)) ^ (-(1 / α)) ∧
      gridStep t 1 ≤
        (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α) ∧
      gridStep t 1 ≤
        (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α) ∧
      (∀ n, 1 ≤ n → n ≤ 4 →
        gridStep t n ≤
          (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * 1) *
            Real.Gamma (2 - α))) ^ (1 / α)) ∧
      (∀ n, 1 ≤ n → n ≤ 4 →
        gridStep t n ≤
          (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ) *
            Real.Gamma (2 - α))) ^ (1 / α)) := by
  intro hθ hθc α h m ε β κ φ₀ τ₀ t
  have hβ_pos : 0 < β := floryHugginsBeta_pos hθ hθc
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨_, ht, hr, _⟩ := geomGrid_step_le_base (κ := κ) hκ_pos
  obtain ⟨hL1, hInner, hCov21⟩ := geomGrid_l1_pred_bounds (κ := κ) hκ_pos
  have hUn21 := geomGrid_l21_mbp_bound (κ := κ) hκ_pos
  have hnorm_φ₀ : gridSupNorm 2 φ₀ ≤ β := by
    rw [gridSupNorm_le_iff]
    intro p
    dsimp only [φ₀]
    rw [Pi.smul_apply, smul_eq_mul, witnessCheckerboard_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hnonconst : φ₀ (0, 0) ≠ φ₀ (0, 1) := by
    dsimp only [φ₀]
    simp only [Pi.smul_apply, smul_eq_mul, witnessCheckerboard_apply]
    intro heq
    have h01 : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
    simp only [↓reduceIte, h01, mul_one, mul_neg] at heq
    linarith
  have hlap_ne : periodicLaplacian2DMatrix 2 h *ᵥ φ₀ ≠ 0 := by
    dsimp only [φ₀]
    rw [periodicLaplacian2DMatrix_checkerboard]
    intro heq
    have h0 := congrFun heq (0, 0)
    simp only [Pi.smul_apply, smul_eq_mul, witnessCheckerboard_apply, ↓reduceIte, mul_one,
      Pi.zero_apply, h] at h0
    ring_nf at h0
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hκ_pos,
    floryHuggins_isPotentialMonotone hθ hθc, cutOffAuxFunctional_isAuxFunctional,
    fun ξ hξ ↦ ⟨(floryHugginsf_deriv_bound hθ hθc hξ).2.1,
      (floryHugginsf_deriv_bound hθ hθc hξ).2.2⟩,
    hnorm_φ₀, hnonconst, hlap_ne, ht, hr, hL1, hInner, hCov21,
    fun n hn1 hn4 ↦ by rw [mul_one κ]; exact hUn21 n hn1 hn4, hUn21⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_19965
