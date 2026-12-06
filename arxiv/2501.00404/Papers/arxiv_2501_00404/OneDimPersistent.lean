module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.PersistentMinimizers
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# One-Dimensional Persistent and Transient Regularized Minimizers

Complete characterization of persistent and transient regularized minimizers for univariate
polynomial Taylor models in the $p$-th order adaptive regularization (AR$p$) framework of
Cartis, Hauser, Liu, Welzel, and Zhu (`arXiv:2501.00404v3`), proved under standard Lean axioms.

## Main declarations

- `oneDimSecondPoly`, `oneDimRootSet`, `oneDimSigma`: critical second-order polynomial
  $t''(\alpha)\alpha - p t'(\alpha)$, positive critical root set $\mathcal{R}_+$, and
  stationary regularization parameter $\sigma(\alpha) = -t'(\alpha) / (|\alpha|^{p-1}\alpha)$.
- `oneDimRootSet_finite`, `exists_isLeast_oneDimRootSet`: finiteness of $\mathcal{R}_+$ and
  existence of its least element $\bar{\alpha}$ whenever $\mathcal{R}_+$ is nonempty and
  $t'(0) \neq 0$.
- `oneDim_second_order_necessary_m`, `oneDim_necessary_system_t`, `oneDim_necessary_m_iff_t`,
  `oneDim_pos_isRegMinimizer_necessary`, `oneDim_pos_strict_sufficient`: first- and second-order
  necessary and sufficient optimality conditions for univariate regularized models.
- `oneDim_poly_eq_highOrderTaylorPoly`: exact identity between a univariate polynomial of degree
  at most $p$ and its $p$-th order Taylor expansion at $0$.
- `one_dimensional_persistent_minimizers_empty`,
  `one_dimensional_persistent_minimizers_nonempty`: interval characterization of persistent
  regularized minimizers when $t'(0) < 0$.
- Companion module `OneDimExamples`: Corollary 4.8 (`exists_maximal_bounded_zeroPersistent_iff`,
  `exists_bounded_zeroPersistent_iff`), reflection symmetry (Remark 4.10), and
  the concrete $p = 3$ minimizer-curve discontinuity example (`fig4Poly`).

## Source correspondence

- `ARp.tex` (lines 663–681, 736–748, 750–898):
  Figure 6, Theorem 4.7, Eq. (20), Eq. (21), Eq. (22), Eq. (23), Eq. (24),
  Corollary 4.8, Remark 4.9, Remark 4.10, Figure 7.
- `appendix.tex` (lines 265–279):
  Appendix B.3 (Proof of Corollary 4.8).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2501_00404

section CriticalPolynomials

/-- The univariate second-order critical polynomial $q(\alpha) = t''(\alpha)\alpha - p t'(\alpha)$
governing monotonicity of the stationary regularization map $\sigma(\alpha)$ and second-order
optimality on $(0, \infty)$. -/
noncomputable def oneDimSecondPoly (t : Polynomial ℝ) (p : ℕ) : Polynomial ℝ :=
  t.derivative.derivative * Polynomial.X - Polynomial.C (p : ℝ) * t.derivative

/-- Definitional expansion of `oneDimSecondPoly`. -/
lemma oneDimSecondPoly_def (t : Polynomial ℝ) (p : ℕ) :
    oneDimSecondPoly t p =
      t.derivative.derivative * Polynomial.X - Polynomial.C (p : ℝ) * t.derivative := by
  rw [oneDimSecondPoly]

/-- Evaluation of `oneDimSecondPoly t p` at `α` equals $t''(\alpha)\alpha - p t'(\alpha)$. -/
@[simp]
lemma eval_oneDimSecondPoly (t : Polynomial ℝ) (p : ℕ) (α : ℝ) :
    (oneDimSecondPoly t p).eval α =
      t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α := by
  simp [oneDimSecondPoly_def]

/-- At the origin, `oneDimSecondPoly t p` evaluates to $-p t'(0)$. -/
lemma eval_zero_oneDimSecondPoly (t : Polynomial ℝ) (p : ℕ) :
    (oneDimSecondPoly t p).eval 0 = -(p : ℝ) * t.derivative.eval 0 := by
  simp [eval_oneDimSecondPoly]

/-- If `t` has degree at most `p`, then `oneDimSecondPoly t p` has degree at most `p - 1`. -/
lemma natDegree_oneDimSecondPoly_le {t : Polynomial ℝ} {p : ℕ} (ht : t.natDegree ≤ p) :
    (oneDimSecondPoly t p).natDegree ≤ p - 1 := by
  rw [oneDimSecondPoly_def]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases hdd : t.derivative.derivative = 0
    · simp [hdd]
    · have hpos : 1 < t.natDegree := by
        by_contra hle1
        apply hdd
        rw [Polynomial.derivative_eq_zero, Polynomial.natDegree_derivative]
        omega
      calc (t.derivative.derivative * Polynomial.X).natDegree
          ≤ t.derivative.derivative.natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ = (t.natDegree - 2) + 1 := by simp [Nat.sub_sub]
        _ ≤ p - 1 := by omega
  · calc (Polynomial.C (p : ℝ) * t.derivative).natDegree
        ≤ (Polynomial.C (p : ℝ)).natDegree + t.derivative.natDegree :=
          Polynomial.natDegree_mul_le
      _ = t.natDegree - 1 := by simp
      _ ≤ p - 1 := by omega

/-- The positive critical root set
$\mathcal{R}_+ = \{\alpha > 0 \mid t'(\alpha) = 0 \vee t''(\alpha)\alpha - p t'(\alpha) = 0\}$. -/
def oneDimRootSet (t : Polynomial ℝ) (p : ℕ) : Set ℝ :=
  {α : ℝ | 0 < α ∧ (t.derivative.eval α = 0 ∨ (oneDimSecondPoly t p).eval α = 0)}

/-- Definitional expansion of `oneDimRootSet`. -/
lemma oneDimRootSet_def (t : Polynomial ℝ) (p : ℕ) :
    oneDimRootSet t p =
      {α : ℝ | 0 < α ∧ (t.derivative.eval α = 0 ∨ (oneDimSecondPoly t p).eval α = 0)} := by
  rw [oneDimRootSet]

/-- Membership characterization for `oneDimRootSet`. -/
@[simp]
lemma mem_oneDimRootSet_iff (t : Polynomial ℝ) (p : ℕ) (α : ℝ) :
    α ∈ oneDimRootSet t p ↔
      0 < α ∧ (t.derivative.eval α = 0 ∨ (oneDimSecondPoly t p).eval α = 0) := by
  rw [oneDimRootSet_def]
  rfl

/-- When $p \ge 1$ and $t'(0) \neq 0$, both critical polynomials are nonzero, so `oneDimRootSet t p`
is finite. -/
theorem oneDimRootSet_finite {t : Polynomial ℝ} (p : ℕ) (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 ≠ 0) : (oneDimRootSet t p).Finite := by
  have hd_ne : t.derivative ≠ 0 := fun h ↦ ht0 (by simp [h])
  have hq_ne : oneDimSecondPoly t p ≠ 0 := fun h ↦ by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : (oneDimSecondPoly t p).eval 0 = 0 := by simp [h]
    rw [eval_zero_oneDimSecondPoly, neg_mul, neg_eq_zero, mul_eq_zero] at h0
    exact h0.elim hp0 ht0
  have hsub : oneDimRootSet t p ⊆
      {α : ℝ | t.derivative.IsRoot α} ∪ {α : ℝ | (oneDimSecondPoly t p).IsRoot α} := by
    intro α hα
    exact (mem_oneDimRootSet_iff t p α |>.mp hα).2
  exact ((Polynomial.finite_setOfPred_isRoot hd_ne).union
    (Polynomial.finite_setOfPred_isRoot hq_ne)).subset hsub

/-- Every nonempty `oneDimRootSet t p` with $p \ge 1$ and $t'(0) \neq 0$ admits a least element
$\bar{\alpha}$. -/
theorem exists_isLeast_oneDimRootSet {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 ≠ 0) (hne : (oneDimRootSet t p).Nonempty) :
    ∃ αBar : ℝ, IsLeast (oneDimRootSet t p) αBar := by
  have hfin := oneDimRootSet_finite p hp ht0
  have hfin_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  refine ⟨hfin.toFinset.min' hfin_ne, ?_, ?_⟩
  · exact hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hfin_ne)
  · intro x hx
    exact Finset.min'_le hfin.toFinset x (hfin.mem_toFinset.mpr hx)

/-- Over $\mathbb{R}$, a root $\alpha$ of a polynomial $P$ has root multiplicity $1$ if and only if
$P(\alpha) = 0$ and $P'(\alpha) \neq 0$. -/
theorem rootMultiplicity_eq_one_iff_eval_zero_and_deriv_ne_zero (P : Polynomial ℝ) (α : ℝ) :
    P.rootMultiplicity α = 1 ↔ P.eval α = 0 ∧ P.derivative.eval α ≠ 0 := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hpos_iff : 1 ≤ P.rootMultiplicity α ↔ P.eval α = 0 :=
      Polynomial.rootMultiplicity_pos hP
    have htwo_iff : 2 ≤ P.rootMultiplicity α ↔ P.eval α = 0 ∧ P.derivative.eval α = 0 := by
      rw [Polynomial.le_rootMultiplicity_iff hP]
      constructor
      · rintro ⟨Q, hQ⟩
        have hev : P.eval α = 0 := by simp [hQ, sq]
        have hd : P.derivative.eval α = 0 := by
          rw [hQ, sq, mul_assoc, Polynomial.derivative_mul]
          simp
        exact ⟨hev, hd⟩
      · rintro ⟨hev, hd⟩
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hev
        have hQ_eval : Q.eval α = 0 := by
          rw [hQ, Polynomial.derivative_mul] at hd
          simpa using hd
        obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_eval
        exact ⟨R, by rw [hQ, hR, sq, mul_assoc]⟩
    constructor
    · intro hm
      have h1 : 1 ≤ P.rootMultiplicity α := by omega
      have hnot2 : ¬ (2 ≤ P.rootMultiplicity α) := by omega
      have hev := hpos_iff.mp h1
      exact ⟨hev, fun hd ↦ hnot2 (htwo_iff.mpr ⟨hev, hd⟩)⟩
    · rintro ⟨hev, hd_ne⟩
      have h1 : 1 ≤ P.rootMultiplicity α := hpos_iff.mpr hev
      have hnot2 : ¬ (2 ≤ P.rootMultiplicity α) := fun h2 ↦ hd_ne (htwo_iff.mp h2).2
      omega

/-- The stationary regularization parameter
$\sigma(\alpha) = \frac{-t'(\alpha)}{|\alpha|^{p-1}\alpha}$ solving $m_{t,\sigma}'(\alpha) = 0$
for $\alpha \neq 0$. -/
noncomputable def oneDimSigma (t : Polynomial ℝ) (p : ℕ) (α : ℝ) : ℝ :=
  -t.derivative.eval α / (|α| ^ (p - 1) * α)

/-- Definitional expansion of `oneDimSigma`. -/
lemma oneDimSigma_def (t : Polynomial ℝ) (p : ℕ) (α : ℝ) :
    oneDimSigma t p α = -t.derivative.eval α / (|α| ^ (p - 1) * α) := by
  rw [oneDimSigma]

/-- For $\alpha > 0$ and $p \ge 1$, `oneDimSigma t p α` simplifies to $-t'(\alpha) / \alpha^p$. -/
lemma oneDimSigma_of_pos {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 < α) :
    oneDimSigma t p α = -t.derivative.eval α / α ^ p := by
  rw [oneDimSigma_def, abs_of_pos hα, ← pow_succ, Nat.sub_add_cancel hp]
/-- Continuity of `oneDimSigma t p` on any subset of $(0, \infty)$ for $p \ge 1$. -/
lemma continuousOn_oneDimSigma_of_subset_Ioi {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) :
    ContinuousOn (oneDimSigma t p) s := by
  intro α hα
  have hα_pos : 0 < α := hs hα
  have hcont_at : ContinuousAt (fun x : ℝ ↦ -t.derivative.eval x / x ^ p) α :=
    t.derivative.continuous.neg.continuousAt.div (continuous_pow p).continuousAt
      (pow_ne_zero p hα_pos.ne')
  have heq : oneDimSigma t p =ᶠ[𝓝 α] fun x : ℝ ↦ -t.derivative.eval x / x ^ p := by
    filter_upwards [Ioi_mem_nhds hα_pos] with x hx
    exact oneDimSigma_of_pos hp hx
  exact (hcont_at.congr heq.symm).continuousWithinAt

/-- Derivative of `oneDimSigma t p` on $(0, \infty)$:
$\sigma'(\alpha) = \frac{-(t''(\alpha)\alpha - p t'(\alpha))}{\alpha^{p+1}}$. -/
theorem hasDerivAt_oneDimSigma_of_pos {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p) {α : ℝ}
    (hα : 0 < α) :
    HasDerivAt (oneDimSigma t p) (-(oneDimSecondPoly t p).eval α / α ^ (p + 1)) α := by
  have hpow_ne : α ^ p ≠ 0 := pow_ne_zero p hα.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ -t.derivative.eval x) (-t.derivative.derivative.eval α) α :=
    (t.derivative.hasDerivAt α).neg
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ p) ((p : ℝ) * α ^ (p - 1)) α := hasDerivAt_pow p α
  have hquot := hnum.div hden hpow_ne
  have heq : oneDimSigma t p =ᶠ[𝓝 α] fun x : ℝ ↦ -t.derivative.eval x / x ^ p := by
    filter_upwards [Ioi_mem_nhds hα] with x hx
    exact oneDimSigma_of_pos hp hx
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [eval_oneDimSecondPoly, div_eq_div_iff (pow_ne_zero 2 hpow_ne) (pow_ne_zero (p + 1) hα.ne')]
  have hp1 : α ^ p = α ^ (p - 1) * α := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hp2 : α ^ (p + 1) = α ^ (p - 1) * α * α := by rw [pow_succ, hp1]
  rw [hp2, hp1]
  ring

end CriticalPolynomials

section OptimalityConditions

/-- Exact first derivative of the univariate regularized model `regModel t.eval p σ` on
$\mathbb{R}$ when $p \ge 1$. -/
theorem hasDerivAt_regModel_poly (t : Polynomial ℝ) {p : ℕ} (hp : 1 ≤ p) (σ α : ℝ) :
    HasDerivAt (regModel t.eval p σ) (t.derivative.eval α + σ * |α| ^ (p - 1) * α) α := by
  have hreg : HasDerivAt (fun u : ℝ ↦ (σ / ((p + 1 : ℕ) : ℝ)) * ‖u‖ ^ (p + 1))
      (σ * |α| ^ (p - 1) * α) α := by
    have hf := (hasFDerivAt_regTerm (E := ℝ) hp σ α).hasDerivAt
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hf
  have hsum := (t.hasDerivAt α).add hreg
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ regModel_def t.eval p σ u)

/-- Exact derivative of $u \mapsto t'(u) + \sigma |u|^{p-1} u$ at any nonzero point $\alpha \neq 0$
for $p \ge 1$. -/
theorem hasDerivAt_regModel_firstDeriv_of_ne_zero (t : Polynomial ℝ) {p : ℕ} (hp : 1 ≤ p) (σ : ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ t.derivative.eval u + σ * |u| ^ (p - 1) * u)
      (t.derivative.derivative.eval α + (p : ℝ) * σ * |α| ^ (p - 1)) α := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) α := (hasDerivAt_id α).neg
    have h2 : HasDerivAt (fun u : ℝ ↦ (-u) ^ p) ((p : ℝ) * (-α) ^ (p - 1) * (-1)) α :=
      (hasDerivAt_pow p (-α)).comp α h1
    have hterm : HasDerivAt (fun u : ℝ ↦ -((-u) ^ p)) ((p : ℝ) * (-α) ^ (p - 1)) α := by
      have hneg2 : HasDerivAt (fun u : ℝ ↦ -((-u) ^ p)) (-((p : ℝ) * (-α) ^ (p - 1) * (-1))) α :=
        h2.neg
      exact hneg2.congr_deriv (by ring)
    have hmul : HasDerivAt (fun u : ℝ ↦ t.derivative.eval u + σ * (-((-u) ^ p)))
        (t.derivative.derivative.eval α + (p : ℝ) * σ * |α| ^ (p - 1)) α :=
      ((t.derivative.hasDerivAt α).add (hterm.const_mul σ)).congr_deriv
        (by rw [abs_of_neg hneg]; ring)
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with u hu
    have hup : (-u) ^ p = (-u) ^ (p - 1) * (-u) := by rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [abs_of_neg hu, hup]
    ring
  · have hterm : HasDerivAt (fun u : ℝ ↦ u ^ p) ((p : ℝ) * α ^ (p - 1)) α := hasDerivAt_pow p α
    have hmul : HasDerivAt (fun u : ℝ ↦ t.derivative.eval u + σ * u ^ p)
        (t.derivative.derivative.eval α + (p : ℝ) * σ * |α| ^ (p - 1)) α :=
      ((t.derivative.hasDerivAt α).add (hterm.const_mul σ)).congr_deriv
        (by rw [abs_of_pos hpos]; ring)
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with u hu
    have hup : u ^ p = u ^ (p - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [abs_of_pos hu, hup]
    ring

/-- First-order necessary optimality condition $t'(\alpha) + \sigma |\alpha|^{p-1}\alpha = 0$
for any local minimizer of `regModel t.eval p σ` when $p \ge 1$. -/
theorem oneDim_first_order_necessary {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p) {σ α : ℝ}
    (hmin : IsLocalMin (regModel t.eval p σ) α) :
    t.derivative.eval α + σ * |α| ^ (p - 1) * α = 0 :=
  hmin.hasDerivAt_eq_zero (hasDerivAt_regModel_poly t hp σ α)

/-- When $t'(0) \neq 0$ and $p \ge 1$, $0$ is never a local minimizer of `regModel t.eval p σ`. -/
theorem oneDim_ne_zero_of_isLocalMin {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 ≠ 0) {σ α : ℝ}
    (hmin : IsLocalMin (regModel t.eval p σ) α) : α ≠ 0 := by
  rintro rfl
  have hfo := oneDim_first_order_necessary hp hmin
  simp only [mul_zero, add_zero] at hfo
  exact ht0 hfo

/-- Second-order necessary optimality conditions for a nonzero local minimizer $\alpha \neq 0$ of
`regModel t.eval p σ` ($p \ge 1$):
$t'(\alpha) + \sigma |\alpha|^{p-1}\alpha = 0$ and
$t''(\alpha) + p \sigma |\alpha|^{p-1} \ge 0$. -/
theorem oneDim_second_order_necessary_m {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p) {σ α : ℝ}
    (hα : α ≠ 0) (hmin : IsLocalMin (regModel t.eval p σ) α) :
    t.derivative.eval α + σ * |α| ^ (p - 1) * α = 0 ∧
      0 ≤ t.derivative.derivative.eval α + (p : ℝ) * σ * |α| ^ (p - 1) := by
  have hfo := oneDim_first_order_necessary hp hmin
  refine ⟨hfo, ?_⟩
  by_contra hneg
  push Not at hneg
  let m₁ : ℝ → ℝ := fun u ↦ t.derivative.eval u + σ * |u| ^ (p - 1) * u
  have hm₁_zero : m₁ α = 0 := hfo
  have hm₁_deriv := hasDerivAt_regModel_firstDeriv_of_ne_zero t hp σ hα
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hm₁_deriv).mono_left (nhdsGT_le_nhdsNE α)
  have hev_neg : ∀ᶠ u in 𝓝[>] α, m₁ u < 0 := by
    filter_upwards [hslope.eventually (eventually_lt_nhds hneg), self_mem_nhdsWithin] with u hu hgt
    rw [slope_def_field, hfo, sub_zero] at hu
    have hpos : 0 < u - α := sub_pos.mpr hgt
    change m₁ u < 0
    exact (div_neg_iff.mp hu).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
  obtain ⟨b, hb_gt, hb_neg⟩ := (nhdsGT_basis α).eventually_iff.mp hev_neg
  have hanti : StrictAntiOn (regModel t.eval p σ) (Set.Icc α ((α + b) / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc α ((α + b) / 2))
      (fun u _ ↦ (hasDerivAt_regModel_poly t hp σ u).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_regModel_poly t hp σ u).deriv]
    exact hb_neg ⟨hu.1, by linarith [hu.2]⟩
  obtain ⟨δ, hδ_pos, hδ_min⟩ := Metric.eventually_nhds_iff.mp hmin
  set u := min ((α + b) / 2) (α + δ / 2)
  have hu_gt : α < u := lt_min (by linarith) (by linarith)
  have hu_dist : dist u α < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
    linarith [min_le_right ((α + b) / 2) (α + δ / 2)]
  have hlt : regModel t.eval p σ u < regModel t.eval p σ α :=
    hanti ⟨le_rfl, by linarith⟩ ⟨hu_gt.le, min_le_left _ _⟩ hu_gt
  linarith [hδ_min hu_dist]

/-- Algebraic equivalence between the $(\alpha, \sigma)$-form and the $\sigma$-eliminated form of
the univariate necessary optimality system for $\alpha \neq 0$. -/
theorem oneDim_necessary_m_iff_t {t : Polynomial ℝ} (p : ℕ) (σ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    (t.derivative.eval α + σ * |α| ^ (p - 1) * α = 0 ∧
      0 ≤ t.derivative.derivative.eval α + (p : ℝ) * σ * |α| ^ (p - 1) ∧
      0 ≤ σ) ↔
    (σ = oneDimSigma t p α ∧
      0 ≤ t.derivative.derivative.eval α + (p : ℝ) * (-t.derivative.eval α / α) ∧
      0 ≤ -t.derivative.eval α / α) := by
  have habs_pos : 0 < |α| ^ (p - 1) := pow_pos (abs_pos.mpr hα) (p - 1)
  have habs_ne : |α| ^ (p - 1) ≠ 0 := habs_pos.ne'
  have hden_ne : |α| ^ (p - 1) * α ≠ 0 := mul_ne_zero habs_ne hα
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hσ : σ = oneDimSigma t p α := by
      rw [oneDimSigma_def, eq_div_iff hden_ne]
      linarith
    have hprod : σ * |α| ^ (p - 1) = -t.derivative.eval α / α := by
      rw [hσ, oneDimSigma_def]
      field_simp [habs_ne, hα]
    refine ⟨hσ, ?_, ?_⟩
    · rw [← hprod]; linarith
    · rw [← hprod]; exact mul_nonneg h3 habs_pos.le
  · rintro ⟨hσ, h2, h3⟩
    have hprod : σ * |α| ^ (p - 1) = -t.derivative.eval α / α := by
      rw [hσ, oneDimSigma_def]
      field_simp [habs_ne, hα]
    refine ⟨?_, ?_, ?_⟩
    · rw [hprod]; field_simp [hα]; ring
    · rw [show (p : ℝ) * σ * |α| ^ (p - 1) = (p : ℝ) * (σ * |α| ^ (p - 1)) by ring, hprod]
      exact h2
    · rw [hσ, oneDimSigma_def,
        show -t.derivative.eval α / (|α| ^ (p - 1) * α) =
          (-t.derivative.eval α / α) / |α| ^ (p - 1) by field_simp [habs_ne, hα]]
      exact div_nonneg h3 habs_pos.le

/-- Eliminating $\sigma \ge 0$ from the univariate necessary optimality conditions when
$t'(0) \neq 0$ and $p \ge 1$. -/
theorem oneDim_necessary_system_t {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 ≠ 0) {σ α : ℝ} (hσ : 0 ≤ σ)
    (hmin : IsLocalMin (regModel t.eval p σ) α) :
    α ≠ 0 ∧ σ = oneDimSigma t p α ∧
      0 ≤ t.derivative.derivative.eval α + (p : ℝ) * (-t.derivative.eval α / α) ∧
      0 ≤ -t.derivative.eval α / α := by
  have hα : α ≠ 0 := oneDim_ne_zero_of_isLocalMin hp ht0 hmin
  obtain ⟨h1, h2⟩ := oneDim_second_order_necessary_m hp hα hmin
  obtain ⟨hσ_eq, ht2, ht1⟩ := (oneDim_necessary_m_iff_t p σ hα).mp ⟨h1, h2, hσ⟩
  exact ⟨hα, hσ_eq, ht2, ht1⟩

/-- Every positive regularized minimizer $\alpha > 0$ of $t$ ($p \ge 1$) satisfies the polynomial
inequalities $-t'(\alpha) \ge 0$ and $t''(\alpha)\alpha - p t'(\alpha) \ge 0$. -/
theorem oneDim_pos_isRegMinimizer_necessary {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p) {α : ℝ}
    (hα : 0 < α) (hreg : IsRegMinimizer t.eval p α) :
    0 ≤ -t.derivative.eval α ∧ 0 ≤ (oneDimSecondPoly t p).eval α := by
  rw [isRegMinimizer_iff] at hreg
  rcases hreg with ⟨σ, hσ, hmin⟩
  obtain ⟨h1, h2⟩ := oneDim_second_order_necessary_m hp hα.ne' hmin
  obtain ⟨_, ht2, ht1⟩ := (oneDim_necessary_m_iff_t p σ hα.ne').mp ⟨h1, h2, hσ⟩
  refine ⟨?_, ?_⟩
  · have hmul := mul_nonneg ht1 hα.le
    rwa [div_mul_cancel₀ _ hα.ne'] at hmul
  · rw [eval_oneDimSecondPoly]
    have hmul := mul_nonneg ht2 hα.le
    have hrew : (t.derivative.derivative.eval α + (p : ℝ) * (-t.derivative.eval α / α)) * α =
        t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α := by
      field_simp [hα.ne']; ring
    rwa [hrew] at hmul

/-- Second-order sufficient condition on $(0, \infty)$: if $\alpha > 0$, $t'(\alpha) < 0$, and
$t''(\alpha)\alpha - p t'(\alpha) > 0$, then $\sigma(\alpha) > 0$ and $\alpha$ is a local minimizer
of `regModel t.eval p (oneDimSigma t p α)`. -/
theorem oneDim_pos_strict_sufficient {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p) {α : ℝ}
    (hα : 0 < α) (hd_neg : t.derivative.eval α < 0)
    (hq_pos : 0 < (oneDimSecondPoly t p).eval α) :
    0 < oneDimSigma t p α ∧ IsLocalMin (regModel t.eval p (oneDimSigma t p α)) α := by
  let σ := oneDimSigma t p α
  have hσ_eq : σ = -t.derivative.eval α / α ^ p := oneDimSigma_of_pos hp hα
  have hσ_pos : 0 < σ := by
    rw [hσ_eq]; exact div_pos (neg_pos.mpr hd_neg) (pow_pos hα p)
  refine ⟨hσ_pos, ?_⟩
  have hderiv_fn : ∀ u : ℝ, deriv (regModel t.eval p σ) u =
      t.derivative.eval u + σ * |u| ^ (p - 1) * u :=
    fun u ↦ (hasDerivAt_regModel_poly t hp σ u).deriv
  have hd_at_α : deriv (regModel t.eval p σ) α = 0 := by
    rw [hderiv_fn α, hσ_eq, abs_of_pos hα, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp,
      div_mul_cancel₀ _ (pow_ne_zero p hα.ne'), add_neg_cancel]
  have hdd_at_α : 0 < deriv (deriv (regModel t.eval p σ)) α := by
    have heq_d : deriv (regModel t.eval p σ) =
        fun u ↦ t.derivative.eval u + σ * |u| ^ (p - 1) * u := funext hderiv_fn
    rw [heq_d, (hasDerivAt_regModel_firstDeriv_of_ne_zero t hp σ hα.ne').deriv]
    have hrew : t.derivative.derivative.eval α + (p : ℝ) * σ * |α| ^ (p - 1) =
        (oneDimSecondPoly t p).eval α / α := by
      rw [eval_oneDimSecondPoly, hσ_eq, abs_of_pos hα]
      have hpow1 : α ^ p = α ^ (p - 1) * α := by rw [← pow_succ, Nat.sub_add_cancel hp]
      rw [hpow1]
      have hαp1_ne : α ^ (p - 1) ≠ 0 := pow_ne_zero (p - 1) hα.ne'
      field_simp [hα.ne', hαp1_ne]
      ring
    rw [hrew]
    exact div_pos hq_pos hα
  exact isLocalMin_of_deriv_deriv_pos hdd_at_α hd_at_α
    (hasDerivAt_regModel_poly t hp σ α).continuousAt

end OptimalityConditions

section TaylorAndPersistenceBridge

private lemma contDiff_poly_eval (t : Polynomial ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n t.eval := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    t.contDiff_aeval (𝕜 := ℝ) n

private lemma fderiv_poly_eval_apply (t : Polynomial ℝ) (x u : ℝ) :
    fderiv ℝ t.eval x u = u * t.derivative.eval x := by
  rw [t.fderiv, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, smul_eq_mul]

/-- Every univariate polynomial `t` of degree at most `p` coincides identically with its `p`-th
order Taylor polynomial `Optimization.highOrderTaylorPoly t.eval p 0` anchored at `0`. -/
theorem oneDim_poly_eq_highOrderTaylorPoly (t : Polynomial ℝ) {p : ℕ} (ht : t.natDegree ≤ p) :
    ∀ s : ℝ, t.eval s = Optimization.highOrderTaylorPoly t.eval p 0 s := by
  induction p generalizing t with
  | zero =>
    intro s
    have h0 : t.natDegree = 0 := Nat.eq_zero_of_le_zero ht
    rw [Optimization.highOrderTaylorPoly_zero, Polynomial.eq_C_of_natDegree_eq_zero h0]
    simp
  | succ p ih =>
    have hd_deg : t.derivative.natDegree ≤ p := by rw [Polynomial.natDegree_derivative]; omega
    have hcd : ContDiff ℝ ((p + 1 : ℕ) : WithTop ℕ∞) t.eval := contDiff_poly_eval t _
    have hdiff_rhs :
        Differentiable ℝ (fun y ↦ Optimization.highOrderTaylorPoly t.eval (p + 1) 0 y) :=
      fun x ↦
        (Optimization.hasFDerivAt_highOrderTaylorPoly (hcd.contDiffAt (x := 0)) x).differentiableAt
    have heq_fn : t.eval = fun y ↦ Optimization.highOrderTaylorPoly t.eval (p + 1) 0 y := by
      refine eq_of_fderiv_eq t.differentiable hdiff_rhs (fun x ↦ ?_) 0
        (Optimization.highOrderTaylorPoly_self t.eval (p + 1) 0).symm
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hrhs : fderiv ℝ (fun y ↦ Optimization.highOrderTaylorPoly t.eval (p + 1) 0 y) x u =
          Optimization.highOrderTaylorPoly (fun y ↦ fderiv ℝ t.eval y u) p 0 x := by
        simpa using Optimization.fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv
          (Nat.succ_pos p) hcd x u
      have hfderiv_u : (fun y : ℝ ↦ fderiv ℝ t.eval y u) = fun y ↦ u • t.derivative.eval y :=
        funext fun y ↦ by rw [fderiv_poly_eval_apply, smul_eq_mul]
      rw [fderiv_poly_eval_apply, hrhs, hfderiv_u,
        Optimization.highOrderTaylorPoly_const_smul
          ((contDiff_poly_eval t.derivative _).contDiffAt (x := 0)) u x,
        ← ih t.derivative hd_deg x]
    exact congrFun heq_fn

/-- Any persistent minimizer curve of a univariate polynomial `t` of degree at most `p` with
$t'(0) \neq 0$ converges to $0$ as $\sigma \to \infty$. -/
theorem tendsto_zero_of_isPersistent_poly {t : Polynomial ℝ} {p : ℕ} (ht : t.natDegree ≤ p)
    (ht0 : t.derivative.eval 0 ≠ 0) {γ : MinimizerCurve t.eval p} (hpers : γ.IsPersistent) :
    Tendsto γ.curve atTop (𝓝 0) := by
  have hf0 : fderiv ℝ t.eval 0 ≠ 0 := by
    intro h
    have h1 : fderiv ℝ t.eval 0 1 = 0 := by rw [h]; simp
    rw [fderiv_poly_eval_apply, one_mul] at h1
    exact ht0 h1
  have htfae := persistent_minimizers_local_of_taylorPoly
    ((contDiff_poly_eval t _).contDiffAt (x := 0))
    (oneDim_poly_eq_highOrderTaylorPoly t ht) hf0 γ
  have himp : γ.IsPersistent ↔ γ.IsPersistent ∧ Tendsto γ.curve atTop (𝓝 0) :=
    htfae.out 1 2 rfl rfl
  exact (himp.mp hpers).2

/-- When $t$ has degree at most $p$ and $t'(0) < 0$, every persistent regularized minimizer of $t$
is strictly positive. -/
theorem pos_of_isPersistentRegMinimizer {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) (ht0 : t.derivative.eval 0 < 0) {α : ℝ}
    (hpers : IsPersistentRegMinimizer t.eval p α) : 0 < α := by
  by_contra hle0
  push Not at hle0
  rw [isPersistentRegMinimizer_iff] at hpers
  rcases hpers with ⟨γ, _, hγ_pers, σ₀, hσ₀, rfl⟩
  have hev_neg : ∀ᶠ x in 𝓝 (0 : ℝ), t.derivative.eval x < 0 :=
    t.derivative.continuousAt.eventually (eventually_lt_nhds ht0)
  obtain ⟨β, hβ_pos, hβ_lt⟩ := Metric.eventually_nhds_iff.mp hev_neg
  have hno_reg : ∀ x ∈ Set.Ioc (-β / 2) 0, ¬ IsRegMinimizer t.eval p x := by
    intro x hx hreg
    rw [isRegMinimizer_iff] at hreg
    rcases hreg with ⟨σ, hσ, hmin⟩
    obtain ⟨hx_ne, _, _, hfo⟩ := oneDim_necessary_system_t hp ht0.ne hσ hmin
    have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx_ne
    have hdist : dist x 0 < β := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hx_neg]
      linarith [hx.1]
    have hquot_neg : -t.derivative.eval x / x < 0 :=
      div_neg_of_pos_of_neg (neg_pos.mpr (hβ_lt hdist)) hx_neg
    linarith
  have hα_lt : γ.curve σ₀ ≤ -β / 2 := by
    by_contra hgt
    push Not at hgt
    exact hno_reg (γ.curve σ₀) ⟨hgt, hle0⟩ (image_subset_isRegMinimizer γ σ₀ hσ₀)
  have htend := tendsto_zero_of_isPersistent_poly ht ht0.ne hγ_pers
  rw [MinimizerCurve.isPersistent_iff] at hγ_pers
  rcases hγ_pers with ⟨c, hc⟩
  rw [MinimizerCurve.isCPersistent_iff] at hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (by linarith : -β / 4 < 0)))
  set σ₁ := max M (max c σ₀) + 1
  have hσ₁_mem : σ₁ ∈ γ.domain := hc.2 (by
    change c < max M (max c σ₀) + 1
    linarith [le_trans (le_max_left c σ₀) (le_max_right M (max c σ₀))])
  have hσ₀_le_σ₁ : σ₀ ≤ σ₁ := by
    change σ₀ ≤ max M (max c σ₀) + 1
    linarith [le_trans (le_max_right c σ₀) (le_max_right M (max c σ₀))]
  have hσ₁_val : -β / 4 < γ.curve σ₁ := hM σ₁ (by linarith [le_max_left M (max c σ₀)])
  have hIcc_sub : Set.Icc σ₀ σ₁ ⊆ γ.domain := γ.ordConnected.out hσ₀ hσ₁_mem
  have hivt : -β / 3 ∈ γ.curve '' Set.Icc σ₀ σ₁ :=
    intermediate_value_Icc hσ₀_le_σ₁ (γ.continuousOn.mono hIcc_sub) ⟨by linarith, by linarith⟩
  rcases hivt with ⟨σ_mid, hσ_mid, hval_mid⟩
  exact hno_reg (-β / 3) ⟨by linarith, by linarith⟩
    (hval_mid ▸ image_subset_isRegMinimizer γ σ_mid (hIcc_sub hσ_mid))

/-- Barrier principle on $(0, \infty)$: if $b > 0$ is not a regularized minimizer of $t$, then no
point $\alpha \ge b$ can be a persistent regularized minimizer of $t$. -/
theorem not_isPersistentRegMinimizer_of_not_isRegMinimizer_pos {t : Polynomial ℝ} {p : ℕ}
    (ht : t.natDegree ≤ p) (ht0 : t.derivative.eval 0 ≠ 0) {b : ℝ} (hb : 0 < b)
    (hnot : ¬ IsRegMinimizer t.eval p b) {α : ℝ} (hα : b ≤ α) :
    ¬ IsPersistentRegMinimizer t.eval p α := by
  intro hpers
  rw [isPersistentRegMinimizer_iff] at hpers
  rcases hpers with ⟨γ, _, hγ_pers, σ₀, hσ₀, rfl⟩
  have htend := tendsto_zero_of_isPersistent_poly ht ht0 hγ_pers
  rw [MinimizerCurve.isPersistent_iff] at hγ_pers
  rcases hγ_pers with ⟨c, hc⟩
  rw [MinimizerCurve.isCPersistent_iff] at hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hb))
  set σ₁ := max M (max c σ₀) + 1
  have hσ₁_mem : σ₁ ∈ γ.domain := hc.2 (by
    change c < max M (max c σ₀) + 1
    linarith [le_trans (le_max_left c σ₀) (le_max_right M (max c σ₀))])
  have hσ₀_le_σ₁ : σ₀ ≤ σ₁ := by
    change σ₀ ≤ max M (max c σ₀) + 1
    linarith [le_trans (le_max_right c σ₀) (le_max_right M (max c σ₀))]
  have hσ₁_lt : γ.curve σ₁ < b := hM σ₁ (by linarith [le_max_left M (max c σ₀)])
  have hIcc_sub : Set.Icc σ₀ σ₁ ⊆ γ.domain := γ.ordConnected.out hσ₀ hσ₁_mem
  have hivt : b ∈ γ.curve '' Set.Icc σ₀ σ₁ :=
    intermediate_value_Icc' hσ₀_le_σ₁ (γ.continuousOn.mono hIcc_sub) ⟨hσ₁_lt.le, hα⟩
  rcases hivt with ⟨σ_mid, hσ_mid, hval_mid⟩
  exact hnot (hval_mid ▸ image_subset_isRegMinimizer γ σ_mid (hIcc_sub hσ_mid))

end TaylorAndPersistenceBridge

section InverseCurveAndMainTheorem

/-- Right-hand limit $\lim_{\alpha \to 0^+} \sigma(\alpha) = +\infty$ when $p \ge 1$ and
$t'(0) < 0$. -/
theorem tendsto_oneDimSigma_nhdsGT_zero_atTop {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 < 0) :
    Tendsto (oneDimSigma t p) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  let c₀ := -t.derivative.eval 0 / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hev_num : ∀ᶠ α in 𝓝 (0 : ℝ), c₀ < -t.derivative.eval α :=
    t.derivative.continuous.neg.continuousAt.eventually (Ioi_mem_nhds (by dsimp [c₀]; linarith))
  obtain ⟨δ, hδ_pos, hδ_num⟩ := Metric.eventually_nhds_iff.mp hev_num
  set M := max B 1 + 1
  have hM_pos : 1 < M := by linarith [le_max_right B 1]
  set r := min δ (min 1 (c₀ / M))
  have hr_pos : 0 < r := lt_min hδ_pos (lt_min one_pos (div_pos hc₀_pos (by linarith)))
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with α hα
  rw [oneDimSigma_of_pos hp hα.1]
  have hα_lt_δ : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact lt_of_lt_of_le hα.2 (min_le_left _ _)
  have hnum_gt : c₀ < -t.derivative.eval α := hδ_num hα_lt_δ
  have hα_le_one : α ≤ 1 := le_trans hα.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hα_lt_cm : α < c₀ / M :=
    lt_of_lt_of_le hα.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hpow_le : α ^ p ≤ α := by
    calc α ^ p ≤ α ^ 1 := pow_le_pow_of_le_one hα.1.le hα_le_one hp
      _ = α := pow_one α
  have hpow_pos : 0 < α ^ p := pow_pos hα.1 p
  calc B ≤ M := by linarith [le_max_left B 1]
    _ = c₀ / (c₀ / M) := by field_simp [hc₀_pos.ne']
    _ ≤ c₀ / α := div_le_div_of_nonneg_left hc₀_pos.le hα.1 hα_lt_cm.le
    _ ≤ c₀ / α ^ p := div_le_div_of_nonneg_left hc₀_pos.le hpow_pos hpow_le
    _ ≤ -t.derivative.eval α / α ^ p := div_le_div_of_nonneg_right hnum_gt.le hpow_pos.le

/-- Limit at infinity $\lim_{\alpha \to \infty} \sigma(\alpha) = 0$ when $p \ge 1$ and
$\deg(t) \le p$. -/
theorem tendsto_oneDimSigma_atTop_zero {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) :
    Tendsto (oneDimSigma t p) atTop (𝓝 0) := by
  let P := -t.derivative
  have hP_lt : P.natDegree < p := by
    dsimp [P]
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_derivative]
    omega
  have hsum_tend : Tendsto
      (fun α : ℝ ↦ ∑ i ∈ Finset.range p, P.coeff i * (α ^ (p - i))⁻¹) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ Finset.range p, (0 : ℝ) by simp]
    refine tendsto_finsetSum (Finset.range p) fun i hi ↦ ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    have hpi_ne : p - i ≠ 0 := by omega
    have hinv : Tendsto (fun α : ℝ ↦ (α ^ (p - i))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hpi_ne)
    simpa using hinv.const_mul (P.coeff i)
  refine hsum_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [oneDimSigma_of_pos hp hα]
  have heval : -t.derivative.eval α = ∑ i ∈ Finset.range p, P.coeff i * α ^ i := by
    rw [← Polynomial.eval_neg]
    exact Polynomial.eval_eq_sum_range' hP_lt α
  rw [heval, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ p := (Finset.mem_range.mp hi).le
  have hpow_split : α ^ p = α ^ i * α ^ (p - i) := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
  rw [hpow_split]
  have hαi_ne : α ^ i ≠ 0 := pow_ne_zero i hα.ne'
  have hαpi_ne : α ^ (p - i) ≠ 0 := pow_ne_zero (p - i) hα.ne'
  field_simp [hαi_ne, hαpi_ne]

private lemma strict_signs_before_root {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 < 0) {α : ℝ} (hα : 0 < α)
    (hno_root : ∀ x ∈ Set.Ioo 0 α, x ∉ oneDimRootSet t p)
    (hα_not_root : α ∉ oneDimRootSet t p) :
    t.derivative.eval α < 0 ∧ 0 < (oneDimSecondPoly t p).eval α := by
  have hnot_mem : ∀ x ∈ Set.Ioc 0 α, x ∉ oneDimRootSet t p := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hα_not_root
    · exact hno_root x ⟨hx.1, hlt⟩
  refine ⟨?_, ?_⟩
  · by_contra hd_nonneg
    push Not at hd_nonneg
    have hivt : (0 : ℝ) ∈ t.derivative.eval '' Set.Icc 0 α :=
      intermediate_value_Icc hα.le t.derivative.continuousOn ⟨ht0.le, hd_nonneg⟩
    rcases hivt with ⟨c, hc, hc0⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; linarith
    exact hnot_mem c ⟨hc_pos, hc.2⟩ ⟨hc_pos, Or.inl hc0⟩
  · by_contra hq_nonpos
    push Not at hq_nonpos
    have hq0 : 0 < (oneDimSecondPoly t p).eval 0 := by
      rw [eval_zero_oneDimSecondPoly]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hivt : (0 : ℝ) ∈ (oneDimSecondPoly t p).eval '' Set.Icc 0 α :=
      intermediate_value_Icc' hα.le (oneDimSecondPoly t p).continuousOn ⟨hq_nonpos, hq0.le⟩
    rcases hivt with ⟨c, hc, hc0⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; linarith
    exact hnot_mem c ⟨hc_pos, hc.2⟩ ⟨hc_pos, Or.inr hc0⟩

private lemma exists_Ioo_eval_neg_of_pos_on_Ioo_of_simple_root (P : Polynomial ℝ) {αBar : ℝ}
    (hαBar : 0 < αBar) (hpos : ∀ α ∈ Set.Ioo 0 αBar, 0 < P.eval α)
    (hroot : P.eval αBar = 0) (hsimple : P.derivative.eval αBar ≠ 0) :
    ∃ β > 0, ∀ α ∈ Set.Ioo αBar (αBar + β), P.eval α < 0 := by
  have hslope_lt : Tendsto (slope P.eval αBar) (𝓝[<] αBar) (𝓝 (P.derivative.eval αBar)) :=
    (hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt αBar)).mono_left (nhdsLT_le_nhdsNE αBar)
  have hderiv_le : P.derivative.eval αBar ≤ 0 := by
    refine le_of_tendsto hslope_lt ?_
    filter_upwards [Ioo_mem_nhdsLT hαBar] with α hα
    rw [slope_def_field, hroot, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos α hα).le (by linarith [hα.2])
  have hderiv_neg : P.derivative.eval αBar < 0 := lt_of_le_of_ne hderiv_le hsimple
  have hslope_gt : Tendsto (slope P.eval αBar) (𝓝[>] αBar) (𝓝 (P.derivative.eval αBar)) :=
    (hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt αBar)).mono_left (nhdsGT_le_nhdsNE αBar)
  have hev : ∀ᶠ α in 𝓝[>] αBar, P.eval α < 0 := by
    filter_upwards [hslope_gt.eventually (eventually_lt_nhds hderiv_neg), self_mem_nhdsWithin]
      with α hlt hgt
    rw [slope_def_field, hroot, sub_zero] at hlt
    have hsub_pos : 0 < α - αBar := sub_pos.mpr hgt
    exact (div_neg_iff.mp hlt).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
  obtain ⟨b, hb_gt, hb_neg⟩ := (nhdsGT_basis αBar).eventually_iff.mp hev
  exact ⟨b - αBar, sub_pos.mpr hb_gt, fun α hα ↦ hb_neg ⟨hα.1, by linarith [hα.2]⟩⟩

/-- Strict antitonicity of `oneDimSigma t p` on $(0, \bar{\alpha}]$ whenever $\bar{\alpha} > 0$
and no element of `oneDimRootSet t p` lies strictly below $\bar{\alpha}$. -/
theorem strictAntiOn_oneDimSigma_Ioc {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 < 0) {αBar : ℝ} (hαBar : 0 < αBar)
    (hno_root : ∀ α ∈ Set.Ioo 0 αBar, α ∉ oneDimRootSet t p) :
    StrictAntiOn (oneDimSigma t p) (Set.Ioc 0 αBar) := by
  let _ := hαBar
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 αBar)
    (continuousOn_oneDimSigma_of_subset_Ioi hp fun _ hx ↦ hx.1) ?_
  intro α hα
  rw [interior_Ioc] at hα
  obtain ⟨_, hq_pos⟩ := strict_signs_before_root hp ht0 hα.1
    (fun x hx ↦ hno_root x ⟨hx.1, hx.2.trans hα.2⟩) (hno_root α hα)
  rw [(hasDerivAt_oneDimSigma_of_pos hp hα.1).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hq_pos) (pow_pos hα.1 (p + 1))

private lemma exists_orderIso_inv_minimizerCurve {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    {S : Set ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hS_pos : S ⊆ Set.Ioi 0) (hS_ord : S.OrdConnected)
    (hsigns : ∀ α ∈ S, t.derivative.eval α < 0 ∧ 0 < (oneDimSecondPoly t p).eval α)
    (hanti : StrictAntiOn (oneDimSigma t p) S)
    (hgt : ∀ α ∈ S, c₀ < oneDimSigma t p α)
    (hsurj : ∀ y : ℝ, c₀ < y → ∃ α ∈ S, oneDimSigma t p α = y) :
    ∃ γ : MinimizerCurve t.eval p,
      γ.domain = Set.Ioi c₀ ∧
      γ.IsCPersistent c₀ ∧
      (∀ σ ∈ γ.domain, γ.curve σ ∈ S ∧ oneDimSigma t p (γ.curve σ) = σ) ∧
      (∀ α ∈ S, oneDimSigma t p α ∈ γ.domain ∧ γ.curve (oneDimSigma t p α) = α) := by
  have : Fact S.OrdConnected := ⟨hS_ord⟩
  have hmono_neg : StrictMonoOn (fun α : ℝ ↦ -oneDimSigma t p α) S :=
    fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy)
  let fIso : S → Set.Iio (-c₀) := fun x ↦ ⟨-oneDimSigma t p x.1, neg_lt_neg (hgt x.1 x.2)⟩
  have hf_bij : Function.Bijective fIso := by
    refine ⟨fun x y h ↦ Subtype.ext (hmono_neg.injOn x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨α, hαS, hαy⟩ := hsurj (-y) (by change y < -c₀ at hy; linarith)
    exact ⟨⟨α, hαS⟩, Subtype.ext (by dsimp [fIso]; linarith)⟩
  let e : S ≃o Set.Iio (-c₀) :=
    { toEquiv := Equiv.ofBijective fIso hf_bij
      map_rel_iff' := fun {a b} ↦ hmono_neg.le_iff_le a.2 b.2 }
  let negMap : Set.Ioi c₀ → Set.Iio (-c₀) :=
    fun s ↦ ⟨-s.1, neg_lt_neg (Set.mem_Ioi.mp s.2)⟩
  have hneg_cont : Continuous negMap :=
    continuous_induced_rng.mpr continuous_subtype_val.neg
  let ψSub : Set.Ioi c₀ → ℝ := fun s ↦ (e.symm (negMap s)).1
  have hψSub_cont : Continuous ψSub :=
    continuous_subtype_val.comp (e.symm.continuous.comp hneg_cont)
  let ψ : ℝ → ℝ := fun σ ↦ if h : σ ∈ Set.Ioi c₀ then ψSub ⟨σ, h⟩ else 0
  have hψ_cont : ContinuousOn ψ (Set.Ioi c₀) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrest : (Set.Ioi c₀).domRestrict ψ = ψSub := by
      ext ⟨σ, hσ⟩
      exact dite_eq_left hσ
    rwa [hrest]
  have hψ_mem_eq : ∀ σ (hσ : σ ∈ Set.Ioi c₀),
      ψ σ ∈ S ∧ oneDimSigma t p (ψ σ) = σ := by
    intro σ hσ
    have hval : ψ σ = (e.symm (negMap ⟨σ, hσ⟩)).1 := dite_eq_left hσ
    have hmem : ψ σ ∈ S := by rw [hval]; exact (e.symm (negMap ⟨σ, hσ⟩)).2
    have happ := congrArg Subtype.val (e.apply_symm_apply (negMap ⟨σ, hσ⟩))
    change -oneDimSigma t p (e.symm (negMap ⟨σ, hσ⟩)).1 = -σ at happ
    rw [← hval] at happ
    exact ⟨hmem, neg_inj.mp happ⟩
  let γ : MinimizerCurve t.eval p :=
    { domain := Set.Ioi c₀
      curve := ψ
      nonempty := ⟨c₀ + 1, by simp⟩
      subset_nonneg := fun σ hσ ↦ hc₀.trans (Set.mem_Ioi.mp hσ).le
      ordConnected := Set.ordConnected_Ioi
      continuousOn := hψ_cont
      isLocalMin := fun σ hσ ↦ by
        obtain ⟨hmem, hσ_eq⟩ := hψ_mem_eq σ hσ
        have hmin := (oneDim_pos_strict_sufficient hp (hS_pos hmem)
          (hsigns (ψ σ) hmem).1 (hsigns (ψ σ) hmem).2).2
        rwa [hσ_eq] at hmin }
  refine ⟨γ, rfl, (MinimizerCurve.isCPersistent_iff γ c₀).mpr ⟨hc₀, Subset.rfl⟩, hψ_mem_eq, ?_⟩
  intro α hα
  have hσ_mem : oneDimSigma t p α ∈ Set.Ioi c₀ := hgt α hα
  refine ⟨hσ_mem, ?_⟩
  have hval : ψ (oneDimSigma t p α) = (e.symm (negMap ⟨oneDimSigma t p α, hσ_mem⟩)).1 :=
    dite_eq_left hσ_mem
  have heq_sub : negMap ⟨oneDimSigma t p α, hσ_mem⟩ = e ⟨α, hα⟩ := Subtype.ext rfl
  change ψ (oneDimSigma t p α) = α
  rw [hval, heq_sub, OrderIso.symm_apply_apply]

/-- Construction of the continuous persistent minimizer curve
$\psi \colon (\sigma(\bar{\alpha}), \infty) \to (0, \bar{\alpha})$ inverting `oneDimSigma t p` on
$(0, \bar{\alpha})$. -/
theorem exists_minimizerCurve_Ioo_of_no_root {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht0 : t.derivative.eval 0 < 0) {αBar : ℝ} (hαBar : 0 < αBar)
    (hno_root : ∀ α ∈ Set.Ioo 0 αBar, α ∉ oneDimRootSet t p) :
    0 ≤ oneDimSigma t p αBar ∧
      ∃ γ : MinimizerCurve t.eval p,
        γ.domain = Set.Ioi (oneDimSigma t p αBar) ∧
        γ.IsCPersistent (oneDimSigma t p αBar) ∧
        (∀ σ ∈ γ.domain, γ.curve σ ∈ Set.Ioo 0 αBar ∧ oneDimSigma t p (γ.curve σ) = σ) ∧
        (∀ α ∈ Set.Ioo 0 αBar, oneDimSigma t p α ∈ γ.domain ∧
          γ.curve (oneDimSigma t p α) = α) := by
  let c₀ := oneDimSigma t p αBar
  have hanti_Ioc := strictAntiOn_oneDimSigma_Ioc hp ht0 hαBar hno_root
  have hsigns : ∀ α ∈ Set.Ioo 0 αBar,
      t.derivative.eval α < 0 ∧ 0 < (oneDimSecondPoly t p).eval α :=
    fun α hα ↦ strict_signs_before_root hp ht0 hα.1
      (fun x hx ↦ hno_root x ⟨hx.1, hx.2.trans hα.2⟩) (hno_root α hα)
  have hc₀_nonneg : 0 ≤ c₀ := by
    have hd_le : t.derivative.eval αBar ≤ 0 := by
      refine le_of_tendsto
        (t.derivative.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio αBar))) ?_
      filter_upwards [Ioo_mem_nhdsLT hαBar] with α hα
      exact (hsigns α hα).1.le
    dsimp [c₀]
    rw [oneDimSigma_of_pos hp hαBar]
    exact div_nonneg (neg_nonneg.mpr hd_le) (pow_pos hαBar p).le
  refine ⟨hc₀_nonneg, exists_orderIso_inv_minimizerCurve hp hc₀_nonneg
    (fun _ hx ↦ hx.1) Set.ordConnected_Ioo hsigns (hanti_Ioc.mono Set.Ioo_subset_Ioc_self)
    (fun α hα ↦ hanti_Ioc ⟨hα.1, hα.2.le⟩ ⟨hαBar, le_rfl⟩ hα.2) ?_⟩
  intro y hy
  obtain ⟨r₁, hr₁_pos, hr₁_top⟩ :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
      ((tendsto_oneDimSigma_nhdsGT_zero_atTop hp ht0).eventually (eventually_gt_atTop y))
  set a₁ := min (r₁ / 2) (αBar / 3)
  have ha₁_pos : 0 < a₁ := lt_min (by linarith) (by linarith)
  have ha₁_gt_y : y < oneDimSigma t p a₁ :=
    hr₁_top ⟨ha₁_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hcont_Ioc := continuousOn_oneDimSigma_of_subset_Ioi (t := t) hp
    (s := Set.Ioc 0 αBar) fun _ hx ↦ hx.1
  have htend_left : Tendsto (oneDimSigma t p) (𝓝[<] αBar) (𝓝 c₀) := by
    refine (hcont_Ioc αBar ⟨hαBar, le_rfl⟩).tendsto.mono_left ?_
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT hαBar] with x hx
    exact ⟨hx.1, hx.2.le⟩
  obtain ⟨r₂, hr₂_lt, hr₂_val⟩ :=
    (nhdsLT_basis αBar).eventually_iff.mp (htend_left.eventually (Iio_mem_nhds hy))
  set a₂ := max ((r₂ + αBar) / 2) (2 * αBar / 3)
  have ha₂_lt_αBar : a₂ < αBar := max_lt (by linarith) (by linarith)
  have ha₂_lt_y : oneDimSigma t p a₂ < y :=
    hr₂_val ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ha₂_lt_αBar⟩
  have ha₁_lt_a₂ : a₁ < a₂ := by
    linarith [min_le_right (r₁ / 2) (αBar / 3), le_max_right ((r₂ + αBar) / 2) (2 * αBar / 3)]
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' ha₁_lt_a₂.le
    (continuousOn_oneDimSigma_of_subset_Ioi hp fun x hx ↦ lt_of_lt_of_le ha₁_pos hx.1)
    ⟨ha₂_lt_y.le, ha₁_gt_y.le⟩
  exact ⟨α, ⟨lt_of_lt_of_le ha₁_pos hα_Icc.1, lt_of_le_of_lt hα_Icc.2 ha₂_lt_αBar⟩, hα_eq⟩

/-- Empty-root-set case of the univariate persistent-minimizer characterization: if $p \ge 1$,
$\deg(t) \le p$, $t'(0) < 0$, and $\mathcal{R}_+ = \emptyset$, then the persistent regularized
minimizers of $t$ are precisely $(0, \infty)$, and there is a $0$-persistent minimizer curve on
$(0, \infty)$ with image $(0, \infty)$. -/
theorem one_dimensional_persistent_minimizers_empty {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) (ht0 : t.derivative.eval 0 < 0)
    (hempty : oneDimRootSet t p = ∅) :
    (∀ α : ℝ, IsPersistentRegMinimizer t.eval p α ↔ 0 < α) ∧
      ∃ γ : MinimizerCurve t.eval p,
        γ.domain = Set.Ioi 0 ∧ γ.IsZeroPersistent ∧ γ.curve '' γ.domain = Set.Ioi 0 := by
  have hno_root : ∀ α > 0, α ∉ oneDimRootSet t p := fun α _ hmem ↦ by
    rw [hempty] at hmem; exact hmem
  have hsigns : ∀ α ∈ Set.Ioi (0 : ℝ),
      t.derivative.eval α < 0 ∧ 0 < (oneDimSecondPoly t p).eval α :=
    fun α hα ↦ strict_signs_before_root hp ht0 hα (fun x hx ↦ hno_root x hx.1) (hno_root α hα)
  have hpos_σ : ∀ α ∈ Set.Ioi (0 : ℝ), 0 < oneDimSigma t p α :=
    fun α hα ↦ (oneDim_pos_strict_sufficient hp hα (hsigns α hα).1 (hsigns α hα).2).1
  have hanti : StrictAntiOn (oneDimSigma t p) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (continuousOn_oneDimSigma_of_subset_Ioi hp Subset.rfl) ?_
    intro α hα
    rw [interior_Ioi] at hα
    rw [(hasDerivAt_oneDimSigma_of_pos hp hα).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hsigns α hα).2) (pow_pos hα (p + 1))
  have hsurj : ∀ y : ℝ, 0 < y → ∃ α ∈ Set.Ioi (0 : ℝ), oneDimSigma t p α = y := by
    intro y hy
    obtain ⟨r₁, hr₁_pos, hr₁_top⟩ :=
      (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
        ((tendsto_oneDimSigma_nhdsGT_zero_atTop hp ht0).eventually (eventually_gt_atTop y))
    set a₁ := min (r₁ / 2) 1
    have ha₁_pos : 0 < a₁ := lt_min (by linarith) one_pos
    have ha₁_gt : y < oneDimSigma t p a₁ :=
      hr₁_top ⟨ha₁_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp ((tendsto_oneDimSigma_atTop_zero hp ht).eventually (Iio_mem_nhds hy))
    set a₂ := max M a₁ + 1
    have ha₁_lt_a₂ : a₁ < a₂ := by linarith [le_max_right M a₁]
    have ha₂_lt : oneDimSigma t p a₂ < y := hM a₂ (by linarith [le_max_left M a₁])
    obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' ha₁_lt_a₂.le
      (continuousOn_oneDimSigma_of_subset_Ioi hp fun x hx ↦ lt_of_lt_of_le ha₁_pos hx.1)
      ⟨ha₂_lt.le, ha₁_gt.le⟩
    exact ⟨α, lt_of_lt_of_le ha₁_pos hα_Icc.1, hα_eq⟩
  obtain ⟨γ, hγ_dom, hγ_cpers, hγ_mem, hγ_inv⟩ :=
    exists_orderIso_inv_minimizerCurve hp le_rfl Subset.rfl Set.ordConnected_Ioi
      hsigns hanti hpos_σ hsurj
  have hγ_zero : γ.IsZeroPersistent := (MinimizerCurve.isZeroPersistent_iff γ).mpr hγ_cpers
  have himg : γ.curve '' γ.domain = Set.Ioi 0 := by
    ext α
    exact ⟨fun ⟨σ, hσ, hσα⟩ ↦ hσα ▸ (hγ_mem σ hσ).1,
      fun hα ↦ ⟨oneDimSigma t p α, (hγ_inv α hα).1, (hγ_inv α hα).2⟩⟩
  refine ⟨fun α ↦ ⟨pos_of_isPersistentRegMinimizer hp ht ht0, fun hα ↦ ?_⟩,
    ⟨γ, hγ_dom, hγ_zero, himg⟩⟩
  rw [isPersistentRegMinimizer_iff_exists_persistent_curve]
  exact ⟨γ, hγ_zero.isPersistent, oneDimSigma t p α, (hγ_inv α hα).1, (hγ_inv α hα).2⟩

/-- Nonempty-root-set case of the univariate persistent-minimizer characterization: if $p \ge 1$,
$\deg(t) \le p$, $t'(0) < 0$, $\bar{\alpha}$ is the least element of $\mathcal{R}_+$, and
$\bar{\alpha}$ is a simple root of either $t'$ or $t''(\alpha)\alpha - p t'(\alpha)$, then all
persistent regularized minimizers of $t$ lie in $(0, \bar{\alpha}]$ and every point of
$(0, \bar{\alpha})$ is a persistent regularized minimizer of $t$. -/
theorem one_dimensional_persistent_minimizers_nonempty {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) (ht0 : t.derivative.eval 0 < 0) {αBar : ℝ}
    (hleast : IsLeast (oneDimRootSet t p) αBar)
    (hsimple :
      (t.derivative.eval αBar = 0 ∧ t.derivative.derivative.eval αBar ≠ 0) ∨
      ((oneDimSecondPoly t p).eval αBar = 0 ∧ (oneDimSecondPoly t p).derivative.eval αBar ≠ 0)) :
    (∀ α : ℝ, IsPersistentRegMinimizer t.eval p α → α ∈ Set.Ioc 0 αBar) ∧
      (∀ α ∈ Set.Ioo 0 αBar, IsPersistentRegMinimizer t.eval p α) := by
  have hαBar_pos : 0 < αBar := (mem_oneDimRootSet_iff t p αBar |>.mp hleast.1).1
  have hno_root : ∀ α ∈ Set.Ioo 0 αBar, α ∉ oneDimRootSet t p :=
    fun α hα hmem ↦ not_le_of_gt hα.2 (hleast.2 hmem)
  have hsigns : ∀ α ∈ Set.Ioo 0 αBar,
      t.derivative.eval α < 0 ∧ 0 < (oneDimSecondPoly t p).eval α :=
    fun α hα ↦ strict_signs_before_root hp ht0 hα.1
      (fun x hx ↦ hno_root x ⟨hx.1, hx.2.trans hα.2⟩) (hno_root α hα)
  have hgap : ∃ β > 0, ∀ b ∈ Set.Ioo αBar (αBar + β), ¬ IsRegMinimizer t.eval p b := by
    rcases hsimple with ⟨hd0, hdd_ne⟩ | ⟨hq0, hqd_ne⟩
    · obtain ⟨β, hβ_pos, hβ_neg⟩ := exists_Ioo_eval_neg_of_pos_on_Ioo_of_simple_root
        (-t.derivative) hαBar_pos
        (fun α hα ↦ by simp [neg_pos.mpr (hsigns α hα).1])
        (by simp [hd0])
        (by simpa [Polynomial.derivative_neg] using hdd_ne)
      refine ⟨β, hβ_pos, fun b hb hreg ↦ ?_⟩
      have hnec := (oneDim_pos_isRegMinimizer_necessary hp (hαBar_pos.trans hb.1) hreg).1
      have hneg := hβ_neg b hb
      simp only [Polynomial.eval_neg] at hneg
      linarith
    · obtain ⟨β, hβ_pos, hβ_neg⟩ := exists_Ioo_eval_neg_of_pos_on_Ioo_of_simple_root
        (oneDimSecondPoly t p) hαBar_pos
        (fun α hα ↦ (hsigns α hα).2) hq0 hqd_ne
      refine ⟨β, hβ_pos, fun b hb hreg ↦ ?_⟩
      have hnec := (oneDim_pos_isRegMinimizer_necessary hp (hαBar_pos.trans hb.1) hreg).2
      linarith [hβ_neg b hb]
  refine ⟨?_, ?_⟩
  · intro α hpers
    refine ⟨pos_of_isPersistentRegMinimizer hp ht ht0 hpers, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨β, hβ_pos, hβ_gap⟩ := hgap
    set b := min ((αBar + α) / 2) (αBar + β / 2)
    have hb_mem : b ∈ Set.Ioo αBar (αBar + β) :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have hb_le_α : b ≤ α := le_trans (min_le_left _ _) (by linarith)
    exact not_isPersistentRegMinimizer_of_not_isRegMinimizer_pos ht ht0.ne
      (hαBar_pos.trans hb_mem.1) (hβ_gap b hb_mem) hb_le_α hpers
  · obtain ⟨_, γ, _, hγ_cpers, _, hγ_inv⟩ :=
      exists_minimizerCurve_Ioo_of_no_root hp ht0 hαBar_pos hno_root
    intro α hα
    rw [isPersistentRegMinimizer_iff_exists_persistent_curve]
    obtain ⟨hmem, hcurve⟩ := hγ_inv α hα
    exact ⟨γ, (MinimizerCurve.isPersistent_iff γ).mpr ⟨oneDimSigma t p αBar, hγ_cpers⟩,
      oneDimSigma t p α, hmem, hcurve⟩

end InverseCurveAndMainTheorem

end Papers.arxiv_2501_00404
