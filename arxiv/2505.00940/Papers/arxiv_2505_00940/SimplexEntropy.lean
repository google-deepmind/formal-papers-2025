module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_00940.BregmanDiv

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Simplex Negative Entropy, Kullback-Leibler Geometry, Pinsker Inequality, and Softmax Step

This module formalizes the simplex negative-entropy mirror map $\psi_2$, Kullback-Leibler
Bregman divergence $D_{\psi_2}$ (bridged to `InformationTheory.discreteKLDiv` from
`PaperLib.InformationTheory.Entropy.Shannon`), $1$-strong convexity on $\Delta^L$ with respect
to $\|\cdot\|_1$ (Pinsker's inequality), entropy range bound $\log L$, and closed-form
multiplicative-weights mirror step from Section 3.2, Appendix A.4, Appendix B.1, Appendix B.8,
and Appendix C.6 of Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`):

1. **Simplex negative entropy and KL divergence**: `simplexNegEntropy`, `simplexKLDiv` (abbreviating
   `InformationTheory.discreteKLDiv`), `simplexKLDiv_eq_bregman`, `simplexKLDiv_nonneg`, and
   `simplexKLDiv_eq_zero_iff`.
2. **Pinsker inequality and entropy range**: `three_mul_sq_sub_le_two_add_four_mul_klTerm`,
   `simplex_l1_sq_le_two_mul_simplexKLDiv`, `simplexKLDiv_uniform_eq`, and
   `simplexKLDiv_uniform_le_log` (`\label{lem: stablepca_condition_verify}`).
3. **Closed-form softmax / multiplicative-weights mirror update**: `simplexMirrorUpdate`,
   `simplexMirrorUpdate_pos`, `simplexMirrorUpdate_sum_eq_one`, `simplexMirrorUpdate_kl_identity`,
   `simplexMirrorUpdate_obj_sub_eq_klDiv`, `simplexMirrorUpdate_le_obj`, and
   `simplexMirrorUpdate_eq_iff_obj_eq` (`\label{prop: closed form revised}`,
   `\label{ex: simplex mirror}`).

## Main declarations

- `Papers.«arxiv-2505.00940».simplexNegEntropy`,
  `Papers.«arxiv-2505.00940».simplexKLDiv`: negative Shannon entropy and KL divergence on
  $\mathbb{R}^L$ (reusing `InformationTheory.discreteKLDiv`).
- `Papers.«arxiv-2505.00940».simplexKLDiv_eq_bregman`,
  `Papers.«arxiv-2505.00940».simplex_l1_sq_le_two_mul_simplexKLDiv`,
  `Papers.«arxiv-2505.00940».simplexKLDiv_uniform_le_log`: Bregman equivalence, Pinsker's
  inequality ($\ell_1$-strong convexity), and $\log L$ range bound.
- `Papers.«arxiv-2505.00940».simplexMirrorUpdate`,
  `Papers.«arxiv-2505.00940».simplexMirrorUpdate_le_obj`,
  `Papers.«arxiv-2505.00940».simplexMirrorUpdate_eq_iff_obj_eq`: closed-form multiplicative
  weights update and its unique global optimality on $\Delta^L$.

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Section 3.2 (`\label{eq: Breg separate}`, lines 560–565; `\label{prop: closed form revised}`,
    `\label{eq: omega update 1}`, `\label{eq: omega update 2}`, lines 594–616): `simplexKLDiv`,
    `simplexMirrorUpdate`, and closed-form simplex mirror optimality.
  - Appendix A.4 (`D_{\psi_2}` derivation, lines 1461–1491; `\label{ex: simplex mirror}` and
    `\label{eq: update closed form in example}`, lines 1517–1554): `simplexNegEntropy`,
    `simplexKLDiv_eq_bregman`, `simplexMirrorUpdate_le_obj`, `simplexMirrorUpdate_eq_iff_obj_eq`.
  - Appendix B.1 (`\label{eq: omega subproblem}`, lines 1785–1847): `simplexMirrorUpdate_pos`,
    `simplexMirrorUpdate_sum_eq_one`, `simplexMirrorUpdate_kl_identity`,
    `simplexMirrorUpdate_obj_sub_eq_klDiv`.
  - Appendix B.8 (`\label{lem: stablepca_condition_verify}`, lines 2416–2446) and Appendix C.6
    (`\label{proof of lem: stablepca_condition_verify}`, lines 3159–3219):
    `three_mul_sq_sub_le_two_add_four_mul_klTerm`, `klTerm_nonneg`, `klTerm_eq_zero_iff`,
    `simplexKLDiv_nonneg`, `simplexKLDiv_eq_zero_iff`, `simplex_l1_sq_le_two_mul_simplexKLDiv`,
    `simplexKLDiv_uniform_eq`, `simplexKLDiv_uniform_le_log`.

## Formalization notes

- In `main.tex` (Appendix A.4, line 1488), the derivation of
  $D_{\psi_2}(\omega, \omega')$ omits the coordinate subscript on $\omega'$ in $(\log \omega' + 1)$;
  the formalization (`simplexKLDiv_eq_bregman`) uses the coordinatewise gradient
  $\log(\omega'_l) + 1$ matching line 1489.
- For `\label{ex: simplex mirror}` (`main.tex:1517–1554`) and `\label{eq: omega update 1}` /
  `\label{eq: omega update 2}` (`main.tex:594–616`, `1785–1847`), `simplexMirrorUpdate` minimizes
  $-\langle g, \omega \rangle + D_{\psi_2}(\omega, \omega')$ over $\Delta^L$, matching the paper's
  simplex mirror steps under $g_l = -\eta [\partial f(x^t)]_l$ and
  $g_l = -\eta_\omega \langle \widehat{\Sigma}^{(l)}, M \rangle$.
- `simplexKLDiv` abbreviates `InformationTheory.discreteKLDiv` on `Fin L → ℝ`, while
  `simplexNegEntropy` and `simplexMirrorUpdate` follow the paper's `Fin L → ℝ` simplex algebra.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set

/-! ### 1. Simplex Negative Entropy, KL Divergence, Pinsker Inequality, and Softmax Step -/

section SimplexEntropyKL

/-- Negative Shannon entropy $\psi_2(\omega) = \sum_{l=1}^L \omega_l \log \omega_l$ on
$\mathbb{R}^L$. -/
@[expose]
noncomputable def simplexNegEntropy {L : ℕ} (ω : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, ω l * Real.log (ω l)

/-- Definitional equation for `simplexNegEntropy`. -/
theorem simplexNegEntropy_def {L : ℕ} (ω : Fin L → ℝ) :
    simplexNegEntropy ω = ∑ l : Fin L, ω l * Real.log (ω l) :=
  rfl

@[grind =]
theorem simplexNegEntropy_apply {L : ℕ} (ω : Fin L → ℝ) :
    simplexNegEntropy ω = ∑ l : Fin L, ω l * Real.log (ω l) :=
  rfl

/-- If $0 \le \omega_l \le 1$ for all $l$, then
$\psi_2(\omega) = \sum_l \omega_l \log \omega_l \le 0$. -/
theorem simplexNegEntropy_nonpos {L : ℕ} {ω : Fin L → ℝ}
    (hω_nonneg : ∀ l : Fin L, 0 ≤ ω l) (hω_le_one : ∀ l : Fin L, ω l ≤ 1) :
    simplexNegEntropy ω ≤ 0 := by
  rw [simplexNegEntropy_def]
  refine sum_nonpos fun l _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hω_nonneg l)
    (Real.log_nonpos (hω_nonneg l) (hω_le_one l))

/-- Kullback-Leibler divergence
$D_{\psi_2}(\omega, \omega') = \sum_{l=1}^L \omega_l \log(\omega_l / \omega'_l)$ on
$\mathbb{R}^L$, reusing `InformationTheory.discreteKLDiv`. -/
noncomputable abbrev simplexKLDiv {L : ℕ} (ω ω' : Fin L → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv ω ω'

/-- Sum representation for `simplexKLDiv`. -/
theorem simplexKLDiv_def {L : ℕ} (ω ω' : Fin L → ℝ) :
    simplexKLDiv ω ω' = ∑ l : Fin L, ω l * Real.log (ω l / ω' l) :=
  InformationTheory.discreteKLDiv_eq_sum ω ω'

@[grind =]
theorem simplexKLDiv_self {L : ℕ} (ω : Fin L → ℝ) :
    simplexKLDiv ω ω = 0 :=
  InformationTheory.discreteKLDiv_self ω

/-- Decomposition
$D_{\psi_2}(\omega, \omega') = \psi_2(\omega) - \sum_{l=1}^L \omega_l \log \omega'_l$
for $\omega \ge 0$ and $\omega' > 0$. -/
theorem simplexKLDiv_eq_simplexNegEntropy_sub {L : ℕ} {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hω' : ∀ l : Fin L, 0 < ω' l) :
    simplexKLDiv ω ω' = simplexNegEntropy ω - ∑ l : Fin L, ω l * Real.log (ω' l) := by
  rw [simplexKLDiv_def, simplexNegEntropy_def, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rcases (hω l).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [Real.log_div hpos.ne' (hω' l).ne', mul_sub]

/-- **Equivalence between KL divergence and the Bregman divergence of negative entropy** on the
probability simplex $\Delta^L$. -/
theorem simplexKLDiv_eq_bregman {L : ℕ} {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hω' : ∀ l : Fin L, 0 < ω' l)
    (hsum : ∑ l : Fin L, ω l = 1) (hsum' : ∑ l : Fin L, ω' l = 1) :
    simplexKLDiv ω ω' =
      bregmanDiv (fun u v : Fin L → ℝ ↦ ∑ l : Fin L, u l * v l)
        simplexNegEntropy (fun u l ↦ Real.log (u l) + 1) ω ω' := by
  rw [bregmanDiv_def, simplexKLDiv_eq_simplexNegEntropy_sub hω hω',
    simplexNegEntropy_def, simplexNegEntropy_def]
  simp only [Pi.sub_apply]
  have h1 :
      (∑ l : Fin L, (Real.log (ω' l) + 1) * (ω l - ω' l)) =
        (∑ l : Fin L, ω l * Real.log (ω' l)) - (∑ l : Fin L, ω' l * Real.log (ω' l)) +
          (∑ l : Fin L, ω l) - (∑ l : Fin L, ω' l) := by
    have hpoint :
        ∀ l : Fin L,
          (Real.log (ω' l) + 1) * (ω l - ω' l) =
            (ω l * Real.log (ω' l) - ω' l * Real.log (ω' l)) + (ω l - ω' l) := by
      intro l
      ring
    simp_rw [hpoint, sum_add_distrib, sum_sub_distrib]
    ring
  rw [h1, hsum, hsum']
  ring

private lemma klTerm_deriv_aux_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (2 * t + 4) * Real.log t - 5 * t + 4 + t⁻¹ := by
  let g₁' : ℝ → ℝ :=
    fun u ↦ 2 * u⁻¹ + 4 * -(u ^ 2)⁻¹ - (-(u ^ 2)⁻¹ * u⁻¹ + u⁻¹ * -(u ^ 2)⁻¹)
  let g₁ : ℝ → ℝ := fun u ↦ 2 * Real.log u - 3 + 4 * u⁻¹ - u⁻¹ * u⁻¹
  let g : ℝ → ℝ := fun u ↦ (2 * u + 4) * Real.log u - 5 * u + 4 + u⁻¹
  have hg₁_deriv : ∀ u > (0 : ℝ), HasDerivAt g₁ (g₁' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.ne'
    have hlog : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x - 3) (2 * u⁻¹) u :=
      ((Real.hasDerivAt_log hu0).const_mul 2).sub_const 3
    have hinv1 : HasDerivAt (fun x : ℝ ↦ 4 * x⁻¹) (4 * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu0).const_mul 4
    have hinv2 :
        HasDerivAt (fun x : ℝ ↦ x⁻¹ * x⁻¹) (-(u ^ 2)⁻¹ * u⁻¹ + u⁻¹ * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu0).mul (hasDerivAt_inv hu0)
    exact (hlog.add hinv1).sub hinv2
  have hg₁_deriv_nonneg : ∀ u > (0 : ℝ), 0 ≤ g₁' u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.ne'
    have hfac : g₁' u = 2 * (u - 1) ^ 2 / u ^ 3 := by
      dsimp [g₁']
      field_simp [hu0]
      ring
    rw [hfac]
    positivity
  have hg₁_mono : MonotoneOn g₁ (Ioi (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g₁') (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · intro u hu
      exact (hg₁_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hg₁_deriv u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact hg₁_deriv_nonneg u hu
  have hg₁_one : g₁ 1 = 0 := by
    dsimp [g₁]
    rw [Real.log_one]
    ring
  have hg_deriv : ∀ u > (0 : ℝ), HasDerivAt g (g₁ u) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.ne'
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 4) (2 * 1) u :=
      ((hasDerivAt_id u).const_mul 2).add_const 4
    have hmul :
        HasDerivAt (fun x : ℝ ↦ (2 * x + 4) * Real.log x)
          (2 * 1 * Real.log u + (2 * u + 4) * u⁻¹) u :=
      hlin.mul (Real.hasDerivAt_log hu0)
    have hsub :
        HasDerivAt (fun x : ℝ ↦ (2 * x + 4) * Real.log x - 5 * x + 4)
          (2 * 1 * Real.log u + (2 * u + 4) * u⁻¹ - 5 * 1) u :=
      (hmul.sub ((hasDerivAt_id u).const_mul 5)).add_const 4
    have htot := hsub.add (hasDerivAt_inv hu0)
    have heq :
        2 * 1 * Real.log u + (2 * u + 4) * u⁻¹ - 5 * 1 + -(u ^ 2)⁻¹ = g₁ u := by
      dsimp [g₁]
      field_simp [hu0]
      ring
    rwa [heq] at htot
  have hg_one : g 1 = 0 := by
    dsimp [g]
    rw [Real.log_one]
    ring
  rcases le_or_gt 1 t with h1t | ht1
  · have hg_mono : MonotoneOn g (Ici (1 : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g₁) (convex_Ici (1 : ℝ)) ?_ ?_ ?_
      · intro u hu
        have hu_pos : (0 : ℝ) < u := zero_lt_one.trans_le hu
        exact (hg_deriv u hu_pos).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu_pos : (0 : ℝ) < u := zero_lt_one.trans hu
        exact (hg_deriv u hu_pos).hasDerivWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu_pos : (0 : ℝ) < u := zero_lt_one.trans hu
        rw [← hg₁_one]
        exact hg₁_mono (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr hu_pos) hu.le
    have hle := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h1t) h1t
    rwa [hg_one] at hle
  · have hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g₁) (convex_Ioc (0 : ℝ) 1) ?_ ?_ ?_
      · intro u hu
        exact (hg_deriv u hu.1).continuousAt.continuousWithinAt
      · intro u hu
        have hu_pos : (0 : ℝ) < u := (interior_subset hu).1
        exact (hg_deriv u hu_pos).hasDerivWithinAt
      · intro u hu
        have hu_mem : u ∈ Ioc (0 : ℝ) 1 := interior_subset hu
        rw [← hg₁_one]
        exact hg₁_mono (mem_Ioi.mpr hu_mem.1) (mem_Ioi.mpr zero_lt_one) hu_mem.2
    have hle := hg_anti ⟨ht, ht1.le⟩ ⟨zero_lt_one, le_rfl⟩ ht1.le
    rwa [hg_one] at hle

/-- **Elementary scalar Pinsker inequality**: for any $x \ge 0$ and $y > 0$,
$3 (x - y)^2 \le (2 x + 4 y)(x \log(x / y) - x + y)$. -/
theorem three_mul_sq_sub_le_two_add_four_mul_klTerm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    3 * (x - y) ^ 2 ≤ (2 * x + 4 * y) * (x * Real.log (x / y) - x + y) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_sub, even_two.neg_pow, mul_zero, zero_mul, sub_zero, zero_add]
    nlinarith [sq_nonneg y]
  · set t := x / y
    have ht : 0 < t := div_pos hx_pos hy
    have haux := klTerm_deriv_aux_nonneg ht
    have hmul := mul_nonneg (mul_nonneg ht.le (sq_nonneg y)) haux
    have hy0 : y ≠ 0 := hy.ne'
    have ht0 : t ≠ 0 := ht.ne'
    have hx_eq : x = t * y := by
      dsimp [t]
      exact (div_mul_cancel₀ x hy0).symm
    have hident :
        t * y ^ 2 * ((2 * t + 4) * Real.log t - 5 * t + 4 + t⁻¹) =
          (2 * x + 4 * y) * (x * Real.log t - x + y) - 3 * (x - y) ^ 2 := by
      rw [hx_eq]
      field_simp [ht0]
      ring
    linarith

/-- Non-negativity of the scalar Kullback-Leibler integrand $x \log(x / y) - x + y \ge 0$
for $x \ge 0$ and $y > 0$, with equality if and only if $x = y$. -/
theorem klTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  have h1 := three_mul_sq_sub_le_two_add_four_mul_klTerm hx hy
  have h2 : 0 ≤ 3 * (x - y) ^ 2 := by positivity
  have h3 : 0 < 2 * x + 4 * y := by positivity
  exact nonneg_of_mul_nonneg_right (h2.trans h1) h3

/-- Characterization of vanishing of the scalar Kullback-Leibler integrand: for $x \ge 0$ and
$y > 0$, $x \log(x / y) - x + y = 0 \leftrightarrow x = y$. -/
theorem klTerm_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) - x + y = 0 ↔ x = y := by
  constructor
  · intro h0
    have h1 := three_mul_sq_sub_le_two_add_four_mul_klTerm hx hy
    rw [h0, mul_zero] at h1
    have h2 : (x - y) ^ 2 ≤ 0 := by linarith
    have h3 : x - y = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
    linarith
  · rintro rfl
    simp [div_self hy.ne']

/-- **Non-negativity of simplex KL divergence**: for $\omega, \omega' \in \Delta^L$ with
$\omega' > 0$, $D_{\psi_2}(\omega, \omega') \ge 0$. -/
theorem simplexKLDiv_nonneg {L : ℕ} {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hω' : ∀ l : Fin L, 0 < ω' l)
    (hsum : ∑ l : Fin L, ω l = 1) (hsum' : ∑ l : Fin L, ω' l = 1) :
    0 ≤ simplexKLDiv ω ω' :=
  InformationTheory.discreteKLDiv_nonneg hω (fun l ↦ (hω' l).le) hsum hsum'
    fun l hl ↦ absurd hl (hω' l).ne'

/-- **Definiteness of simplex KL divergence**: for $\omega, \omega' \in \Delta^L$ with
$\omega' > 0$, $D_{\psi_2}(\omega, \omega') = 0 \leftrightarrow \omega = \omega'$. -/
theorem simplexKLDiv_eq_zero_iff {L : ℕ} {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hω' : ∀ l : Fin L, 0 < ω' l)
    (hsum : ∑ l : Fin L, ω l = 1) (hsum' : ∑ l : Fin L, ω' l = 1) :
    simplexKLDiv ω ω' = 0 ↔ ω = ω' := by
  constructor
  · intro h0
    have hsum_zero :
        ∑ l : Fin L, (ω l * Real.log (ω l / ω' l) - ω l + ω' l) = 0 := by
      simp only [sum_add_distrib, sum_sub_distrib, hsum, hsum', ← simplexKLDiv_def, h0]
      ring
    have hall := (sum_eq_zero_iff_of_nonneg fun l _ ↦ klTerm_nonneg (hω l) (hω' l)).mp hsum_zero
    ext l
    exact (klTerm_eq_zero_iff (hω l) (hω' l)).mp (hall l (mem_univ l))
  · rintro rfl
    exact simplexKLDiv_self ω

/-- **Simplex Pinsker's inequality ($1$-strong convexity of negative entropy on $\Delta^L$ with
respect to $\|\cdot\|_1$)**: for any $\omega, \omega' \in \Delta^L$ with $\omega' > 0$,
$\left(\sum_{l=1}^L |\omega_l - \omega'_l|\right)^2 \le 2 D_{\psi_2}(\omega, \omega')$. -/
theorem simplex_l1_sq_le_two_mul_simplexKLDiv {L : ℕ} {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hω' : ∀ l : Fin L, 0 < ω' l)
    (hsum : ∑ l : Fin L, ω l = 1) (hsum' : ∑ l : Fin L, ω' l = 1) :
    (∑ l : Fin L, |ω l - ω' l|) ^ 2 ≤ 2 * simplexKLDiv ω ω' := by
  let a : Fin L → ℝ := fun l ↦ |ω l - ω' l|
  let b : Fin L → ℝ := fun l ↦ 2 * ω l + 4 * ω' l
  have hb_pos : ∀ l : Fin L, 0 < b l := fun l ↦ by
    dsimp [b]
    have h1 := hω l
    have h2 := hω' l
    positivity
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin L))
    (fun l ↦ a l / Real.sqrt (b l)) (fun l ↦ Real.sqrt (b l))
  have hlhs :
      (∑ l : Fin L, a l / Real.sqrt (b l) * Real.sqrt (b l)) = ∑ l : Fin L, a l := by
    refine sum_congr rfl fun l _ ↦ ?_
    exact div_mul_cancel₀ (a l) (Real.sqrt_pos.mpr (hb_pos l)).ne'
  have hrhs1 :
      (∑ l : Fin L, (a l / Real.sqrt (b l)) ^ 2) = ∑ l : Fin L, (a l) ^ 2 / b l := by
    refine sum_congr rfl fun l _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (hb_pos l).le]
  have hrhs2 :
      (∑ l : Fin L, (Real.sqrt (b l)) ^ 2) = 6 := by
    have h1 : (∑ l : Fin L, (Real.sqrt (b l)) ^ 2) = ∑ l : Fin L, b l := by
      refine sum_congr rfl fun l _ ↦ Real.sq_sqrt (hb_pos l).le
    rw [h1]
    dsimp [b]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, hsum']
    norm_num
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hterm_le :
      (∑ l : Fin L, (a l) ^ 2 / b l) * 3 ≤
        ∑ l : Fin L, (ω l * Real.log (ω l / ω' l) - ω l + ω' l) := by
    rw [sum_mul]
    refine sum_le_sum fun l _ ↦ ?_
    have hpin := three_mul_sq_sub_le_two_add_four_mul_klTerm (hω l) (hω' l)
    have hsq_abs : (a l) ^ 2 = (ω l - ω' l) ^ 2 := sq_abs (ω l - ω' l)
    rw [div_mul_eq_mul_div, div_le_iff₀ (hb_pos l), hsq_abs]
    dsimp [b]
    linarith
  have hsum_kl :
      (∑ l : Fin L, (ω l * Real.log (ω l / ω' l) - ω l + ω' l)) = simplexKLDiv ω ω' := by
    simp only [sum_add_distrib, sum_sub_distrib, hsum, hsum', ← simplexKLDiv_def]
    ring
  rw [hsum_kl] at hterm_le
  dsimp [a] at hcs
  linarith

/-- **Simplex KL divergence to the uniform distribution**: for $L > 0$ and $\omega \in \Delta^L$,
$D_{\psi_2}(\omega, \frac{1}{L}\mathbf{1}_L) = \psi_2(\omega) + \log L$. -/
theorem simplexKLDiv_uniform_eq {L : ℕ} (hL : 0 < L) {ω : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hsum : ∑ l : Fin L, ω l = 1) :
    simplexKLDiv ω (fun _ : Fin L ↦ (1 : ℝ) / (L : ℝ)) =
      simplexNegEntropy ω + Real.log (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hunif_pos : ∀ l : Fin L, 0 < (1 : ℝ) / (L : ℝ) := fun _ ↦ one_div_pos.mpr hL_pos
  rw [simplexKLDiv_eq_simplexNegEntropy_sub hω hunif_pos]
  have hlog : Real.log ((1 : ℝ) / (L : ℝ)) = -Real.log (L : ℝ) := by
    rw [one_div, Real.log_inv]
  simp only [hlog, mul_neg, sum_neg_distrib, ← sum_mul, hsum, one_mul, sub_neg_eq_add]

/-- **Simplex KL range bound from the uniform initializer**: for $L > 0$ and $\omega \in \Delta^L$,
$D_{\psi_2}(\omega, \frac{1}{L}\mathbf{1}_L) \le \log L$. -/
theorem simplexKLDiv_uniform_le_log {L : ℕ} (hL : 0 < L) {ω : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hsum : ∑ l : Fin L, ω l = 1) :
    simplexKLDiv ω (fun _ : Fin L ↦ (1 : ℝ) / (L : ℝ)) ≤ Real.log (L : ℝ) := by
  rw [simplexKLDiv_uniform_eq hL hω hsum]
  have hle_one : ∀ l : Fin L, ω l ≤ 1 := by
    intro l
    rw [← hsum]
    exact single_le_sum (fun j _ ↦ hω j) (mem_univ l)
  have hneg := simplexNegEntropy_nonpos hω hle_one
  linarith

/-- Closed-form multiplicative-weights / softmax mirror update on the probability simplex:
$\omega^*_l = \frac{\omega'_l \exp(g_l)}{\sum_{j=1}^L \omega'_j \exp(g_j)}$. -/
@[expose]
noncomputable def simplexMirrorUpdate {L : ℕ} (ω' g : Fin L → ℝ) : Fin L → ℝ :=
  fun l ↦ (ω' l * Real.exp (g l)) / ∑ j : Fin L, ω' j * Real.exp (g j)

/-- Definitional equation for `simplexMirrorUpdate`. -/
theorem simplexMirrorUpdate_def {L : ℕ} (ω' g : Fin L → ℝ) :
    simplexMirrorUpdate ω' g =
      fun l ↦ (ω' l * Real.exp (g l)) / ∑ j : Fin L, ω' j * Real.exp (g j) :=
  rfl

@[simp, grind =]
theorem simplexMirrorUpdate_apply {L : ℕ} (ω' g : Fin L → ℝ) (l : Fin L) :
    simplexMirrorUpdate ω' g l =
      (ω' l * Real.exp (g l)) / ∑ j : Fin L, ω' j * Real.exp (g j) :=
  rfl

private lemma sum_mul_exp_pos {L : ℕ} (hL : 0 < L) {ω' : Fin L → ℝ}
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) :
    0 < ∑ j : Fin L, ω' j * Real.exp (g j) := by
  have hne : (univ : Finset (Fin L)).Nonempty := by
    have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    exact univ_nonempty
  exact sum_pos (fun j _ ↦ mul_pos (hω' j) (Real.exp_pos (g j))) hne

/-- For $\omega' > 0$ and $L > 0$, every coordinate of `simplexMirrorUpdate ω' g` is strictly
positive. -/
theorem simplexMirrorUpdate_pos {L : ℕ} (hL : 0 < L) {ω' : Fin L → ℝ}
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) (l : Fin L) :
    0 < simplexMirrorUpdate ω' g l := by
  rw [simplexMirrorUpdate_apply]
  exact div_pos (mul_pos (hω' l) (Real.exp_pos (g l))) (sum_mul_exp_pos hL hω' g)

/-- For $\omega' > 0$ and $L > 0$, `simplexMirrorUpdate ω' g` sums to $1$. -/
theorem simplexMirrorUpdate_sum_eq_one {L : ℕ} (hL : 0 < L) {ω' : Fin L → ℝ}
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) :
    ∑ l : Fin L, simplexMirrorUpdate ω' g l = 1 := by
  simp only [simplexMirrorUpdate_apply, ← sum_div]
  exact div_self (sum_mul_exp_pos hL hω' g).ne'

/-- **Exact KL decomposition of the simplex mirror objective**: for $\omega \in \Delta^L$ and
$\omega' > 0$,
$-\langle g, \omega\rangle + D_{\psi_2}(\omega, \omega') =
D_{\psi_2}(\omega, \mathrm{simplexMirrorUpdate}(\omega', g)) -
\log\left(\sum_{j=1}^L \omega'_j \exp(g_j)\right)$. -/
theorem simplexMirrorUpdate_kl_identity {L : ℕ} (hL : 0 < L) {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hsum : ∑ l : Fin L, ω l = 1)
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) :
    -(∑ l : Fin L, ω l * g l) + simplexKLDiv ω ω' =
      simplexKLDiv ω (simplexMirrorUpdate ω' g) -
        Real.log (∑ j : Fin L, ω' j * Real.exp (g j)) := by
  have hZ_pos : 0 < ∑ j : Fin L, ω' j * Real.exp (g j) := sum_mul_exp_pos hL hω' g
  have hupd_pos : ∀ l : Fin L, 0 < simplexMirrorUpdate ω' g l :=
    simplexMirrorUpdate_pos hL hω' g
  rw [simplexKLDiv_eq_simplexNegEntropy_sub hω hω',
    simplexKLDiv_eq_simplexNegEntropy_sub hω hupd_pos]
  have hlog_upd :
      ∀ l : Fin L,
        Real.log (simplexMirrorUpdate ω' g l) =
          Real.log (ω' l) + g l - Real.log (∑ j : Fin L, ω' j * Real.exp (g j)) := by
    intro l
    rw [simplexMirrorUpdate_apply,
      Real.log_div (mul_pos (hω' l) (Real.exp_pos (g l))).ne' hZ_pos.ne',
      Real.log_mul (hω' l).ne' (Real.exp_pos (g l)).ne', Real.log_exp]
  have hsum_log :
      (∑ l : Fin L, ω l * Real.log (simplexMirrorUpdate ω' g l)) =
        (∑ l : Fin L, ω l * Real.log (ω' l)) + (∑ l : Fin L, ω l * g l) -
          Real.log (∑ j : Fin L, ω' j * Real.exp (g j)) := by
    simp_rw [hlog_upd, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hsum, one_mul]
  rw [hsum_log]
  ring

/-- **Simplex mirror update optimality gap identity**: for any $\omega \in \Delta^L$, the
difference between the mirror objective at $\omega$ and at
$\omega^* = \mathrm{simplexMirrorUpdate}(\omega', g)$ equals $D_{\psi_2}(\omega, \omega^*)$. -/
theorem simplexMirrorUpdate_obj_sub_eq_klDiv {L : ℕ} (hL : 0 < L) {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hsum : ∑ l : Fin L, ω l = 1)
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) :
    (-(∑ l : Fin L, ω l * g l) + simplexKLDiv ω ω') -
        (-(∑ l : Fin L, simplexMirrorUpdate ω' g l * g l) +
          simplexKLDiv (simplexMirrorUpdate ω' g) ω') =
      simplexKLDiv ω (simplexMirrorUpdate ω' g) := by
  have hupd_nonneg : ∀ l : Fin L, 0 ≤ simplexMirrorUpdate ω' g l :=
    fun l ↦ (simplexMirrorUpdate_pos hL hω' g l).le
  have hupd_sum : ∑ l : Fin L, simplexMirrorUpdate ω' g l = 1 :=
    simplexMirrorUpdate_sum_eq_one hL hω' g
  rw [simplexMirrorUpdate_kl_identity hL hω hsum hω' g,
    simplexMirrorUpdate_kl_identity hL hupd_nonneg hupd_sum hω' g,
    simplexKLDiv_self]
  ring

/-- **Global optimality of `simplexMirrorUpdate` on the probability simplex $\Delta^L$**:
$\omega^* = \mathrm{simplexMirrorUpdate}(\omega', g)$ minimizes
$\omega \mapsto -\langle g, \omega\rangle + D_{\psi_2}(\omega, \omega')$ over $\Delta^L$. -/
theorem simplexMirrorUpdate_le_obj {L : ℕ} (hL : 0 < L) {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hsum : ∑ l : Fin L, ω l = 1)
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) :
    -(∑ l : Fin L, simplexMirrorUpdate ω' g l * g l) +
        simplexKLDiv (simplexMirrorUpdate ω' g) ω' ≤
      -(∑ l : Fin L, ω l * g l) + simplexKLDiv ω ω' := by
  have hdiff := simplexMirrorUpdate_obj_sub_eq_klDiv hL hω hsum hω' g
  have hkl_nonneg := simplexKLDiv_nonneg hω (simplexMirrorUpdate_pos hL hω' g) hsum
    (simplexMirrorUpdate_sum_eq_one hL hω' g)
  linarith

/-- **Unique minimality of `simplexMirrorUpdate` on the probability simplex $\Delta^L$**:
an element $\omega \in \Delta^L$ attains the minimum of
$\omega \mapsto -\langle g, \omega\rangle + D_{\psi_2}(\omega, \omega')$ if and only if
$\omega = \mathrm{simplexMirrorUpdate}(\omega', g)$. -/
theorem simplexMirrorUpdate_eq_iff_obj_eq {L : ℕ} (hL : 0 < L) {ω ω' : Fin L → ℝ}
    (hω : ∀ l : Fin L, 0 ≤ ω l) (hsum : ∑ l : Fin L, ω l = 1)
    (hω' : ∀ l : Fin L, 0 < ω' l) (g : Fin L → ℝ) :
    -(∑ l : Fin L, ω l * g l) + simplexKLDiv ω ω' =
        -(∑ l : Fin L, simplexMirrorUpdate ω' g l * g l) +
          simplexKLDiv (simplexMirrorUpdate ω' g) ω' ↔
      ω = simplexMirrorUpdate ω' g := by
  have hdiff := simplexMirrorUpdate_obj_sub_eq_klDiv hL hω hsum hω' g
  have hkl_iff := simplexKLDiv_eq_zero_iff hω (simplexMirrorUpdate_pos hL hω' g) hsum
    (simplexMirrorUpdate_sum_eq_one hL hω' g)
  constructor
  · intro heq
    apply hkl_iff.mp
    linarith
  · rintro rfl
    rfl

end SimplexEntropyKL

end Papers.arxiv_2505_00940
