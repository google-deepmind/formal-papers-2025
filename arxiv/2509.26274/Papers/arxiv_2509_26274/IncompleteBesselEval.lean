module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EpsteinZeta.OriginLimits
public import Papers.arxiv_2509_26274.CrandallTheorem

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Crandall Derivative Representations and Incomplete Bessel Evaluation (Section 4)

Formalization under standard Lean axioms of Section 4 (`sec:generalized_zeta_computation`,
lines 774–1186) from Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and
Filipp N. Rybakov, *Zeta expansion for long-range interactions under periodic boundary conditions
with applications to micromagnetics* (`arXiv:2509.26274v3`):

- **Lemma 4.1 (`der-crandall`, lines 788–824)** and **Remark 4.2 (lines 860–867)**:
  analytic representations of multi-index partial derivatives $G_\nu^{(\bm\alpha)}(\bm r)$,
  $g_\nu^{(\bm\alpha)}(\bm r)$, and $G_\nu^{(\bm\alpha)}(\bm k, \bm r)$ as finite sums over
  $|\bm\beta| \le |\bm\alpha| / 2$ with monomials $p_{\bm\alpha, \bm\beta}(\bm r)$, their
  continuous origin extensions and meromorphic continuations (`eq:derG`), multinomial product
  factorization, and the Erratum 4a pole witness at $\nu \in -2\mathbb{N}_0$.
- **Algorithm 1 (`alg`, lines 871–957)** and **Lemmas 4.3–4.5 (lines 977–1086)**:
  vanishing-argument reductions (`zero`) together with the Erratum 4b divergence witness at
  $\bm r \neq \bm 0, \nu = 2 \in 2\mathbb{N}_+$, the incomplete Bessel reflection formula
  (`bessel-reflection`), the asymptotic upper bound (Lemma 4.5) and its exact equivalence with
  Algorithm 1's cutoff formula, convergence of the Harris power-series regime, the swapped
  reflection regime, and the 3-term Slevinsky–Safaee rational recurrence step.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`):
- Lemma 4.1 (`der-crandall`, lines 788–824): `Papers.«arxiv-2509.26274».crandallUpperDeriv_eq`,
  `Papers.«arxiv-2509.26274».crandallLowerDeriv_eq`,
  `Papers.«arxiv-2509.26274».incompleteBesselDeriv_eq`,
  `Papers.«arxiv-2509.26274».tendsto_crandallUpperDeriv_zero`,
  `Papers.«arxiv-2509.26274».crandallLowerDeriv_zero`,
  `Papers.«arxiv-2509.26274».tendsto_incompleteBesselDeriv_zero`,
  `Papers.«arxiv-2509.26274».crandallUpperOriginCont`,
  `Papers.«arxiv-2509.26274».crandallLowerOriginCont`,
  `Papers.«arxiv-2509.26274».incompleteBesselOriginCont`,
  `Papers.«arxiv-2509.26274».not_integrableOn_lowerCrandall_zero_erratum`.
- Remark 4.2 (lines 860–867):
  `Papers.«arxiv-2509.26274».crandallPoly_multinomial_factorization`.
- Algorithm 1 (`alg`, lines 871–957) & Lemmas 4.3–4.5 (lines 977–1086):
  `Papers.«arxiv-2509.26274».incompleteBessel_zero_zero_eq`,
  `Papers.«arxiv-2509.26274».incompleteBessel_zero_right_eq`,
  `Papers.«arxiv-2509.26274».incompleteBessel_zero_left_eq`,
  `Papers.«arxiv-2509.26274».not_integrableOn_incompleteBessel_two_of_ne_zero_erratum`,
  `Papers.«arxiv-2509.26274».incompleteBessel_reflection_eq`,
  `Papers.«arxiv-2509.26274».incompleteBessel_le_exp_bound_eq`,
  `Papers.«arxiv-2509.26274».alg1AsymBound`,
  `Papers.«arxiv-2509.26274».alg1AsymBound_eq_lemma45`,
  `Papers.«arxiv-2509.26274».incompleteBessel_lt_of_alg1AsymBound_lt`,
  `Papers.«arxiv-2509.26274».alg1SeriesApprox`,
  `Papers.«arxiv-2509.26274».tendsto_alg1SeriesApprox`,
  `Papers.«arxiv-2509.26274».alg1RecurrenceStep`,
  `Papers.«arxiv-2509.26274».alg1SwapReflect_eq`.
- Erratum 3 formal counterexamples (`thm:crandall`, lines 405–418):
  `Papers.«arxiv-2509.26274».upperCrandall_zero_ne_neg_half_nu`,
  `Papers.«arxiv-2509.26274».crandallUnsignedDerivRHS`,
  `Papers.«arxiv-2509.26274».crandall_unsigned_deriv_counterexample`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix Pointwise Real

namespace Papers.arxiv_2509_26274

/-! ### 1. Analytic Derivatives of Crandall and Incomplete Bessel Functions (Lemma 4.1) -/

private lemma sum_iicFinset_eq_filter_half_degree {d : ℕ} {M : Type*} [AddCommMonoid M]
    (α : MultiIndex d) (f : MultiIndex d → M)
    (hvan : ∀ β : MultiIndex d, ¬ 2 • β ≤ α → f β = 0) :
    (∑ β ∈ α.iicFinset, f β) =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree), f β := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun β hβ hnot ↦ ?_).symm
  refine hvan β fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hβ, ?_⟩)
  have hdeg := MultiIndex.degree_le_half_of_two_smul_le h2
  omega

/-- **Lemma 4.1a (Multi-Index Derivatives of the Upper Crandall Function $G_\nu$)**
(`der-crandall`, `main.tex` lines 792–794): for $\nu \in \mathbb{R}$, $\bm\alpha \in
\mathbb{N}^d$, and $\bm r \in \mathbb{R}^d \setminus \{\bm 0\}$,
$G_\nu^{(\bm\alpha)}(\bm r) = \sum_{|\bm\beta| \le |\bm\alpha|/2} p_{\bm\alpha, \bm\beta}(\bm r)\,
G_{\nu + 2|\bm\alpha| - 2|\bm\beta|}(\bm r)$. -/
theorem crandallUpperDeriv_eq (ν : ℝ) {d : ℕ} (α : MultiIndex d) {r : Fin d → ℝ} (hr : r ≠ 0) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ Real.upperCrandall ν (WithLp.toLp 2 y)) r =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree),
        Real.crandallPoly α β r *
          Real.upperCrandall (ν + 2 * (α.degree : ℝ) - 2 * (β.degree : ℝ)) (WithLp.toLp 2 r) := by
  rw [Real.partialDerivVec_upperCrandall ν α hr]
  exact sum_iicFinset_eq_filter_half_degree α _ fun β hβ ↦ by
    rw [Real.crandallPoly_eq_zero_of_not_two_smul_le hβ, zero_mul]

/-- Complex-analytic counterpart of `crandallUpperDeriv_eq` for $\nu \in \mathbb{C}$ and
$\bm u$ in the open complex cone (`main.tex` lines 790–794). -/
theorem crandallUpperDeriv_complex_eq (ν : ℂ) {d : ℕ} (α : MultiIndex d) {u : Fin d → ℂ}
    (hu : Complex.inComplexCone u) :
    partialDerivVec ℂ α (Complex.upperCrandall ν) u =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree),
        Complex.crandallPoly α β u *
          Complex.upperCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u := by
  rw [Complex.partialDerivVec_upperCrandall ν α hu]
  exact sum_iicFinset_eq_filter_half_degree α _ fun β hβ ↦ by
    rw [Complex.crandallPoly_eq_zero_of_not_two_smul_le hβ, zero_mul]

/-- **Lemma 4.1b (Multi-Index Derivatives of the Lower Crandall Function $g_\nu$)**
(`der-crandall`, `main.tex` lines 795–797): for $\nu \notin -2\mathbb{N}_0$, $\bm\alpha \in
\mathbb{N}^d$, and all $\bm r \in \mathbb{R}^d$,
$g_\nu^{(\bm\alpha)}(\bm r) = \sum_{|\bm\beta| \le |\bm\alpha|/2} p_{\bm\alpha, \bm\beta}(\bm r)\,
g_{\nu + 2|\bm\alpha| - 2|\bm\beta|}(\bm r)$. -/
theorem crandallLowerDeriv_eq {ν : ℝ} (hν : ∀ j : ℕ, ν + 2 * (j : ℝ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) (r : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ Real.lowerCrandall ν (WithLp.toLp 2 y)) r =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree),
        Real.crandallPoly α β r *
          Real.lowerCrandall (ν + 2 * (α.degree : ℝ) - 2 * (β.degree : ℝ)) (WithLp.toLp 2 r) := by
  rw [Real.partialDerivVec_lowerCrandall hν α r]
  exact sum_iicFinset_eq_filter_half_degree α _ fun β hβ ↦ by
    rw [Real.crandallPoly_eq_zero_of_not_two_smul_le hβ, zero_mul]

/-- Complex-analytic counterpart of `crandallLowerDeriv_eq` for $\nu \in \mathbb{C} \setminus
(-2\mathbb{N}_0)$ (`main.tex` lines 795–797). -/
theorem crandallLowerDeriv_complex_eq {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) (u : Fin d → ℂ) :
    partialDerivVec ℂ α (Complex.lowerCrandall ν) u =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree),
        Complex.crandallPoly α β u *
          Complex.lowerCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u := by
  rw [Complex.partialDerivVec_lowerCrandall hν α u]
  exact sum_iicFinset_eq_filter_half_degree α _ fun β hβ ↦ by
    rw [Complex.crandallPoly_eq_zero_of_not_two_smul_le hβ, zero_mul]

/-- **Lemma 4.1c (Multi-Index Derivatives of the Incomplete Bessel Function $G_\nu(\bm k, \bm r)$)**
(`der-crandall`, `main.tex` line 798): for $\bm k \neq \bm 0$ (or $\nu \notin 2\mathbb{N}_0$),
$G_\nu^{(\bm\alpha)}(\bm k, \bm r) = \sum_{|\bm\beta| \le |\bm\alpha|/2}
p_{\bm\alpha, \bm\beta}(\bm r)\,G_{\nu - 2|\bm\alpha| + 2|\bm\beta|}(\bm k, \bm r)$. -/
theorem incompleteBesselDeriv_eq {ν : ℝ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ∀ j : ℕ, -ν + 2 * (j : ℝ) ≠ 0) (α : MultiIndex m) (r : Fin m → ℝ) :
    partialDerivVec ℝ α (fun y : Fin m → ℝ ↦ Real.incompleteBessel ν k (WithLp.toLp 2 y)) r =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree),
        Real.crandallPoly α β r *
          Real.incompleteBessel (ν - 2 * (α.degree : ℝ) + 2 * (β.degree : ℝ)) k
            (WithLp.toLp 2 r) := by
  rw [Real.partialDerivVec_incompleteBessel hkν α r]
  exact sum_iicFinset_eq_filter_half_degree α _ fun β hβ ↦ by
    rw [Real.crandallPoly_eq_zero_of_not_two_smul_le hβ, zero_mul]

/-- Complex-analytic counterpart of `incompleteBesselDeriv_eq` (`main.tex` line 798). -/
theorem incompleteBesselDeriv_complex_eq {ν : ℂ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ∀ j : ℕ, -ν + 2 * (j : ℂ) ≠ 0) (α : MultiIndex m) (u : Fin m → ℂ) :
    partialDerivVec ℂ α (Complex.incompleteBessel ν k) u =
      ∑ β ∈ α.iicFinset.filter (fun β ↦ 2 * β.degree ≤ α.degree),
        Complex.crandallPoly α β u *
          Complex.incompleteBessel (ν - 2 * (α.degree : ℂ) + 2 * (β.degree : ℂ)) k u := by
  rw [Complex.partialDerivVec_incompleteBessel hkν α u]
  exact sum_iicFinset_eq_filter_half_degree α _ fun β hβ ↦ by
    rw [Complex.crandallPoly_eq_zero_of_not_two_smul_le hβ, zero_mul]

/-- **Lemma 4.1 Origin Limit for $G_\nu^{(\bm\alpha)}$** (`eq:derG`, `main.tex` lines 808–810):
when $\nu + |\bm\alpha| < 0$, $G_\nu^{(\bm\alpha)}(\bm r) \to
-2\chi(\bm\alpha)\frac{p_{\bm\alpha, \bm\alpha/2}(\bm 0)}{\nu + |\bm\alpha|}$ as
$\bm r \to \bm 0$ ($\bm r \neq \bm 0$). -/
theorem tendsto_crandallUpperDeriv_zero {ν : ℝ} {d : ℕ} {α : MultiIndex d}
    (hν : ν + (α.degree : ℝ) < 0) :
    Tendsto (partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ Real.upperCrandall ν (WithLp.toLp 2 y)))
      (𝓝[≠] (0 : Fin d → ℝ))
      (𝓝 (-2 * (α.evenParityIndicator : ℝ) * Real.crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℝ)))) :=
  Real.tendsto_partialDerivVec_upperCrandall_zero hν

/-- **Lemma 4.1 Origin Evaluation for $g_\nu^{(\bm\alpha)}$** (`eq:derG`, `main.tex` lines 812–814):
for $\nu \notin -2\mathbb{N}_0$ (including all $\mathrm{Re}(\nu) + |\bm\alpha| > 0$ off
$-2\mathbb{N}_0$), $g_\nu^{(\bm\alpha)}(\bm 0) =
2\chi(\bm\alpha)\frac{p_{\bm\alpha, \bm\alpha/2}(\bm 0)}{\nu + |\bm\alpha|}$. -/
theorem crandallLowerDeriv_zero {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) :
    partialDerivVec ℂ α (Complex.lowerCrandall ν) (0 : Fin d → ℂ) =
      2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℂ)) :=
  Complex.partialDerivVec_lowerCrandall_zero hν α

/-- **Lemma 4.1 Origin Limit for $G_\nu^{(\bm\alpha)}(\bm k, \bm r)$** (`main.tex` lines 818–823):
when $\nu - |\bm\alpha| < 0$, $G_\nu^{(\bm\alpha)}(\bm k, \bm r) \to
-2\chi(\bm\alpha)\frac{p_{\bm\alpha, \bm\alpha/2}(\bm 0)}{\nu - |\bm\alpha|}$ as
$(\bm k, \bm r) \to (\bm 0, \bm 0)$ with $\bm k \neq \bm 0$. -/
theorem tendsto_incompleteBesselDeriv_zero {ν : ℝ} {n m : ℕ} {α : MultiIndex m}
    (hν : ν - (α.degree : ℝ) < 0) :
    Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) ↦
        partialDerivVec ℝ α (fun y : Fin m → ℝ ↦ Real.incompleteBessel ν p.1 (WithLp.toLp 2 y))
          p.2)
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) | p.1 ≠ 0}] (0, 0))
      (𝓝 (-2 * (α.evenParityIndicator : ℝ) * Real.crandallPoly α (α / 2) 0 /
        (ν - (α.degree : ℝ)))) :=
  Real.tendsto_partialDerivVec_incompleteBessel_zero hν

/-- Meromorphic continuation of $G_\nu^{(\bm\alpha)}(\bm 0)$ to $\nu \in \mathbb{C} \setminus
\{-|\bm\alpha|\}$ (`main.tex` line 816). -/
def crandallUpperOriginCont {d : ℕ} (α : MultiIndex d) (ν : ℂ) : ℂ :=
  -2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 / (ν + (α.degree : ℂ))

/-- Defining formula for `Papers.«arxiv-2509.26274».crandallUpperOriginCont`. -/
theorem crandallUpperOriginCont_def {d : ℕ} (α : MultiIndex d) (ν : ℂ) :
    crandallUpperOriginCont α ν =
      -2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℂ)) := (rfl)

/-- Holomorphy of `crandallUpperOriginCont α` on $\mathbb{C} \setminus \{-|\bm\alpha|\}$
(`main.tex` line 816). -/
theorem differentiableOn_crandallUpperOriginCont {d : ℕ} (α : MultiIndex d) :
    DifferentiableOn ℂ (crandallUpperOriginCont α) ({-(α.degree : ℂ)}ᶜ) :=
  (differentiableOn_const _).div (differentiable_id.add (differentiable_const _)).differentiableOn
    fun _ hν ↦ add_eq_zero_iff_eq_neg.not.mpr hν

/-- Meromorphic continuation of $g_\nu^{(\bm\alpha)}(\bm 0)$ to $\nu \in \mathbb{C} \setminus
\{-|\bm\alpha|\}$ (`main.tex` line 816). -/
def crandallLowerOriginCont {d : ℕ} (α : MultiIndex d) (ν : ℂ) : ℂ :=
  2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 / (ν + (α.degree : ℂ))

/-- Defining formula for `Papers.«arxiv-2509.26274».crandallLowerOriginCont`. -/
theorem crandallLowerOriginCont_def {d : ℕ} (α : MultiIndex d) (ν : ℂ) :
    crandallLowerOriginCont α ν =
      2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℂ)) := (rfl)

/-- Holomorphy of `crandallLowerOriginCont α` on $\mathbb{C} \setminus \{-|\bm\alpha|\}$
(`main.tex` line 816). -/
theorem differentiableOn_crandallLowerOriginCont {d : ℕ} (α : MultiIndex d) :
    DifferentiableOn ℂ (crandallLowerOriginCont α) ({-(α.degree : ℂ)}ᶜ) :=
  (differentiableOn_const _).div (differentiable_id.add (differentiable_const _)).differentiableOn
    fun _ hν ↦ add_eq_zero_iff_eq_neg.not.mpr hν

/-- Meromorphic continuation of $G_\nu^{(\bm\alpha)}(\bm 0, \bm 0)$ to $\nu \in \mathbb{C}
\setminus \{|\bm\alpha|\}$ (`main.tex` lines 820–823). -/
def incompleteBesselOriginCont {m : ℕ} (α : MultiIndex m) (ν : ℂ) : ℂ :=
  -2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 / (ν - (α.degree : ℂ))

/-- Defining formula for `Papers.«arxiv-2509.26274».incompleteBesselOriginCont`. -/
theorem incompleteBesselOriginCont_def {m : ℕ} (α : MultiIndex m) (ν : ℂ) :
    incompleteBesselOriginCont α ν =
      -2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        (ν - (α.degree : ℂ)) := (rfl)

/-- Holomorphy of `incompleteBesselOriginCont α` on $\mathbb{C} \setminus \{|\bm\alpha|\}$
(`main.tex` line 823). -/
theorem differentiableOn_incompleteBesselOriginCont {m : ℕ} (α : MultiIndex m) :
    DifferentiableOn ℂ (incompleteBesselOriginCont α) ({(α.degree : ℂ)}ᶜ) :=
  (differentiableOn_const _).div (differentiable_id.sub (differentiable_const _)).differentiableOn
    fun _ hν ↦ sub_ne_zero.mpr hν

/-- **Erratum 4a Witness (Unexcluded Poles $\nu \in -2\mathbb{N}_0$ of $g_\nu$)**: at $\nu = 0$, the
defining Mellin integral $2 \int_0^1 t^{\nu - 1} e^{-\pi \|\bm r\|^2 t^2}\,\mathrm{d}t$ of
$g_\nu(\bm r)$ diverges on $(0, 1)$ for every $\bm r \in \mathbb{R}^d$, and the $j = k$ series
denominator $\nu + 2k$ vanishes at $\nu = -2k$. -/
theorem not_integrableOn_lowerCrandall_zero_erratum {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    ¬ IntegrableOn (fun t : ℝ ↦ 2 * t ^ ((0 : ℝ) - 1) * Real.exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2))
        (Ioo 0 1) := by
  intro hint
  have hnot : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  refine hnot ?_
  have hc : 0 < 2 * Real.exp (-Real.pi * ‖r‖ ^ 2) := by positivity
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (2 * Real.exp (-Real.pi * ‖r‖ ^ 2))⁻¹ *
        (2 * t ^ ((0 : ℝ) - 1) * Real.exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2))) (Ioo 0 1) :=
    hint.const_mul _
  refine hdom.mono' (ContinuousOn.aestronglyMeasurable
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioo.mp ht).1.ne')
    measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), zero_sub]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hexp : Real.exp (-Real.pi * ‖r‖ ^ 2) ≤ Real.exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖r‖), ht2])
  calc t ^ (-1 : ℝ)
      = (2 * Real.exp (-Real.pi * ‖r‖ ^ 2))⁻¹ *
          (2 * t ^ (-1 : ℝ) * Real.exp (-Real.pi * ‖r‖ ^ 2)) := by
        field_simp [hc.ne']
    _ ≤ (2 * Real.exp (-Real.pi * ‖r‖ ^ 2))⁻¹ *
          (2 * t ^ (-1 : ℝ) * Real.exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
        exact mul_le_mul_of_nonneg_left hexp (mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _))

/-- **Remark 4.2 (Efficient Multinomial & Falling-Factorial Factorization of
$p_{\bm\alpha, \bm\beta}$)** (`main.tex` lines 860–867): for $2\bm\beta \le \bm\alpha$,
$\binom{\bm\alpha}{\bm\beta} = \prod_{i=1}^d \binom{\alpha_i}{\beta_i}$, the factorial quotient
$\frac{(\bm\alpha - \bm\beta)!}{(\bm\alpha - 2\bm\beta)!} =
\prod_{i=1}^d \prod_{m=0}^{\beta_i - 1} (\alpha_i - 2\beta_i + 1 + m)$ multiplies $|\bm\beta| \le
\lfloor |\bm\alpha| / 2 \rfloor$ integers, and $p_{\bm\alpha, \bm\beta}(\bm r)$ decomposes into
these products. -/
theorem crandallPoly_multinomial_factorization {d : ℕ} {α β : MultiIndex d} (h : 2 • β ≤ α)
    (r : Fin d → ℝ) :
    α.choose β = (∏ i : Fin d, (α i).choose (β i)) ∧
      (α - β).factorial / (α - 2 • β).factorial =
        (∏ i : Fin d, ∏ m ∈ Finset.range (β i), (α i - 2 * β i + 1 + m)) ∧
      β.degree ≤ α.degree / 2 ∧
      Real.crandallPoly α β r =
        (-Real.pi) ^ (α.degree - β.degree) *
          (∏ i : Fin d, ((α i).choose (β i) : ℝ)) *
          (∏ i : Fin d, ∏ m ∈ Finset.range (β i), ((α i - 2 * β i + 1 + m : ℕ) : ℝ)) *
          MultiIndex.monomial (fun i ↦ 2 * r i) (α - 2 • β) :=
  ⟨MultiIndex.choose_eq_prod α β,
    MultiIndex.factorial_sub_div_factorial_sub_two_smul h,
    MultiIndex.degree_le_half_of_two_smul_le h,
    Real.crandallPoly_eq_prod_of_two_smul_le h r⟩

/-! ### 2. Incomplete Bessel Special Cases, Reflection, Bounds, and Algorithm 1 (Section 4.2) -/

/-- **Lemma 4.3a ($G_\nu(\bm 0, \bm 0) = -2/\nu$)** (`zero`, `main.tex` lines 979–982). -/
theorem incompleteBessel_zero_zero_eq (ν : ℝ) {n m : ℕ} :
    Real.incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) =
      -2 / ν :=
  Real.incompleteBessel_zero_zero ν

/-- **Lemma 4.3b ($G_\nu(\bm k, \bm 0) = G_\nu(\bm k)$)** (`zero`, `main.tex` lines 983–987). -/
theorem incompleteBessel_zero_right_eq (ν : ℝ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    Real.incompleteBessel ν k (0 : EuclideanSpace ℝ (Fin m)) = Real.upperCrandall ν k :=
  Real.incompleteBessel_zero_right ν k

/-- **Lemma 4.3c ($G_\nu(\bm 0, \bm r) = g_{-\nu}(\bm r)$)** (`zero`, `main.tex` lines 988–991):
valid for all $\nu \notin 2\mathbb{N}_0$, and also at $\bm r = \bm 0$ for $\nu \in 2\mathbb{N}_+$.
-/
theorem incompleteBessel_zero_left_eq (ν : ℝ) {n m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    Real.incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) r = Real.lowerCrandall (-ν) r :=
  Real.incompleteBessel_zero_left ν r

/-- At $\bm r = \bm 0$ and $\nu = 2m$ ($m \ge 1$), $G_{2m}(\bm 0, \bm 0) = -1 / m$ is finite
(whereas for $\bm r \neq \bm 0$, the integral diverges, see
`not_integrableOn_incompleteBessel_two_of_ne_zero_erratum`). -/
theorem incompleteBessel_two_mul_zero_zero {n m : ℕ} {p : ℕ} (hp : 0 < p) :
    Real.incompleteBessel (2 * (p : ℝ)) (0 : EuclideanSpace ℝ (Fin n))
        (0 : EuclideanSpace ℝ (Fin m)) = -1 / (p : ℝ) := by
  rw [Real.incompleteBessel_zero_zero]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp [hp0]

/-- **Erratum 4b Witness (Inverted Condition on Line 988 of `main.tex`)**: when $\nu = 2 \in
2\mathbb{N}_+$ and $\bm r \neq \bm 0$, the integral $2\int_0^1 t^{-3} e^{-\pi \|\bm r\|^2 t^2}\,
\mathrm{d}t$ defining $G_2(\bm 0, \bm r)$ fails to be integrable on $(0, 1)$, matching the skip
condition $\bm k = \bm 0, \bm r \neq \bm 0, \nu \in 2\mathbb{N}$ on line 1182 and refuting the
inverted wording "where $\bm r \neq \bm 0$ if $\nu \in 2\mathbb{N}$" on line 988. -/
theorem not_integrableOn_incompleteBessel_two_of_ne_zero_erratum {m : ℕ}
    {r : EuclideanSpace ℝ (Fin m)} (hr : r ≠ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-3 : ℝ) * Real.exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2))
        (Ioo 0 1) :=
  Real.not_integrableOn_incompleteBessel_two_of_ne_zero hr

/-- **Lemma 4.4 (Incomplete Bessel Reflection Formula)** (`bessel-reflection`, `main.tex`
lines 1009–1021): for $\nu \in \mathbb{R}$ and $\bm k, \bm r \neq \bm 0$,
$G_\nu(\bm k, \bm r) = 2(\bm r^2 / \bm k^2)^{\nu/4} K_{\nu/2}(2\pi\sqrt{\bm k^2 \bm r^2}) -
G_{-\nu}(\bm r, \bm k)$. -/
theorem incompleteBessel_reflection_eq (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0) :
    Real.incompleteBessel ν k r =
      2 * (‖r‖ ^ 2 / ‖k‖ ^ 2) ^ (ν / 4) *
        Real.besselK (ν / 2) (2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
      Real.incompleteBessel (-ν) r k :=
  Real.incompleteBessel_reflection ν hk hr

/-- **Lemma 4.5 (Asymptotic Exponential Upper Bound for $G_\nu(\bm k, \bm r)$)** (`main.tex`
lines 1049–1058): for $\nu \in \mathbb{R}$ and $\bm k, \bm r \neq \bm 0$,
$G_\nu(\bm k, \bm r) \le 2(\bm k^2)^{-(\nu+1)/4} (\bm r^2)^{(\nu-1)/4}
\exp\bigl(\frac{\nu^2}{16\pi\sqrt{\bm k^2 \bm r^2}} - 2\pi\sqrt{\bm k^2 \bm r^2}\bigr)$. -/
theorem incompleteBessel_le_exp_bound_eq (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0) :
    Real.incompleteBessel ν k r ≤
      2 * (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) *
        Real.exp (ν ^ 2 / (16 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
          2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) :=
  Real.incompleteBessel_le_exp_bound ν hk hr

/-- **Algorithm 1 Cutoff Formula** (`alg`, `main.tex` line 898):
$B_{\mathrm{alg}}(\nu, x, y) = 2\sqrt{\pi}\,x^{-(\nu+1)/4} y^{(\nu-1)/4}
\exp\bigl((\nu^2 / 16 - 2 x y) / \sqrt{x y}\bigr)$ for $x = \pi\bm k^2, y = \pi\bm r^2$. -/
def alg1AsymBound (ν x y : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * x ^ (-(ν + 1) / 4) * y ^ ((ν - 1) / 4) *
    Real.exp ((ν ^ 2 / 16 - 2 * x * y) / Real.sqrt (x * y))

/-- Defining formula for `Papers.«arxiv-2509.26274».alg1AsymBound`. -/
theorem alg1AsymBound_def (ν x y : ℝ) :
    alg1AsymBound ν x y =
      2 * Real.sqrt Real.pi * x ^ (-(ν + 1) / 4) * y ^ ((ν - 1) / 4) *
        Real.exp ((ν ^ 2 / 16 - 2 * x * y) / Real.sqrt (x * y)) := (rfl)

/-- Exact algebraic equivalence between Algorithm 1's `(x, y)` cutoff bound (`main.tex` line 898)
at $x = \pi\|\bm k\|^2, y = \pi\|\bm r\|^2$ and Lemma 4.5's vector bound (`main.tex` line 1055). -/
theorem alg1AsymBound_eq_lemma45 (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0) :
    alg1AsymBound ν (Real.pi * ‖k‖ ^ 2) (Real.pi * ‖r‖ ^ 2) =
      2 * (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) *
        Real.exp (ν ^ 2 / (16 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
          2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) := by
  rw [alg1AsymBound_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk2 : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  rw [Real.mul_rpow hpi.le hk2.le, Real.mul_rpow hpi.le hr2.le, Real.sqrt_eq_rpow Real.pi]
  have hpi_cancel : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-(ν + 1) / 4) * Real.pi ^ ((ν - 1) / 4) =
      1 := by
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi,
      show (1 / 2 : ℝ) + -(ν + 1) / 4 + (ν - 1) / 4 = 0 by ring, Real.rpow_zero]
  have hsqrt_xy : Real.sqrt ((Real.pi * ‖k‖ ^ 2) * (Real.pi * ‖r‖ ^ 2)) =
      Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2) := by
    rw [show (Real.pi * ‖k‖ ^ 2) * (Real.pi * ‖r‖ ^ 2) =
      Real.pi ^ 2 * (‖k‖ ^ 2 * ‖r‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq hpi.le]
  have hexp_arg : (ν ^ 2 / 16 - 2 * (Real.pi * ‖k‖ ^ 2) * (Real.pi * ‖r‖ ^ 2)) /
      Real.sqrt ((Real.pi * ‖k‖ ^ 2) * (Real.pi * ‖r‖ ^ 2)) =
      ν ^ 2 / (16 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
        2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2) := by
    rw [hsqrt_xy]
    set S : ℝ := Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hk2 hr2)
    have hS2 : S ^ 2 = ‖k‖ ^ 2 * ‖r‖ ^ 2 := Real.sq_sqrt (mul_pos hk2 hr2).le
    rw [show 2 * (Real.pi * ‖k‖ ^ 2) * (Real.pi * ‖r‖ ^ 2) =
      2 * Real.pi ^ 2 * (‖k‖ ^ 2 * ‖r‖ ^ 2) by ring, ← hS2]
    field_simp [hpi.ne', hS_pos.ne']
  rw [hexp_arg]
  calc 2 * Real.pi ^ (1 / 2 : ℝ) *
        (Real.pi ^ (-(ν + 1) / 4) * (‖k‖ ^ 2) ^ (-(ν + 1) / 4)) *
        (Real.pi ^ ((ν - 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4)) *
        Real.exp (ν ^ 2 / (16 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
          2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2))
      = 2 * (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-(ν + 1) / 4) * Real.pi ^ ((ν - 1) / 4)) *
          (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) *
          Real.exp (ν ^ 2 / (16 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
            2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) := by ring
    _ = 2 * (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) *
          Real.exp (ν ^ 2 / (16 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
            2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) := by rw [hpi_cancel]; ring

/-- **Algorithm 1 Asymptotic Cutoff Correctness** (`alg`, `main.tex` lines 898–902): whenever
`alg1AsymBound ν (π ‖k‖^2) (π ‖r‖^2) < ε` (with $\varepsilon = 10^{-16}$ in Algorithm 1),
$0 < G_\nu(\bm k, \bm r) < \varepsilon$. -/
theorem incompleteBessel_lt_of_alg1AsymBound_lt {ν ε : ℝ} {n m : ℕ}
    {k : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0)
    (hcut : alg1AsymBound ν (Real.pi * ‖k‖ ^ 2) (Real.pi * ‖r‖ ^ 2) < ε) :
    0 < Real.incompleteBessel ν k r ∧ Real.incompleteBessel ν k r < ε :=
  ⟨Real.incompleteBessel_pos ν hk r,
    (incompleteBessel_le_exp_bound_eq ν hk hr).trans_lt
      ((alg1AsymBound_eq_lemma45 ν hk hr).symm ▸ hcut)⟩

/-- **Algorithm 1 Power-Series Partial Sum** (`alg`, `main.tex` lines 920–925):
$S_N(s, \bm k, y) = \sum_{j=0}^N G_{-2(s+j)}(\bm k)\,(-y)^j / j!$ ($N = 20$ in Algorithm 1). -/
def alg1SeriesApprox (s : ℝ) {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (y : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    Real.upperCrandall (-2 * (s + (j : ℝ))) k * (-y) ^ j / (j.factorial : ℝ)

/-- Defining formula for `Papers.«arxiv-2509.26274».alg1SeriesApprox`. -/
theorem alg1SeriesApprox_def (s : ℝ) {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (y : ℝ) (N : ℕ) :
    alg1SeriesApprox s k y N =
      ∑ j ∈ Finset.range (N + 1),
        Real.upperCrandall (-2 * (s + (j : ℝ))) k * (-y) ^ j / (j.factorial : ℝ) := (rfl)

/-- **Convergence of Algorithm 1's Series Expansion** (`alg`, `main.tex` lines 920–925): for
$\bm k \neq \bm 0$, $s = -\nu / 2$, and $y = \pi \|\bm r\|^2$, `alg1SeriesApprox (-ν / 2) k (π
‖r‖^2) N` converges as $N \to \infty$ to $G_\nu(\bm k, \bm r)$. -/
theorem tendsto_alg1SeriesApprox (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0)
    (r : EuclideanSpace ℝ (Fin m)) :
    Tendsto (alg1SeriesApprox (-ν / 2) k (Real.pi * ‖r‖ ^ 2)) atTop
      (𝓝 (Real.incompleteBessel ν k r)) := by
  have hsum := (Real.hasSum_incompleteBessel_series ν hk r).tendsto_sum_nat
  have hshift := hsum.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun N ↦ ?_
  simp only [Function.comp_apply, alg1SeriesApprox_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnu : -2 * (-ν / 2 + (j : ℝ)) = ν - 2 * (j : ℝ) := by ring
  rw [hnu, show -(Real.pi * ‖r‖ ^ 2) = -Real.pi * ‖r‖ ^ 2 by ring]; ring

/-- **Algorithm 1 Three-Term Recurrence Step** (`alg`, `main.tex` lines 934–938): single step of
the Slevinsky–Safaee rational recurrence for $x + y \ge 3/2$. -/
def alg1RecurrenceStep (x y s : ℝ) (j : ℕ) (u₁ u₂ u₃ : ℝ) : ℝ :=
  ((x - y + s + 1 + 2 * ((j : ℝ) - 1)) * u₃ +
    (2 * y - s - ((j : ℝ) - 1)) * u₂ - y * u₁) / (j : ℝ)

/-- Defining formula for `Papers.«arxiv-2509.26274».alg1RecurrenceStep`. -/
theorem alg1RecurrenceStep_def (x y s : ℝ) (j : ℕ) (u₁ u₂ u₃ : ℝ) :
    alg1RecurrenceStep x y s j u₁ u₂ u₃ =
      ((x - y + s + 1 + 2 * ((j : ℝ) - 1)) * u₃ +
        (2 * y - s - ((j : ℝ) - 1)) * u₂ - y * u₁) / (j : ℝ) := (rfl)

/-- **Algorithm 1 Swapped-Parameter Post-Reflection Exactness** (`alg`, `main.tex` lines 906–909
and 950–952): after swapping $(s, x, y) \leftarrow (\nu / 2, \pi\|\bm r\|^2, \pi\|\bm k\|^2)$,
$2(x_{\mathrm{swap}} / y_{\mathrm{swap}})^{s_{\mathrm{swap}} / 2}
K_{s_{\mathrm{swap}}}(2\sqrt{x_{\mathrm{swap}} y_{\mathrm{swap}}}) - G_{-\nu}(\bm r, \bm k) =
G_\nu(\bm k, \bm r)$. -/
theorem alg1SwapReflect_eq (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0) :
    let s_swap := ν / 2
    let x_swap := Real.pi * ‖r‖ ^ 2
    let y_swap := Real.pi * ‖k‖ ^ 2
    2 * (x_swap / y_swap) ^ (s_swap / 2) *
        Real.besselK s_swap (2 * Real.sqrt (x_swap * y_swap)) -
      Real.incompleteBessel (-ν) r k =
      Real.incompleteBessel ν k r := by
  intro s_swap x_swap y_swap
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : x_swap / y_swap = ‖r‖ ^ 2 / ‖k‖ ^ 2 := by
    dsimp [x_swap, y_swap]; field_simp [hpi.ne']
  have hprod : 2 * Real.sqrt (x_swap * y_swap) =
      2 * Real.pi * Real.sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2) := by
    dsimp [x_swap, y_swap]
    rw [show (Real.pi * ‖r‖ ^ 2) * (Real.pi * ‖k‖ ^ 2) =
      Real.pi ^ 2 * (‖k‖ ^ 2 * ‖r‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq hpi.le]; ring
  have hexp : s_swap / 2 = ν / 4 := by dsimp [s_swap]; ring
  rw [hdiv, hprod, hexp, incompleteBessel_reflection_eq ν hk hr]

/-! ### 3. Erratum 3 Formal Counterexamples (`thm:crandall`, Lines 405–418) -/

/-- **Erratum 3b Counterexample ($G_\nu(\bm 0) = -2/\nu \neq -\nu/2$)**: at $\nu = 1$,
$G_1(\bm 0) = -2$, refuting the typo $G_\nu(\bm 0) = -\nu / 2$ on line 418 of `main.tex`. -/
theorem upperCrandall_zero_ne_neg_half_nu {d : ℕ} :
    Complex.upperCrandall (1 : ℂ) (0 : Fin d → ℂ) ≠ -(1 : ℂ) / 2 := by
  rw [Complex.upperCrandall_zero]
  norm_num

/-- Literal unsigned right-hand side of `main.tex` lines 405–412 (omitting $(-1)^{|\bm\alpha|}$ on
$G_\nu^{(\bm\alpha)}$ and $g_\nu^{(\bm\alpha)}$). -/
def crandallUnsignedDerivRHS {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (α : MultiIndex d) (r : Fin d → ℝ) : ℂ :=
  (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
    ((∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
        ((lam : ℂ) ^ α.degree)⁻¹ *
          partialDerivVec ℂ α (Complex.upperCrandall ν)
            (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) -
      (∑ z ∈ L_near,
        ((lam : ℂ) ^ α.degree)⁻¹ *
          partialDerivVec ℂ α (Complex.lowerCrandall ν)
            (fun i ↦ (z i - r i) / (lam : ℂ))) +
      ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
        ∑' k : ↑(bravaisDualLattice A),
          (∏ i : Fin n,
            (-2 * Real.pi * Complex.I * ((k : Fin n → ℝ) i : ℂ)) ^ (projPar hn α i)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * ((projPar hn r i : ℝ) : ℂ)) *
          ((lam : ℂ) ^ MultiIndex.degree (projPerp hn α))⁻¹ *
          partialDerivVec ℂ (projPerp hn α)
            (Complex.incompleteBessel ((n : ℂ) - ν)
              (WithLp.toLp 2 (lam • (k : Fin n → ℝ))))
            (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)))

/-- Defining formula for `Papers.«arxiv-2509.26274».crandallUnsignedDerivRHS`. -/
theorem crandallUnsignedDerivRHS_def {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (α : MultiIndex d) (r : Fin d → ℝ) :
    crandallUnsignedDerivRHS hn A L_near lam ν α r =
      (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
        ((∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
            ((lam : ℂ) ^ α.degree)⁻¹ *
              partialDerivVec ℂ α (Complex.upperCrandall ν)
                (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) -
          (∑ z ∈ L_near,
            ((lam : ℂ) ^ α.degree)⁻¹ *
              partialDerivVec ℂ α (Complex.lowerCrandall ν)
                (fun i ↦ (z i - r i) / (lam : ℂ))) +
          ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
            ∑' k : ↑(bravaisDualLattice A),
              (∏ i : Fin n,
                (-2 * Real.pi * Complex.I * ((k : Fin n → ℝ) i : ℂ)) ^ (projPar hn α i)) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * ((projPar hn r i : ℝ) : ℂ)) *
              ((lam : ℂ) ^ MultiIndex.degree (projPerp hn α))⁻¹ *
              partialDerivVec ℂ (projPerp hn α)
                (Complex.incompleteBessel ((n : ℂ) - ν)
                  (WithLp.toLp 2 (lam • (k : Fin n → ℝ))))
                (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ))) := (rfl)

/-- **Erratum 3a Counterexample (Missing $(-1)^{|\bm\alpha|}$ Sign in Theorem 2.6)**:
at $d = n = 1$, $A = 1$, $L_{\mathrm{near}} = \{0, 1\}$, $\nu = 3$, $\lambda = 1$,
$\bm\alpha = (1)$, and $\bm r = 0 \notin L_{\mathrm{far}} = \mathbb{Z} \setminus \{0, 1\}$,
all hypotheses of Theorem 2.6 hold ($\mathrm{Re}(\nu) = 3 > 1 = n$), yet the literal unsigned
formula on lines 405–412 of `main.tex` evaluates to $+3 \neq -3 =
\partial^{(1)} Z_{L_{\mathrm{far}}, 3}(0)$. -/
theorem crandall_unsigned_deriv_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L_near : Finset (Fin 1 → ℝ) := {(0 : Fin 1 → ℝ), fun _ ↦ (1 : ℝ)}
    let α₁ : MultiIndex 1 := fun _ ↦ 1
    crandallUnsignedDerivRHS le_rfl A L_near 1 (3 : ℂ) α₁ 0 ≠
      partialDerivVec ℝ α₁
        (setZeta (bravaisLattice (d := 1) A \ (L_near : Set (Fin 1 → ℝ))) (3 : ℂ)) 0 := by
  classical
  intro A L_near α₁
  have hA : A.det ≠ 0 := by simp [A]
  have hnear : (L_near : Set (Fin 1 → ℝ)) ⊆ bravaisLattice (d := 1) A := by
    intro z hz
    rw [bravaisLattice_def]
    simp only [L_near, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨0, ?_⟩; ext i; simp [bravaisVec_def, embedPar_def, A]
    · refine ⟨fun _ ↦ 1, ?_⟩; ext i; simp [bravaisVec_def, embedPar_def, A]
  have hr : (0 : Fin 1 → ℝ) ∉ bravaisLattice (d := 1) A \ (L_near : Set (Fin 1 → ℝ)) := by
    intro h0; exact h0.2 (by simp [L_near])
  have hν : ((1 : ℕ) : ℝ) < (3 : ℂ).re := by norm_num
  have hdeg_α₁ : α₁.degree = 1 := by simp [α₁, MultiIndex.degree_def]
  have hperp_α₁ : projPerp (le_rfl : 1 ≤ 1) α₁ = 0 := by
    ext j; exact Fin.elim0 j
  have hdual_zero :
      (∑' k : ↑(bravaisDualLattice A),
        (∏ i : Fin 1,
          (-2 * Real.pi * Complex.I * ((k : Fin 1 → ℝ) i : ℂ)) ^ (projPar le_rfl α₁ i)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin 1, ((k : Fin 1 → ℝ) i : ℂ) * ((projPar le_rfl (0 : Fin 1 → ℝ) i : ℝ) : ℂ)) *
        (((1 : ℝ) : ℂ) ^ MultiIndex.degree (projPerp le_rfl α₁))⁻¹ *
        partialDerivVec ℂ (projPerp le_rfl α₁)
          (Complex.incompleteBessel (((1 : ℕ) : ℂ) - (3 : ℂ))
            (WithLp.toLp 2 ((1 : ℝ) • (k : Fin 1 → ℝ))))
          (fun j ↦ ((projPerp le_rfl (0 : Fin 1 → ℝ) j : ℝ) : ℂ) / ((1 : ℝ) : ℂ))) = 0 := by
    let e_d : (Fin 1 → ℤ) ≃ ↑(bravaisDualLattice A) :=
      (Equiv.ofInjective _ (bravaisDualVec_injective hA)).trans
        ⟨fun x ↦ ⟨x.1, (bravaisDualLattice_def A).symm ▸ x.2⟩,
         fun x ↦ ⟨x.1, (bravaisDualLattice_def A) ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have he_d_coe : ∀ l : Fin 1 → ℤ, (e_d l : Fin 1 → ℝ) = bravaisDualVec A l := fun _ ↦ rfl
    rw [← e_d.tsum_eq]
    let g_odd : (Fin 1 → ℤ) → ℂ := fun l ↦
      (-2 * Real.pi * Complex.I * (bravaisDualVec A l 0 : ℂ)) *
        Complex.incompleteBessel (-2 : ℂ) (WithLp.toLp 2 (bravaisDualVec A l))
          (0 : Fin (1 - 1) → ℂ)
    have hcongr : ∀ l : Fin 1 → ℤ,
        (∏ i : Fin 1,
          (-2 * Real.pi * Complex.I * ((e_d l : Fin 1 → ℝ) i : ℂ)) ^ (projPar le_rfl α₁ i)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin 1, ((e_d l : Fin 1 → ℝ) i : ℂ) *
            ((projPar le_rfl (0 : Fin 1 → ℝ) i : ℝ) : ℂ)) *
        (((1 : ℝ) : ℂ) ^ MultiIndex.degree (projPerp le_rfl α₁))⁻¹ *
        partialDerivVec ℂ (projPerp le_rfl α₁)
          (Complex.incompleteBessel (((1 : ℕ) : ℂ) - (3 : ℂ))
            (WithLp.toLp 2 ((1 : ℝ) • (e_d l : Fin 1 → ℝ))))
          (fun j ↦ ((projPerp le_rfl (0 : Fin 1 → ℝ) j : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) = g_odd l := by
      intro l
      simp only [he_d_coe]
      have h0_perp : (fun j : Fin (1 - 1) ↦
          ((projPerp le_rfl (0 : Fin 1 → ℝ) j : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) = 0 := by
        ext j; exact Fin.elim0 j
      rw [hperp_α₁, h0_perp, partialDerivVec_zero]
      simp [g_odd, α₁, projPar_def, MultiIndex.degree_def,
        show (1 : ℂ) - 3 = -2 by norm_num]
    rw [tsum_congr hcongr]
    have hneg : ∀ l : Fin 1 → ℤ, g_odd (-l) = -g_odd l := fun l ↦ by
      dsimp [g_odd]
      have hbv : bravaisDualVec A (-l) = -bravaisDualVec A l := by
        ext i; simp [bravaisDualVec_def, A]
      have hib : Complex.incompleteBessel (-2 : ℂ) (WithLp.toLp 2 (-bravaisDualVec A l))
          (0 : Fin (1 - 1) → ℂ) =
          Complex.incompleteBessel (-2 : ℂ) (WithLp.toLp 2 (bravaisDualVec A l))
            (0 : Fin (1 - 1) → ℂ) := by
        rw [Complex.incompleteBessel_def, Complex.incompleteBessel_def]
        have heq0 : (WithLp.toLp 2 (-bravaisDualVec A l) = 0) ↔
            (WithLp.toLp 2 (bravaisDualVec A l) = 0) := by
          constructor <;> intro h0
          · have h1 : bravaisDualVec A l = 0 := neg_eq_zero.mp (congrArg WithLp.ofLp h0)
            simp [h1]
          · have h1 : bravaisDualVec A l = 0 := congrArg WithLp.ofLp h0
            simp [h1]
        have hnorm : ‖WithLp.toLp 2 (-bravaisDualVec A l)‖ =
            ‖WithLp.toLp 2 (bravaisDualVec A l)‖ :=
          norm_neg (WithLp.toLp 2 (bravaisDualVec A l))
        by_cases hk0 : WithLp.toLp 2 (bravaisDualVec A l) = 0
        · rw [ite_eq_left (heq0.mpr hk0), ite_eq_left hk0]
        · rw [ite_eq_right (heq0.not.mpr hk0), ite_eq_right hk0, hnorm]
      rw [hbv, Pi.neg_apply, Complex.ofReal_neg, hib]; ring
    have hts : (∑' l : Fin 1 → ℤ, g_odd l) = -(∑' l : Fin 1 → ℤ, g_odd l) := by
      calc (∑' l : Fin 1 → ℤ, g_odd l)
          = ∑' l : Fin 1 → ℤ, g_odd (-l) := ((Equiv.neg (Fin 1 → ℤ)).tsum_eq g_odd).symm
        _ = ∑' l : Fin 1 → ℤ, -g_odd l := tsum_congr hneg
        _ = -(∑' l : Fin 1 → ℤ, g_odd l) := tsum_neg
    linear_combination (1 / 2 : ℂ) * hts
  have htrue :=
    partialDerivVec_setZeta_eq_crandall Nat.one_pos le_rfl hA hnear zero_lt_one hν α₁ hr
  have hopp : crandallUnsignedDerivRHS le_rfl A L_near 1 (3 : ℂ) α₁ 0 =
      -partialDerivVec ℝ α₁
        (setZeta (bravaisLattice (d := 1) A \ (L_near : Set (Fin 1 → ℝ))) (3 : ℂ)) 0 := by
    rw [htrue, crandallUnsignedDerivRHS_def, hdual_zero, mul_zero, add_zero, hdeg_α₁]
    simp only [pow_one, Complex.ofReal_one, inv_one, one_mul, neg_one_mul, tsum_neg,
      Finset.sum_neg_distrib]
    ring
  let z_neg1 : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
  let L_sym_near : Finset (Fin 1 → ℝ) := {z_neg1, (0 : Fin 1 → ℝ), fun _ ↦ (1 : ℝ)}
  set L_far := bravaisLattice (d := 1) A \ (L_near : Set (Fin 1 → ℝ))
  set L_sym := bravaisLattice (d := 1) A \ (L_sym_near : Set (Fin 1 → ℝ))
  have hz_mem_far : z_neg1 ∈ L_far := by
    rw [Set.mem_sdiff, bravaisLattice_def]
    refine ⟨⟨fun _ ↦ -1, ?_⟩, ?_⟩
    · ext i; simp [bravaisVec_def, embedPar_def, A, z_neg1]
    · simp only [L_near, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro (h1 | h2)
      · have := congr_fun h1 0; norm_num [z_neg1] at this
      · have := congr_fun h2 0; norm_num [z_neg1] at this
  have hsym_near_sub : (L_sym_near : Set (Fin 1 → ℝ)) ⊆ bravaisLattice (d := 1) A := by
    intro z hz
    simp only [L_sym_near, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hz_mem_far.1
    · exact hnear (by simp [L_near])
    · exact hnear (by simp [L_near])
  have hsplit_ball : ∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) (1 / 2),
      setZeta L_far (3 : ℂ) x = ((1 + x 0 : ℝ) : ℂ) ^ (-3 : ℂ) + setZeta L_sym (3 : ℂ) x := by
    intro x hx
    have hx0_abs : |x 0| < 1 / 2 := by
      have hd : ‖x - 0‖ < 1 / 2 := mem_ball_iff_norm.mp hx
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - 0) 0).trans_lt hd
    have hx_not_far : x ∉ L_far := by
      rintro ⟨hm_mem, hnot_near⟩
      rw [bravaisLattice_def] at hm_mem
      rcases hm_mem with ⟨m, rfl⟩
      have hm0 : |(m 0 : ℝ)| < 1 / 2 := by
        simpa [bravaisVec_def, embedPar_def, A] using hx0_abs
      have hm_eq : m 0 = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        linarith
      refine hnot_near ?_
      have hz0 : bravaisVec (d := 1) A m = 0 := by
        ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A, hm_eq]
      rw [hz0]; simp [L_near]
    have hx_not_sym : x ∉ L_sym := fun h ↦ hx_not_far ⟨h.1, fun hn ↦ h.2 (by
      simp only [L_near, L_sym_near, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hn ⊢
      tauto)⟩
    rw [setZeta_of_notMem (3 : ℂ) hx_not_far, setZeta_of_notMem (3 : ℂ) hx_not_sym]
    let f_term : (Fin 1 → ℝ) → ℂ := fun z ↦ ((‖WithLp.toLp 2 (z - x)‖ : ℝ) : ℂ) ^ (-3 : ℂ)
    have hunion : ({z_neg1} : Set (Fin 1 → ℝ)) ∪ L_sym = L_far := by
      ext z; simp only [L_far, L_sym, L_near, L_sym_near, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff]
      constructor
      · rintro (rfl | ⟨hzB, hnot⟩)
        · exact ⟨hz_mem_far.1, by simpa [L_near] using hz_mem_far.2⟩
        · exact ⟨hzB, by tauto⟩
      · rintro ⟨hzB, hnot⟩
        by_cases hz1 : z = z_neg1
        · exact Or.inl hz1
        · exact Or.inr ⟨hzB, by tauto⟩
    have hdisj : Disjoint ({z_neg1} : Set (Fin 1 → ℝ)) L_sym := by
      rw [Set.disjoint_singleton_left]
      intro h; exact h.2 (by simp [L_sym_near])
    have hs1 : Summable (fun z : ↑({z_neg1} : Set (Fin 1 → ℝ)) ↦ f_term z.1) :=
      (Set.finite_singleton z_neg1).summable f_term
    have hs2 : Summable (fun z : ↑L_sym ↦ f_term z.1) := by
      refine (summable_setZeta_bravais_far Nat.one_pos le_rfl hA Set.sdiff_subset hν x).congr
        fun z ↦ ?_
      have hne : (z : Fin 1 → ℝ) ≠ x := fun heq ↦ hx_not_sym (heq ▸ z.2)
      exact ite_eq_right hne
    have hu : (∑' z : ↑(({z_neg1} : Set (Fin 1 → ℝ)) ∪ L_sym), f_term z.1) =
        (∑' z : ↑({z_neg1} : Set (Fin 1 → ℝ)), f_term z.1) + (∑' z : ↑L_sym, f_term z.1) :=
      Summable.tsum_union_of_disjoint hdisj hs1 hs2
    let e_u : ↑(({z_neg1} : Set (Fin 1 → ℝ)) ∪ L_sym) ≃ ↑L_far :=
      ⟨fun z ↦ ⟨z.1, hunion ▸ z.2⟩, fun z ↦ ⟨z.1, hunion.symm ▸ z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hs1_eq : (∑' z : ↑({z_neg1} : Set (Fin 1 → ℝ)), f_term z.1) = f_term z_neg1 := by
      let e1 : Unit ≃ ↑({z_neg1} : Set (Fin 1 → ℝ)) :=
        ⟨fun _ ↦ ⟨z_neg1, rfl⟩, fun _ ↦ (), fun _ ↦ rfl,
          fun ⟨z, hz⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hz).symm⟩
      rw [← e1.tsum_eq, tsum_fintype]; simp [e1]
    change (∑' z : ↑L_far, f_term z.1) = _
    rw [← e_u.tsum_eq (fun z ↦ f_term z.1)]
    change (∑' z : ↑(({z_neg1} : Set (Fin 1 → ℝ)) ∪ L_sym), f_term z.1) = _
    rw [hu, hs1_eq]
    congr 1
    dsimp only [f_term]
    have hnorm1 : ‖WithLp.toLp 2 (z_neg1 - x)‖ = 1 + x 0 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Pi.sub_apply, z_neg1, Real.norm_eq_abs, sq_abs]
      have hpos : 0 < 1 + x 0 := by linarith [(abs_lt.mp hx0_abs).1]
      rw [show (-1 - x 0) ^ 2 = (1 + x 0) ^ 2 by ring, Real.sqrt_sq hpos.le]
    rw [hnorm1]
  have hsym_even : ∀ x : Fin 1 → ℝ, setZeta L_sym (3 : ℂ) (-x) = setZeta L_sym (3 : ℂ) x := by
    intro x
    have hmem_neg : ∀ z : Fin 1 → ℝ, z ∈ L_sym ↔ -z ∈ L_sym := fun z ↦ by
      simp only [L_sym, L_sym_near, bravaisLattice_def, Set.mem_sdiff, Set.mem_range,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨m, rfl⟩, hnot⟩
        refine ⟨⟨-m, by ext i; simp [bravaisVec_def, embedPar_def, A]⟩, ?_⟩
        rintro (h1 | h2 | h3)
        · refine hnot (Or.inr (Or.inr ?_))
          ext i; have := congr_fun h1 i; simp [z_neg1] at this ⊢; linarith
        · refine hnot (Or.inr (Or.inl ?_))
          ext i; have := congr_fun h2 i; simp at this ⊢; linarith
        · refine hnot (Or.inl ?_)
          ext i; have := congr_fun h3 i; simp [z_neg1] at this ⊢; linarith
      · rintro ⟨⟨m, hm⟩, hnot⟩
        refine ⟨⟨-m, by
          ext i; have := congr_fun hm i
          simp [bravaisVec_def, embedPar_def, A] at this ⊢; linarith⟩, ?_⟩
        rintro (h1 | h2 | h3)
        · refine hnot (Or.inr (Or.inr ?_)); rw [h1]; ext i; simp [z_neg1]
        · refine hnot (Or.inr (Or.inl ?_)); rw [h2]; simp
        · refine hnot (Or.inl ?_); rw [h3]; ext i; simp [z_neg1]
    let e_sym : ↑L_sym ≃ ↑L_sym :=
      { toFun := fun z ↦ ⟨-z.1, (hmem_neg z.1).mp z.2⟩
        invFun := fun z ↦ ⟨-z.1, (hmem_neg z.1).mp z.2⟩
        left_inv := fun z ↦ Subtype.ext (neg_neg z.1)
        right_inv := fun z ↦ Subtype.ext (neg_neg z.1) }
    rw [setZeta_def, setZeta_def, ← e_sym.tsum_eq]
    refine tsum_congr fun z ↦ ?_
    simp only [e_sym, Equiv.coe_fn_mk]
    have heq_iff : (-z.1 = -x) ↔ (z.1 = x) := neg_inj
    have hnorm_eq : ‖WithLp.toLp 2 (-z.1 - -x)‖ = ‖WithLp.toLp 2 (z.1 - x)‖ := by
      rw [show -z.1 - -x = -(z.1 - x) by abel,
        show WithLp.toLp 2 (-(z.1 - x)) = -WithLp.toLp 2 (z.1 - x) from rfl, norm_neg]
    by_cases hz : z.1 = x
    · rw [ite_eq_left (heq_iff.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (heq_iff.not.mpr hz), ite_eq_right hz, hnorm_eq]
  have hr_sym : (0 : Fin 1 → ℝ) ∉ L_sym := fun h ↦ h.2 (by simp [L_sym_near])
  have hsym_diff : DifferentiableAt ℝ (setZeta L_sym (3 : ℂ)) 0 := by
    have hU : IsOpen (farConeDomain L_sym) := isOpen_farConeDomain le_rfl hA Set.sdiff_subset
    have h0_cone : ofRealPi (0 : Fin 1 → ℝ) ∈ farConeDomain L_sym :=
      ofRealPi_mem_farConeDomain hr_sym
    have hp1 : ∀ j : ℕ, (3 : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
      have hre := congrArg Complex.re hj; simp at hre; linarith
    have hp2 : (1 : ℕ) = 1 ∨ ∀ j : ℕ, (3 : ℂ) - ((1 : ℕ) : ℂ) + 2 * (j : ℂ) ≠ 0 := Or.inl rfl
    have hF_diff : DifferentiableAt ℂ (crandallZeta le_rfl A L_sym_near 1 (3 : ℂ))
        (ofRealPi 0) :=
      (differentiableOn_crandallZeta le_rfl hA L_sym_near zero_lt_one hp1 hp2).differentiableAt
        (hU.mem_nhds h0_cone)
    have hF_real : DifferentiableAt ℝ
        (fun y : Fin 1 → ℝ ↦ crandallZeta le_rfl A L_sym_near 1 (3 : ℂ) (ofRealPi y)) 0 :=
      (hF_diff.restrictScalars ℝ).comp 0 (ofRealPiCLM 1).differentiableAt
    refine hF_real.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage (continuous_ofRealPi 1)).mem_nhds h0_cone] with y hy
    have hy_not : y ∉ L_sym := fun hyL ↦ by
      change ofRealPi y ∈ farConeDomain L_sym at hy
      rw [farConeDomain_def] at hy
      have hc := hy y hyL
      rw [show ofRealPi y - ofRealPi y = 0 by simp] at hc
      exact Complex.not_inComplexCone_zero hc
    exact (crandallZeta_ofRealPi_eq_setZeta Nat.one_pos le_rfl hA hsym_near_sub zero_lt_one hν
      hy_not).symm
  have hsym_deriv_zero : fderiv ℝ (setZeta L_sym (3 : ℂ)) 0 (Pi.single 0 1) = 0 := by
    have hneg_fd : HasFDerivAt (fun x : Fin 1 → ℝ ↦ setZeta L_sym (3 : ℂ) (-x))
        ((fderiv ℝ (setZeta L_sym (3 : ℂ)) 0).comp
          (-ContinuousLinearMap.id ℝ (Fin 1 → ℝ))) 0 := by
      have h1 : HasFDerivAt (setZeta L_sym (3 : ℂ)) (fderiv ℝ (setZeta L_sym (3 : ℂ)) 0) (-0) := by
        simpa using hsym_diff.hasFDerivAt
      exact h1.comp 0 (-ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).hasFDerivAt
    have heq_fd : (fderiv ℝ (setZeta L_sym (3 : ℂ)) 0).comp
        (-ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) = fderiv ℝ (setZeta L_sym (3 : ℂ)) 0 := by
      rw [← hneg_fd.fderiv, funext hsym_even]
    have hap := ContinuousLinearMap.ext_iff.mp heq_fd (Pi.single 0 1)
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at hap
    exact CharZero.eq_neg_self_iff.mp hap.symm
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hterm_fd : HasFDerivAt (fun x : Fin 1 → ℝ ↦ ((1 + x 0 : ℝ) : ℂ) ^ (-3 : ℂ))
      ((-3 : ℂ) • (Complex.ofRealCLM.comp proj0)) 0 := by
    let g_lin : (Fin 1 → ℝ) → ℂ := fun x ↦ 1 + (x 0 : ℂ)
    have hg_fd : HasFDerivAt g_lin (Complex.ofRealCLM.comp proj0) 0 := by
      have h := (hasFDerivAt_const (1 : ℂ) (0 : Fin 1 → ℝ)).add
        (Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin 1 → ℝ) proj0.hasFDerivAt)
      rw [zero_add] at h
      exact h
    have hcpow : HasDerivAt (fun w : ℂ ↦ w ^ (-3 : ℂ)) ((-3 : ℂ) * (1 : ℂ) ^ (-3 - 1 : ℂ)) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).cpow_const
        (Or.inl (by norm_num : 0 < (1 : ℂ).re))
    rw [Complex.one_cpow, mul_one] at hcpow
    have hg0 : g_lin (0 : Fin 1 → ℝ) = 1 := by simp [g_lin]
    have hfd_w := hcpow.hasFDerivAt.restrictScalars ℝ
    rw [← hg0] at hfd_w
    have hcomp := hfd_w.comp (0 : Fin 1 → ℝ) hg_fd
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp [g_lin]; push_cast; rfl)).congr_fderiv ?_
    ext x
    simp [ContinuousLinearMap.comp_apply, proj0, mul_comm]
  have hα₁_eq : α₁ = Pi.single 0 1 + 0 := by ext i; fin_cases i; simp [α₁]
  have hsum_fd : HasFDerivAt
      (fun x : Fin 1 → ℝ ↦ ((1 + x 0 : ℝ) : ℂ) ^ (-3 : ℂ) + setZeta L_sym (3 : ℂ) x)
      ((-3 : ℂ) • (Complex.ofRealCLM.comp proj0) +
        fderiv ℝ (setZeta L_sym (3 : ℂ)) 0) 0 :=
    hterm_fd.add hsym_diff.hasFDerivAt
  have hfar_fd : HasFDerivAt (setZeta L_far (3 : ℂ))
      ((-3 : ℂ) • (Complex.ofRealCLM.comp proj0) +
        fderiv ℝ (setZeta L_sym (3 : ℂ)) 0) 0 :=
    hsum_fd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
        fun x hx ↦ hsplit_ball x hx)
  have hfar_cd : ContDiffAt ℝ ((0 : MultiIndex 1).degree + 1 : ℕ) (setZeta L_far (3 : ℂ)) 0 := by
    have hU : IsOpen (farConeDomain L_far) := isOpen_farConeDomain le_rfl hA Set.sdiff_subset
    have hp1 : ∀ j : ℕ, (3 : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
      have hre := congrArg Complex.re hj; simp at hre; linarith
    have hp2 : (1 : ℕ) = 1 ∨ ∀ j : ℕ, (3 : ℂ) - ((1 : ℕ) : ℂ) + 2 * (j : ℂ) ≠ 0 := Or.inl rfl
    have hF_df : DifferentiableOn ℂ (crandallZeta le_rfl A L_near 1 (3 : ℂ))
        (farConeDomain L_far) :=
      differentiableOn_crandallZeta le_rfl hA L_near zero_lt_one hp1 hp2
    have hF_an : AnalyticAt ℂ (crandallZeta le_rfl A L_near 1 (3 : ℂ)) (ofRealPi 0) :=
      hF_df.analyticAt_of_finiteDimensional (hU.mem_nhds (ofRealPi_mem_farConeDomain hr))
    have hF_cd : ContDiffAt ℂ ((0 : MultiIndex 1).degree + 1 : ℕ)
        (crandallZeta le_rfl A L_near 1 (3 : ℂ)) (ofRealPi 0) :=
      hF_an.contDiffAt.of_le le_top
    have hcd_real : ContDiffAt ℝ ((0 : MultiIndex 1).degree + 1 : ℕ)
        (fun y : Fin 1 → ℝ ↦ crandallZeta le_rfl A L_near 1 (3 : ℂ) (ofRealPi y)) 0 :=
      (hF_cd.restrict_scalars ℝ).comp 0 (ofRealPiCLM 1).contDiff.contDiffAt
    refine hcd_real.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage (continuous_ofRealPi 1)).mem_nhds
      (ofRealPi_mem_farConeDomain hr)] with y hy
    have hy_not : y ∉ L_far := fun hyL ↦ by
      change ofRealPi y ∈ farConeDomain L_far at hy
      rw [farConeDomain_def] at hy
      have hc := hy y hyL
      rw [show ofRealPi y - ofRealPi y = 0 by simp] at hc
      exact Complex.not_inComplexCone_zero hc
    exact (crandallZeta_ofRealPi_eq_setZeta Nat.one_pos le_rfl hA hnear zero_lt_one hν
      hy_not).symm
  have hval_neg3 : partialDerivVec ℝ α₁ (setZeta L_far (3 : ℂ)) 0 = -3 := by
    rw [hα₁_eq, partialDerivVec_single_add 0 0 hfar_cd]
    have hz0 : partialDerivVec ℝ (0 : MultiIndex 1) (setZeta L_far (3 : ℂ)) =
        setZeta L_far (3 : ℂ) := by
      ext y; exact partialDerivVec_zero _ y
    rw [hz0, hfar_fd.fderiv]
    simp [hsym_deriv_zero, proj0]
  rw [hopp, hval_neg3]
  norm_num

end Papers.arxiv_2509_26274
