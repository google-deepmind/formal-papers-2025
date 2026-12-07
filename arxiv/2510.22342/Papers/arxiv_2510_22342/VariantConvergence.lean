module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Kumar, Ashutosh Sharma, Gauransh
   Dingwani, Nikhil Gupta, Vaishnavi Gupta, Ishan Bajaj, "INTHOP: A Second-Order Globally
   Convergent Method for Nonconvex Optimization", arXiv:2510.22342 (v4),
   https://arxiv.org/abs/2510.22342. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22342.Algorithms
public import Papers.arxiv_2510_22342.GlobalConvergence

import PaperLib.Optimization.FirstOrder.QuasiNewton
import TauCeti.Analysis.Calculus.Gradient

/-!
# End-to-End Variant Convergence, Concrete Algorithm Counterexample, and Nonconvex Witness

Combines the concrete interval-Hessian algorithm sequences (`inthopFixedIterates`,
`inthopA1Iterates`, and `inthopA2Iterates`) with the abstract trajectory convergence theory to
establish unconditional global gradient-norm convergence and stationary accumulation points under
compact iterate containment alone—for any symmetric interval-Hessian enclosure oracle bounded on
compact boxes, any uniformly positively bounded per-outer-step `chooseGTilde`, and any initial
Armijo trial step `θ₀ > 0`—refutes the printed `(1 + b) * A + c₁ * gTilde` denominator of the
per-step decrease lemma directly on `inthopFixedIterates` for every `AlphaMethod` and enclosure
oracle, and instantiates all three concrete variants on the two-dimensional nonconvex objective
`nonconvexDoubleWell`, verified under standard Lean axioms.

## Main declarations

* **Concrete global convergence (`INTHOP:F`, `INTHOP:A1`, `INTHOP:A2`)**:
  `Papers.arxiv_2510_22342.tendsto_grad_norm_zero_inthopFixedIterates`,
  `exists_stationary_clusterPt_inthopFixedIterates`,
  `tendsto_grad_norm_zero_inthopA1Iterates`,
  `exists_stationary_clusterPt_inthopA1Iterates`,
  `tendsto_grad_norm_zero_inthopA2Iterates`,
  `exists_stationary_clusterPt_inthopA2Iterates`.
* **Concrete `INTHOP:F` counterexample to the printed `(1 + b) * A + c₁ * gTilde` denominator**:
  `Papers.arxiv_2510_22342.sexticCounterObj`, `sexticCounterObj_def`, `sexticCounterObj_apply`,
  `contDiff_sexticCounterObj`, `counterexample_differencelemma_inthopFixedIterates`.
* **Two-dimensional nonconvex multi-variant witness**:
  `Papers.arxiv_2510_22342.nonconvexDoubleWell_all_variants_converge`.

## Source correspondence

Anchored to `Version1.tex` (`arXiv:2510.22342v4`):
- `L412–444`, `L548–591`, `L601–649`, `L685–687`, `L851–871` (`Algorithm 1`,
  `Assumption 1`): end-to-end global convergence and stationary cluster point existence for
  `INTHOP:F`, `INTHOP:A1`, and `INTHOP:A2` without external `α` boundedness hypotheses.
- `L820–847`: concrete `INTHOP:F` trajectory counterexample showing that
  distant nonconvexity inside `symBox x₀ δ₀` forces `2 α₀` to exceed `(1 + b) A` on the compact
  iterate tube for every interval eigenvalue method `m : AlphaMethod` and valid enclosure oracle.
-/

public section

open ContinuousLinearMap Filter Matrix NumericalAnalysis Optimization Set Topology
open scoped ContDiff Matrix.Norms.L2Operator Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_22342

noncomputable section

/-! ### 1. End-to-End Global Convergence for `INTHOP:F`, `INTHOP:A1`, and `INTHOP:A2` -/

section ConcreteVariantConvergence

variable {n : ℕ}

/-- Unconditional global gradient-norm convergence `‖∇f((seq k).x)‖ → 0` for `INTHOP:F`
(`inthopFixedIterates`) on any `C²` objective, symmetric interval-Hessian enclosure oracle
`intHess` bounded on compact boxes, positively bounded outer-step scale `chooseGTilde`, and
initial Armijo trial step `θ₀ > 0`, whenever iterates remain in a compact set `S`. -/
theorem tendsto_grad_norm_zero_inthopFixedIterates [NeZero n] (m : AlphaMethod)
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
    (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k, (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x ∈ S)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) :
    Tendsto
      (fun k ↦ ‖gradient f
        (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x‖)
      atTop (𝓝 0) := by
  obtain ⟨gMin, gMax, hgMin, hgT⟩ := hgT_bdd
  obtain ⟨αMax, _, hα⟩ := exists_alpha_bound_inthopFixedIterates m hsym hBdd f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ x₀ hS hxS
  have htraj := isInthopTrajectory_inthopFixedIterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1
    δ₀ hδ₀ x₀ hxS fun x hx ↦ lt_of_lt_of_le hgMin (hgT x hx).1
  exact htraj.tendsto_grad_norm_zero hf hS hxS ⟨αMax, hα⟩
    ⟨gMin, gMax, hgMin, fun k ↦
      inthopFixedIterates_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
        hxS hgT k⟩

/-- Existence of a stationary accumulation point `xStar ∈ S` (`gradient f xStar = 0`) for
`INTHOP:F` (`inthopFixedIterates`) under compact iterate containment. -/
theorem exists_stationary_clusterPt_inthopFixedIterates [NeZero n] (m : AlphaMethod)
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
    (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k, (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x ∈ S)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) :
    ∃ xStar ∈ S,
      MapClusterPt xStar atTop
        (fun k ↦ (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x) ∧
      gradient f xStar = 0 := by
  obtain ⟨gMin, gMax, hgMin, hgT⟩ := hgT_bdd
  obtain ⟨αMax, _, hα⟩ := exists_alpha_bound_inthopFixedIterates m hsym hBdd f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ x₀ hS hxS
  have htraj := isInthopTrajectory_inthopFixedIterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1
    δ₀ hδ₀ x₀ hxS fun x hx ↦ lt_of_lt_of_le hgMin (hgT x hx).1
  exact htraj.exists_stationary_clusterPt hf hS hxS ⟨αMax, hα⟩
    ⟨gMin, gMax, hgMin, fun k ↦
      inthopFixedIterates_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
        hxS hgT k⟩

/-- Unconditional global gradient-norm convergence `‖∇f((seq k).x)‖ → 0` for `INTHOP:A1`
(`inthopA1Iterates`) on any `C²` objective, symmetric interval-Hessian enclosure oracle
`intHess` bounded on compact boxes, positively bounded outer-step scale `chooseGTilde`, and
initial Armijo trial step `θ₀ > 0`, whenever iterates remain in a compact set `S`. -/
theorem tendsto_grad_norm_zero_inthopA1Iterates [NeZero n] (m : AlphaMethod)
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
    (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (r : ℝ) (hr : 0 ≤ r) (β : ℝ) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x ∈ S)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) :
    Tendsto
      (fun k ↦ ‖gradient f
        (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x‖)
      atTop (𝓝 0) := by
  obtain ⟨gMin, gMax, hgMin, hgT⟩ := hgT_bdd
  obtain ⟨αMax, _, hα⟩ := exists_alpha_bound_inthopA1Iterates m hsym hBdd f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ hS hxS
  have htraj := isInthopTrajectory_inthopA1Iterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1
    δ₀ hδ₀ r hr β hβ x₀ hxS fun x hx ↦ lt_of_lt_of_le hgMin (hgT x hx).1
  exact htraj.tendsto_grad_norm_zero hf hS hxS ⟨αMax, hα⟩
    ⟨gMin, gMax, hgMin, fun k ↦
      inthopA1Iterates_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
        hxS hgT k⟩

/-- Existence of a stationary accumulation point `xStar ∈ S` (`gradient f xStar = 0`) for
`INTHOP:A1` (`inthopA1Iterates`) under compact iterate containment. -/
theorem exists_stationary_clusterPt_inthopA1Iterates [NeZero n] (m : AlphaMethod)
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
    (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (r : ℝ) (hr : 0 ≤ r) (β : ℝ) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x ∈ S)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) :
    ∃ xStar ∈ S,
      MapClusterPt xStar atTop
        (fun k ↦
          (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x) ∧
      gradient f xStar = 0 := by
  obtain ⟨gMin, gMax, hgMin, hgT⟩ := hgT_bdd
  obtain ⟨αMax, _, hα⟩ := exists_alpha_bound_inthopA1Iterates m hsym hBdd f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ hS hxS
  have htraj := isInthopTrajectory_inthopA1Iterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1
    δ₀ hδ₀ r hr β hβ x₀ hxS fun x hx ↦ lt_of_lt_of_le hgMin (hgT x hx).1
  exact htraj.exists_stationary_clusterPt hf hS hxS ⟨αMax, hα⟩
    ⟨gMin, gMax, hgMin, fun k ↦
      inthopA1Iterates_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
        hxS hgT k⟩

/-- Unconditional global gradient-norm convergence `‖∇f((seq k).x)‖ → 0` for `INTHOP:A2`
(`inthopA2Iterates`) on any `C²` objective, symmetric interval-Hessian enclosure oracle
`intHess` bounded on compact boxes, positively bounded outer-step scale `chooseGTilde`, and
initial Armijo trial step `θ₀ > 0`, whenever iterates remain in a compact set `S`. -/
theorem tendsto_grad_norm_zero_inthopA2Iterates [NeZero n] (m : AlphaMethod)
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
    (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ δMin δMax : ℝ) (hδMin : 0 ≤ δMin) (hδ₀_lo : δMin ≤ δ₀) (hδ₀_hi : δ₀ ≤ δMax)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo
        hδ₀_hi x₀ k).x ∈ S)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) :
    Tendsto
      (fun k ↦ ‖gradient f
        (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo
          hδ₀_hi x₀ k).x‖)
      atTop (𝓝 0) := by
  obtain ⟨gMin, gMax, hgMin, hgT⟩ := hgT_bdd
  obtain ⟨αMax, _, hα⟩ := exists_alpha_bound_inthopA2Iterates m hsym hBdd f c₁ chooseGTilde
    θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi x₀ hS hxS
  have htraj := isInthopTrajectory_inthopA2Iterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1
    δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi x₀ hxS fun x hx ↦ lt_of_lt_of_le hgMin (hgT x hx).1
  exact htraj.tendsto_grad_norm_zero hf hS hxS ⟨αMax, hα⟩
    ⟨gMin, gMax, hgMin, fun k ↦
      inthopA2Iterates_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
        hδ₀_lo hδ₀_hi x₀ hxS hgT k⟩

/-- Existence of a stationary accumulation point `xStar ∈ S` (`gradient f xStar = 0`) for
`INTHOP:A2` (`inthopA2Iterates`) under compact iterate containment. -/
theorem exists_stationary_clusterPt_inthopA2Iterates [NeZero n] (m : AlphaMethod)
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
    (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ δMin δMax : ℝ) (hδMin : 0 ≤ δMin) (hδ₀_lo : δMin ≤ δ₀) (hδ₀_hi : δ₀ ≤ δMax)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo
        hδ₀_hi x₀ k).x ∈ S)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) :
    ∃ xStar ∈ S,
      MapClusterPt xStar atTop
        (fun k ↦
          (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo
            hδ₀_hi x₀ k).x) ∧
      gradient f xStar = 0 := by
  obtain ⟨gMin, gMax, hgMin, hgT⟩ := hgT_bdd
  obtain ⟨αMax, _, hα⟩ := exists_alpha_bound_inthopA2Iterates m hsym hBdd f c₁ chooseGTilde
    θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi x₀ hS hxS
  have htraj := isInthopTrajectory_inthopA2Iterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1
    δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi x₀ hxS fun x hx ↦ lt_of_lt_of_le hgMin (hgT x hx).1
  exact htraj.exists_stationary_clusterPt hf hS hxS ⟨αMax, hα⟩
    ⟨gMin, gMax, hgMin, fun k ↦
      inthopA2Iterates_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
        hδ₀_lo hδ₀_hi x₀ hxS hgT k⟩

end ConcreteVariantConvergence

/-! ### 2. Concrete `INTHOP:F` Counterexample and Multi-Variant Nonconvex Witness -/

section ConcreteCounterexampleAndWitness

/-- Coercive degree-six nonconvex objective
`sexticCounterObj z = (1 / 2) z₀² + 20 z₀⁴ (z₀ - 2)²` on `EuclideanSpace ℝ (Fin 1)` used to
separate the active box curvature (`z₀ = 3 / 2`) from the compact iterate tube near `0`. -/
@[nolint defsWithUnderscore]
def sexticCounterObj (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (z 0) ^ 2 + 20 * (z 0) ^ 4 * (z 0 - 2) ^ 2

/-- Definitional expansion of `sexticCounterObj`. -/
theorem sexticCounterObj_def :
    sexticCounterObj = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (z 0) ^ 2 + 20 * (z 0) ^ 4 * (z 0 - 2) ^ 2 := by rfl

/-- Pointwise evaluation formula for `sexticCounterObj`. -/
@[simp, grind =]
theorem sexticCounterObj_apply (z : EuclideanSpace ℝ (Fin 1)) :
    sexticCounterObj z = (1 / 2 : ℝ) * (z 0) ^ 2 + 20 * (z 0) ^ 4 * (z 0 - 2) ^ 2 := by rfl

private lemma sexticCounterObj_expand :
    sexticCounterObj = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (z 0) ^ 2 + 20 * (z 0) ^ 6 - 80 * (z 0) ^ 5 + 80 * (z 0) ^ 4 := by
  funext z
  rw [sexticCounterObj_apply]
  ring

/-- Twice continuous differentiability of `sexticCounterObj`. -/
theorem contDiff_sexticCounterObj : ContDiff ℝ 2 sexticCounterObj := by
  rw [sexticCounterObj_expand]
  have hp : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact (((contDiff_const.mul (hp.pow 2)).add (contDiff_const.mul (hp.pow 6))).sub
    (contDiff_const.mul (hp.pow 5))).add (contDiff_const.mul (hp.pow 4))

private lemma hasGradientAt_sexticCounterObj (z : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt sexticCounterObj
      (WithLp.toLp 2 ![z 0 + 120 * (z 0) ^ 5 - 400 * (z 0) ^ 4 + 320 * (z 0) ^ 3]) z := by
  rw [hasGradientAt_iff_hasFDerivAt, sexticCounterObj_expand]
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := z)
  have hraw := ((((hp.pow 2).const_mul (1 / 2 : ℝ)).add ((hp.pow 6).const_mul (20 : ℝ))).sub
    ((hp.pow 5).const_mul (80 : ℝ))).add ((hp.pow 4).const_mul (80 : ℝ))
  refine hraw.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero]
  ring

private lemma hessianMatrix_sexticCounterObj (z : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix sexticCounterObj z =
      (1 + 600 * (z 0) ^ 4 - 1600 * (z 0) ^ 3 + 960 * (z 0) ^ 2) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := z)
  have hd := (((hp.add ((hp.pow 5).const_mul (120 : ℝ))).sub
    ((hp.pow 4).const_mul (400 : ℝ))).add ((hp.pow 3).const_mul (320 : ℝ))).smul_const
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hg_fderiv : HasFDerivAt (gradient sexticCounterObj) _ z :=
    hd.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y ↦ by
      rw [(hasGradientAt_sexticCounterObj y).gradient]
      ext i
      rw [Fin.eq_zero i]
      simp [EuclideanSpace.proj]
  have hd_loc : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ sexticCounterObj y :=
    Filter.Eventually.of_forall fun y ↦ (contDiff_sexticCounterObj.differentiable (by decide)) y
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  rw [hessianMatrix_eq_inner_hessianOperator hd_loc hg_fderiv.differentiableAt,
    ← TauCeti.fderiv_gradient, hg_fderiv.fderiv]
  simp [EuclideanSpace.inner_single_right, EuclideanSpace.proj]
  ring

private lemma opNorm_smul_one_fin1_le (s : ℝ) :
    ‖s • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ |s| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have heq : Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i
    simp
  rw [heq, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg s) ContinuousLinearMap.norm_id_le

private lemma norm_toLp_fin1 (c : ℝ) :
    ‖(WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma sexticCounterObj_diff_le {u v : ℝ} (hu : |u| ≤ 1 / 50) (hv : |v| ≤ 1 / 50) :
    ((1 / 2 : ℝ) * u ^ 2 + 20 * u ^ 4 * (u - 2) ^ 2) -
      ((1 / 2 : ℝ) * v ^ 2 + 20 * v ^ 4 * (v - 2) ^ 2) ≤ (3 / 100 : ℝ) * |u - v| := by
  let q : ℝ := (1 / 2 : ℝ) * (u + v) +
    20 * (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5) -
    80 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4) +
    80 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
  have hfac : ((1 / 2 : ℝ) * u ^ 2 + 20 * u ^ 4 * (u - 2) ^ 2) -
      ((1 / 2 : ℝ) * v ^ 2 + 20 * v ^ 4 * (v - 2) ^ 2) = q * (u - v) := by
    dsimp [q]
    ring
  rw [hfac]
  have hmon : ∀ {i j : ℕ}, |u ^ i * v ^ j| ≤ (1 / 50 : ℝ) ^ (i + j) := by
    intro i j
    rw [abs_mul, abs_pow, abs_pow, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu i)
      (pow_le_pow_left₀ (abs_nonneg v) hv j) (pow_nonneg (abs_nonneg v) j) (by positivity)
  have hq_abs : |q| ≤ 3 / 100 := by
    have h1 : |(1 / 2 : ℝ) * (u + v)| ≤ 1 / 50 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [abs_add_le u v]
    have h5 : |u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5| ≤
        6 * (1 / 50 : ℝ) ^ 5 := by
      have hu5 : |u ^ 5| ≤ (1 / 50 : ℝ) ^ 5 := by simpa using @hmon 5 0
      have hv5 : |v ^ 5| ≤ (1 / 50 : ℝ) ^ 5 := by simpa using @hmon 0 5
      have h41 : |u ^ 4 * v| ≤ (1 / 50 : ℝ) ^ 5 := by simpa using @hmon 4 1
      have h32 : |u ^ 3 * v ^ 2| ≤ (1 / 50 : ℝ) ^ 5 := by simpa using @hmon 3 2
      have h23 : |u ^ 2 * v ^ 3| ≤ (1 / 50 : ℝ) ^ 5 := by simpa using @hmon 2 3
      have h14 : |u * v ^ 4| ≤ (1 / 50 : ℝ) ^ 5 := by simpa using @hmon 1 4
      linarith [abs_add_le (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4) (v ^ 5),
        abs_add_le (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3) (u * v ^ 4),
        abs_add_le (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2) (u ^ 2 * v ^ 3),
        abs_add_le (u ^ 5 + u ^ 4 * v) (u ^ 3 * v ^ 2),
        abs_add_le (u ^ 5) (u ^ 4 * v)]
    have h4 : |u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4| ≤
        5 * (1 / 50 : ℝ) ^ 4 := by
      have hu4 : |u ^ 4| ≤ (1 / 50 : ℝ) ^ 4 := by simpa using @hmon 4 0
      have hv4 : |v ^ 4| ≤ (1 / 50 : ℝ) ^ 4 := by simpa using @hmon 0 4
      have h31 : |u ^ 3 * v| ≤ (1 / 50 : ℝ) ^ 4 := by simpa using @hmon 3 1
      have h22 : |u ^ 2 * v ^ 2| ≤ (1 / 50 : ℝ) ^ 4 := by simpa using @hmon 2 2
      have h13 : |u * v ^ 3| ≤ (1 / 50 : ℝ) ^ 4 := by simpa using @hmon 1 3
      linarith [abs_add_le (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3) (v ^ 4),
        abs_add_le (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2) (u * v ^ 3),
        abs_add_le (u ^ 4 + u ^ 3 * v) (u ^ 2 * v ^ 2),
        abs_add_le (u ^ 4) (u ^ 3 * v)]
    have h3 : |u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3| ≤ 4 * (1 / 50 : ℝ) ^ 3 := by
      have hu3 : |u ^ 3| ≤ (1 / 50 : ℝ) ^ 3 := by simpa using @hmon 3 0
      have hv3 : |v ^ 3| ≤ (1 / 50 : ℝ) ^ 3 := by simpa using @hmon 0 3
      have h21 : |u ^ 2 * v| ≤ (1 / 50 : ℝ) ^ 3 := by simpa using @hmon 2 1
      have h12 : |u * v ^ 2| ≤ (1 / 50 : ℝ) ^ 3 := by simpa using @hmon 1 2
      linarith [abs_add_le (u ^ 3 + u ^ 2 * v + u * v ^ 2) (v ^ 3),
        abs_add_le (u ^ 3 + u ^ 2 * v) (u * v ^ 2),
        abs_add_le (u ^ 3) (u ^ 2 * v)]
    let s5 := u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5
    let s4 := u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4
    let s3 := u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3
    have hs5 : |20 * s5| ≤ 20 * (6 * (1 / 50 : ℝ) ^ 5) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]; linarith
    have hs4 : |80 * s4| ≤ 80 * (5 * (1 / 50 : ℝ) ^ 4) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 80)]; linarith
    have hs3 : |80 * s3| ≤ 80 * (4 * (1 / 50 : ℝ) ^ 3) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 80)]; linarith
    have htri1 := abs_add_le ((1 / 2 : ℝ) * (u + v) + 20 * s5 - 80 * s4) (80 * s3)
    have htri2 := abs_sub ((1 / 2 : ℝ) * (u + v) + 20 * s5) (80 * s4)
    have htri3 := abs_add_le ((1 / 2 : ℝ) * (u + v)) (20 * s5)
    dsimp [q]
    linarith
  calc
    q * (u - v) ≤ |q * (u - v)| := le_abs_self _
    _ = |q| * |u - v| := abs_mul q (u - v)
    _ ≤ (3 / 100 : ℝ) * |u - v| := mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _)

/-- Concrete `inthopFixedIterates` counterexample refuting the printed `(1 + b) * A + c₁ * gTilde`
denominator of the per-step decrease bound across every interval eigenvalue method
`m : AlphaMethod`, every symmetric interval-Hessian enclosure oracle `intHess`, and every
`b ∈ Set.Icc (0 : ℝ) 5`:
on `sexticCounterObj` starting at `x₀ = ![1 / 100]` with box width `δ₀ = 4`, the iterates remain
in `closedBox ![-(1 / 50)] ![1 / 50]` where `‖hessianMatrix sexticCounterObj y‖ ≤ 2` (`A = 2`) on
the thickened tube, yet nonconvex curvature inside `symBox x₀ 4` at `![3 / 2]` forces
`2 * (seq 0).α ≥ 403 / 2` and makes the initial step decrease strictly smaller than the printed
bound. -/
theorem counterexample_differencelemma_inthopFixedIterates (m : AlphaMethod)
    {intHess : (l u : Fin 1 → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin 1) (Fin 1)}
    (hsym : ∀ (l u : Fin 1 → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
    (hEnc : ∀ (l u : Fin 1 → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) sexticCounterObj l u) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 100]
    let seq := inthopFixedIterates m intHess hsym sexticCounterObj
      10 (fun _ ↦ 1) 1 (1 / 2) (1 / 2) 4 (by norm_num) x₀
    let S : Set (EuclideanSpace ℝ (Fin 1)) := closedBox ![-(1 / 50)] ![1 / 50]
    let G : ℝ := 1 / 10
    let A : ℝ := 2
    let θMin : ℝ := min 1 (2 * (1 - (1 / 2 : ℝ)) * 10 * 1 / A * (1 / 2))
    IsCompact S ∧
      (∀ k, (seq k).x ∈ S) ∧
      (∀ k, ‖gradient sexticCounterObj (seq k).x‖ ≤ G) ∧
      (∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (G / (10 * 1)),
        ‖hessianMatrix sexticCounterObj y‖ ≤ A) ∧
      (1 / 100 : ℝ) ≤ ‖gradient sexticCounterObj (seq 0).x‖ ∧
      ∀ b ∈ Set.Icc (0 : ℝ) 5,
        sexticCounterObj (seq 0).x - sexticCounterObj (seq 1).x <
          (1 / 2 : ℝ) * ‖gradient sexticCounterObj (seq 0).x‖ ^ 2 * θMin /
            ((1 + b) * A + 10 * 1) := by
  intro x₀ seq S G A θMin
  have htraj : IsInthopTrajectory sexticCounterObj 10 1 (1 / 2) (1 / 2) (fun k ↦ (seq k).x)
      (fun k ↦ (seq k).center) (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α)
      (inthopStepSeq sexticCounterObj 10 1 (1 / 2) (1 / 2) seq) :=
    isInthopTrajectory_inthopFixedIterates m hsym contDiff_sexticCounterObj hEnc
      (by norm_num) (fun _ ↦ zero_lt_one) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 4 (by norm_num) x₀
  have hxS : ∀ k, (seq k).x ∈ S := by
    intro k
    have hfk : sexticCounterObj (seq k).x ≤ sexticCounterObj (seq 0).x :=
      htraj.objective_antitone (contDiff_sexticCounterObj.differentiable (by decide))
        (Nat.zero_le k)
    have h0x : (seq 0).x = x₀ := inthopFixedIterates_zero_x m intHess hsym sexticCounterObj
      10 (fun _ ↦ 1) 1 (1 / 2) (1 / 2) 4 (by norm_num) x₀
    rw [h0x] at hfk
    have hx0_lt : sexticCounterObj x₀ < (1 / 2 : ℝ) * (1 / 50 : ℝ) ^ 2 := by
      simp only [sexticCounterObj_apply, x₀, Matrix.cons_val_zero]
      norm_num
    rw [sexticCounterObj_apply] at hfk
    have hnonneg : 0 ≤ 20 * ((seq k).x 0) ^ 4 * ((seq k).x 0 - 2) ^ 2 := by positivity
    have hsq : ((seq k).x 0) ^ 2 < (1 / 50 : ℝ) ^ 2 := by linarith
    intro i
    rw [Fin.eq_zero i]
    change -(1 / 50 : ℝ) ≤ (seq k).x 0 ∧ (seq k).x 0 ≤ 1 / 50
    exact ⟨by nlinarith [sq_nonneg ((seq k).x 0 + 1 / 50)],
      by nlinarith [sq_nonneg ((seq k).x 0 - 1 / 50)]⟩
  have hG : ∀ k, ‖gradient sexticCounterObj (seq k).x‖ ≤ G := by
    intro k
    have hmem : -(1 / 50 : ℝ) ≤ (seq k).x 0 ∧ (seq k).x 0 ≤ 1 / 50 := by simpa [S] using hxS k 0
    have habs : |(seq k).x 0| ≤ 1 / 50 := abs_le.mpr hmem
    rw [(hasGradientAt_sexticCounterObj (seq k).x).gradient, norm_toLp_fin1]
    let t := (seq k).x 0
    have ht5 : |120 * t ^ 5| ≤ 120 * (1 / 50 : ℝ) ^ 5 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 120), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) habs 5) (by norm_num)
    have ht4 : |400 * t ^ 4| ≤ 400 * (1 / 50 : ℝ) ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) habs 4) (by norm_num)
    have ht3 : |320 * t ^ 3| ≤ 320 * (1 / 50 : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 320), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) habs 3) (by norm_num)
    have htri1 := abs_add_le (t + 120 * t ^ 5 - 400 * t ^ 4) (320 * t ^ 3)
    have htri2 := abs_sub (t + 120 * t ^ 5) (400 * t ^ 4)
    have htri3 := abs_add_le t (120 * t ^ 5)
    dsimp only [G, t] at *
    linarith
  have hA_tube : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (G / (10 * 1)),
      ‖hessianMatrix sexticCounterObj y‖ ≤ A := by
    intro y hy
    rw [Set.mem_add] at hy
    obtain ⟨w, hw, u, hu, rfl⟩ := hy
    have hw_mem : -(1 / 50 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 50 := by simpa [S] using hw 0
    have hw0 : |w 0| ≤ 1 / 50 := abs_le.mpr hw_mem
    have hu_norm : ‖u‖ ≤ 1 / 100 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      dsimp only [G] at hu
      linarith
    have hu0 : |u 0| ≤ 1 / 100 := by
      have := norm_toLp_fin1 (u 0)
      have heq : WithLp.toLp 2 ![u 0] = u := by ext i; rw [Fin.eq_zero i]; simp
      rw [heq] at this
      linarith
    have hy0 : |(w + u) 0| ≤ 3 / 100 := by
      simpa only [PiLp.add_apply] using (abs_add_le (w 0) (u 0)).trans (by linarith)
    rw [hessianMatrix_sexticCounterObj]
    refine (opNorm_smul_one_fin1_le _).trans ?_
    let t := (w + u) 0
    have ht4 : |600 * t ^ 4| ≤ 600 * (3 / 100 : ℝ) ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 600), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hy0 4) (by norm_num)
    have ht3 : |1600 * t ^ 3| ≤ 1600 * (3 / 100 : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1600), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hy0 3) (by norm_num)
    have ht2 : |960 * t ^ 2| ≤ 960 * (3 / 100 : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 960), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hy0 2) (by norm_num)
    have htri1 := abs_add_le (1 + 600 * t ^ 4 - 1600 * t ^ 3) (960 * t ^ 2)
    have htri2 := abs_sub (1 + 600 * t ^ 4) (1600 * t ^ 3)
    have htri3 := abs_add_le (1 : ℝ) (600 * t ^ 4)
    have h1 : |(1 : ℝ)| = 1 := abs_one
    dsimp only [A, t] at *
    linarith
  have hg0_bounds : (1 / 100 : ℝ) ≤ ‖gradient sexticCounterObj x₀‖ ∧
      ‖gradient sexticCounterObj x₀‖ ≤ 11 / 1000 := by
    rw [(hasGradientAt_sexticCounterObj x₀).gradient, norm_toLp_fin1]
    simp only [x₀, Matrix.cons_val_zero]
    norm_num
  refine ⟨isCompact_closedBox ![-(1 / 50)] ![1 / 50], hxS, hG, hA_tube, ?_, ?_⟩
  · simpa only [seq, inthopFixedIterates_zero_x] using hg0_bounds.1
  · intro b hb
    let zBad : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 2]
    have hzBad_mem : zBad ∈ symBox x₀ 4 := by
      rw [mem_symBox_iff]
      intro i
      rw [Fin.eq_zero i]
      simp only [x₀, zBad, Matrix.cons_val_zero]
      norm_num
    have hpsd_bad : (hessianMatrix sexticCounterObj zBad +
        (2 * (seq 0).α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
      dsimp only [seq]
      rw [inthopFixedIterates_zero_α]
      exact posSemidef_hessian_add_symIntervalAlphaWith m hsym contDiff_sexticCounterObj hEnc
        x₀ 4 (by norm_num) zBad hzBad_mem
    have hdiag_bad : hessianMatrix sexticCounterObj zBad +
        (2 * (seq 0).α) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal ![-403 / 2 + 2 * (seq 0).α] := by
      rw [hessianMatrix_sexticCounterObj]
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [zBad, Matrix.cons_val_zero, Matrix.add_apply, Matrix.smul_apply, one_apply_eq,
        smul_eq_mul, mul_one, diagonal_apply_eq]
      norm_num
    have hα_ge : (403 / 2 : ℝ) ≤ 2 * (seq 0).α := by
      rw [hdiag_bad, Matrix.posSemidef_diagonal_iff] at hpsd_bad
      have h0 := hpsd_bad 0
      simp only [Matrix.cons_val_zero] at h0
      linarith
    let s : ℝ := (1 + 600 * (x₀ 0) ^ 4 - 1600 * (x₀ 0) ^ 3 + 960 * (x₀ 0) ^ 2) +
      2 * (seq 0).α + 10 * 1
    have hs_ge : (212 : ℝ) ≤ s := by
      have hx0_curv : (1 : ℝ) ≤ 1 + 600 * (x₀ 0) ^ 4 - 1600 * (x₀ 0) ^ 3 + 960 * (x₀ 0) ^ 2 := by
        simp only [x₀, Matrix.cons_val_zero]
        norm_num
      dsimp only [s]
      linarith
    have hs_pos : 0 < s := by linarith
    have hreg_eq : inthopRegHessian sexticCounterObj x₀ (seq 0).α 10 1 =
        s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [inthopRegHessian_eq_add_smul_one, hessianMatrix_sexticCounterObj]
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [s, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      ring
    have hinv : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Algebra.mul_smul_comm, mul_one, Matrix.smul_apply, one_apply_eq, smul_eq_mul]
      exact mul_inv_cancel₀ hs_pos.ne'
    let p₀ := inthopDirection sexticCounterObj x₀
      (inthopRegHessian sexticCounterObj x₀ (seq 0).α 10 1)
    have hp₀_eq : p₀ = (-s⁻¹) • gradient sexticCounterObj x₀ := by
      ext i
      rw [Fin.eq_zero i]
      change p₀.ofLp 0 = ((-s⁻¹) • gradient sexticCounterObj x₀).ofLp 0
      rw [inthopDirection_ofLp, hreg_eq, hinv]
      simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    let θstep := inthopStepSeq sexticCounterObj 10 1 (1 / 2) (1 / 2) seq 0
    have hθstep_nonneg : 0 ≤ θstep := by
      dsimp only [θstep]
      rw [inthopStepSeq_apply]
      exact (backtrackingStep_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) _ _).le
    have hθstep_le_one : θstep ≤ 1 := by
      dsimp only [θstep]
      rw [inthopStepSeq_apply]
      exact backtrackingStep_le_init zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) _ _
    have hx1_eq : (seq 1).x = x₀ + θstep • p₀ := by
      have hsucc := inthopFixedIterates_x_succ m intHess hsym sexticCounterObj
        10 (fun _ ↦ 1) 1 (1 / 2) (1 / 2) 4 (by norm_num) x₀ 0
      simpa only [seq, inthopFixedIterates_zero_x, inthopFixedIterates_zero_center,
        inthopFixedIterates_zero_gTilde, θstep, p₀] using hsucc
    have hstep_abs : |x₀ 0 - (seq 1).x 0| ≤ 1 / 19000 := by
      have hsub : x₀ - (seq 1).x = (-θstep) • p₀ := by
        rw [hx1_eq]; ext i; simp [smul_eq_mul]
      have heq_norm : |x₀ 0 - (seq 1).x 0| = ‖x₀ - (seq 1).x‖ := by
        have hlp : WithLp.toLp 2 ![x₀ 0 - (seq 1).x 0] = x₀ - (seq 1).x := by
          ext i; rw [Fin.eq_zero i]; simp
        rw [← hlp, norm_toLp_fin1]
      rw [heq_norm, hsub, norm_smul, hp₀_eq, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_neg, abs_of_nonneg hθstep_nonneg, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hinv_le : s⁻¹ ≤ 1 / 212 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hs_ge
      have hp_prod : s⁻¹ * ‖gradient sexticCounterObj x₀‖ ≤ (1 / 212 : ℝ) * (11 / 1000) :=
        mul_le_mul hinv_le hg0_bounds.2 (norm_nonneg _) (by norm_num)
      have hθ_prod : θstep * (s⁻¹ * ‖gradient sexticCounterObj x₀‖) ≤
          1 * ((1 / 212 : ℝ) * (11 / 1000)) :=
        mul_le_mul hθstep_le_one hp_prod (by positivity) zero_le_one
      linarith
    have hx0_abs : |x₀ 0| ≤ 1 / 50 := by simp only [x₀, Matrix.cons_val_zero]; norm_num
    have hx1_mem : -(1 / 50 : ℝ) ≤ (seq 1).x 0 ∧ (seq 1).x 0 ≤ 1 / 50 := by
      simpa [S] using hxS 1 0
    have hx1_abs : |(seq 1).x 0| ≤ 1 / 50 := abs_le.mpr hx1_mem
    have h0_eq : (seq 0).x = x₀ := inthopFixedIterates_zero_x m intHess hsym sexticCounterObj
      10 (fun _ ↦ 1) 1 (1 / 2) (1 / 2) 4 (by norm_num) x₀
    have hlhs : sexticCounterObj x₀ - sexticCounterObj (seq 1).x ≤ (3 / 100 : ℝ) * (1 / 19000) := by
      rw [sexticCounterObj_apply, sexticCounterObj_apply]
      exact (sexticCounterObj_diff_le hx0_abs hx1_abs).trans
        (mul_le_mul_of_nonneg_left hstep_abs (by norm_num))
    have hθMin_eq : θMin = 1 := by
      dsimp only [θMin, A]
      exact min_eq_left (by norm_num)
    rw [h0_eq, hθMin_eq]
    have hg_sq : (1 / 100 : ℝ) ^ 2 ≤ ‖gradient sexticCounterObj x₀‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hg0_bounds.1 2
    have hden_pos : 0 < (1 + b) * A + 10 * 1 := by dsimp only [A]; linarith [hb.1]
    have hden_le : (1 + b) * A + 10 * 1 ≤ 22 := by dsimp only [A]; linarith [hb.2]
    have hrhs_ge : (1 / 2 : ℝ) * (1 / 100) ^ 2 * 1 / 22 ≤
        (1 / 2 : ℝ) * ‖gradient sexticCounterObj x₀‖ ^ 2 * 1 / ((1 + b) * A + 10 * 1) := by
      have h1 : (1 / 2 : ℝ) * (1 / 100) ^ 2 * 1 / 22 ≤
          (1 / 2 : ℝ) * (1 / 100) ^ 2 * 1 / ((1 + b) * A + 10 * 1) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      have h2 : (1 / 2 : ℝ) * (1 / 100) ^ 2 * 1 / ((1 + b) * A + 10 * 1) ≤
          (1 / 2 : ℝ) * ‖gradient sexticCounterObj x₀‖ ^ 2 * 1 / ((1 + b) * A + 10 * 1) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      exact h1.trans h2
    linarith

private lemma mem_box_of_nonconvexDoubleWell_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz : nonconvexDoubleWell z ≤ 1 / 64) :
    z ∈ closedBox ![-2, -2] ![2, 2] := by
  rw [nonconvexDoubleWell_apply] at hz
  have hsq0 : ((z 0) ^ 2 - 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 1)]
  have hx0_sq : (z 0) ^ 2 ≤ 4 := by nlinarith [sq_nonneg ((z 0) ^ 2 - 3)]
  have hx1_sq : (z 1) ^ 2 ≤ 4 := by nlinarith [sq_nonneg ((z 0) ^ 2 - 1)]
  intro i
  fin_cases i
  · change (-2 : ℝ) ≤ z 0 ∧ z 0 ≤ 2
    exact ⟨by nlinarith [sq_nonneg (z 0 + 2)], by nlinarith [sq_nonneg (z 0 - 2)]⟩
  · change (-2 : ℝ) ≤ z 1 ∧ z 1 ≤ 2
    exact ⟨by nlinarith [sq_nonneg (z 1 + 2)], by nlinarith [sq_nonneg (z 1 - 2)]⟩

/-- Concrete two-dimensional nonconvex convergence witness instantiating all three INTHOP algorithm
variants (`inthopFixedIterates`, `inthopA1Iterates`, and `inthopA2Iterates`) for any interval
eigenvalue method `m : AlphaMethod` on `nonconvexDoubleWell` starting at `![1 / 2, 1 / 2]` with
dynamic gradient-majorant rule `chooseGTilde x = max 1 ‖∇f(x)‖ ≥ ‖∇f(x)‖`, where the exact
Hessian `diagonal ![-1 / 4, 1]` is indefinite and the gradient is nonzero. -/
theorem nonconvexDoubleWell_all_variants_converge (m : AlphaMethod) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := closedBox ![-2, -2] ![2, 2]
    let intHess := fun l u hlu ↦
      unitedIntervalHessian nonconvexDoubleWell l u hlu contDiff_nonconvexDoubleWell
    let hsym := fun l u hlu ↦
      unitedIntervalHessian_isSymmetric nonconvexDoubleWell l u hlu contDiff_nonconvexDoubleWell
    let chooseGTilde : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ max 1 ‖gradient nonconvexDoubleWell x‖
    let seqF := inthopFixedIterates m intHess hsym nonconvexDoubleWell
      1 chooseGTilde 1 (1 / 4) (1 / 2) (1 / 10) (by norm_num) x₀
    let seqA1 := inthopA1Iterates m intHess hsym nonconvexDoubleWell
      1 chooseGTilde 1 (1 / 4) (1 / 2) (1 / 10) (by norm_num) 2 (by norm_num) 1 zero_lt_one x₀
    let seqA2 := inthopA2Iterates m intHess hsym nonconvexDoubleWell
      1 chooseGTilde 1 (1 / 4) (1 / 2) (1 / 10) (1 / 100) 1
      (by norm_num) (by norm_num) (by norm_num) x₀
    ContDiff ℝ 2 nonconvexDoubleWell ∧
      ¬ ConvexOn ℝ Set.univ nonconvexDoubleWell ∧
      gradient nonconvexDoubleWell x₀ ≠ 0 ∧
      ¬ (hessianMatrix nonconvexDoubleWell x₀).PosSemidef ∧
      IsCompact S ∧
      ((∀ k, (seqF k).x ∈ S) ∧
        Tendsto (fun k ↦ ‖gradient nonconvexDoubleWell (seqF k).x‖) atTop (𝓝 0) ∧
        (∃ xStar ∈ S, MapClusterPt xStar atTop (fun k ↦ (seqF k).x) ∧
          gradient nonconvexDoubleWell xStar = 0)) ∧
      ((∀ k, (seqA1 k).x ∈ S) ∧
        Tendsto (fun k ↦ ‖gradient nonconvexDoubleWell (seqA1 k).x‖) atTop (𝓝 0) ∧
        (∃ xStar ∈ S, MapClusterPt xStar atTop (fun k ↦ (seqA1 k).x) ∧
          gradient nonconvexDoubleWell xStar = 0)) ∧
      ((∀ k, (seqA2 k).x ∈ S) ∧
        Tendsto (fun k ↦ ‖gradient nonconvexDoubleWell (seqA2 k).x‖) atTop (𝓝 0) ∧
        (∃ xStar ∈ S, MapClusterPt xStar atTop (fun k ↦ (seqA2 k).x) ∧
          gradient nonconvexDoubleWell xStar = 0)) := by
  intro x₀ S intHess hsym chooseGTilde seqF seqA1 seqA2
  have hbase := nonconvexDoubleWell_trajectory_converges
  have hnot_conv : ¬ ConvexOn ℝ Set.univ nonconvexDoubleWell := hbase.2.1
  have hg0 : gradient nonconvexDoubleWell x₀ ≠ 0 := hbase.2.2.1
  have hindef : ¬ (hessianMatrix nonconvexDoubleWell x₀).PosSemidef := by
    rw [hessianMatrix_nonconvexDoubleWell, Matrix.posSemidef_diagonal_iff]
    intro h
    have h0 := h 0
    simp only [x₀, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hx0_val : nonconvexDoubleWell x₀ = 1 / 64 := by
    simp [x₀]; norm_num
  have hdf : Differentiable ℝ nonconvexDoubleWell :=
    contDiff_nonconvexDoubleWell.differentiable (by decide)
  have hS_comp : IsCompact S := isCompact_closedBox ![-2, -2] ![2, 2]
  have hEnc : ∀ (l u : Fin 2 → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) nonconvexDoubleWell l u :=
    fun l u hlu ↦
      unitedIntervalHessian_isIntervalHessianOn nonconvexDoubleWell l u hlu
        contDiff_nonconvexDoubleWell
  have hBdd : IsBoundedOnCompactBoxes intHess :=
    isBoundedOnCompactBoxes_unitedIntervalHessian nonconvexDoubleWell contDiff_nonconvexDoubleWell
  have hchoose_pos : ∀ x, 0 < chooseGTilde x :=
    fun x ↦ lt_of_lt_of_le one_pos (le_max_left 1 _)
  have hgT_bdd : ∃ gMin gMax, 0 < gMin ∧
      ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax := by
    have hcont : ContinuousOn (fun z ↦ ‖gradient nonconvexDoubleWell z‖) S :=
      (continuous_norm.comp
        (ContDiff.continuous_gradient contDiff_nonconvexDoubleWell (by decide))).continuousOn
    obtain ⟨G, hG⟩ := hS_comp.exists_bound_of_continuousOn hcont
    refine ⟨1, max 1 G, one_pos, fun x hx ↦ ⟨le_max_left 1 _, ?_⟩⟩
    exact max_le (le_max_left 1 G)
      (le_trans (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm)
        ((hG x hx).trans (le_max_right 1 G)))
  have hη0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hη1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hν0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hν1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hxF : ∀ k, (seqF k).x ∈ S := fun k ↦ by
    have htraj := isInthopTrajectory_inthopFixedIterates m hsym contDiff_nonconvexDoubleWell hEnc
      zero_lt_one hchoose_pos zero_lt_one hη0 hη1 hν0 hν1 (1 / 10) (by norm_num) x₀
    have hle := htraj.objective_antitone hdf (Nat.zero_le k)
    dsimp only at hle
    rw [inthopFixedIterates_zero_x, hx0_val] at hle
    exact mem_box_of_nonconvexDoubleWell_le hle
  have hxA1 : ∀ k, (seqA1 k).x ∈ S := fun k ↦ by
    have htraj := isInthopTrajectory_inthopA1Iterates m hsym contDiff_nonconvexDoubleWell hEnc
      zero_lt_one hchoose_pos zero_lt_one hη0 hη1 hν0 hν1 (1 / 10) (by norm_num)
      2 (by norm_num) 1 zero_lt_one x₀
    have hle := htraj.objective_antitone hdf (Nat.zero_le k)
    dsimp only at hle
    rw [inthopA1Iterates_zero_x, hx0_val] at hle
    exact mem_box_of_nonconvexDoubleWell_le hle
  have hxA2 : ∀ k, (seqA2 k).x ∈ S := fun k ↦ by
    have htraj := isInthopTrajectory_inthopA2Iterates m hsym contDiff_nonconvexDoubleWell hEnc
      zero_lt_one hchoose_pos zero_lt_one hη0 hη1 hν0 hν1 (1 / 10) (1 / 100) 1
      (by norm_num) (by norm_num) (by norm_num) x₀
    have hle := htraj.objective_antitone hdf (Nat.zero_le k)
    dsimp only at hle
    rw [inthopA2Iterates_zero_x, hx0_val] at hle
    exact mem_box_of_nonconvexDoubleWell_le hle
  refine ⟨contDiff_nonconvexDoubleWell, hnot_conv, hg0, hindef, hS_comp, ?_, ?_, ?_⟩
  · exact ⟨hxF,
      tendsto_grad_norm_zero_inthopFixedIterates m hsym nonconvexDoubleWell
        contDiff_nonconvexDoubleWell hEnc hBdd zero_lt_one chooseGTilde zero_lt_one
        hη0 hη1 hν0 hν1 (1 / 10) (by norm_num) x₀ hS_comp hxF hgT_bdd,
      exists_stationary_clusterPt_inthopFixedIterates m hsym nonconvexDoubleWell
        contDiff_nonconvexDoubleWell hEnc hBdd zero_lt_one chooseGTilde zero_lt_one
        hη0 hη1 hν0 hν1 (1 / 10) (by norm_num) x₀ hS_comp hxF hgT_bdd⟩
  · exact ⟨hxA1,
      tendsto_grad_norm_zero_inthopA1Iterates m hsym nonconvexDoubleWell
        contDiff_nonconvexDoubleWell hEnc hBdd zero_lt_one chooseGTilde zero_lt_one
        hη0 hη1 hν0 hν1 (1 / 10) (by norm_num) 2 (by norm_num) 1 zero_lt_one x₀ hS_comp hxA1
        hgT_bdd,
      exists_stationary_clusterPt_inthopA1Iterates m hsym nonconvexDoubleWell
        contDiff_nonconvexDoubleWell hEnc hBdd zero_lt_one chooseGTilde zero_lt_one
        hη0 hη1 hν0 hν1 (1 / 10) (by norm_num) 2 (by norm_num) 1 zero_lt_one x₀ hS_comp hxA1
        hgT_bdd⟩
  · exact ⟨hxA2,
      tendsto_grad_norm_zero_inthopA2Iterates m hsym nonconvexDoubleWell
        contDiff_nonconvexDoubleWell hEnc hBdd zero_lt_one chooseGTilde zero_lt_one
        hη0 hη1 hν0 hν1 (1 / 10) (1 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
        x₀ hS_comp hxA2 hgT_bdd,
      exists_stationary_clusterPt_inthopA2Iterates m hsym nonconvexDoubleWell
        contDiff_nonconvexDoubleWell hEnc hBdd zero_lt_one chooseGTilde zero_lt_one
        hη0 hη1 hν0 hν1 (1 / 10) (1 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
        x₀ hS_comp hxA2 hgT_bdd⟩

end ConcreteCounterexampleAndWitness

end

end Papers.arxiv_2510_22342
