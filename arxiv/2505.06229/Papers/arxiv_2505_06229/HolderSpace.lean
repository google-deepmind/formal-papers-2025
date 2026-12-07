module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_06229.FractalInterpolation
public import TauCeti.Analysis.Holder.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm

import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
import Papers.arxiv_2505_06229.SigmoidalKernel
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölderian Function Spaces and Endpoint Interpolation Subspaces

Formalization of Section 4 (Definition 4.1, lines 514–528) of Bhat, Khan, and
Mursaleen (`arXiv:2505.06229v2`), equipping `TauCeti.HolderSpace μ (Set.Icc a b) ℝ` with the
paper's Hölderian norm $\|\phi\|_{0,\mu} = \max\{\|\phi\|_\infty, |\phi|_\mu\}$, proving
equivalence with the canonical sum norm, constructing sub-exponent embeddings
$\mathcal{H}^{0,\nu}([a,b]) \hookrightarrow \mathcal{H}^{0,\mu}([a,b])$, and proving closedness,
completeness, and nonemptiness of the endpoint-interpolating subspace
$\mathcal{H}^{0,\mu}_{y_0,y_N}([a,b])$.

## Main declarations

- `Papers.arxiv_2505_06229.holderPaperSeminorm`,
  `Papers.arxiv_2505_06229.holderPaperNorm`,
  `Papers.arxiv_2505_06229.holderPaperNorm_le_norm`,
  `Papers.arxiv_2505_06229.norm_le_two_mul_holderPaperNorm`.
- `Papers.arxiv_2505_06229.holderSpaceOfHolderOnWith`,
  `Papers.arxiv_2505_06229.holderSpaceSubExponent`.
- `Papers.arxiv_2505_06229.holderEndpointInterpSpace`,
  `Papers.arxiv_2505_06229.isClosed_holderEndpointInterpSpace`,
  `Papers.arxiv_2505_06229.instCompleteSpaceHolderEndpointInterpSpace`,
  `Papers.arxiv_2505_06229.nonempty_holderEndpointInterpSpace`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 4):
  - Definition 4.1 (lines 514–528): `Papers.arxiv_2505_06229.holderPaperSeminorm`,
    `Papers.arxiv_2505_06229.holderPaperNorm`,
    `Papers.arxiv_2505_06229.holderPaperNorm_le_norm`,
    `Papers.arxiv_2505_06229.norm_le_two_mul_holderPaperNorm`,
    `Papers.arxiv_2505_06229.holderEndpointInterpSpace`,
    `Papers.arxiv_2505_06229.instCompleteSpaceHolderEndpointInterpSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06229

section HolderPaperNorm

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The $\mu$-Hölder seminorm $|\phi|_\mu = \sup_{x \ne y} \frac{|\phi(x) - \phi(y)|}{|x - y|^\mu}$
on `TauCeti.HolderSpace μ (Set.Icc a b) ℝ` (Definition 4.1). -/
@[expose] noncomputable def holderPaperSeminorm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : ℝ :=
  (nnHolderNorm μ (φ : Set.Icc a b → ℝ) : ℝ)

/-- Definitional equation for `holderPaperSeminorm`. -/
lemma holderPaperSeminorm_def (μ : ℝ≥0) {a b : ℝ} :
    holderPaperSeminorm μ (a := a) (b := b) =
      fun φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ ↦
        (nnHolderNorm μ (φ : Set.Icc a b → ℝ) : ℝ) := rfl

/-- Pointwise evaluation of `holderPaperSeminorm`. -/
@[grind =] lemma holderPaperSeminorm_apply (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperSeminorm μ φ = (nnHolderNorm μ (φ : Set.Icc a b → ℝ) : ℝ) := rfl

/-- The paper's Hölderian norm $\|\phi\|_{0,\mu} = \max\{\|\phi\|_\infty, |\phi|_\mu\}$ on
`TauCeti.HolderSpace μ (Set.Icc a b) ℝ` (Definition 4.1). -/
@[expose] noncomputable def holderPaperNorm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : ℝ :=
  max ‖φ.toBoundedContinuousFunction‖ (holderPaperSeminorm μ φ)

/-- Definitional equation for `holderPaperNorm`. -/
lemma holderPaperNorm_def (μ : ℝ≥0) {a b : ℝ} :
    holderPaperNorm μ (a := a) (b := b) =
      fun φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ ↦
        max ‖φ.toBoundedContinuousFunction‖ (holderPaperSeminorm μ φ) := rfl

/-- Pointwise evaluation of `holderPaperNorm`. -/
@[grind =] lemma holderPaperNorm_apply (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperNorm μ φ = max ‖φ.toBoundedContinuousFunction‖ (holderPaperSeminorm μ φ) := rfl

/-- Nonnegativity of `holderPaperSeminorm`. -/
theorem holderPaperSeminorm_nonneg (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : 0 ≤ holderPaperSeminorm μ φ :=
  NNReal.zero_le_coe

/-- Vanishing of `holderPaperSeminorm` at zero. -/
@[simp] theorem holderPaperSeminorm_zero (μ : ℝ≥0) (a b : ℝ) :
    holderPaperSeminorm μ (0 : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) = 0 := by
  have h0 : ((0 : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : Set.Icc a b → ℝ) = 0 :=
    funext TauCeti.HolderSpace.zero_apply
  rw [holderPaperSeminorm_apply, h0, nnHolderNorm_zero, NNReal.coe_zero]

/-- Subadditivity of `holderPaperSeminorm`. -/
theorem holderPaperSeminorm_add_le (μ : ℝ≥0) {a b : ℝ}
    (φ ψ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperSeminorm μ (φ + ψ) ≤ holderPaperSeminorm μ φ + holderPaperSeminorm μ ψ := by
  have hfn : ((φ + ψ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : Set.Icc a b → ℝ) =
      (φ : Set.Icc a b → ℝ) + (ψ : Set.Icc a b → ℝ) :=
    funext (TauCeti.HolderSpace.add_apply φ ψ)
  have hφ : MemHolder μ (φ : Set.Icc a b → ℝ) :=
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction φ ▸ φ.memHolder
  have hψ : MemHolder μ (ψ : Set.Icc a b → ℝ) :=
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction ψ ▸ ψ.memHolder
  rw [holderPaperSeminorm_apply, holderPaperSeminorm_apply, holderPaperSeminorm_apply, hfn]
  exact_mod_cast hφ.nnHolderNorm_add_le hψ

/-- Absolute homogeneity of `holderPaperSeminorm`. -/
@[simp] theorem holderPaperSeminorm_smul (μ : ℝ≥0) {a b : ℝ} (c : ℝ)
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperSeminorm μ (c • φ) = |c| * holderPaperSeminorm μ φ := by
  have hfn : ((c • φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : Set.Icc a b → ℝ) =
      c • (φ : Set.Icc a b → ℝ) := funext (TauCeti.HolderSpace.smul_apply c φ)
  have hφ : MemHolder μ (φ : Set.Icc a b → ℝ) :=
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction φ ▸ φ.memHolder
  rw [holderPaperSeminorm_apply, holderPaperSeminorm_apply, hfn]
  have hcoe : ((nnHolderNorm μ (c • (φ : Set.Icc a b → ℝ)) : ℝ≥0) : ℝ) =
      (‖c‖₊ : ℝ) * (nnHolderNorm μ (φ : Set.Icc a b → ℝ) : ℝ) := by
    exact_mod_cast hφ.nnHolderNorm_smul c
  simpa [coe_nnNorm, Real.norm_eq_abs] using hcoe

/-- Negation invariance of `holderPaperSeminorm`. -/
@[simp] theorem holderPaperSeminorm_neg (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperSeminorm μ (-φ) = holderPaperSeminorm μ φ := by
  rw [← neg_one_smul ℝ φ, holderPaperSeminorm_smul, abs_neg, abs_one, one_mul]

/-- Triangle inequality for differences in `holderPaperSeminorm`. -/
theorem holderPaperSeminorm_sub_le (μ : ℝ≥0) {a b : ℝ}
    (φ ψ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperSeminorm μ (φ - ψ) ≤ holderPaperSeminorm μ φ + holderPaperSeminorm μ ψ := by
  rw [sub_eq_add_neg]
  exact (holderPaperSeminorm_add_le μ φ (-ψ)).trans_eq (by rw [holderPaperSeminorm_neg])

/-- Pointwise Hölder increment bound $|\phi(x) - \phi(y)| \le |\phi|_\mu |x - y|^\mu$. -/
theorem abs_sub_le_holderPaperSeminorm_mul (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) (x y : Set.Icc a b) :
    |φ x - φ y| ≤ holderPaperSeminorm μ φ * |x.1 - y.1| ^ (μ : ℝ) := by
  have hxy := φ.holderWith x y
  rw [edist_dist, edist_dist, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hxy
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg NNReal.zero_le_coe (Real.rpow_nonneg (abs_nonneg _) _))).mp hxy

/-- The supremum norm is bounded by `holderPaperNorm`. -/
theorem norm_toBoundedContinuousFunction_le_holderPaperNorm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    ‖φ.toBoundedContinuousFunction‖ ≤ holderPaperNorm μ φ := le_max_left _ _

/-- The Hölder seminorm is bounded by `holderPaperNorm`. -/
theorem holderPaperSeminorm_le_holderPaperNorm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperSeminorm μ φ ≤ holderPaperNorm μ φ := le_max_right _ _

/-- Pointwise evaluation bound $|\phi(x)| \le \|\phi\|_{0,\mu}$. -/
theorem abs_apply_le_holderPaperNorm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) (x : Set.Icc a b) :
    |φ x| ≤ holderPaperNorm μ φ := by
  rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
  exact (φ.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_max_left _ _)

/-- Nonnegativity of `holderPaperNorm`. -/
theorem holderPaperNorm_nonneg (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : 0 ≤ holderPaperNorm μ φ :=
  le_max_of_le_left (norm_nonneg _)

/-- Vanishing of `holderPaperNorm` at zero. -/
@[simp] theorem holderPaperNorm_zero (μ : ℝ≥0) (a b : ℝ) :
    holderPaperNorm μ (0 : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) = 0 := by
  rw [holderPaperNorm_apply, TauCeti.HolderSpace.toBoundedContinuousFunction_zero, norm_zero,
    holderPaperSeminorm_zero, max_self]

/-- Definiteness of `holderPaperNorm`: $\|\phi\|_{0,\mu} = 0 \iff \phi = 0$. -/
@[simp] theorem holderPaperNorm_eq_zero_iff (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperNorm μ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, holderPaperNorm_zero]⟩
  have hsup : ‖φ.toBoundedContinuousFunction‖ = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq h) (norm_nonneg _)
  exact TauCeti.HolderSpace.toBoundedContinuousFunction_injective
    ((norm_eq_zero.mp hsup).trans TauCeti.HolderSpace.toBoundedContinuousFunction_zero.symm)

/-- Subadditivity of `holderPaperNorm`. -/
theorem holderPaperNorm_add_le (μ : ℝ≥0) {a b : ℝ}
    (φ ψ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperNorm μ (φ + ψ) ≤ holderPaperNorm μ φ + holderPaperNorm μ ψ := by
  rw [holderPaperNorm_apply]
  refine max_le ?_ ?_
  · rw [TauCeti.HolderSpace.toBoundedContinuousFunction_add]
    exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (holderPaperSeminorm_add_le μ φ ψ).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Absolute homogeneity of `holderPaperNorm`. -/
@[simp] theorem holderPaperNorm_smul (μ : ℝ≥0) {a b : ℝ} (c : ℝ)
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperNorm μ (c • φ) = |c| * holderPaperNorm μ φ := by
  rw [holderPaperNorm_apply, TauCeti.HolderSpace.toBoundedContinuousFunction_smul, norm_smul,
    Real.norm_eq_abs, holderPaperSeminorm_smul, ← mul_max_of_nonneg _ _ (abs_nonneg c),
    holderPaperNorm_apply]

/-- Negation invariance of `holderPaperNorm`. -/
@[simp] theorem holderPaperNorm_neg (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperNorm μ (-φ) = holderPaperNorm μ φ := by
  rw [← neg_one_smul ℝ φ, holderPaperNorm_smul, abs_neg, abs_one, one_mul]

/-- Triangle inequality for differences in `holderPaperNorm`. -/
theorem holderPaperNorm_sub_le (μ : ℝ≥0) {a b : ℝ}
    (φ ψ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :
    holderPaperNorm μ (φ - ψ) ≤ holderPaperNorm μ φ + holderPaperNorm μ ψ := by
  rw [sub_eq_add_neg]
  exact (holderPaperNorm_add_le μ φ (-ψ)).trans_eq (by rw [holderPaperNorm_neg])

/-- Upper comparison $\|\phi\|_{0,\mu} \le \|\phi\|$ with the sum norm on `TauCeti.HolderSpace`. -/
theorem holderPaperNorm_le_norm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : holderPaperNorm μ φ ≤ ‖φ‖ := by
  rw [holderPaperNorm_apply, TauCeti.HolderSpace.norm_def,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction, holderPaperSeminorm_apply]
  exact max_le (le_add_of_nonneg_right NNReal.zero_le_coe) (le_add_of_nonneg_left (norm_nonneg _))

/-- Lower comparison $\|\phi\| \le 2 \|\phi\|_{0,\mu}$ with the sum norm on
`TauCeti.HolderSpace`. -/
theorem norm_le_two_mul_holderPaperNorm (μ : ℝ≥0) {a b : ℝ}
    (φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ) : ‖φ‖ ≤ 2 * holderPaperNorm μ φ := by
  rw [TauCeti.HolderSpace.norm_def, TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
  have h1 := norm_toBoundedContinuousFunction_le_holderPaperNorm μ φ
  have h2 := holderPaperSeminorm_le_holderPaperNorm μ φ
  rw [holderPaperSeminorm_apply] at h2
  linarith

private lemma holderWith_comp_subtype {μ K : ℝ≥0} {a b : ℝ} {g : ℝ → ℝ}
    (hg : HolderOnWith K μ g (Set.Icc a b)) : HolderWith K μ (fun x : Set.Icc a b ↦ g x.1) :=
  fun x y ↦ hg x.1 x.2 y.1 y.2

/-- Promotes a function satisfying `HolderOnWith K μ g (Set.Icc a b)` to an element of
`TauCeti.HolderSpace μ (Set.Icc a b) ℝ`. -/
noncomputable def holderSpaceOfHolderOnWith {μ K : ℝ≥0} (hμ0 : 0 < μ) {a b : ℝ} {g : ℝ → ℝ}
    (hg : HolderOnWith K μ g (Set.Icc a b)) : TauCeti.HolderSpace μ (Set.Icc a b) ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Set.Icc a b ↦ g x.1, (holderWith_comp_subtype hg).continuous hμ0⟩)
    (holderWith_comp_subtype hg).memHolder

/-- Pointwise evaluation of `holderSpaceOfHolderOnWith`. -/
@[simp] theorem holderSpaceOfHolderOnWith_apply {μ K : ℝ≥0} (hμ0 : 0 < μ) {a b : ℝ} {g : ℝ → ℝ}
    (hg : HolderOnWith K μ g (Set.Icc a b)) (x : Set.Icc a b) :
    holderSpaceOfHolderOnWith hμ0 hg x = g x.1 :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Seminorm bound $|\mathrm{holderSpaceOfHolderOnWith}\ hg|_\mu \le K$. -/
theorem holderPaperSeminorm_holderSpaceOfHolderOnWith_le {μ K : ℝ≥0} (hμ0 : 0 < μ) {a b : ℝ}
    {g : ℝ → ℝ} (hg : HolderOnWith K μ g (Set.Icc a b)) :
    holderPaperSeminorm μ (holderSpaceOfHolderOnWith hμ0 hg) ≤ K := by
  have hfn : (holderSpaceOfHolderOnWith hμ0 hg : Set.Icc a b → ℝ) = fun x : Set.Icc a b ↦ g x.1 :=
    funext (holderSpaceOfHolderOnWith_apply hμ0 hg)
  rw [holderPaperSeminorm_apply, hfn]
  exact_mod_cast (holderWith_comp_subtype hg).nnholderNorm_le

/-- Embedding $\mathcal{H}^{0,\nu}([a,b]) \hookrightarrow \mathcal{H}^{0,\mu}([a,b])$ for
exponents $0 < \mu \le \nu$. -/
noncomputable def holderSpaceSubExponent {μ ν : ℝ≥0} (hμ0 : 0 < μ) (hμν : μ ≤ ν)
    {a b : ℝ} (hab : a ≤ b) (φ : TauCeti.HolderSpace ν (Set.Icc a b) ℝ) :
    TauCeti.HolderSpace μ (Set.Icc a b) ℝ :=
  have hLip : HolderOnWith
      (nnHolderNorm ν (φ : Set.Icc a b → ℝ) * Real.toNNReal ((b - a) ^ ((ν : ℝ) - (μ : ℝ)))) μ
      (fun u : ℝ ↦ φ (clampIcc hab u)) (Set.Icc a b) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, clampIcc_of_mem hab hx, clampIcc_of_mem hab hy]
    have hφ := abs_sub_le_holderPaperSeminorm_mul ν φ ⟨x, hx⟩ ⟨y, hy⟩
    rw [holderPaperSeminorm_apply] at hφ
    have hxy_le : |x - y| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hsub_nn : 0 ≤ (ν : ℝ) - (μ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hμν)
    have hrpow : |x - y| ^ (ν : ℝ) = |x - y| ^ ((ν : ℝ) - (μ : ℝ)) * |x - y| ^ (μ : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hsub_nn (NNReal.coe_nonneg μ), sub_add_cancel]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hxy_le hsub_nn
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (sub_nonneg.mpr hab) _)]
    calc
      |φ ⟨x, hx⟩ - φ ⟨y, hy⟩| ≤
          (nnHolderNorm ν (φ : Set.Icc a b → ℝ) : ℝ) *
            (|x - y| ^ ((ν : ℝ) - (μ : ℝ)) * |x - y| ^ (μ : ℝ)) := hrpow ▸ hφ
      _ ≤ (nnHolderNorm ν (φ : Set.Icc a b → ℝ) : ℝ) *
            ((b - a) ^ ((ν : ℝ) - (μ : ℝ)) * |x - y| ^ (μ : ℝ)) := by gcongr
      _ = (nnHolderNorm ν (φ : Set.Icc a b → ℝ) : ℝ) *
            (b - a) ^ ((ν : ℝ) - (μ : ℝ)) * |x - y| ^ (μ : ℝ) := by ring
  holderSpaceOfHolderOnWith hμ0 hLip

/-- Pointwise evaluation of `holderSpaceSubExponent`. -/
@[simp] theorem holderSpaceSubExponent_apply {μ ν : ℝ≥0} (hμ0 : 0 < μ) (hμν : μ ≤ ν)
    {a b : ℝ} (hab : a ≤ b) (φ : TauCeti.HolderSpace ν (Set.Icc a b) ℝ) (x : Set.Icc a b) :
    holderSpaceSubExponent hμ0 hμν hab φ x = φ x := by
  simp [holderSpaceSubExponent, clampIcc_of_mem hab x.2]

/-- Closed affine subspace $\mathcal{H}^{0,\mu}_{y_0, y_N} = \{\phi \in \mathcal{H}^{0,\mu}([a,b])
\mid \phi(a) = y_0 \text{ and } \phi(b) = y_N\}$ of endpoint-interpolating Hölder functions. -/
@[expose] def holderEndpointInterpSpace (μ : ℝ≥0) (a b y₀ yN : ℝ) :
    Set (TauCeti.HolderSpace μ (Set.Icc a b) ℝ) :=
  {φ | (∀ ha : a ∈ Set.Icc a b, φ ⟨a, ha⟩ = y₀) ∧
       (∀ hb : b ∈ Set.Icc a b, φ ⟨b, hb⟩ = yN)}

/-- Definitional equation for `holderEndpointInterpSpace`. -/
lemma holderEndpointInterpSpace_def (μ : ℝ≥0) (a b y₀ yN : ℝ) :
    holderEndpointInterpSpace μ a b y₀ yN =
      {φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ |
        (∀ ha : a ∈ Set.Icc a b, φ ⟨a, ha⟩ = y₀) ∧
        (∀ hb : b ∈ Set.Icc a b, φ ⟨b, hb⟩ = yN)} := rfl

/-- Membership characterization for `holderEndpointInterpSpace`. -/
@[simp, grind =] lemma mem_holderEndpointInterpSpace_iff {μ : ℝ≥0} {a b y₀ yN : ℝ}
    {φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ} :
    φ ∈ holderEndpointInterpSpace μ a b y₀ yN ↔
      (∀ ha : a ∈ Set.Icc a b, φ ⟨a, ha⟩ = y₀) ∧
      (∀ hb : b ∈ Set.Icc a b, φ ⟨b, hb⟩ = yN) := Iff.rfl

/-- Closedness of `holderEndpointInterpSpace` in `TauCeti.HolderSpace μ (Set.Icc a b) ℝ`. -/
theorem isClosed_holderEndpointInterpSpace (μ : ℝ≥0) (a b y₀ yN : ℝ) :
    IsClosed (holderEndpointInterpSpace μ a b y₀ yN) := by
  have h_eq : holderEndpointInterpSpace μ a b y₀ yN =
      (⋂ ha : a ∈ Set.Icc a b, {φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ | φ ⟨a, ha⟩ = y₀}) ∩
      (⋂ hb : b ∈ Set.Icc a b, {φ : TauCeti.HolderSpace μ (Set.Icc a b) ℝ | φ ⟨b, hb⟩ = yN}) := by
    ext φ; simp
  rw [h_eq]
  refine (isClosed_iInter fun ha ↦ isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun hb ↦ isClosed_eq ?_ continuous_const)
  · exact Continuous.congr
      (TauCeti.HolderSpace.evalCLM (α := μ) (Y := ℝ) (⟨a, ha⟩ : Set.Icc a b)).continuous
      fun φ ↦ TauCeti.HolderSpace.evalCLM_apply _ φ
  · exact Continuous.congr
      (TauCeti.HolderSpace.evalCLM (α := μ) (Y := ℝ) (⟨b, hb⟩ : Set.Icc a b)).continuous
      fun φ ↦ TauCeti.HolderSpace.evalCLM_apply _ φ

/-- Completeness of `holderEndpointInterpSpace` in the metric induced by `TauCeti.HolderSpace`. -/
instance instCompleteSpaceHolderEndpointInterpSpace (μ : ℝ≥0) (a b y₀ yN : ℝ) :
    CompleteSpace (holderEndpointInterpSpace μ a b y₀ yN) :=
  (isClosed_holderEndpointInterpSpace μ a b y₀ yN).completeSpace_coe

/-- Nonemptiness of `holderEndpointInterpSpace` when $a < b$ and $0 < \mu \le 1$. -/
theorem nonempty_holderEndpointInterpSpace {μ : ℝ≥0} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) :
    (holderEndpointInterpSpace μ a b y₀ yN).Nonempty := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let slope : ℝ := (yN - y₀) / (b - a)
  have h1 : HolderOnWith (Real.toNNReal |slope|) 1
      (fun x : ℝ ↦ y₀ + slope * (x - a)) (Set.Icc a b) := by
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, Real.rpow_one,
      Real.coe_toNNReal _ (abs_nonneg _),
      show (y₀ + slope * (x - a)) - (y₀ + slope * (y - a)) = slope * (x - y) by ring, abs_mul]
  let φ₁ : TauCeti.HolderSpace 1 (Set.Icc a b) ℝ := holderSpaceOfHolderOnWith zero_lt_one h1
  refine ⟨holderSpaceSubExponent hμ0 hμ1 hab.le φ₁, fun ha ↦ ?_, fun hb ↦ ?_⟩
  · simp [φ₁, slope]
  · simp [φ₁, slope, div_mul_cancel₀ _ hne]

end HolderPaperNorm

end Papers.arxiv_2505_06229
