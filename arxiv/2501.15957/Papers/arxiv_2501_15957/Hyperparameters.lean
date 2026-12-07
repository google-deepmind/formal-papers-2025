module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Yuan Zhang, Joschka Boedecker,
   "Inverse Reinforcement Learning via Convex Optimization", arXiv:2501.15957 (v2),
   https://arxiv.org/abs/2501.15957v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15957.Defs
public import PaperLib.Analysis.Convex.CompositionSubdiff
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Analysis.Convex.EffectiveDomain
import Mathlib.Topology.Order.Compact

/-!
# Convex Inverse Reinforcement Learning: Hyperparameter Selection and Auto-Tuning

Formalizes Section 2.3 and Appendix A of Hao Zhu, Yuan Zhang, and Joschka Boedecker,
*Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`):

1. **Subdifferential of the $\ell_1$ norm at `0`**: characterization of
   `∂(‖·‖₁)(0)` and `∂(λ ‖·‖₁)(0)` (`0 ≤ λ`) under `TauCeti.piDotPairing S` via coordinatewise
   bounds `|z s| ≤ λ`, sup-norm bounds `‖z‖ ≤ λ`, and scalar multiples `λ • w`.
2. **Subdifferential `∂J(0)` of the margin objective**: `cirlMarginSubdiffAtZero`, nonemptiness
   via an explicit subgradient constructed from any non-expert action `a₀ ≠ aStar`, convexity,
   closedness, coordinatewise bounds, and compactness in `S → ℝ`.
3. **Critical regularization threshold `λ^max` (`\eqref{eq:lbdmax}`)**:
   `cirlLambdaMax = sInf (norm '' cirlMarginSubdiffAtZero P aStar γ)`, attainment of the infimum,
   subdifferential sum-rule optimality characterization `0 ∈ ∂J(0) + ∂(λ ‖·‖₁)(0)` via
   `TauCeti.subdifferential_add_coe_of_continuous`, global optimality of `r = 0` iff
   `cirlLambdaMax ≤ λ`, feasibility and optimality of `r = 0` on symmetric and nonnegative box
   feasible sets for `cirlLambdaMax ≤ λ`, and existence of negative objective values for
   `0 ≤ λ < cirlLambdaMax`.
4. **Scaling invariance of `r^max` and unboxed unboundedness**: radial rescaling equivalence
   between `cirlFeasibleSet P aStar γ rMax₁` and `cirlFeasibleSet P aStar γ rMax₂` for positive
   bounds, preservation of nonzero reward support, and unboundedness below of `cirlObj` without
   box constraints whenever a Bellman-feasible direction achieves a negative objective value.
5. **Appendix A bisection auto-tuning theory**: optimal value functions `cirlOptVal` and
   `cirlNonnegOptVal`, nonpositivity, monotonicity in `λ`, characterization of `0` optimal value
   via optimality of `r = 0`, constrained threshold `cirlConstrainedLambdaMax`, and soundness of
   bisection interval updates.

## Main declarations

* `Papers.arxiv_2501_15957.mem_subdifferential_l1Norm_zero_iff`,
  `Papers.arxiv_2501_15957.mem_subdifferential_l1Norm_zero_iff_norm_le_one`,
  `Papers.arxiv_2501_15957.mem_subdifferential_smul_l1Norm_zero_iff`,
  `Papers.arxiv_2501_15957.mem_subdifferential_smul_l1Norm_zero_iff_norm_le`,
  `Papers.arxiv_2501_15957.mem_subdifferential_smul_l1Norm_zero_iff_exists_smul`.
* `Papers.arxiv_2501_15957.cirlMarginSubdiffAtZero`,
  `Papers.arxiv_2501_15957.nonempty_cirlMarginSubdiffAtZero`,
  `Papers.arxiv_2501_15957.isCompact_cirlMarginSubdiffAtZero`.
* `Papers.arxiv_2501_15957.cirlLambdaMax`,
  `Papers.arxiv_2501_15957.exists_mem_cirlMarginSubdiffAtZero_norm_eq_cirlLambdaMax`,
  `Papers.arxiv_2501_15957.zero_mem_subdifferential_cirlObj_iff`,
  `Papers.arxiv_2501_15957.isMinOn_univ_cirlObj_zero_iff`,
  `Papers.arxiv_2501_15957.isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le`,
  `Papers.arxiv_2501_15957.isMinOn_cirlNonnegFeasibleSet_zero_of_cirlLambdaMax_le`,
  `Papers.arxiv_2501_15957.exists_cirlObj_lt_zero_of_lt_cirlLambdaMax`.
* `Papers.arxiv_2501_15957.mem_cirlFeasibleSet_smul_iff`,
  `Papers.arxiv_2501_15957.support_smul_eq`,
  `Papers.arxiv_2501_15957.isMinOn_cirlFeasibleSet_smul_iff`,
  `Papers.arxiv_2501_15957.unboundedBelow_cirlObj_of_exists_neg`.
* `Papers.arxiv_2501_15957.cirlOptVal`,
  `Papers.arxiv_2501_15957.cirlNonnegOptVal`,
  `Papers.arxiv_2501_15957.cirlConstrainedLambdaMax`,
  `Papers.arxiv_2501_15957.isMinOn_cirlFeasibleSet_zero_iff_cirlConstrainedLambdaMax_le`,
  `Papers.arxiv_2501_15957.lt_cirlConstrainedLambdaMax_of_cirlOptVal_lt_zero`.

## Source correspondence

* `main.tex` (`arXiv:2501.15957v2`):
  * Section 2.3 (lines 118–145) and `\eqref{eq:lbdmax}` (lines 120–139).
  * Appendix A (, lines 326–336) and
    `media/lambda_autotune.py` (lines 1–43).

## Formalization Notes

None for Section 2.3 and Appendix A (`arXiv:2501.15957v2`).
-/

public section

namespace Papers.arxiv_2501_15957

open PaperLib
open Filter Set Topology
open scoped BigOperators Matrix Pointwise

/-! ### 1. Subdifferential of the $\ell_1$ norm at `0` -/

section L1Subdifferential

variable {S : Type*} [Fintype S]

/-- Characterization of `∂(‖·‖₁)(0)` under `TauCeti.piDotPairing S` via coordinatewise bounds
`|z s| ≤ 1` (`main.tex` line 132). -/
theorem mem_subdifferential_l1Norm_zero_iff {z : S → ℝ} :
    z ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r : S → ℝ ↦ (Optimization.l1Norm r : EReal)) 0 ↔
      ∀ s : S, |z s| ≤ 1 := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [Optimization.l1Norm_zero, zero_add, sub_zero, TauCeti.piDotPairing_apply]
  simp only [Optimization.l1Norm_def]
  constructor
  · intro h s
    have hpos := h (Pi.single s (1 : ℝ))
    have hneg := h (Pi.single s (-1 : ℝ))
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, abs_ite, abs_one, abs_neg, abs_zero] at hpos hneg
    exact abs_le.mpr ⟨by linarith, hpos⟩
  · intro hz r
    refine Finset.sum_le_sum fun s _ ↦ ?_
    calc r s * z s ≤ |r s * z s| := le_abs_self _
      _ = |r s| * |z s| := abs_mul _ _
      _ ≤ |r s| * 1 := mul_le_mul_of_nonneg_left (hz s) (abs_nonneg _)
      _ = |r s| := mul_one _

/-- Sup-norm characterization of `∂(‖·‖₁)(0)` on `S → ℝ`: `z ∈ ∂(‖·‖₁)(0) ↔ ‖z‖ ≤ 1`. -/
theorem mem_subdifferential_l1Norm_zero_iff_norm_le_one {z : S → ℝ} :
    z ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r : S → ℝ ↦ (Optimization.l1Norm r : EReal)) 0 ↔
      ‖z‖ ≤ 1 := by
  rw [mem_subdifferential_l1Norm_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

/-- Characterization of `∂(λ ‖·‖₁)(0)` for `0 ≤ λ` via coordinatewise bounds `|z s| ≤ λ`
(`main.tex` line 132). -/
theorem mem_subdifferential_smul_l1Norm_zero_iff {lam : ℝ} (hlam : 0 ≤ lam) {z : S → ℝ} :
    z ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r : S → ℝ ↦ (lam * Optimization.l1Norm r : EReal)) 0 ↔
      ∀ s : S, |z s| ≤ lam := by
  classical
  simp only [← EReal.coe_mul]
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [Optimization.l1Norm_zero, mul_zero, zero_add, sub_zero, TauCeti.piDotPairing_apply]
  simp only [Optimization.l1Norm_def]
  constructor
  · intro h s
    have hpos := h (Pi.single s (1 : ℝ))
    have hneg := h (Pi.single s (-1 : ℝ))
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, abs_ite, abs_one, abs_neg, abs_zero, mul_one] at hpos hneg
    exact abs_le.mpr ⟨by linarith, hpos⟩
  · intro hz r
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    calc r s * z s ≤ |r s * z s| := le_abs_self _
      _ = |r s| * |z s| := abs_mul _ _
      _ ≤ |r s| * |lam| :=
          mul_le_mul_of_nonneg_left ((hz s).trans (le_abs_self lam)) (abs_nonneg _)
      _ = |r s| * lam := by rw [abs_of_nonneg hlam]
      _ = lam * |r s| := mul_comm _ _

/-- Sup-norm characterization of `∂(λ ‖·‖₁)(0)` for `0 ≤ λ`: `z ∈ ∂(λ ‖·‖₁)(0) ↔ ‖z‖ ≤ λ`. -/
theorem mem_subdifferential_smul_l1Norm_zero_iff_norm_le {lam : ℝ} (hlam : 0 ≤ lam) {z : S → ℝ} :
    z ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r : S → ℝ ↦ (lam * Optimization.l1Norm r : EReal)) 0 ↔
      ‖z‖ ≤ lam := by
  rw [mem_subdifferential_smul_l1Norm_zero_iff hlam, pi_norm_le_iff_of_nonneg hlam]
  simp only [Real.norm_eq_abs]

/-- Homogeneity of `∂(λ ‖·‖₁)(0)` at `0`: for `0 ≤ λ`, `∂(λ ‖·‖₁)(0) = λ • ∂(‖·‖₁)(0)`
(`main.tex` line 127). -/
theorem mem_subdifferential_smul_l1Norm_zero_iff_exists_smul {lam : ℝ} (hlam : 0 ≤ lam)
    {z : S → ℝ} :
    z ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r : S → ℝ ↦ (lam * Optimization.l1Norm r : EReal)) 0 ↔
      ∃ w ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
          (fun r : S → ℝ ↦ (Optimization.l1Norm r : EReal)) 0,
        z = lam • w := by
  rw [mem_subdifferential_smul_l1Norm_zero_iff hlam]
  simp only [mem_subdifferential_l1Norm_zero_iff]
  constructor
  · intro hz
    rcases eq_or_lt_of_le hlam with rfl | hpos
    · refine ⟨0, fun _ ↦ by simp, funext fun s ↦ ?_⟩
      simpa using hz s
    · refine ⟨lam⁻¹ • z, fun s ↦ ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        calc lam⁻¹ * |z s| ≤ lam⁻¹ * lam :=
              mul_le_mul_of_nonneg_left (hz s) (inv_nonneg.mpr hlam)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      · ext s
        simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  · rintro ⟨w, hw, rfl⟩ s
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hlam]
    calc lam * |w s| ≤ lam * 1 := mul_le_mul_of_nonneg_left (hw s) hlam
      _ = lam := mul_one lam

end L1Subdifferential

/-! ### 2. Subdifferential `∂J(0)` of the CIRL margin objective -/

section MarginSubdifferential

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nontrivial A]

/-- Subdifferential `∂J(0)` of `cirlMarginObj P aStar γ` at `r = 0` under `TauCeti.piDotPairing S`
(`main.tex` line 122). -/
@[expose] noncomputable def cirlMarginSubdiffAtZero (P : A → Matrix S S ℝ) (aStar : A)
    (γ : ℝ) : Set (S → ℝ) :=
  TauCeti.subdifferential (TauCeti.piDotPairing S)
    (fun r ↦ (cirlMarginObj P aStar γ r : EReal)) 0

/-- Definitional formula for `cirlMarginSubdiffAtZero`. -/
theorem cirlMarginSubdiffAtZero_def (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    cirlMarginSubdiffAtZero P aStar γ =
      TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r ↦ (cirlMarginObj P aStar γ r : EReal)) 0 :=
  rfl

/-- Membership characterization for `cirlMarginSubdiffAtZero`. -/
@[simp, grind =]
theorem mem_cirlMarginSubdiffAtZero_iff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {z : S → ℝ} :
    z ∈ cirlMarginSubdiffAtZero P aStar γ ↔
      ∀ r : S → ℝ, ∑ s : S, r s * z s ≤ cirlMarginObj P aStar γ r := by
  rw [cirlMarginSubdiffAtZero_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [cirlMarginObj_zero, zero_add, sub_zero, TauCeti.piDotPairing_apply]

omit [Fintype A] [DecidableEq A] [Nontrivial A] in
private theorem cirlMarginDiff_eq_sum_single (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A)
    (r : S → ℝ) (i : S) :
    cirlMarginDiff P aStar γ a r i =
      ∑ s : S, r s * cirlMarginDiff P aStar γ a (Pi.single s 1) i := by
  conv_lhs => rw [pi_eq_sum_univ r]
  have hsum : ∀ (F : Finset S) (f : S → S → ℝ),
      cirlMarginDiff P aStar γ a (∑ s ∈ F, f s) i =
        ∑ s ∈ F, cirlMarginDiff P aStar γ a (f s) i := by
    intro F f
    induction F using Finset.induction_on with
    | empty => simp
    | insert s F hs ih =>
      rw [Finset.sum_insert hs, cirlMarginDiff_add, ih, Finset.sum_insert hs]
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cirlMarginDiff_smul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

/-- Nonemptiness of `∂J(0)`: any non-expert action `a₀ ≠ aStar` induces an explicit subgradient
`z s = ∑ i, -cirlMarginDiff P aStar γ a₀ (Pi.single s 1) i` in `cirlMarginSubdiffAtZero`. -/
theorem nonempty_cirlMarginSubdiffAtZero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    (cirlMarginSubdiffAtZero P aStar γ).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := exists_ne aStar
  refine ⟨fun s : S ↦ ∑ i : S, -cirlMarginDiff P aStar γ a₀ (Pi.single s 1) i, ?_⟩
  rw [mem_cirlMarginSubdiffAtZero_iff]
  intro r
  have hdot : (∑ s : S, r s * ∑ i : S, -cirlMarginDiff P aStar γ a₀ (Pi.single s 1) i) =
      ∑ i : S, -cirlMarginDiff P aStar γ a₀ r i := by
    simp only [Finset.mul_sum, mul_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_neg_distrib, cirlMarginDiff_eq_sum_single]
  rw [hdot, cirlMarginObj_eq_sum_sup']
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.le_sup' (fun a ↦ -cirlMarginDiff P aStar γ a r i)
    (Finset.mem_erase.mpr ⟨ha₀, Finset.mem_univ a₀⟩)

/-- Convexity of `cirlMarginSubdiffAtZero`. -/
theorem convex_cirlMarginSubdiffAtZero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    Convex ℝ (cirlMarginSubdiffAtZero P aStar γ) :=
  TauCeti.convex_subdifferential (TauCeti.piDotPairing S) _ 0

/-- Closedness of `cirlMarginSubdiffAtZero` in `S → ℝ`. -/
theorem isClosed_cirlMarginSubdiffAtZero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    IsClosed (cirlMarginSubdiffAtZero P aStar γ) := by
  have hcont : ∀ r : S → ℝ, Continuous ((TauCeti.piDotPairing S) r) := by
    intro r
    have heq : ⇑((TauCeti.piDotPairing S) r) = fun z : S → ℝ ↦ ∑ i : S, r i * z i :=
      funext fun z ↦ TauCeti.piDotPairing_apply S r z
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact TauCeti.isClosed_subdifferential (TauCeti.piDotPairing S) hcont _ 0

/-- Coordinatewise bound on elements of `cirlMarginSubdiffAtZero`. -/
theorem abs_apply_le_of_mem_cirlMarginSubdiffAtZero {P : A → Matrix S S ℝ} {aStar : A} {γ : ℝ}
    {z : S → ℝ} (hz : z ∈ cirlMarginSubdiffAtZero P aStar γ) (s : S) :
    |z s| ≤ max (cirlMarginObj P aStar γ (Pi.single s 1))
      (cirlMarginObj P aStar γ (Pi.single s (-1))) := by
  have hall := (mem_cirlMarginSubdiffAtZero_iff P aStar γ).mp hz
  have hpos := hall (Pi.single s (1 : ℝ))
  have hneg := hall (Pi.single s (-1 : ℝ))
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hpos hneg
  have hmax1 : cirlMarginObj P aStar γ (Pi.single s 1) ≤
      max (cirlMarginObj P aStar γ (Pi.single s 1))
        (cirlMarginObj P aStar γ (Pi.single s (-1))) := le_max_left _ _
  have hmax2 : cirlMarginObj P aStar γ (Pi.single s (-1)) ≤
      max (cirlMarginObj P aStar γ (Pi.single s 1))
        (cirlMarginObj P aStar γ (Pi.single s (-1))) := le_max_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Compactness of `cirlMarginSubdiffAtZero` in `S → ℝ`. -/
theorem isCompact_cirlMarginSubdiffAtZero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    IsCompact (cirlMarginSubdiffAtZero P aStar γ) := by
  let B : S → ℝ := fun s ↦ max (cirlMarginObj P aStar γ (Pi.single s 1))
    (cirlMarginObj P aStar γ (Pi.single s (-1)))
  have hsub : cirlMarginSubdiffAtZero P aStar γ ⊆ Set.univ.pi fun s : S ↦ Set.Icc (-B s) (B s) :=
    fun z hz s _ ↦ abs_le.mp (abs_apply_le_of_mem_cirlMarginSubdiffAtZero hz s)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_cirlMarginSubdiffAtZero P aStar γ) hsub

end MarginSubdifferential

/-! ### 3. Critical regularization threshold `λ^max` (`\eqref{eq:lbdmax}`) -/

section CriticalLambdaMax

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nontrivial A]

/-- Critical regularization threshold `λ^max = inf_{z ∈ ∂J(0)} ‖z‖_∞` from `\eqref{eq:lbdmax}`
(`main.tex` lines 121–123). -/
@[expose] noncomputable def cirlLambdaMax (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) : ℝ :=
  sInf (norm '' cirlMarginSubdiffAtZero P aStar γ)

/-- Definitional formula for `cirlLambdaMax`. -/
theorem cirlLambdaMax_def (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    cirlLambdaMax P aStar γ = sInf (norm '' cirlMarginSubdiffAtZero P aStar γ) :=
  rfl

/-- Nonnegativity of `cirlLambdaMax`. -/
theorem cirlLambdaMax_nonneg (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    0 ≤ cirlLambdaMax P aStar γ :=
  Real.sInf_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z)

/-- `cirlLambdaMax` is the least element of `norm '' cirlMarginSubdiffAtZero P aStar γ`. -/
theorem isLeast_cirlLambdaMax (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    IsLeast (norm '' cirlMarginSubdiffAtZero P aStar γ) (cirlLambdaMax P aStar γ) := by
  obtain ⟨x, hx, hlb⟩ :=
    ((isCompact_cirlMarginSubdiffAtZero P aStar γ).image continuous_norm).exists_isLeast
      ((nonempty_cirlMarginSubdiffAtZero P aStar γ).image norm)
  have hleast : IsLeast (norm '' cirlMarginSubdiffAtZero P aStar γ) x := ⟨hx, hlb⟩
  have heq : cirlLambdaMax P aStar γ = x := hleast.csInf_eq
  rwa [heq]

/-- Existence of a minimum-norm subgradient `z ∈ ∂J(0)` attaining `‖z‖ = cirlLambdaMax`. -/
theorem exists_mem_cirlMarginSubdiffAtZero_norm_eq_cirlLambdaMax
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    ∃ z ∈ cirlMarginSubdiffAtZero P aStar γ, ‖z‖ = cirlLambdaMax P aStar γ := by
  obtain ⟨⟨z, hz, heq⟩, _⟩ := isLeast_cirlLambdaMax P aStar γ
  exact ⟨z, hz, heq⟩

omit [DecidableEq S] in
private noncomputable def piDotDual (α : S → ℝ) : StrongDual ℝ (S → ℝ) :=
  LinearMap.toContinuousLinearMap ((TauCeti.piDotPairing S).flip α)

omit [DecidableEq S] in
private theorem piDotDual_zero : piDotDual (S := S) 0 = 0 := by
  ext r; simp [piDotDual]

omit [DecidableEq S] in
private theorem piDotDual_add (α β : S → ℝ) :
    piDotDual (S := S) (α + β) = piDotDual (S := S) α + piDotDual (S := S) β := by
  ext r; simp [piDotDual]

omit [DecidableEq S] in
private theorem piDotDual_injective : Function.Injective (piDotDual (S := S)) := by
  classical
  intro α β h
  ext s
  have hs := DFunLike.congr_fun h (Pi.single s (1 : ℝ))
  simpa [piDotDual, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using hs

omit [DecidableEq S] in
private theorem zero_mem_subdifferential_piDotPairing_add_iff {f u : (S → ℝ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cont : Continuous u) :
    (0 : S → ℝ) ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r ↦ (f r + u r : EReal)) 0 ↔
      (0 : S → ℝ) ∈
        TauCeti.subdifferential (TauCeti.piDotPairing S) (fun r ↦ (f r : EReal)) 0 +
          TauCeti.subdifferential (TauCeti.piDotPairing S) (fun r ↦ (u r : EReal)) 0 := by
  have hf_epi : Convex ℝ {p : (S → ℝ) × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := f)).mp hf_conv
  have hsum := TauCeti.subdifferential_add_coe_of_continuous (TauCeti.isProper_coe f) hf_epi
    hu_conv hu_cont (0 : S → ℝ)
  have hfun : (fun r : S → ℝ ↦ (f r + u r : EReal)) =
      fun r : S → ℝ ↦ (f r : EReal) + (u r : EReal) :=
    funext fun r ↦ EReal.coe_add (f r) (u r)
  rw [hfun, TauCeti.mem_subdifferential_piDotPairing_iff_toContinuousLinearMap,
    show LinearMap.toContinuousLinearMap ((TauCeti.piDotPairing S).flip (0 : S → ℝ)) = 0 by
      exact piDotDual_zero,
    hsum]
  constructor
  · intro h0
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ12⟩ := Set.mem_add.mp h0
    obtain ⟨α₁, rfl⟩ := TauCeti.exists_eq_toContinuousLinearMap_piDotPairing ℓ₁
    obtain ⟨α₂, rfl⟩ := TauCeti.exists_eq_toContinuousLinearMap_piDotPairing ℓ₂
    rw [← TauCeti.mem_subdifferential_piDotPairing_iff_toContinuousLinearMap] at hℓ₁ hℓ₂
    refine Set.mem_add.mpr ⟨α₁, hℓ₁, α₂, hℓ₂, piDotDual_injective ?_⟩
    rw [piDotDual_add, piDotDual_zero]
    exact hℓ12
  · intro h0
    obtain ⟨α₁, hα₁, α₂, hα₂, hα12⟩ := Set.mem_add.mp h0
    rw [TauCeti.mem_subdifferential_piDotPairing_iff_toContinuousLinearMap] at hα₁ hα₂
    refine Set.mem_add.mpr ⟨_, hα₁, _, hα₂, ?_⟩
    change piDotDual (S := S) α₁ + piDotDual (S := S) α₂ = 0
    rw [← piDotDual_add, hα12, piDotDual_zero]

/-- Moreau–Rockafellar subdifferential optimality decomposition at `r = 0`: for `0 ≤ λ`,
`0 ∈ ∂(J + λ ‖·‖₁)(0) ↔ 0 ∈ ∂J(0) + ∂(λ ‖·‖₁)(0)` (`main.tex` line 127). -/
theorem zero_mem_subdifferential_cirlObj_iff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : S → ℝ) ∈ TauCeti.subdifferential (TauCeti.piDotPairing S)
        (fun r ↦ (cirlObj P aStar γ lam r : EReal)) 0 ↔
      (0 : S → ℝ) ∈ cirlMarginSubdiffAtZero P aStar γ +
        TauCeti.subdifferential (TauCeti.piDotPairing S)
          (fun r : S → ℝ ↦ (lam * Optimization.l1Norm r : EReal)) 0 := by
  have heq : (fun r : S → ℝ ↦ (cirlObj P aStar γ lam r : EReal)) =
      fun r : S → ℝ ↦ ((cirlMarginObj P aStar γ r + lam * Optimization.l1Norm r : ℝ) : EReal) :=
    funext fun r ↦ by rw [cirlObj_def]
  simp only [← EReal.coe_mul]
  rw [heq, cirlMarginSubdiffAtZero_def]
  exact zero_mem_subdifferential_piDotPairing_add_iff
    (convexOn_cirlMarginObj P aStar γ)
    (convexOn_l1Norm_pi.smul hlam) (continuous_const.mul Optimization.continuous_l1Norm)

/-- Set-sum membership equivalence `0 ∈ A + B ↔ (-A ∩ B).Nonempty` (`main.tex` line 128). -/
theorem zero_mem_add_iff_neg_inter_nonempty {G : Type*} [AddCommGroup G] (A B : Set G) :
    (0 : G) ∈ A + B ↔ (Neg.neg '' A ∩ B).Nonempty := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp h
    exact ⟨b, ⟨a, ha, neg_eq_of_add_eq_zero_right hab⟩, hb⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
    exact Set.mem_add.mpr ⟨a, ha, -a, hb, add_neg_cancel a⟩

/-- Intersection equivalence `(-∂J(0) ∩ ∂(λ ‖·‖₁)(0)).Nonempty ↔ ∃ z ∈ ∂J(0), ‖z‖ ≤ λ` for `0 ≤ λ`
(`main.tex` lines 130–133). -/
theorem neg_inter_l1Subdiff_nonempty_iff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Neg.neg '' cirlMarginSubdiffAtZero P aStar γ ∩
        TauCeti.subdifferential (TauCeti.piDotPairing S)
          (fun r : S → ℝ ↦ (lam * Optimization.l1Norm r : EReal)) 0).Nonempty ↔
      ∃ z ∈ cirlMarginSubdiffAtZero P aStar γ, ‖z‖ ≤ lam := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
    rw [mem_subdifferential_smul_l1Norm_zero_iff_norm_le hlam, norm_neg] at hw
    exact ⟨z, hz, hw⟩
  · rintro ⟨z, hz, hnorm⟩
    refine ⟨-z, ⟨z, hz, rfl⟩, ?_⟩
    rw [mem_subdifferential_smul_l1Norm_zero_iff_norm_le hlam, norm_neg]
    exact hnorm

/-- Infimum attainment equivalence `(∃ z ∈ ∂J(0), ‖z‖ ≤ λ) ↔ λ^max ≤ λ`
(`main.tex` lines 134–138). -/
theorem exists_mem_cirlMarginSubdiffAtZero_norm_le_iff
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) :
    (∃ z ∈ cirlMarginSubdiffAtZero P aStar γ, ‖z‖ ≤ lam) ↔
      cirlLambdaMax P aStar γ ≤ lam := by
  constructor
  · rintro ⟨z, hz, hnorm⟩
    exact ((isLeast_cirlLambdaMax P aStar γ).2 ⟨z, hz, rfl⟩).trans hnorm
  · intro hlam
    obtain ⟨z, hz, hnorm⟩ := exists_mem_cirlMarginSubdiffAtZero_norm_eq_cirlLambdaMax P aStar γ
    exact ⟨z, hz, hnorm.trans_le hlam⟩

/-- Global optimality of `r = 0` for `cirlObj` (`0 ≤ λ`) holds if and only if `λ^max ≤ λ`
(`main.tex` lines 124–139). -/
theorem isMinOn_univ_cirlObj_zero_iff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (cirlObj P aStar γ lam) Set.univ 0 ↔ cirlLambdaMax P aStar γ ≤ lam := by
  have her : IsMinOn (cirlObj P aStar γ lam) Set.univ 0 ↔
      IsMinOn (fun r ↦ (cirlObj P aStar γ lam r : EReal)) Set.univ 0 := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      EReal.coe_le_coe_iff]
  rw [her, ← TauCeti.zero_mem_subdifferential_iff_isMinOn (TauCeti.piDotPairing S)
      (TauCeti.isProper_coe _) 0,
    zero_mem_subdifferential_cirlObj_iff P aStar γ hlam,
    zero_mem_add_iff_neg_inter_nonempty,
    neg_inter_l1Subdiff_nonempty_iff P aStar γ hlam,
    exists_mem_cirlMarginSubdiffAtZero_norm_le_iff]

/-- Main threshold theorem (`main.tex` lines 120–139): if `0 ≤ rMax` and `λ^max ≤ λ`, then `r = 0`
is feasible and optimal for `\eqref{prob:cirl_gen}` / `\eqref{prob:cirl_sc}`. -/
theorem isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax lam : ℝ}
    (hrMax : 0 ≤ rMax) (hlam : cirlLambdaMax P aStar γ ≤ lam) :
    (0 : S → ℝ) ∈ cirlFeasibleSet P aStar γ rMax ∧
      IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) 0 := by
  refine ⟨zero_mem_cirlFeasibleSet P aStar γ hrMax, ?_⟩
  have hmin := (isMinOn_univ_cirlObj_zero_iff P aStar γ
    (le_trans (cirlLambdaMax_nonneg P aStar γ) hlam)).mpr hlam
  exact hmin.of_subset (Set.subset_univ _)

/-- Asymmetric nonnegative box counterpart: if `0 ≤ rMax` and `λ^max ≤ λ`, then `r = 0` is
feasible and optimal on `cirlNonnegFeasibleSet`. -/
theorem isMinOn_cirlNonnegFeasibleSet_zero_of_cirlLambdaMax_le
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax lam : ℝ}
    (hrMax : 0 ≤ rMax) (hlam : cirlLambdaMax P aStar γ ≤ lam) :
    (0 : S → ℝ) ∈ cirlNonnegFeasibleSet P aStar γ rMax ∧
      IsMinOn (cirlObj P aStar γ lam) (cirlNonnegFeasibleSet P aStar γ rMax) 0 := by
  refine ⟨zero_mem_cirlNonnegFeasibleSet P aStar γ hrMax, ?_⟩
  have hmin := (isMinOn_univ_cirlObj_zero_iff P aStar γ
    (le_trans (cirlLambdaMax_nonneg P aStar γ) hlam)).mpr hlam
  exact hmin.of_subset (Set.subset_univ _)

/-- Strict sub-threshold regime (`0 ≤ λ < λ^max`): there exists `r : S → ℝ` achieving strictly
negative objective `cirlObj P aStar γ lam r < 0` (`main.tex` line 142). -/
theorem exists_cirlObj_lt_zero_of_lt_cirlLambdaMax
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam : lam < cirlLambdaMax P aStar γ) :
    ∃ r : S → ℝ, cirlObj P aStar γ lam r < 0 := by
  have hnot : ¬ IsMinOn (cirlObj P aStar γ lam) Set.univ 0 := by
    rw [isMinOn_univ_cirlObj_zero_iff P aStar γ hlam₀]
    exact not_le.mpr hlam
  rw [isMinOn_univ_iff] at hnot
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  rw [cirlObj_zero] at hr
  exact ⟨r, hr⟩

end CriticalLambdaMax

/-! ### 4. Scaling invariance of `r^max` and unboxed unboundedness -/

section ScalingAndUnboundedness

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Positive rescaling invariance of the CIRL feasible set (`main.tex` line 144): for `0 < rMax₁`
and `0 < rMax₂`,
`(rMax₂ / rMax₁) • r ∈ cirlFeasibleSet ... rMax₂ ↔ r ∈ cirlFeasibleSet ... rMax₁`. -/
theorem mem_cirlFeasibleSet_smul_iff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax₁ rMax₂ : ℝ} (hr₁ : 0 < rMax₁) (hr₂ : 0 < rMax₂) (r : S → ℝ) :
    (rMax₂ / rMax₁) • r ∈ cirlFeasibleSet P aStar γ rMax₂ ↔
      r ∈ cirlFeasibleSet P aStar γ rMax₁ := by
  set c : ℝ := rMax₂ / rMax₁
  have hc : 0 < c := div_pos hr₂ hr₁
  have hcr : c * rMax₁ = rMax₂ := div_mul_cancel₀ rMax₂ hr₁.ne'
  simp only [mem_cirlFeasibleSet_iff, mdpValue_smul, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun a _ ↦ ?_
    simp only [Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    exact forall_congr' fun _ ↦ mul_nonneg_iff_of_pos_left hc
  · refine forall_congr' fun s ↦ ?_
    rw [← hcr]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨le_of_mul_le_mul_left (by linarith) hc, le_of_mul_le_mul_left hhi hc⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨by nlinarith, mul_le_mul_of_nonneg_left hhi hc.le⟩

omit [Fintype S] [DecidableEq S] in
/-- Nonzero scalar multiplication preserves the support `{s | r s ≠ 0}` (`main.tex` line 144). -/
theorem support_smul_eq {c : ℝ} (hc : c ≠ 0) (r : S → ℝ) :
    Function.support (c • r) = Function.support r :=
  Set.ext fun s ↦ by simp [hc]

/-- Positive rescaling invariance of CIRL minimizers (`main.tex` line 144): `r` minimizes
`cirlObj` over `cirlFeasibleSet ... rMax₁` iff `(rMax₂ / rMax₁) • r` minimizes `cirlObj` over
`cirlFeasibleSet ... rMax₂`. -/
theorem isMinOn_cirlFeasibleSet_smul_iff [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) {rMax₁ rMax₂ : ℝ}
    (hr₁ : 0 < rMax₁) (hr₂ : 0 < rMax₂) (r : S → ℝ) :
    IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax₂) ((rMax₂ / rMax₁) • r) ↔
      IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax₁) r := by
  set c : ℝ := rMax₂ / rMax₁
  set d : ℝ := rMax₁ / rMax₂
  have hc : 0 < c := div_pos hr₂ hr₁
  have hcd : c * d = 1 := by
    simp only [c, d, div_mul_div_comm, mul_comm rMax₂ rMax₁]
    exact div_self (mul_ne_zero hr₁.ne' hr₂.ne')
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor
  · intro hmin r' hr'
    have hcr' : c • r' ∈ cirlFeasibleSet P aStar γ rMax₂ :=
      (mem_cirlFeasibleSet_smul_iff P aStar γ hr₁ hr₂ r').mpr hr'
    have hle := hmin _ hcr'
    rw [cirlObj_smul_of_nonneg P aStar γ lam hc.le r,
      cirlObj_smul_of_nonneg P aStar γ lam hc.le r'] at hle
    exact le_of_mul_le_mul_left hle hc
  · intro hmin r' hr'
    have hdr' : d • r' ∈ cirlFeasibleSet P aStar γ rMax₁ :=
      (mem_cirlFeasibleSet_smul_iff P aStar γ hr₂ hr₁ r').mpr hr'
    have hle := hmin _ hdr'
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    rw [← cirlObj_smul_of_nonneg P aStar γ lam hc.le r,
      ← cirlObj_smul_of_nonneg P aStar γ lam hc.le (d • r'), smul_smul, hcd, one_smul] at hmul
    exact hmul

/-- Without the box bound `rMax`, any Bellman-feasible ray `c • r₀` (`c > 0`) on which
`cirlObj ... r₀ < 0` makes the objective unbounded below (`main.tex` line 144). -/
theorem unboundedBelow_cirlObj_of_exists_neg [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) {r₀ : S → ℝ}
    (hbell : ∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r₀)
    (hneg : cirlObj P aStar γ lam r₀ < 0) (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ (c • r₀)) ∧
      cirlObj P aStar γ lam (c • r₀) < M := by
  set v₀ : ℝ := cirlObj P aStar γ lam r₀
  have hv₀ : 0 < -v₀ := neg_pos.mpr hneg
  set c : ℝ := max 1 ((|M| + 1) / (-v₀))
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, hc, fun a ha s ↦ ?_, ?_⟩
  · simp only [mdpValue_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact mul_nonneg hc.le (hbell a ha s)
  · rw [cirlObj_smul_of_nonneg P aStar γ lam hc.le r₀]
    have hdiv : (|M| + 1) / (-v₀) ≤ c := le_max_right _ _
    have hprod : |M| + 1 ≤ c * (-v₀) := (div_le_iff₀ hv₀).mp hdiv
    have hM : -|M| ≤ M := neg_abs_le M
    change c * v₀ < M
    linarith

end ScalingAndUnboundedness

/-! ### 5. Appendix A bisection auto-tuning theory (`sec:impl_autotune`) -/

section BisectionAutoTuning

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nontrivial A]

/-- Optimal objective value of `\eqref{prob:cirl_gen}` over the symmetric feasible set
`cirlFeasibleSet P aStar γ rMax` as a function of `λ`. -/
@[expose] noncomputable def cirlOptVal (P : A → Matrix S S ℝ) (aStar : A) (γ rMax lam : ℝ) : ℝ :=
  sInf (cirlObj P aStar γ lam '' cirlFeasibleSet P aStar γ rMax)

/-- Definitional formula for `cirlOptVal`. -/
theorem cirlOptVal_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax lam : ℝ) :
    cirlOptVal P aStar γ rMax lam =
      sInf (cirlObj P aStar γ lam '' cirlFeasibleSet P aStar γ rMax) :=
  rfl

/-- Optimal objective value over the asymmetric nonnegative box feasible set
`cirlNonnegFeasibleSet P aStar γ rMax` (`media/lambda_autotune.py` lines 27–31). -/
@[expose] noncomputable def cirlNonnegOptVal (P : A → Matrix S S ℝ) (aStar : A)
    (γ rMax lam : ℝ) : ℝ :=
  sInf (cirlObj P aStar γ lam '' cirlNonnegFeasibleSet P aStar γ rMax)

/-- Definitional formula for `cirlNonnegOptVal`. -/
theorem cirlNonnegOptVal_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax lam : ℝ) :
    cirlNonnegOptVal P aStar γ rMax lam =
      sInf (cirlObj P aStar γ lam '' cirlNonnegFeasibleSet P aStar γ rMax) :=
  rfl

private theorem bddBelow_image_cirlObj_of_isCompact {K : Set (S → ℝ)} (hK : IsCompact K)
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) :
    BddBelow (cirlObj P aStar γ lam '' K) :=
  (hK.image (continuous_cirlObj P aStar γ lam)).bddBelow

private theorem sInf_image_cirlObj_le_of_mem {K : Set (S → ℝ)} (hK : IsCompact K)
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) {r : S → ℝ} (hr : r ∈ K) :
    sInf (cirlObj P aStar γ lam '' K) ≤ cirlObj P aStar γ lam r :=
  csInf_le (bddBelow_image_cirlObj_of_isCompact hK P aStar γ lam) ⟨r, hr, rfl⟩

private theorem sInf_image_cirlObj_le_zero {K : Set (S → ℝ)} (hK : IsCompact K)
    (h0 : (0 : S → ℝ) ∈ K) (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) :
    sInf (cirlObj P aStar γ lam '' K) ≤ 0 :=
  (sInf_image_cirlObj_le_of_mem hK P aStar γ lam h0).trans_eq (cirlObj_zero P aStar γ lam)

private theorem monotone_sInf_image_cirlObj {K : Set (S → ℝ)} (hK : IsCompact K)
    (h0 : (0 : S → ℝ) ∈ K) (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    Monotone fun lam ↦ sInf (cirlObj P aStar γ lam '' K) := by
  intro lam₁ lam₂ hle
  obtain ⟨r₂, hr₂, hmin₂⟩ :=
    hK.exists_isMinOn ⟨0, h0⟩ (continuous_cirlObj P aStar γ lam₂).continuousOn
  have hleast₂ : IsLeast (cirlObj P aStar γ lam₂ '' K) (cirlObj P aStar γ lam₂ r₂) :=
    ⟨⟨r₂, hr₂, rfl⟩, by rintro _ ⟨r', hr', rfl⟩; exact hmin₂ hr'⟩
  have hobj : cirlObj P aStar γ lam₁ r₂ ≤ cirlObj P aStar γ lam₂ r₂ := by
    rw [cirlObj_def, cirlObj_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hle (Optimization.l1Norm_nonneg r₂)) _
  exact (sInf_image_cirlObj_le_of_mem hK P aStar γ lam₁ hr₂).trans
    (hobj.trans_eq hleast₂.csInf_eq.symm)

private theorem sInf_image_cirlObj_eq_zero_iff_isMinOn_zero {K : Set (S → ℝ)} (hK : IsCompact K)
    (h0 : (0 : S → ℝ) ∈ K) (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) :
    sInf (cirlObj P aStar γ lam '' K) = 0 ↔ IsMinOn (cirlObj P aStar γ lam) K 0 := by
  refine ⟨fun hopt r hr ↦ ?_, fun hmin ↦ le_antisymm
    (sInf_image_cirlObj_le_zero hK h0 P aStar γ lam)
    (le_csInf ⟨0, ⟨0, h0, cirlObj_zero P aStar γ lam⟩⟩ ?_)⟩
  · rw [cirlObj_zero, ← hopt]
    exact sInf_image_cirlObj_le_of_mem hK P aStar γ lam hr
  · rintro _ ⟨r, hr, rfl⟩
    rw [← cirlObj_zero P aStar γ lam]
    exact hmin hr

/-- Every feasible reward vector bounds `cirlOptVal` from above. -/
theorem cirlOptVal_le_of_mem {P : A → Matrix S S ℝ} {aStar : A} {γ rMax lam : ℝ} {r : S → ℝ}
    (hr : r ∈ cirlFeasibleSet P aStar γ rMax) :
    cirlOptVal P aStar γ rMax lam ≤ cirlObj P aStar γ lam r :=
  sInf_image_cirlObj_le_of_mem (isCompact_cirlFeasibleSet P aStar γ rMax) P aStar γ lam hr

/-- Nonpositivity of `cirlOptVal` whenever `0 ≤ rMax` (`r = 0` is feasible with value `0`). -/
theorem cirlOptVal_le_zero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    cirlOptVal P aStar γ rMax lam ≤ 0 :=
  sInf_image_cirlObj_le_zero (isCompact_cirlFeasibleSet P aStar γ rMax)
    (zero_mem_cirlFeasibleSet P aStar γ hrMax) P aStar γ lam

/-- Attainment of `cirlOptVal` on `cirlFeasibleSet` whenever `0 ≤ rMax`. -/
theorem exists_mem_cirlFeasibleSet_cirlObj_eq_cirlOptVal
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    ∃ r ∈ cirlFeasibleSet P aStar γ rMax,
      cirlObj P aStar γ lam r = cirlOptVal P aStar γ rMax lam := by
  obtain ⟨r, hr, hmin⟩ := exists_isMinOn_cirlObj P aStar γ hrMax lam
  have hleast : IsLeast (cirlObj P aStar γ lam '' cirlFeasibleSet P aStar γ rMax)
      (cirlObj P aStar γ lam r) :=
    ⟨⟨r, hr, rfl⟩, by rintro _ ⟨r', hr', rfl⟩; exact hmin hr'⟩
  exact ⟨r, hr, hleast.csInf_eq.symm⟩

/-- Monotonicity of `cirlOptVal P aStar γ rMax` in the regularization weight `λ`. -/
theorem monotone_cirlOptVal (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    Monotone (cirlOptVal P aStar γ rMax) :=
  monotone_sInf_image_cirlObj (isCompact_cirlFeasibleSet P aStar γ rMax)
    (zero_mem_cirlFeasibleSet P aStar γ hrMax) P aStar γ

/-- `cirlOptVal ... lam = 0` iff `r = 0` is an optimal solution over `cirlFeasibleSet`. -/
theorem cirlOptVal_eq_zero_iff_isMinOn_zero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    cirlOptVal P aStar γ rMax lam = 0 ↔
      IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) 0 :=
  sInf_image_cirlObj_eq_zero_iff_isMinOn_zero (isCompact_cirlFeasibleSet P aStar γ rMax)
    (zero_mem_cirlFeasibleSet P aStar γ hrMax) P aStar γ lam

omit [Fintype A] [DecidableEq A] [Nontrivial A] in
/-- Closedness of `cirlNonnegFeasibleSet` in `S → ℝ`. -/
theorem isClosed_cirlNonnegFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    IsClosed (cirlNonnegFeasibleSet P aStar γ rMax) := by
  have heq : cirlNonnegFeasibleSet P aStar γ rMax =
      (⋂ (a : A) (_ : a ≠ aStar) (s : S),
          {r : S → ℝ | 0 ≤ ((P aStar - P a) *ᵥ mdpValue P aStar γ r) s}) ∩
        (⋂ s : S, {r : S → ℝ | 0 ≤ r s} ∩ {r : S → ℝ | r s ≤ rMax}) := by
    ext r
    simp [mem_cirlNonnegFeasibleSet_iff, Pi.le_def]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦ ?_
    refine isClosed_le continuous_const ?_
    have hmul : Continuous fun v : S → ℝ ↦ ((P aStar - P a) *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact hmul.comp (continuous_mdpValue P aStar γ)
  · exact isClosed_iInter fun s ↦
      (isClosed_le continuous_const (continuous_apply s)).inter
        (isClosed_le (continuous_apply s) continuous_const)

omit [Fintype A] [DecidableEq A] [Nontrivial A] in
/-- Compactness of `cirlNonnegFeasibleSet` in `S → ℝ`. -/
theorem isCompact_cirlNonnegFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    IsCompact (cirlNonnegFeasibleSet P aStar γ rMax) := by
  have hsub : cirlNonnegFeasibleSet P aStar γ rMax ⊆
      Set.univ.pi (fun _ : S ↦ Set.Icc (0 : ℝ) rMax) :=
    fun _ hr s _ ↦ (mem_cirlNonnegFeasibleSet_iff.mp hr).2 s
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_cirlNonnegFeasibleSet P aStar γ rMax) hsub

/-- Nonpositivity of `cirlNonnegOptVal` whenever `0 ≤ rMax`. -/
theorem cirlNonnegOptVal_le_zero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    cirlNonnegOptVal P aStar γ rMax lam ≤ 0 :=
  sInf_image_cirlObj_le_zero (isCompact_cirlNonnegFeasibleSet P aStar γ rMax)
    (zero_mem_cirlNonnegFeasibleSet P aStar γ hrMax) P aStar γ lam

/-- Monotonicity of `cirlNonnegOptVal P aStar γ rMax` in `λ`. -/
theorem monotone_cirlNonnegOptVal (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    Monotone (cirlNonnegOptVal P aStar γ rMax) :=
  monotone_sInf_image_cirlObj (isCompact_cirlNonnegFeasibleSet P aStar γ rMax)
    (zero_mem_cirlNonnegFeasibleSet P aStar γ hrMax) P aStar γ

/-- `cirlNonnegOptVal ... lam = 0` iff `r = 0` is optimal on `cirlNonnegFeasibleSet`. -/
theorem cirlNonnegOptVal_eq_zero_iff_isMinOn_zero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    cirlNonnegOptVal P aStar γ rMax lam = 0 ↔
      IsMinOn (cirlObj P aStar γ lam) (cirlNonnegFeasibleSet P aStar γ rMax) 0 :=
  sInf_image_cirlObj_eq_zero_iff_isMinOn_zero (isCompact_cirlNonnegFeasibleSet P aStar γ rMax)
    (zero_mem_cirlNonnegFeasibleSet P aStar γ hrMax) P aStar γ lam

/-- Constrained critical threshold
`sInf {lam | 0 ≤ lam ∧ IsMinOn (cirlObj ... lam) (cirlFeasibleSet ...) 0}` targeted by the
bisection auto-tuning routine (`main.tex` lines 333–335, `media/lambda_autotune.py`). -/
@[expose] noncomputable def cirlConstrainedLambdaMax (P : A → Matrix S S ℝ) (aStar : A)
    (γ rMax : ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) 0}

/-- Definitional formula for `cirlConstrainedLambdaMax`. -/
theorem cirlConstrainedLambdaMax_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    cirlConstrainedLambdaMax P aStar γ rMax =
      sInf {lam : ℝ | 0 ≤ lam ∧
        IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) 0} :=
  rfl

/-- Nonnegativity of `cirlConstrainedLambdaMax`. -/
theorem cirlConstrainedLambdaMax_nonneg (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    0 ≤ cirlConstrainedLambdaMax P aStar γ rMax :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- The constrained threshold never exceeds the unconstrained threshold `cirlLambdaMax`. -/
theorem cirlConstrainedLambdaMax_le_cirlLambdaMax (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    cirlConstrainedLambdaMax P aStar γ rMax ≤ cirlLambdaMax P aStar γ := by
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨cirlLambdaMax_nonneg P aStar γ, ?_⟩
  exact (isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le P aStar γ hrMax le_rfl).2

private theorem isMinOn_cirlFeasibleSet_zero_mono
    {P : A → Matrix S S ℝ} {aStar : A} {γ rMax lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (hmin : IsMinOn (cirlObj P aStar γ lam₁) (cirlFeasibleSet P aStar γ rMax) 0) :
    IsMinOn (cirlObj P aStar γ lam₂) (cirlFeasibleSet P aStar γ rMax) 0 := by
  intro r hr
  have h1 := hmin hr
  rw [cirlObj_zero] at h1 ⊢
  have h2 : cirlObj P aStar γ lam₁ r ≤ cirlObj P aStar γ lam₂ r := by
    rw [cirlObj_def, cirlObj_def]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right hle (Optimization.l1Norm_nonneg r)) _
  exact h1.trans h2

/-- Threshold characterization of `cirlConstrainedLambdaMax`: for `0 ≤ rMax` and `0 ≤ λ`,
`r = 0` is optimal over `cirlFeasibleSet` if and only if `cirlConstrainedLambdaMax ≤ λ`. -/
theorem isMinOn_cirlFeasibleSet_zero_iff_cirlConstrainedLambdaMax_le
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) 0 ↔
      cirlConstrainedLambdaMax P aStar γ rMax ≤ lam := by
  set T : Set ℝ :=
    {μ : ℝ | 0 ≤ μ ∧ IsMinOn (cirlObj P aStar γ μ) (cirlFeasibleSet P aStar γ rMax) 0}
  have hT_bdd : BddBelow T := ⟨0, fun _ h ↦ h.1⟩
  have hT_ne : T.Nonempty := ⟨cirlLambdaMax P aStar γ, cirlLambdaMax_nonneg P aStar γ,
    (isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le P aStar γ hrMax le_rfl).2⟩
  constructor
  · intro hmin
    exact csInf_le hT_bdd ⟨hlam, hmin⟩
  · intro hle
    have hgt : ∀ μ, cirlConstrainedLambdaMax P aStar γ rMax < μ →
        IsMinOn (cirlObj P aStar γ μ) (cirlFeasibleSet P aStar γ rMax) 0 := by
      intro μ hμ
      obtain ⟨μ₀, hμ₀, hμ₀_lt⟩ := (csInf_lt_iff hT_bdd hT_ne).mp hμ
      exact isMinOn_cirlFeasibleSet_zero_mono hμ₀_lt.le hμ₀.2
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hgt lam hlt
    · intro r hr
      rw [cirlObj_zero]
      change 0 ≤ cirlObj P aStar γ (cirlConstrainedLambdaMax P aStar γ rMax) r
      rw [cirlObj_def]
      set lam₀ := cirlConstrainedLambdaMax P aStar γ rMax
      have hseq : ∀ n : ℕ, 0 ≤ cirlMarginObj P aStar γ r +
          (lam₀ + 1 / ((n : ℝ) + 1)) * Optimization.l1Norm r := by
        intro n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hmin_n : cirlObj P aStar γ (lam₀ + 1 / ((n : ℝ) + 1)) 0 ≤
            cirlObj P aStar γ (lam₀ + 1 / ((n : ℝ) + 1)) r :=
          hgt (lam₀ + 1 / ((n : ℝ) + 1)) (by linarith) hr
        rwa [cirlObj_zero, cirlObj_def] at hmin_n
      have htend : Tendsto (fun n : ℕ ↦ cirlMarginObj P aStar γ r +
          (lam₀ + 1 / ((n : ℝ) + 1)) * Optimization.l1Norm r)
          atTop (𝓝 (cirlMarginObj P aStar γ r + lam₀ * Optimization.l1Norm r)) := by
        have h1 : Tendsto (fun n : ℕ ↦ lam₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 lam₀) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
      exact ge_of_tendsto' htend hseq

/-- Bisection soundness (`main.tex` line 335, `media/lambda_autotune.py` lines 37–42): whenever
`0 ≤ rMax`, `0 ≤ λ`, and `cirlOptVal P aStar γ rMax lam < 0`, `λ` lies strictly below the
constrained threshold `cirlConstrainedLambdaMax`. -/
theorem lt_cirlConstrainedLambdaMax_of_cirlOptVal_lt_zero
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax)
    {lam : ℝ} (hlam : 0 ≤ lam) (hopt : cirlOptVal P aStar γ rMax lam < 0) :
    lam < cirlConstrainedLambdaMax P aStar γ rMax := by
  refine not_le.mp fun hle ↦ ?_
  have hmin :=
    (isMinOn_cirlFeasibleSet_zero_iff_cirlConstrainedLambdaMax_le P aStar γ hrMax hlam).mpr hle
  have heq := (cirlOptVal_eq_zero_iff_isMinOn_zero P aStar γ hrMax lam).mpr hmin
  linarith

/-- Exact bisection invariant step (`media/lambda_autotune.py` lines 34–42): given a bracket
`0 ≤ lbdLow < cirlConstrainedLambdaMax ≤ lbdUp`, testing `mid = (lbdLow + lbdUp) / 2` halves
the bracket width while preserving the invariant in both branches (`cirlOptVal = 0` vs `< 0`). -/
theorem cirlBisection_step_invariant
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax)
    {lbdLow lbdUp : ℝ} (hlow₀ : 0 ≤ lbdLow)
    (hlow : lbdLow < cirlConstrainedLambdaMax P aStar γ rMax)
    (hup : cirlConstrainedLambdaMax P aStar γ rMax ≤ lbdUp) :
    let mid := (lbdLow + lbdUp) / 2
    (cirlOptVal P aStar γ rMax mid = 0 →
      cirlConstrainedLambdaMax P aStar γ rMax ≤ mid ∧ mid - lbdLow = (lbdUp - lbdLow) / 2) ∧
    (cirlOptVal P aStar γ rMax mid < 0 →
      mid < cirlConstrainedLambdaMax P aStar γ rMax ∧ lbdUp - mid = (lbdUp - lbdLow) / 2) := by
  intro mid
  have hmid₀ : 0 ≤ mid := by dsimp only [mid]; linarith
  refine ⟨fun heq ↦ ⟨?_, by dsimp only [mid]; ring⟩, fun hlt ↦ ⟨?_, by dsimp only [mid]; ring⟩⟩
  · exact (isMinOn_cirlFeasibleSet_zero_iff_cirlConstrainedLambdaMax_le P aStar γ hrMax hmid₀).mp
      ((cirlOptVal_eq_zero_iff_isMinOn_zero P aStar γ hrMax mid).mp heq)
  · exact lt_cirlConstrainedLambdaMax_of_cirlOptVal_lt_zero P aStar γ hrMax hmid₀ hlt

end BisectionAutoTuning

end Papers.arxiv_2501_15957
