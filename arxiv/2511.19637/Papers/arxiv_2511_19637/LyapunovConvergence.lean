module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19637.Foundations
public import Papers.arxiv_2511_19637.LyapunovIdentities
public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Rockafellar
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Cost.Pairing
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Lyapunov Convergence Analysis, Main Theorem, and One-Dimensional Corollary

Formalization under standard Lean axioms of the summability, boundedness, and weak convergence
proofs over $\partial\mathcal{F} \times \mathcal{A}$, tightness counterexamples over
$\partial\mathcal{F} \times \partial\mathcal{F}$, main characterization theorem, and
one-dimensional maximal-monotone corollary (via one-dimensional Rockafellar cyclic monotonicity)
from Sections 3 and 4 of Max Nilsson, Anton Åkerman, and Pontus Giselsson,
"Extending Douglas-Rachford Splitting for Convex Optimization" (`arXiv:2511.19637v2`).

## Main declarations

- **Summability, boundedness, and $Q_k$ limits (Proposition 4.2)**:
  `lyapunov_telescoping_bound_S1`, `lyapunov_telescoping_bound_S2`, `summable_lyapunovR1_S1`,
  `summable_lyapunovI_S1`, `summable_lyapunovR2_S2`, `summable_lyapunovI_S2`,
  `tendsto_edrX1Seq_sub_edrX2Seq_zero`, `tendsto_edrU1Seq_add_edrU2Seq_zero`,
  `isBounded_edrSequences`, `tendsto_lyapunovQ1_S1`, `tendsto_lyapunovQ2_S2`,
  `tendsto_lyapunovQ1`, `tendsto_lyapunovQ2`.
- **Weak convergence (Proposition 4.3)**:
  `convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union`.
- **Tightness counterexamples and main theorem (Proposition 4.4, Theorem 3.3)**:
  `mem_union_of_convergesUnconditionally_subdifferential`,
  `convergesUnconditionally_subdifferential_iff`, `uncondConvRegion_subdifferential_eq`,
  `reversedMixedUnconditionalConvergenceConjecture_iff_eq_union`.
- **One-dimensional Rockafellar integration and Corollary 3.1**:
  `maximalMonotoneSet_real_eq_subdifferentialOpSet`, `uncondConvRegion_real_maximalMonotone_eq`,
  `maximalMonotoneSet_finrank_one_eq_subdifferentialOpSet`,
  `uncondConvRegion_finrank_one_maximalMonotone_eq`.

## Source correspondence

Anchored to `sections/`:
- `4_Lyapunov_Analysis.tex`:
  - Proposition 4.2: `lyapunov_telescoping_bound_S1`, `lyapunov_telescoping_bound_S2`,
    `summable_lyapunovR1_S1`, `summable_lyapunovI_S1`, `summable_lyapunovR2_S2`,
    `summable_lyapunovI_S2`, `tendsto_edrX1Seq_sub_edrX2Seq_zero`,
    `tendsto_edrU1Seq_add_edrU2Seq_zero`, `isBounded_edrSequences`, `tendsto_lyapunovQ1_S1`,
    `tendsto_lyapunovQ2_S2`, `tendsto_lyapunovQ1`, `tendsto_lyapunovQ2`.
  - Proposition 4.3:
    `convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union`.
  - Proposition 4.4: `mem_union_of_convergesUnconditionally_subdifferential`.
- `3_Problem_setting.tex`:
  - Theorem 3.3: `convergesUnconditionally_subdifferential_iff`,
    `uncondConvRegion_subdifferential_eq`.
  - Corollary 3.1 and 1D Hilbert remark:
    `maximalMonotoneSet_real_eq_subdifferentialOpSet`, `uncondConvRegion_real_maximalMonotone_eq`,
    `maximalMonotoneSet_finrank_one_eq_subdifferentialOpSet`,
    `uncondConvRegion_finrank_one_maximalMonotone_eq`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Matrix Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Proposition 4.2: Summability, Vanishing Differences, Boundedness, and $Q_k$ Limits -/

section LyapunovAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Finite telescoping identity and uniform bound for `lyapunovV1`, `lyapunovR1`, and `lyapunovI`
on $S^{(1)}$. -/
theorem lyapunov_telescoping_bound_S1 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, (lyapunovR1 f B z₀ α β θ k +
        θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k) =
      lyapunovV1 f B z₀ xStar zStar α β θ 0 - lyapunovV1 f B z₀ xStar zStar α β θ K ∧
      lyapunovV1 f B z₀ xStar zStar α β θ K ≤ lyapunovV1 f B z₀ xStar zStar α β θ 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨_, _, hstep⟩ := lyapunov_equality_S1 hf hB z₀ hS1 hfix K
    have hI_nn := lyapunovI_nonneg hf hB z₀ hS1.1 hS1.2.1 θ hfix K
    have hpos : 0 ≤ θ * α := mul_nonneg hS1.2.2.1.le hS1.1.le
    rw [Finset.sum_range_succ, ih.1, hstep]
    exact ⟨by ring, by nlinarith⟩

/-- Finite telescoping identity and uniform bound for `lyapunovV2`, `lyapunovR2`, and `lyapunovI`
on $S^{(2)}$. -/
theorem lyapunov_telescoping_bound_S2 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, (lyapunovR2 f B z₀ α β θ k +
        θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k) =
      lyapunovV2 f B z₀ xStar zStar α β θ 0 - lyapunovV2 f B z₀ xStar zStar α β θ K ∧
      lyapunovV2 f B z₀ xStar zStar α β θ K ≤ lyapunovV2 f B z₀ xStar zStar α β θ 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨_, _, hstep⟩ := lyapunov_equality_S2 hf hB z₀ hS2 hfix K
    have hI_nn := lyapunovI_nonneg hf hB z₀ hS2.1 hS2.2.1 θ hfix K
    have hpos : 0 ≤ θ * α := mul_nonneg hS2.2.2.1.le hS2.1.le
    rw [Finset.sum_range_succ, ih.1, hstep]
    exact ⟨by ring, by nlinarith⟩

private lemma summable_pair_of_telescoping {R I V : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hV_nn : ∀ k, 0 ≤ V k) (hR_nn : ∀ k, 0 ≤ R k) (hI_nn : ∀ k, 0 ≤ I k)
    (htel : ∀ K, ∑ k ∈ Finset.range K, (R k + c * I k) = V 0 - V K) :
    Summable R ∧ Summable I := by
  have hsum : ∀ K, ∑ k ∈ Finset.range K, (R k + c * I k) ≤ V 0 := fun K ↦ by
    linarith [htel K, hV_nn K]
  have hR : Summable R := summable_of_sum_range_le hR_nn fun K ↦
    (Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_right (mul_nonneg hc.le (hI_nn k))).trans
      (hsum K)
  have hcI : Summable (fun k ↦ c * I k) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg hc.le (hI_nn k)) fun K ↦
      (Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_left (hR_nn k)).trans (hsum K)
  exact ⟨hR, by simpa [hc.ne'] using hcI.mul_left c⁻¹⟩

/-- Summability of the Lyapunov residual $R_k^{(1)}$ on $S^{(1)}$. -/
theorem summable_lyapunovR1_S1 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Summable (fun k ↦ lyapunovR1 f B z₀ α β θ k) :=
  (summable_pair_of_telescoping (mul_pos hS1.2.2.1 hS1.1)
    (fun k ↦ (lyapunov_equality_S1 hf hB z₀ hS1 hfix k).1)
    (fun k ↦ (lyapunov_equality_S1 hf hB z₀ hS1 hfix k).2.1)
    (lyapunovI_nonneg hf hB z₀ hS1.1 hS1.2.1 θ hfix)
    (fun K ↦ (lyapunov_telescoping_bound_S1 hf hB z₀ hS1 hfix K).1)).1

/-- Summability of the monotonicity pairing $I_k$ on $S^{(1)}$. -/
theorem summable_lyapunovI_S1 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Summable (fun k ↦
      lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k) :=
  (summable_pair_of_telescoping (mul_pos hS1.2.2.1 hS1.1)
    (fun k ↦ (lyapunov_equality_S1 hf hB z₀ hS1 hfix k).1)
    (fun k ↦ (lyapunov_equality_S1 hf hB z₀ hS1 hfix k).2.1)
    (lyapunovI_nonneg hf hB z₀ hS1.1 hS1.2.1 θ hfix)
    (fun K ↦ (lyapunov_telescoping_bound_S1 hf hB z₀ hS1 hfix K).1)).2

/-- Summability of the Lyapunov residual $R_k^{(2)}$ on $S^{(2)}$. -/
theorem summable_lyapunovR2_S2 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Summable (fun k ↦ lyapunovR2 f B z₀ α β θ k) :=
  (summable_pair_of_telescoping (mul_pos hS2.2.2.1 hS2.1)
    (fun k ↦ (lyapunov_equality_S2 hf hB z₀ hS2 hfix k).1)
    (fun k ↦ (lyapunov_equality_S2 hf hB z₀ hS2 hfix k).2.1)
    (lyapunovI_nonneg hf hB z₀ hS2.1 hS2.2.1 θ hfix)
    (fun K ↦ (lyapunov_telescoping_bound_S2 hf hB z₀ hS2 hfix K).1)).1

/-- Summability of the monotonicity pairing $I_k$ on $S^{(2)}$. -/
theorem summable_lyapunovI_S2 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Summable (fun k ↦
      lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k) :=
  (summable_pair_of_telescoping (mul_pos hS2.2.2.1 hS2.1)
    (fun k ↦ (lyapunov_equality_S2 hf hB z₀ hS2 hfix k).1)
    (fun k ↦ (lyapunov_equality_S2 hf hB z₀ hS2 hfix k).2.1)
    (lyapunovI_nonneg hf hB z₀ hS2.1 hS2.2.1 θ hfix)
    (fun K ↦ (lyapunov_telescoping_bound_S2 hf hB z₀ hS2 hfix K).1)).2

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma tendsto_norm_zero_of_mul_sq_tendsto {c : ℝ} (hc : 0 < c) {v : ℕ → H} {R : ℕ → ℝ}
    (hbd : ∀ k, c * ‖v k‖ ^ 2 ≤ R k) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖v k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ (le_div_iff₀' hc).mpr (hbd k))
      (by simpa [zero_div] using hR.div_const c)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Vanishing difference $x_1^k - x_2^k \to 0$ in norm for $(\alpha, \beta, \theta) \in S^{(1)}
\cup S^{(2)}$. -/
theorem tendsto_edrX1Seq_sub_edrX2Seq_zero {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Tendsto (fun k ↦
        edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k -
          edrX2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)
      atTop (𝓝 0) := by
  set A := TauCeti.subdifferential (innerₗ H) f
  rcases hU with hS1 | hS2
  · rcases hS1 with ⟨hα, hβ, hθ, hτ_le, hθ_lt⟩
    refine tendsto_norm_zero_of_mul_sq_tendsto (mul_pos hθ (sub_pos.mpr hθ_lt)) (fun k ↦ ?_)
      (summable_lyapunovR1_S1 hf hB z₀ ⟨hα, hβ, hθ, hτ_le, hθ_lt⟩ hfix).tendsto_atTop_zero
    have hx1_dom : f (edrX1Seq A B z₀ α β θ k) ≠ ⊤ :=
      (mem_effectiveDomain_of_mem_subdifferential (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)).1
    have hb := subgradientBregman_nonneg hf.ne_bot hx1_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ (k + 1))
    have h1mτ : 0 ≤ 1 - α / β := sub_nonneg.mpr hτ_le
    rw [lyapunovR1_def]
    have ht1 : 0 ≤ (1 - α / β) * ‖edrX1Seq A B z₀ α β θ (k + 1) - edrX1Seq A B z₀ α β θ k‖ ^ 2 :=
      by positivity
    have ht2 : 0 ≤ 2 * α * (1 - α / β) * subgradientBregman f (edrX1Seq A B z₀ α β θ k)
        (edrX1Seq A B z₀ α β θ (k + 1)) (edrU1Seq A B z₀ α β θ (k + 1)) := by positivity
    linarith
  · rcases hS2 with ⟨hα, hβ, hθ, hτ_ge, hθ_lt⟩
    refine tendsto_norm_zero_of_mul_sq_tendsto
      (mul_pos (mul_pos (div_pos hα hβ) hθ) (sub_pos.mpr hθ_lt)) (fun k ↦ ?_)
      (summable_lyapunovR2_S2 hf hB z₀ ⟨hα, hβ, hθ, hτ_ge, hθ_lt⟩ hfix).tendsto_atTop_zero
    have hx1_dom : f (edrX1Seq A B z₀ α β θ (k + 1)) ≠ ⊤ :=
      (mem_effectiveDomain_of_mem_subdifferential
        (edrU1Seq_mem_subdifferential hf B z₀ hα β θ (k + 1))).1
    have hb := subgradientBregman_nonneg hf.ne_bot hx1_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)
    have hτm1 : 0 ≤ α / β - 1 := sub_nonneg.mpr hτ_ge
    rw [lyapunovR2_def]
    have ht1 : 0 ≤ (α / β - 1) * ‖edrX1Seq A B z₀ α β θ (k + 1) - edrX1Seq A B z₀ α β θ k +
        θ • (edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k)‖ ^ 2 := by positivity
    have ht2 : 0 ≤ 2 * α * (α / β - 1) * subgradientBregman f (edrX1Seq A B z₀ α β θ (k + 1))
        (edrX1Seq A B z₀ α β θ k) (edrU1Seq A B z₀ α β θ k) := by positivity
    linarith

/-- Vanishing dual residual $u_1^k + u_2^k \to 0$ in norm for $(\alpha, \beta, \theta) \in
S^{(1)} \cup S^{(2)}$. -/
theorem tendsto_edrU1Seq_add_edrU2Seq_zero {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Tendsto (fun k ↦
        edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k +
          edrU2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)
      atTop (𝓝 0) := by
  have hβ : β ≠ 0 := by rcases hU with h | h <;> exact h.2.1.ne'
  have hlim := ((tendsto_edrX1Seq_sub_edrX2Seq_zero hf hB z₀ hU hfix).const_smul β⁻¹)
  rw [smul_zero] at hlim
  exact hlim.congr fun k ↦ (edrU1Seq_add_edrU2Seq _ B z₀ α hβ θ k).symm

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma norm_le_bound_of_tendsto_zero {v : ℕ → H} (hv : Tendsto v atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖v k‖ ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hv) 1 zero_lt_one
  refine ⟨max 1 (∑ k ∈ Finset.range N, ‖v k‖), zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_range.mpr hk)).trans
      (le_max_right _ _)
  · have hlt := hN k (not_lt.mp hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le.trans (le_max_left _ _)

/-- Boundedness of the sequences $(z^k)$, $(x_1^k)$, $(x_2^k)$, $(u_1^k)$, and $(u_2^k)$ for
$(\alpha, \beta, \theta) \in S^{(1)} \cup S^{(2)}$. -/
theorem isBounded_edrSequences {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Bornology.IsBounded (Set.range (edrZSeq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ)) ∧
      Bornology.IsBounded
        (Set.range (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ)) ∧
      Bornology.IsBounded
        (Set.range (edrX2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ)) ∧
      Bornology.IsBounded
        (Set.range (edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ)) ∧
      Bornology.IsBounded
        (Set.range (edrU2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ)) := by
  set A := TauCeti.subdifferential (innerₗ H) f
  obtain ⟨Md, _, hMd⟩ := norm_le_bound_of_tendsto_zero
    (tendsto_edrX1Seq_sub_edrX2Seq_zero hf hB z₀ hU hfix)
  have hm_bd : ∀ k, ‖(θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)‖ ≤
      (|θ| / 2) * Md := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k =
        -(edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k) by abel, norm_neg]
    exact mul_le_mul_of_nonneg_left (hMd k) (by positivity)
  obtain ⟨Cz, _, hCz⟩ : ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ k, ‖edrZSeq A B z₀ α β θ k - zStar‖ ≤ Cz := by
    rcases hU with hS1 | hS2
    · rcases hS1 with ⟨hα, hβ, hθ, hτ_le, hθ_lt⟩
      set τ := α / β; set V0 := lyapunovV1 f B z₀ xStar zStar α β θ 0
      have hVbd : ∀ k, ‖edrZSeq A B z₀ α β θ k - zStar +
            (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
            (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ^ 2 +
          (θ * (4 * τ - θ) / 4) * ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k‖ ^ 2 +
          τ * (1 - τ) * ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 +
          2 * α * (1 - τ) * subgradientBregman f (edrX1Seq A B z₀ α β θ k) xStar
            (edrUStar α xStar zStar) ≤ V0 := fun k ↦
        (lyapunov_telescoping_bound_S1 hf hB z₀ ⟨hα, hβ, hθ, hτ_le, hθ_lt⟩ hfix k).2
      have hpos : ∀ k,
          0 ≤ (θ * (4 * τ - θ) / 4) * ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k‖ ^ 2 ∧
          0 ≤ τ * (1 - τ) * ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 ∧
          0 ≤ 2 * α * (1 - τ) * subgradientBregman f (edrX1Seq A B z₀ α β θ k) xStar
            (edrUStar α xStar zStar) := fun k ↦ by
        have hx1_dom : f (edrX1Seq A B z₀ α β θ k) ≠ ⊤ :=
          (mem_effectiveDomain_of_mem_subdifferential
            (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)).1
        have hb := subgradientBregman_nonneg hf.ne_bot hx1_dom
          (edrUStar_mem_subdifferential hf hB hα hβ hfix)
        have h1mτ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_le
        have h4τθ : 0 ≤ 4 * τ - θ := by linarith [div_pos hα hβ]
        have hτ0 : 0 ≤ τ := (div_pos hα hβ).le
        exact ⟨by positivity, by positivity, by positivity⟩
      have hterm1 : ∀ k, ‖edrZSeq A B z₀ α β θ k - zStar +
          (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
          (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ≤ Real.sqrt V0 := fun k ↦ by
        have hsq : ‖edrZSeq A B z₀ α β θ k - zStar +
            (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
            (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ^ 2 ≤ V0 := by
          linarith [hVbd k, hpos k]
        simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      obtain ⟨Cx, _, hCx⟩ :
          ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ k, ‖(τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ≤ Cx := by
        by_cases hτ1 : τ = 1
        · exact ⟨0, le_rfl, fun k ↦ by simp [hτ1]⟩
        · have h1mτ_pos : 0 < 1 - τ := sub_pos.mpr (lt_of_le_of_ne hτ_le (by simpa [τ] using hτ1))
          have hc : 0 < τ * (1 - τ) := mul_pos (div_pos hα hβ) h1mτ_pos
          refine ⟨(1 - τ) * Real.sqrt (V0 / (τ * (1 - τ))), by positivity, fun k ↦ ?_⟩
          have hsq : ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 ≤ V0 / (τ * (1 - τ)) :=
            (le_div_iff₀' hc).mpr (by linarith [hVbd k, hpos k, sq_nonneg ‖edrZSeq A B z₀ α β θ k -
              zStar + (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
              (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖])
          have hn : ‖edrX1Seq A B z₀ α β θ k - xStar‖ ≤ Real.sqrt (V0 / (τ * (1 - τ))) := by
            simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
          have habs : |τ - 1| = 1 - τ := by rw [abs_of_nonpos (by linarith)]; ring
          rw [norm_smul, Real.norm_eq_abs, habs]
          exact mul_le_mul_of_nonneg_left hn h1mτ_pos.le
      refine ⟨Real.sqrt V0 + (|θ| / 2) * Md + Cx, by positivity, fun k ↦ ?_⟩
      set a := edrZSeq A B z₀ α β θ k - zStar +
        (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
        (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)
      set b := (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)
      set c := (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)
      rw [show edrZSeq A B z₀ α β θ k - zStar = a - b - c by dsimp [a, b, c]; abel]
      linarith [norm_sub_le (a - b) c, norm_sub_le a b, hterm1 k, hm_bd k, hCx k]
    · rcases hS2 with ⟨hα, hβ, hθ, hτ_ge, hθ_lt⟩
      set τ := α / β; set V0 := lyapunovV2 f B z₀ xStar zStar α β θ 0
      have hterm1 : ∀ k, ‖edrZSeq A B z₀ α β θ k - zStar +
          (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)‖ ≤ Real.sqrt V0 := fun k ↦
        by
        have hk := (lyapunov_telescoping_bound_S2 hf hB z₀ ⟨hα, hβ, hθ, hτ_ge, hθ_lt⟩ hfix k).2
        have hxStar_dom : f xStar ≠ ⊤ := (mem_effectiveDomain_of_mem_subdifferential
          (edrUStar_mem_subdifferential hf hB hα hβ hfix)).1
        have hb := subgradientBregman_nonneg hf.ne_bot hxStar_dom
          (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)
        have hτm1 : 0 ≤ τ - 1 := sub_nonneg.mpr hτ_ge
        have h4τθ : 0 < 4 * τ - θ := by linarith
        have h4θ : 0 ≤ 4 - θ := by linarith
        have hτ0 : 0 ≤ τ := (div_pos hα hβ).le
        have h2 : 0 ≤ (θ * (4 * τ - θ) / 4) *
            ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k +
              (2 * (τ - 1) / (4 * τ - θ)) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ^ 2 := by positivity
        have h3 : 0 ≤ (τ * (τ - 1) * (4 - θ) / (4 * τ - θ)) *
            ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hτ0 hτm1) h4θ) h4τθ.le) (sq_nonneg _)
        have h4 : 0 ≤ 2 * α * (τ - 1) * subgradientBregman f xStar (edrX1Seq A B z₀ α β θ k)
            (edrU1Seq A B z₀ α β θ k) := by positivity
        change ‖edrZSeq A B z₀ α β θ k - zStar +
            (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)‖ ^ 2 +
          (θ * (4 * τ - θ) / 4) * ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k +
            (2 * (τ - 1) / (4 * τ - θ)) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ^ 2 +
          (τ * (τ - 1) * (4 - θ) / (4 * τ - θ)) * ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 +
          2 * α * (τ - 1) * subgradientBregman f xStar (edrX1Seq A B z₀ α β θ k)
            (edrU1Seq A B z₀ α β θ k) ≤ V0 at hk
        have hsq : ‖edrZSeq A B z₀ α β θ k - zStar +
            (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)‖ ^ 2 ≤ V0 := by
          linarith
        simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      refine ⟨Real.sqrt V0 + (|θ| / 2) * Md, by positivity, fun k ↦ ?_⟩
      set a := edrZSeq A B z₀ α β θ k - zStar +
        (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)
      set b := (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)
      rw [show edrZSeq A B z₀ α β θ k - zStar = a - b by dsimp [a, b]; abel]
      linarith [norm_sub_le a b, hterm1 k, hm_bd k]
  have hα : 0 < α := by rcases hU with h | h <;> exact h.1
  have hx1_lip : ∀ k, ‖edrX1Seq A B z₀ α β θ k - xStar‖ ≤ Cz := fun k ↦ by
    have hres_fix : MonotoneOperator.resolvent A α zStar = xStar :=
      ((mem_extendedDRFix_iff.mp hfix).2.1).symm
    have hle :=
      ((isMaximalMonotone_subdifferential_of_inGamma0 hf).isFirmlyNonexpansive_resolvent
        hα).lipschitzWith_one.dist_le_mul (edrZSeq A B z₀ α β θ k) zStar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hle
    rw [edrX1Seq_apply, ← hres_fix]
    exact hle.trans (hCz k)
  obtain ⟨Mu, _, hMu⟩ := norm_le_bound_of_tendsto_zero
    (tendsto_edrU1Seq_add_edrU2Seq_zero hf hB z₀ hU hfix)
  have hu1_bd : ∀ k, ‖edrU1Seq A B z₀ α β θ k‖ ≤ α⁻¹ * (Cz + Cz + ‖zStar - xStar‖) := fun k ↦ by
    rw [edrU1Seq_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα.le)
    rw [show edrZSeq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k =
      (edrZSeq A B z₀ α β θ k - zStar) - (edrX1Seq A B z₀ α β θ k - xStar) + (zStar - xStar) by
        abel]
    linarith [norm_add_le ((edrZSeq A B z₀ α β θ k - zStar) - (edrX1Seq A B z₀ α β θ k - xStar))
      (zStar - xStar), norm_sub_le (edrZSeq A B z₀ α β θ k - zStar)
      (edrX1Seq A B z₀ α β θ k - xStar), hCz k, hx1_lip k]
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨Cz + ‖zStar‖, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨Cz + ‖xStar‖, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨Md + Cz + ‖xStar‖, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨α⁻¹ * (Cz + Cz + ‖zStar - xStar‖),
      fun _ ⟨k, hk⟩ ↦ hk ▸ hu1_bd k⟩,
    isBounded_iff_forall_norm_le.mpr ⟨Mu + α⁻¹ * (Cz + Cz + ‖zStar - xStar‖),
      fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩⟩
  · rw [show edrZSeq A B z₀ α β θ k = (edrZSeq A B z₀ α β θ k - zStar) + zStar by abel]
    linarith [norm_add_le (edrZSeq A B z₀ α β θ k - zStar) zStar, hCz k]
  · rw [show edrX1Seq A B z₀ α β θ k = (edrX1Seq A B z₀ α β θ k - xStar) + xStar by abel]
    linarith [norm_add_le (edrX1Seq A B z₀ α β θ k - xStar) xStar, hx1_lip k]
  · rw [show edrX2Seq A B z₀ α β θ k = -(edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k) +
      (edrX1Seq A B z₀ α β θ k - xStar) + xStar by abel]
    linarith [norm_add_le (-(edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k) +
      (edrX1Seq A B z₀ α β θ k - xStar)) xStar, norm_add_le
      (-(edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k)) (edrX1Seq A B z₀ α β θ k - xStar),
      norm_neg (edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k), hMd k, hx1_lip k]
  · rw [show edrU2Seq A B z₀ α β θ k = (edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k) -
      edrU1Seq A B z₀ α β θ k by abel]
    linarith [norm_sub_le (edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k)
      (edrU1Seq A B z₀ α β θ k), hMu k, hu1_bd k]

private lemma tendsto_subgradientBregman_fix_zero {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    Tendsto (fun k ↦ subgradientBregman f
        (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k) xStar
        (edrUStar α xStar zStar)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ subgradientBregman f xStar
        (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)
        (edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)) atTop (𝓝 0) := by
  set A := TauCeti.subdifferential (innerₗ H) f
  have hα : 0 < α := by rcases hU with h | h <;> exact h.1
  have hβ : 0 < β := by rcases hU with h | h <;> exact h.2.1
  obtain ⟨-, hx1_bd, -, -, hu2_bd⟩ := isBounded_edrSequences hf hB z₀ hU hfix
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx1_bd
  obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hu2_bd
  have hneg := neg_edrUStar_mem_of_mem_extendedDRFix hf hB hα hβ hfix
  have huStar := edrUStar_mem_subdifferential hf hB hα hβ hfix
  have hxStar_dom : f xStar ≠ ⊤ := (mem_effectiveDomain_of_mem_subdifferential huStar).1
  have hsum_bd : ∀ k,
      subgradientBregman f (edrX1Seq A B z₀ α β θ k) xStar (edrUStar α xStar zStar) +
        subgradientBregman f xStar (edrX1Seq A B z₀ α β θ k) (edrU1Seq A B z₀ α β θ k) ≤
      ‖edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k‖ * (max 0 Cx + ‖xStar‖) +
        (max 0 Cu + ‖edrUStar α xStar zStar‖) *
          ‖edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k‖ := fun k ↦ by
    rw [subgradientBregman_two_point_eq]
    have hBmono : 0 ≤ ⟪edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar,
        edrX2Seq A B z₀ α β θ k - xStar⟫_ℝ := by
      rw [real_inner_comm, show edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar =
        edrU2Seq A B z₀ α β θ k - (-edrUStar α xStar zStar) by abel]
      exact hB.isSetMonotone (edrU2Seq_mem A hB z₀ α hβ θ k) hneg
    have hsplit : ⟪edrU1Seq A B z₀ α β θ k - edrUStar α xStar zStar,
        edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ +
        ⟪edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar,
          edrX2Seq A B z₀ α β θ k - xStar⟫_ℝ =
        ⟪edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k,
          edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ -
        ⟪edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar,
          edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k⟫_ℝ := by
      simp only [inner_add_left, inner_sub_left, inner_sub_right]; ring
    have hx1_le : ‖edrX1Seq A B z₀ α β θ k‖ ≤ max 0 Cx :=
      (hCx _ (mem_range_self k)).trans (le_max_right 0 Cx)
    have hu2_le : ‖edrU2Seq A B z₀ α β θ k‖ ≤ max 0 Cu :=
      (hCu _ (mem_range_self k)).trans (le_max_right 0 Cu)
    have hcs1 : ⟪edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k,
        edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ ≤
        ‖edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k‖ * (max 0 Cx + ‖xStar‖) :=
      (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
        (by linarith [norm_sub_le (edrX1Seq A B z₀ α β θ k) xStar]) (norm_nonneg _)
    have hcs2 : -⟪edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar,
        edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k⟫_ℝ ≤
        (max 0 Cu + ‖edrUStar α xStar zStar‖) *
          ‖edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k‖ :=
      (neg_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right
        (by linarith [norm_add_le (edrU2Seq A B z₀ α β θ k) (edrUStar α xStar zStar)])
        (norm_nonneg _)
    linarith
  have hsum_lim : Tendsto (fun k ↦
      subgradientBregman f (edrX1Seq A B z₀ α β θ k) xStar (edrUStar α xStar zStar) +
        subgradientBregman f xStar (edrX1Seq A B z₀ α β θ k) (edrU1Seq A B z₀ α β θ k))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) hsum_bd ?_
    · have hx1_dom : f (edrX1Seq A B z₀ α β θ k) ≠ ⊤ := (mem_effectiveDomain_of_mem_subdifferential
        (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)).1
      exact add_nonneg (subgradientBregman_nonneg hf.ne_bot hx1_dom huStar)
        (subgradientBregman_nonneg hf.ne_bot hxStar_dom
          (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k))
    · have ht1 : Tendsto (fun k ↦ ‖edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k‖ *
          (max 0 Cx + ‖xStar‖)) atTop (𝓝 0) := by
        simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_edrU1Seq_add_edrU2Seq_zero hf hB z₀ hU hfix)).mul_const _)
      have ht2 : Tendsto (fun k ↦ (max 0 Cu + ‖edrUStar α xStar zStar‖) *
          ‖edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k‖) atTop (𝓝 0) := by
        simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_edrX1Seq_sub_edrX2Seq_zero hf hB z₀ hU hfix)).const_mul _)
      simpa using ht1.add ht2
  refine ⟨squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hsum_lim,
    squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hsum_lim⟩
  · exact subgradientBregman_nonneg hf.ne_bot
      (mem_effectiveDomain_of_mem_subdifferential (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)).1
      huStar
  · exact le_add_of_nonneg_right (subgradientBregman_nonneg hf.ne_bot hxStar_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k))
  · exact subgradientBregman_nonneg hf.ne_bot hxStar_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)
  · exact le_add_of_nonneg_left (subgradientBregman_nonneg hf.ne_bot
      (mem_effectiveDomain_of_mem_subdifferential (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)).1
      huStar)

/-- Convergence of the first Lyapunov quadratic term $Q_k^{(1)}$ on $S^{(1)}$ to a finite
nonnegative limit. -/
theorem tendsto_lyapunovQ1_S1 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦
        lyapunovQ1 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k)
      atTop (𝓝 L) := by
  have hanti : Antitone (fun k ↦ lyapunovV1 f B z₀ xStar zStar α β θ k) :=
    antitone_nat_of_succ_le fun k ↦ by
      obtain ⟨_, _, hstep⟩ := lyapunov_equality_S1 hf hB z₀ hS1 hfix k
      have hI_nn := lyapunovI_nonneg hf hB z₀ hS1.1 hS1.2.1 θ hfix k
      have hpos : 0 ≤ θ * α := mul_nonneg hS1.2.2.1.le hS1.1.le
      linarith [mul_nonneg hpos hI_nn]
  have hbdd : BddBelow (Set.range (fun k ↦ lyapunovV1 f B z₀ xStar zStar α β θ k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (lyapunov_equality_S1 hf hB z₀ hS1 hfix k).1⟩
  let L := ⨅ k, lyapunovV1 f B z₀ xStar zStar α β θ k
  have hlim := (tendsto_atTop_ciInf hanti hbdd).sub
    ((tendsto_subgradientBregman_fix_zero hf hB z₀ (Or.inl hS1) hfix).1.const_mul
      (2 * α * (1 - α / β)))
  refine ⟨L, le_ciInf fun k ↦ (lyapunov_equality_S1 hf hB z₀ hS1 hfix k).1, ?_⟩
  simpa [L, lyapunovV1_def] using hlim

/-- Convergence of the second Lyapunov quadratic term $Q_k^{(2)}$ on $S^{(2)}$ to a finite
nonnegative limit. -/
theorem tendsto_lyapunovQ2_S2 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦
        lyapunovQ2 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k)
      atTop (𝓝 L) := by
  have hanti : Antitone (fun k ↦ lyapunovV2 f B z₀ xStar zStar α β θ k) :=
    antitone_nat_of_succ_le fun k ↦ by
      obtain ⟨_, _, hstep⟩ := lyapunov_equality_S2 hf hB z₀ hS2 hfix k
      have hI_nn := lyapunovI_nonneg hf hB z₀ hS2.1 hS2.2.1 θ hfix k
      have hpos : 0 ≤ θ * α := mul_nonneg hS2.2.2.1.le hS2.1.le
      linarith [mul_nonneg hpos hI_nn]
  have hbdd : BddBelow (Set.range (fun k ↦ lyapunovV2 f B z₀ xStar zStar α β θ k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (lyapunov_equality_S2 hf hB z₀ hS2 hfix k).1⟩
  let L := ⨅ k, lyapunovV2 f B z₀ xStar zStar α β θ k
  have hlim := (tendsto_atTop_ciInf hanti hbdd).sub
    ((tendsto_subgradientBregman_fix_zero hf hB z₀ (Or.inr hS2) hfix).2.const_mul
      (2 * α * (α / β - 1)))
  refine ⟨L, le_ciInf fun k ↦ (lyapunov_equality_S2 hf hB z₀ hS2 hfix k).1, ?_⟩
  simpa [L, lyapunovV2_def] using hlim

/-- Convergence of the first Lyapunov quadratic term $Q_k^{(1)}$ across $S^{(1)} \cup S^{(2)}$
to a finite nonnegative limit (Proposition 4.2(iv)). -/
theorem tendsto_lyapunovQ1 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦
        lyapunovQ1 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k)
      atTop (𝓝 L) := by
  rcases hU with hS1 | hS2
  · exact tendsto_lyapunovQ1_S1 hf hB z₀ hS1 hfix
  · obtain ⟨L, hL0, hQ2⟩ := tendsto_lyapunovQ2_S2 hf hB z₀ hS2 hfix
    have hV2 : Tendsto (fun k ↦ lyapunovV2 f B z₀ xStar zStar α β θ k) atTop (𝓝 L) := by
      have h := hQ2.add
        ((tendsto_subgradientBregman_fix_zero hf hB z₀ (Or.inr hS2) hfix).2.const_mul
          (2 * α * (α / β - 1)))
      simpa only [lyapunovV2_def, mul_zero, add_zero] using h
    have hV1 : Tendsto (fun k ↦ lyapunovV1 f B z₀ xStar zStar α β θ k) atTop (𝓝 L) :=
      hV2.congr fun k ↦ (lyapunovV1_eq_lyapunovV2 f B z₀ xStar zStar hS2.1.ne'
        (ne_four_mul_div_of_mem_union (Or.inr hS2)) k).symm
    have hQ1 : Tendsto (fun k ↦
        lyapunovQ1 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k)
        atTop (𝓝 L) := by
      have h := hV1.sub
        ((tendsto_subgradientBregman_fix_zero hf hB z₀ (Or.inr hS2) hfix).1.const_mul
          (2 * α * (1 - α / β)))
      simpa only [lyapunovV1_def, add_sub_cancel_right, mul_zero, sub_zero] using h
    exact ⟨L, hL0, hQ1⟩

/-- Convergence of the second Lyapunov quadratic term $Q_k^{(2)}$ across $S^{(1)} \cup S^{(2)}$
to a finite nonnegative limit (Proposition 4.2(iv)). -/
theorem tendsto_lyapunovQ2 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦
        lyapunovQ2 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k)
      atTop (𝓝 L) := by
  rcases hU with hS1 | hS2
  · obtain ⟨L, hL0, hQ1⟩ := tendsto_lyapunovQ1_S1 hf hB z₀ hS1 hfix
    have hV1 : Tendsto (fun k ↦ lyapunovV1 f B z₀ xStar zStar α β θ k) atTop (𝓝 L) := by
      have h := hQ1.add
        ((tendsto_subgradientBregman_fix_zero hf hB z₀ (Or.inl hS1) hfix).1.const_mul
          (2 * α * (1 - α / β)))
      simpa only [lyapunovV1_def, mul_zero, add_zero] using h
    have hV2 : Tendsto (fun k ↦ lyapunovV2 f B z₀ xStar zStar α β θ k) atTop (𝓝 L) :=
      hV1.congr fun k ↦ lyapunovV1_eq_lyapunovV2 f B z₀ xStar zStar hS1.1.ne'
        (ne_four_mul_div_of_mem_union (Or.inl hS1)) k
    have hQ2 : Tendsto (fun k ↦
        lyapunovQ2 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k)
        atTop (𝓝 L) := by
      have h := hV2.sub
        ((tendsto_subgradientBregman_fix_zero hf hB z₀ (Or.inl hS1) hfix).2.const_mul
          (2 * α * (α / β - 1)))
      simpa only [lyapunovV2_def, add_sub_cancel_right, mul_zero, sub_zero] using h
    exact ⟨L, hL0, hQ2⟩
  · exact tendsto_lyapunovQ2_S2 hf hB z₀ hS2 hfix

end LyapunovAnalysis

/-! ### Proposition 4.3: Weak Convergence over $\partial\mathcal{F} \times \mathcal{A}$ -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma tendsto_toWeakSpace_withLp_prod {l : Filter ℕ} {x u : ℕ → H} {x₀ u₀ : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H x₀)))
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) l (𝓝 (toWeakSpace ℝ H u₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × H)) (WithLp.toLp 2 (x k, u k))) l
      (𝓝 (toWeakSpace ℝ (WithLp 2 (H × H)) (WithLp.toLp 2 (x₀, u₀)))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx hu ⊢
  intro F
  let inlL : H →ₗ[ℝ] WithLp 2 (H × H) :=
    { toFun := fun a ↦ WithLp.toLp 2 (a, (0 : H))
      map_add' := fun a b ↦ by apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp
      map_smul' := fun c a ↦ by apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp }
  let inrL : H →ₗ[ℝ] WithLp 2 (H × H) :=
    { toFun := fun b ↦ WithLp.toLp 2 ((0 : H), b)
      map_add' := fun a b ↦ by apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp
      map_smul' := fun c a ↦ by apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp }
  let inl := inlL.mkContinuous 1 fun a ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp [inlL]
  let inr := inrL.mkContinuous 1 fun b ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp [inrL]
  have hsum : ∀ a b : H, F (WithLp.toLp 2 (a, b)) = (F.comp inl) a + (F.comp inr) b := by
    intro a b
    have hadd : WithLp.toLp 2 (a, b) = inl a + inr b := by
      apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp [inl, inlL, inr, inrL]
    rw [hadd, map_add]; rfl
  simpa only [hsum] using (hx (F.comp inl)).add (hu (F.comp inr))

private lemma cluster_mem_extendedDRFix {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    (hfix_ne : (extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β).Nonempty)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar₁ xBar₂ zBar : H}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
        (edrPiLpSeq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
        (tripleToPiLp xBar₁ xBar₂ zBar)))) :
    xBar₂ = xBar₁ ∧
      (xBar₁, xBar₁, zBar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β := by
  set A := TauCeti.subdifferential (innerₗ H) f
  have hα : 0 < α := by rcases hU with h | h <;> exact h.1
  have hβ : 0 < β := by rcases hU with h | h <;> exact h.2.1
  obtain ⟨⟨xStar, xStar', zStar⟩, hfix_mem⟩ := hfix_ne
  obtain rfl : xStar' = xStar := (mem_extendedDRFix_iff.mp hfix_mem).1.symm
  rw [MonotoneOperator.tendsto_toWeakSpace_piLp_iff] at hlim
  have hx1_w : Tendsto (fun k ↦ toWeakSpace ℝ H (edrX1Seq A B z₀ α β θ (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H xBar₁)) := by
    simpa only [edrPiLpSeq_def, tripleToPiLp_zero] using hlim 0
  have hx2_w : Tendsto (fun k ↦ toWeakSpace ℝ H (edrX2Seq A B z₀ α β θ (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H xBar₂)) := by
    simpa only [edrPiLpSeq_def, tripleToPiLp_one] using hlim 1
  have hz_w : Tendsto (fun k ↦ toWeakSpace ℝ H (edrZSeq A B z₀ α β θ (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H zBar)) := by
    simpa only [edrPiLpSeq_def, tripleToPiLp_two] using hlim 2
  have hdiff_s := tendsto_edrX1Seq_sub_edrX2Seq_zero hf hB z₀ hU hfix_mem
  have hdiff_w : Tendsto (fun k ↦ toWeakSpace ℝ H (edrX1Seq A B z₀ α β θ (φ k) -
      edrX2Seq A B z₀ α β θ (φ k))) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro F
    simpa only [Function.comp_def, map_sub] using
      (F.continuous.tendsto 0).comp (hdiff_s.comp hφ.tendsto_atTop)
  have hx2_w' : Tendsto (fun k ↦ toWeakSpace ℝ H (edrX2Seq A B z₀ α β θ (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H xBar₁)) := by
    have hsub := hx1_w.sub hdiff_w
    rw [← map_sub, sub_zero] at hsub
    exact hsub.congr fun k ↦ by
      rw [← map_sub, show edrX1Seq A B z₀ α β θ (φ k) -
        (edrX1Seq A B z₀ α β θ (φ k) - edrX2Seq A B z₀ α β θ (φ k)) =
        edrX2Seq A B z₀ α β θ (φ k) by abel]
  have hx21 : xBar₂ = xBar₁ := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hx2_w hx2_w')
  refine ⟨hx21, ?_⟩
  let S_lin : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)
      map_add' := fun p q ↦ by apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp [add_comm]
      map_smul' := fun c p ↦ by apply (WithLp.equiv 2 (H × H)).injective; ext <;> simp }
  let S : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := S_lin.mkContinuous 1 fun p ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [S_lin, add_comm]
  have hS_mono : ∀ p : WithLp 2 (H × H), 0 ≤ ⟪p, S p⟫_ℝ := fun p ↦ by
    rw [WithLp.prod_inner_apply]
    change 0 ≤ ⟪p.ofLp.1, p.ofLp.2⟫_ℝ + ⟪p.ofLp.2, -p.ofLp.1⟫_ℝ
    rw [inner_neg_right, real_inner_comm p.ofLp.2 p.ofLp.1, add_neg_cancel]
  have hC : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (MonotoneOperator.prodPairOp A (MonotoneOperator.opInv B))
        (MonotoneOperator.ofFun S)) :=
    ((isMaximalMonotone_subdifferential_of_inGamma0 hf).prodPairOp
      hB.opInv).add_continuousLinearMap hS_mono
  let pSeq : ℕ → WithLp 2 (H × H) :=
    fun k ↦ WithLp.toLp 2 (edrX1Seq A B z₀ α β θ (φ k), edrU2Seq A B z₀ α β θ (φ k))
  let wSeq : ℕ → WithLp 2 (H × H) :=
    fun k ↦ WithLp.toLp 2 (edrU1Seq A B z₀ α β θ (φ k) + edrU2Seq A B z₀ α β θ (φ k),
      edrX2Seq A B z₀ α β θ (φ k) - edrX1Seq A B z₀ α β θ (φ k))
  have hmem : ∀ k, wSeq k ∈
      MonotoneOperator.opAdd (MonotoneOperator.prodPairOp A (MonotoneOperator.opInv B))
        (MonotoneOperator.ofFun S) (pSeq k) := fun k ↦ by
    refine ⟨WithLp.toLp 2 (edrU1Seq A B z₀ α β θ (φ k), edrX2Seq A B z₀ α β θ (φ k)),
      ⟨edrU1Seq_mem_subdifferential hf B z₀ hα β θ (φ k),
        edrU2Seq_mem A hB z₀ α hβ θ (φ k)⟩, S (pSeq k), rfl, ?_⟩
    apply (WithLp.equiv 2 (H × H)).injective
    ext <;> simp [wSeq, pSeq, S, S_lin, sub_eq_add_neg]
  have hw_lim : Tendsto wSeq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖wSeq k‖ ^ 2) atTop (𝓝 0) := by
      have hu0 : Tendsto (fun k ↦
          ‖edrU1Seq A B z₀ α β θ (φ k) + edrU2Seq A B z₀ α β θ (φ k)‖ ^ 2) atTop (𝓝 0) := by
        have ht := ((tendsto_zero_iff_norm_tendsto_zero.mp
          ((tendsto_edrU1Seq_add_edrU2Seq_zero hf hB z₀ hU hfix_mem).comp
            hφ.tendsto_atTop)).pow 2)
        simpa only [Function.comp_def, zero_pow two_ne_zero] using ht
      have hx0 : Tendsto (fun k ↦
          ‖edrX1Seq A B z₀ α β θ (φ k) - edrX2Seq A B z₀ α β θ (φ k)‖ ^ 2) atTop (𝓝 0) := by
        have ht := ((tendsto_zero_iff_norm_tendsto_zero.mp
          (hdiff_s.comp hφ.tendsto_atTop)).pow 2)
        simpa only [Function.comp_def, zero_pow two_ne_zero] using ht
      have heq : ∀ k, ‖wSeq k‖ ^ 2 =
          ‖edrU1Seq A B z₀ α β θ (φ k) + edrU2Seq A B z₀ α β θ (φ k)‖ ^ 2 +
            ‖edrX1Seq A B z₀ α β θ (φ k) - edrX2Seq A B z₀ α β θ (φ k)‖ ^ 2 := fun k ↦ by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        simp only [wSeq, real_inner_self_eq_norm_sq]
        rw [show edrX2Seq A B z₀ α β θ (φ k) - edrX1Seq A B z₀ α β θ (φ k) =
          -(edrX1Seq A B z₀ α β θ (φ k) - edrX2Seq A B z₀ α β θ (φ k)) by abel, norm_neg]
      simpa only [heq, zero_add] using hu0.add hx0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hu2_w : Tendsto (fun k ↦ toWeakSpace ℝ H (edrU2Seq A B z₀ α β θ (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H (α⁻¹ • (xBar₁ - zBar)))) := by
    have hcomb := (((hx1_w.const_smul (β⁻¹ * (1 + β / α))).sub
      (hz_w.const_smul (β⁻¹ * (β / α)))).sub (hx2_w'.const_smul β⁻¹))
    have htarget : (β⁻¹ * (1 + β / α)) • toWeakSpace ℝ H xBar₁ -
        (β⁻¹ * (β / α)) • toWeakSpace ℝ H zBar - β⁻¹ • toWeakSpace ℝ H xBar₁ =
        toWeakSpace ℝ H (α⁻¹ • (xBar₁ - zBar)) := by
      rw [← map_smul, ← map_smul, ← map_sub, ← map_smul, ← map_sub]
      congr 1
      rw [show β⁻¹ * (1 + β / α) = β⁻¹ + α⁻¹ by field_simp [hα.ne', hβ.ne'],
        show β⁻¹ * (β / α) = α⁻¹ by field_simp [hα.ne', hβ.ne']]
      module
    rw [htarget] at hcomb
    refine hcomb.congr fun k ↦ ?_
    rw [edrU2Seq_def, ← map_smul, ← map_smul, ← map_sub, ← map_smul, ← map_sub]
    congr 1; rw [smul_sub, smul_sub, smul_smul, smul_smul]
  have h0_mem := hC.mem_of_tendsto_toWeakSpace_of_tendsto
    (tendsto_toWeakSpace_withLp_prod hx1_w hu2_w) hw_lim hmem
  rcases h0_mem with ⟨v, hv, _, rfl, hvS⟩
  have hv1 : v.ofLp.1 = -(α⁻¹ • (xBar₁ - zBar)) := by
    have h01 : (v + S (WithLp.toLp 2 (xBar₁, α⁻¹ • (xBar₁ - zBar)))).ofLp.1 = 0 :=
      congrArg (fun p : WithLp 2 (H × H) ↦ p.ofLp.1) hvS
    change v.ofLp.1 + α⁻¹ • (xBar₁ - zBar) = 0 at h01
    exact eq_neg_of_add_eq_zero_left h01
  have hv2 : v.ofLp.2 = xBar₁ := by
    have h02 : (v + S (WithLp.toLp 2 (xBar₁, α⁻¹ • (xBar₁ - zBar)))).ofLp.2 = 0 :=
      congrArg (fun p : WithLp 2 (H × H) ↦ p.ofLp.2) hvS
    change v.ofLp.2 + (-xBar₁) = 0 at h02
    rw [← sub_eq_add_neg] at h02
    exact eq_of_sub_eq_zero h02
  refine (mem_extendedDRFix_iff_mem_sub
    (isMaximalMonotone_subdifferential_of_inGamma0 hf) hB hα hβ).2 ⟨?_, ?_⟩
  · have hmemA := hv.1
    rw [hv1, show -(α⁻¹ • (xBar₁ - zBar)) = α⁻¹ • (zBar - xBar₁) by module] at hmemA
    exact hmemA
  · have hmemB : v.ofLp.2 ∈ MonotoneOperator.opInv B (α⁻¹ • (xBar₁ - zBar)) := hv.2
    rw [hv2, MonotoneOperator.mem_opInv_iff] at hmemB
    exact hmemB

private lemma cluster_unique_extendedDRFix {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {xBar zBar xHat zHat : H}
    (hfix_bar : (xBar, xBar, zBar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (hfix_hat : (xHat, xHat, zHat) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (hφ_lim : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
        (edrPiLpSeq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
        (tripleToPiLp xBar xBar zBar))))
    (hψ_lim : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
        (edrPiLpSeq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (ψ k)))
      atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
        (tripleToPiLp xHat xHat zHat)))) :
    xBar = xHat ∧ zBar = zHat := by
  set A := TauCeti.subdifferential (innerₗ H) f
  let vSeq : ℕ → Fin 3 → H := fun k ↦
    ![edrX1Seq A B z₀ α β θ k, edrX2Seq A B z₀ α β θ k, edrZSeq A B z₀ α β θ k]
  let vBar : Fin 3 → H := ![xBar, xBar, zBar]
  let vHat : Fin 3 → H := ![xHat, xHat, zHat]
  let bilinM : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → H) → (Fin 3 → H) → ℝ :=
    fun M u w ↦ ∑ i : Fin 3, ∑ j : Fin 3, M i j * ⟪u j, w i⟫_ℝ
  have hbilin_sub : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ}, Mᵀ = M → ∀ u w : Fin 3 → H,
      MonotoneOperator.kroneckerQuadForm M (u - w) =
        MonotoneOperator.kroneckerQuadForm M u - 2 * bilinM M u w +
          MonotoneOperator.kroneckerQuadForm M w := fun {M} hM u w ↦ by
    have hs : ∀ i j : Fin 3, M j i = M i j := fun i j ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
    have hdiag : ∀ x : Fin 3 → H, MonotoneOperator.kroneckerQuadForm M x = bilinM M x x := fun x ↦
      MonotoneOperator.kroneckerQuadForm_eq_sum_sum M x
    have hsym_bil : bilinM M w u = bilinM M u w := by
      dsimp only [bilinM]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hs j i, real_inner_comm]
    have hleft : ∀ a b c : Fin 3 → H,
        bilinM M (a - b) c = bilinM M a c - bilinM M b c := fun a b c ↦ by
      simp only [bilinM, Pi.sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    have hright : ∀ a b c : Fin 3 → H,
        bilinM M a (b - c) = bilinM M a b - bilinM M a c := fun a b c ↦ by
      simp only [bilinM, Pi.sub_apply, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
    rw [hdiag (u - w), hdiag u, hdiag w, hleft, hright, hright, hsym_bil]
    ring
  have hM_uniq : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ = M →
      (∃ L₁ : ℝ, Tendsto (fun k ↦ MonotoneOperator.kroneckerQuadForm M (vSeq k - vBar))
        atTop (𝓝 L₁)) →
      (∃ L₂ : ℝ, Tendsto (fun k ↦ MonotoneOperator.kroneckerQuadForm M (vSeq k - vHat))
        atTop (𝓝 L₂)) →
      MonotoneOperator.kroneckerQuadForm M (vBar - vHat) = 0 := by
    rintro M hM ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    have hbil_lim : Tendsto (fun k ↦ bilinM M (vSeq k) (vBar - vHat)) atTop
        (𝓝 ((L₂ - L₁ + MonotoneOperator.kroneckerQuadForm M vBar -
          MonotoneOperator.kroneckerQuadForm M vHat) / 2)) := by
      have hid : ∀ k, bilinM M (vSeq k) (vBar - vHat) =
          (MonotoneOperator.kroneckerQuadForm M (vSeq k - vHat) -
            MonotoneOperator.kroneckerQuadForm M (vSeq k - vBar) +
            MonotoneOperator.kroneckerQuadForm M vBar -
            MonotoneOperator.kroneckerQuadForm M vHat) / 2 := fun k ↦ by
        have hb1 := hbilin_sub hM (vSeq k) vBar
        have hb2 := hbilin_sub hM (vSeq k) vHat
        have hlin : bilinM M (vSeq k) (vBar - vHat) =
            bilinM M (vSeq k) vBar - bilinM M (vSeq k) vHat := by
          simp only [bilinM, Pi.sub_apply, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
        linarith
      simpa only [hid] using (((hL₂.sub hL₁).add_const _).sub_const _).div_const 2
    rw [MonotoneOperator.tendsto_toWeakSpace_piLp_iff] at hφ_lim hψ_lim
    have hweak_bil : ∀ {r : ℕ → ℕ} {vLim : Fin 3 → H},
        (∀ i : Fin 3, Tendsto (fun k ↦ toWeakSpace ℝ H (vSeq (r k) i)) atTop
          (𝓝 (toWeakSpace ℝ H (vLim i)))) →
        Tendsto (fun k ↦ bilinM M (vSeq (r k)) (vBar - vHat)) atTop
          (𝓝 (bilinM M vLim (vBar - vHat))) := fun {r vLim} hr ↦ by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hinner := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hr j))
        (innerSL ℝ ((vBar - vHat) i))
      have h1 : ∀ k, (innerSL ℝ ((vBar - vHat) i)) (vSeq (r k) j) =
          ⟪vSeq (r k) j, (vBar - vHat) i⟫_ℝ := fun k ↦ real_inner_comm _ _
      have h2 : (innerSL ℝ ((vBar - vHat) i)) (vLim j) = ⟪vLim j, (vBar - vHat) i⟫_ℝ :=
        real_inner_comm _ _
      have hcongr : Tendsto (fun k ↦ ⟪vSeq (r k) j, (vBar - vHat) i⟫_ℝ) atTop
          (𝓝 ⟪vLim j, (vBar - vHat) i⟫_ℝ) := h2 ▸ hinner.congr h1
      exact hcongr.const_mul (M i j)
    have hφ_coord : ∀ i : Fin 3, Tendsto (fun k ↦ toWeakSpace ℝ H (vSeq (φ k) i)) atTop
        (𝓝 (toWeakSpace ℝ H (vBar i))) := fun i ↦ by
      have h0 := hφ_lim 0; have h1 := hφ_lim 1; have h2 := hφ_lim 2
      fin_cases i <;> simpa [vSeq, vBar, edrPiLpSeq_def, tripleToPiLp_def]
    have hψ_coord : ∀ i : Fin 3, Tendsto (fun k ↦ toWeakSpace ℝ H (vSeq (ψ k) i)) atTop
        (𝓝 (toWeakSpace ℝ H (vHat i))) := fun i ↦ by
      have h0 := hψ_lim 0; have h1 := hψ_lim 1; have h2 := hψ_lim 2
      fin_cases i <;> simpa [vSeq, vHat, edrPiLpSeq_def, tripleToPiLp_def]
    have heq_bar := tendsto_nhds_unique (hweak_bil hφ_coord) (hbil_lim.comp hφ.tendsto_atTop)
    have heq_hat := tendsto_nhds_unique (hweak_bil hψ_coord) (hbil_lim.comp hψ.tendsto_atTop)
    have hdiag : MonotoneOperator.kroneckerQuadForm M (vBar - vHat) =
        bilinM M vBar (vBar - vHat) - bilinM M vHat (vBar - vHat) := by
      simp only [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, bilinM, Pi.sub_apply,
        inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hvec_diff : vBar - vHat = ![xBar - xHat, xBar - xHat, zBar - zHat] := by
    ext i; fin_cases i <;> rfl
  have hz_eq : zBar = zHat := by
    rcases hU with hS1 | hS2
    · obtain ⟨L₁, -, hL₁⟩ := tendsto_lyapunovQ1_S1 hf hB z₀ hS1 hfix_bar
      obtain ⟨L₂, -, hL₂⟩ := tendsto_lyapunovQ1_S1 hf hB z₀ hS1 hfix_hat
      have hq0 := hM_uniq (lyapunovMatrixQV1 (α / β) θ) (lyapunovMatrixQV1_transpose (α / β) θ)
        ⟨L₁, hL₁.congr fun k ↦ lyapunovQ1_eq_kroneckerQuadForm A B z₀ xBar zBar α β θ k⟩
        ⟨L₂, hL₂.congr fun k ↦ lyapunovQ1_eq_kroneckerQuadForm A B z₀ xHat zHat α β θ k⟩
      have hexp : MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV1 (α / β) θ) (vBar - vHat) =
          ‖(zBar - zHat) + (α / β - 1) • (xBar - xHat)‖ ^ 2 +
            (α / β) * (1 - α / β) * ‖xBar - xHat‖ ^ 2 := by
        rw [hvec_diff, lyapunovMatrixQV1_def, MonotoneOperator.kroneckerQuadForm_eq_sum_sum,
          Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, real_inner_self_eq_norm_sq, real_inner_comm (xBar - xHat) (zBar - zHat)]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
          real_inner_comm (zBar - zHat) (xBar - xHat)]
        simp; ring
      rw [hexp] at hq0
      have h1mτ : 0 ≤ 1 - α / β := sub_nonneg.mpr hS1.2.2.2.1
      have hτ0 : 0 ≤ α / β := (div_pos hS1.1 hS1.2.1).le
      have hterm2 : 0 ≤ (α / β) * (1 - α / β) * ‖xBar - xHat‖ ^ 2 := by positivity
      have hnorm0 : ‖(zBar - zHat) + (α / β - 1) • (xBar - xHat)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(zBar - zHat) + (α / β - 1) • (xBar - xHat)‖]
      have hvec0 : (zBar - zHat) + (α / β - 1) • (xBar - xHat) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      by_cases hτ1 : α / β = 1
      · rw [hτ1, sub_self, zero_smul, add_zero] at hvec0; exact sub_eq_zero.mp hvec0
      · have hpos2 : 0 < (α / β) * (1 - α / β) :=
          mul_pos (div_pos hS1.1 hS1.2.1) (sub_pos.mpr (lt_of_le_of_ne hS1.2.2.2.1 hτ1))
        have hx0 : ‖xBar - xHat‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖(zBar - zHat) + (α / β - 1) • (xBar - xHat)‖,
            sq_nonneg ‖xBar - xHat‖]
        have hx_eq : xBar - xHat = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
        rw [hx_eq, smul_zero, add_zero] at hvec0; exact sub_eq_zero.mp hvec0
    · obtain ⟨L₁, -, hL₁⟩ := tendsto_lyapunovQ2_S2 hf hB z₀ hS2 hfix_bar
      obtain ⟨L₂, -, hL₂⟩ := tendsto_lyapunovQ2_S2 hf hB z₀ hS2 hfix_hat
      have hneq : θ ≠ 4 * (α / β) := ne_four_mul_div_of_mem_union (Or.inr hS2)
      have hq0 := hM_uniq (lyapunovMatrixQV2 (α / β) θ) (lyapunovMatrixQV2_transpose (α / β) θ)
        ⟨L₁, hL₁.congr fun k ↦ lyapunovQ2_eq_kroneckerQuadForm A B z₀ xBar zBar hneq k⟩
        ⟨L₂, hL₂.congr fun k ↦ lyapunovQ2_eq_kroneckerQuadForm A B z₀ xHat zHat hneq k⟩
      have hexp : MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV2 (α / β) θ) (vBar - vHat) =
          ‖zBar - zHat‖ ^ 2 + (α / β - 1) * ‖xBar - xHat‖ ^ 2 := by
        rw [hvec_diff, lyapunovMatrixQV2_def, MonotoneOperator.kroneckerQuadForm_eq_sum_sum,
          Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, real_inner_self_eq_norm_sq, real_inner_comm (xBar - xHat) (zBar - zHat)]
        simp; ring
      rw [hexp] at hq0
      have hnonneg : 0 ≤ (α / β - 1) * ‖xBar - xHat‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hS2.2.2.2.1) (sq_nonneg _)
      have hnorm0 : ‖zBar - zHat‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖zBar - zHat‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hx_eq : xBar = xHat := by
    have h1 := (mem_extendedDRFix_iff.mp hfix_bar).2.1
    have h2 := (mem_extendedDRFix_iff.mp hfix_hat).2.1
    dsimp only at h1 h2
    rw [h1, hz_eq, ← h2]
  exact ⟨hx_eq, hz_eq⟩

/-- **Weak convergence over $\partial\mathcal{F} \times \mathcal{A}$**:
if $(\alpha, \beta, \theta) \in S^{(1)} \cup S^{(2)}$, then extended Douglas–Rachford splitting
converges unconditionally over $\partial\mathcal{F} \times \mathcal{A}$. -/
theorem convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union {α β θ : ℝ}
    (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2) :
    ConvergesUnconditionally (subdifferentialOpSet H ×ˢ maximalMonotoneSet H) α β θ := by
  have hα : 0 < α := by rcases hU with h | h <;> exact h.1
  have hβ : 0 < β := by rcases hU with h | h <;> exact h.2.1
  have hθ : θ ≠ 0 := by rcases hU with h | h <;> exact h.2.2.1.ne'
  refine ⟨hα, hβ, hθ, fun z₀ A B hAB hzer ↦ ?_⟩
  rcases hAB with ⟨⟨f, hf, rfl⟩, hB⟩
  rw [mem_maximalMonotoneSet_iff] at hB
  rw [mem_closedProperConvexSet_iff] at hf
  obtain ⟨x₀, hx₀⟩ := hzer
  obtain ⟨z₀', hz₀'⟩ := (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix
    (isMaximalMonotone_subdifferential_of_inGamma0 hf) hB hα hβ x₀).mp hx₀
  have hfix_ne : (extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β).Nonempty :=
    ⟨(x₀, x₀, z₀'), hz₀'⟩
  obtain ⟨hz_bd, hx1_bd, hx2_bd, -, -⟩ := isBounded_edrSequences hf hB z₀ hU hz₀'
  obtain ⟨Cz, hCz⟩ := isBounded_iff_forall_norm_le.mp hz_bd
  obtain ⟨C1, hC1⟩ := isBounded_iff_forall_norm_le.mp hx1_bd
  obtain ⟨C2, hC2⟩ := isBounded_iff_forall_norm_le.mp hx2_bd
  let pSeq := edrPiLpSeq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ
  have hp_bd : Bornology.IsBounded (Set.range pSeq) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (max 0 C1 ^ 2 + max 0 C2 ^ 2 + max 0 Cz ^ 2), fun _ ⟨k, hk⟩ ↦ ?_⟩
    rw [← hk, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have h1 : ‖pSeq k 0‖ ≤ max 0 C1 :=
      (hC1 _ (mem_range_self k)).trans (le_max_right 0 C1)
    have h2 : ‖pSeq k 1‖ ≤ max 0 C2 :=
      (hC2 _ (mem_range_self k)).trans (le_max_right 0 C2)
    have h3 : ‖pSeq k 2‖ ≤ max 0 Cz :=
      (hCz _ (mem_range_self k)).trans (le_max_right 0 Cz)
    have hs1 : ‖pSeq k 0‖ ^ 2 ≤ max 0 C1 ^ 2 := by nlinarith [norm_nonneg (pSeq k 0)]
    have hs2 : ‖pSeq k 1‖ ^ 2 ≤ max 0 C2 ^ 2 := by nlinarith [norm_nonneg (pSeq k 1)]
    have hs3 : ‖pSeq k 2‖ ^ 2 ≤ max 0 Cz ^ 2 := by nlinarith [norm_nonneg (pSeq k 2)]
    simpa only [Fin.isValue, pSeq, edrPiLpSeq_def, tripleToPiLp_zero, tripleToPiLp_one,
      tripleToPiLp_two] using add_le_add (add_le_add hs1 hs2) hs3
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact
      (closure (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H)) '' Set.range pSeq)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hp_bd
  obtain ⟨pBar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  let xBar := pBar 0
  let xBar₂ := pBar 1
  let zBar := pBar 2
  have hpBar_eq : pBar = tripleToPiLp xBar xBar₂ zBar := by
    ext i; fin_cases i <;> rfl
  rw [hpBar_eq] at hlim₀
  obtain ⟨hx21, hfix_bar⟩ := cluster_mem_extendedDRFix hf hB z₀ hU hfix_ne hφ₀ hlim₀
  rw [hx21] at hpBar_eq hlim₀
  refine ⟨xBar, zBar, hfix_bar, ?_⟩
  rw [tendstoWeakTriple_def]
  change Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H)) (pSeq k)) atTop
    (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H)) (tripleToPiLp xBar xBar zBar)))
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨pHat, τ, hτ, hlim_hat⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ pSeq (ν (σ k))) fun k ↦ mem_range_self _
  have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
  let xHat := pHat 0
  let xHat₂ := pHat 1
  let zHat := pHat 2
  have hpHat_eq : pHat = tripleToPiLp xHat xHat₂ zHat := by ext i; fin_cases i <;> rfl
  rw [hpHat_eq] at hlim_hat
  obtain ⟨hx21_hat, hfix_hat⟩ := cluster_mem_extendedDRFix hf hB z₀ hU hfix_ne hψ hlim_hat
  rw [hx21_hat] at hlim_hat
  obtain ⟨hx_eq, hz_eq⟩ :=
    cluster_unique_extendedDRFix hf hB z₀ hU hφ₀ hψ hfix_bar hfix_hat hlim₀ hlim_hat
  rw [← hx_eq, ← hz_eq] at hlim_hat
  exact ⟨fun k ↦ σ (τ k), hlim_hat⟩

end WeakConvergence

/-! ### Proposition 4.4 and Theorem 3.3: Tightness Counterexamples and Main Characterization -/

section CounterexamplesAndMainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma resolvent_subdifferential_zero {γ : ℝ} (hγ : 0 < γ) (z : H) :
    MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) (0 : H → EReal)) γ z = z := by
  symm
  rw [(isMaximalMonotone_subdifferential_of_inGamma0 inGamma0_zero).eq_resolvent_iff_mem hγ]
  simp

private lemma resolvent_subdifferential_charIndicator_zero {γ : ℝ} (hγ : 0 < γ) (z : H) :
    MonotoneOperator.resolvent
      (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({(0 : H)} : Set H)))
      γ z = 0 := by
  symm
  rw [(isMaximalMonotone_subdifferential_of_inGamma0
    (inGamma0_charIndicator_singleton (0 : H))).eq_resolvent_iff_mem hγ,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨Set.mem_singleton _, fun _ hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩

omit [CompleteSpace H] in
private lemma zero_mem_zeroSet_zero_add_charIndicator :
    (0 : H) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ H) (0 : H → EReal))
      (TauCeti.subdifferential (innerₗ H)
        (VariationalAnalysis.charIndicator ({(0 : H)} : Set H)))) := by
  refine ⟨0, by simp, 0, ?_, add_zero 0⟩
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨Set.mem_singleton _, fun _ hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩

omit [CompleteSpace H] in
private lemma zero_mem_zeroSet_charIndicator_add_zero :
    (0 : H) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ H)
        (VariationalAnalysis.charIndicator ({(0 : H)} : Set H)))
      (TauCeti.subdifferential (innerₗ H) (0 : H → EReal))) := by
  refine ⟨0, ?_, 0, by simp, add_zero 0⟩
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨Set.mem_singleton _, fun _ hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩

omit [CompleteSpace H] in
private lemma abs_lt_one_of_tendsto_toWeakSpace_pow_smul {r : ℝ} {z₀ : H} (hz₀ : z₀ ≠ 0)
    (hlim : Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H ((r ^ k) • z₀)) atTop
      (𝓝 (toWeakSpace ℝ H 0))) : |r| < 1 := by
  have hinner := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ z₀)
  have heval : ∀ k : ℕ, (innerSL ℝ z₀) ((r ^ k) • z₀) = r ^ k * ‖z₀‖ ^ 2 := fun k ↦ by
    change ⟪z₀, (r ^ k) • z₀⟫_ℝ = r ^ k * ‖z₀‖ ^ 2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
  have h0 : (innerSL ℝ z₀) (0 : H) = 0 := map_zero _
  simp only [heval, h0] at hinner
  have hnz : ‖z₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz₀)
  have hdiv := hinner.div_const (‖z₀‖ ^ 2)
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) := by
    simpa only [zero_div] using hdiv.congr fun k ↦ mul_div_cancel_right₀ (r ^ k) hnz
  exact tendsto_pow_atTop_nhds_zero_iff.mp hpow

/-- **Tightness counterexamples over $\partial\mathcal{F} \times \partial\mathcal{F}$**: if
$\dim H \ge 1$ and extended Douglas–Rachford splitting converges unconditionally for
$(\alpha, \beta, \theta)$ over $\partial\mathcal{F} \times \partial\mathcal{F}$, then
$(\alpha, \beta, \theta) \in S^{(1)} \cup S^{(2)}$. -/
theorem mem_union_of_convergesUnconditionally_subdifferential [Nontrivial H] {α β θ : ℝ}
    (hconv : ConvergesUnconditionally (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) α β θ) :
    (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2 := by
  rcases hconv with ⟨hα, hβ, -, hconv⟩
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H)
  let f₀ : H → EReal := 0
  let g₀ : H → EReal := VariationalAnalysis.charIndicator ({(0 : H)} : Set H)
  let A₀ := TauCeti.subdifferential (innerₗ H) f₀
  let B₀ := TauCeti.subdifferential (innerₗ H) g₀
  have hmem₁ : (A₀, B₀) ∈ subdifferentialOpSet H ×ˢ subdifferentialOpSet H :=
    ⟨⟨f₀, inGamma0_zero, rfl⟩, ⟨g₀, inGamma0_charIndicator_singleton 0, rfl⟩⟩
  have hmem₂ : (B₀, A₀) ∈ subdifferentialOpSet H ×ˢ subdifferentialOpSet H :=
    ⟨⟨g₀, inGamma0_charIndicator_singleton 0, rfl⟩, ⟨f₀, inGamma0_zero, rfl⟩⟩
  obtain ⟨xStar₁, zStar₁, hfix₁, hlim₁⟩ :=
    hconv z₀ A₀ B₀ hmem₁ ⟨0, zero_mem_zeroSet_zero_add_charIndicator⟩
  have hxStar₁ : xStar₁ = 0 := by
    have h := (mem_extendedDRFix_iff.mp hfix₁).2.2
    rw [resolvent_subdifferential_charIndicator_zero hβ] at h; exact h
  have hzStar₁ : zStar₁ = 0 := by
    have h := (mem_extendedDRFix_iff.mp hfix₁).2.1
    dsimp only at h
    rw [resolvent_subdifferential_zero hα, hxStar₁] at h; exact h.symm
  have hzSeq₁ : ∀ k, edrZSeq A₀ B₀ z₀ α β θ k = (1 - θ) ^ k • z₀ := fun k ↦ by
    induction k with
    | zero => simp [edrZSeq_zero]
    | succ k ih =>
      rw [edrZSeq_succ_eq, edrX1Seq_apply, edrX2Seq_apply,
        resolvent_subdifferential_zero hα, resolvent_subdifferential_charIndicator_zero hβ, ih]
      rw [pow_succ']; module
  have hz_lim₁ := ((tendstoWeakTriple_iff.mp hlim₁).2.2).congr fun k ↦ by
    rw [edrTripleSeq_def, hzSeq₁]
  rw [hzStar₁] at hz_lim₁
  have hlt_one : |1 - θ| < 1 := abs_lt_one_of_tendsto_toWeakSpace_pow_smul hz₀ hz_lim₁
  rw [abs_lt] at hlt_one
  obtain ⟨xStar₂, zStar₂, hfix₂, hlim₂⟩ :=
    hconv z₀ B₀ A₀ hmem₂ ⟨0, zero_mem_zeroSet_charIndicator_add_zero⟩
  have hxStar₂ : xStar₂ = 0 := by
    have h := (mem_extendedDRFix_iff.mp hfix₂).2.1
    rw [resolvent_subdifferential_charIndicator_zero hα] at h; exact h
  have hzStar₂ : zStar₂ = 0 := by
    have h := (mem_extendedDRFix_iff.mp hfix₂).2.2
    dsimp only at h
    rw [resolvent_subdifferential_zero hβ, hxStar₂, smul_zero, zero_sub, ← neg_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (div_pos hβ hα).ne')
  have hzSeq₂ : ∀ k, edrZSeq B₀ A₀ z₀ α β θ k = (1 - θ * (β / α)) ^ k • z₀ := fun k ↦ by
    induction k with
    | zero => simp [edrZSeq_zero]
    | succ k ih =>
      rw [edrZSeq_succ_eq, edrX2Seq_apply, edrX1Seq_apply,
        resolvent_subdifferential_charIndicator_zero hα, resolvent_subdifferential_zero hβ, ih]
      simp only [smul_zero, zero_sub, sub_zero, pow_succ']
      module
  have hz_lim₂ := ((tendstoWeakTriple_iff.mp hlim₂).2.2).congr fun k ↦ by
    rw [edrTripleSeq_def, hzSeq₂]
  rw [hzStar₂] at hz_lim₂
  have hlt_two : |1 - θ * (β / α)| < 1 := abs_lt_one_of_tendsto_toWeakSpace_pow_smul hz₀ hz_lim₂
  rw [abs_lt] at hlt_two
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt_two : θ < 2 := by linarith
  have hθ_lt_ratio : θ < 2 * (α / β) := by
    have h1 : θ * (β / α) < 2 := by linarith
    have h2 : θ * (β / α) * (α / β) < 2 * (α / β) := mul_lt_mul_of_pos_right h1 (div_pos hα hβ)
    have hprod : (β / α) * (α / β) = 1 := by field_simp [hα.ne', hβ.ne']
    nlinarith
  exact mem_paramRegionS1_union_paramRegionS2_iff.mpr
    ⟨hα, hβ, hθ_pos, lt_min hθ_lt_two hθ_lt_ratio⟩

/-- **Unconditional convergence characterization (pointwise)**: for any real Hilbert space $H$
with $\dim H \ge 1$, extended Douglas–Rachford splitting converges unconditionally for
$(\alpha, \beta, \theta)$ over $\partial\mathcal{F} \times \partial\mathcal{F}$ if and only if
$\theta \in (0, \min\{2, 2\alpha/\beta\})$ (equivalently $(\alpha, \beta, \theta) \in S^{(1)}
\cup S^{(2)}$). -/
theorem convergesUnconditionally_subdifferential_iff [Nontrivial H] (α β θ : ℝ) :
    ConvergesUnconditionally (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) α β θ ↔
      0 < α ∧ 0 < β ∧ 0 < θ ∧ θ < min 2 (2 * (α / β)) := by
  rw [← mem_paramRegionS1_union_paramRegionS2_iff (p := (α, β, θ))]
  refine ⟨mem_union_of_convergesUnconditionally_subdifferential, fun hU ↦ ?_⟩
  have hmem : (α, β, θ) ∈ uncondConvRegion (subdifferentialOpSet H ×ˢ maximalMonotoneSet H) :=
    convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union hU
  exact uncondConvRegion_anti
    (Set.prod_mono Subset.rfl (subdifferentialOpSet_subset_maximalMonotoneSet H)) hmem

/-- **Unconditional convergence characterization (parameter sets)**: on any real Hilbert space $H$
with $\dim H \ge 1$, $S(\partial\mathcal{F} \times \partial\mathcal{F}) =
S(\partial\mathcal{F} \times \mathcal{A}) = S^{(1)} \cup S^{(2)}$. -/
theorem uncondConvRegion_subdifferential_eq [Nontrivial H] :
    uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) =
        paramRegionS1 ∪ paramRegionS2 ∧
      uncondConvRegion (subdifferentialOpSet H ×ˢ maximalMonotoneSet H) =
        paramRegionS1 ∪ paramRegionS2 := by
  have h1 : paramRegionS1 ∪ paramRegionS2 ⊆
      uncondConvRegion (subdifferentialOpSet H ×ˢ maximalMonotoneSet H) :=
    fun _ hp ↦ convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union hp
  have h2 : uncondConvRegion (subdifferentialOpSet H ×ˢ maximalMonotoneSet H) ⊆
      uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) :=
    uncondConvRegion_anti
      (Set.prod_mono Subset.rfl (subdifferentialOpSet_subset_maximalMonotoneSet H))
  have h3 : uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ⊆
      paramRegionS1 ∪ paramRegionS2 :=
    fun _ hp ↦ mem_union_of_convergesUnconditionally_subdifferential hp
  exact ⟨Subset.antisymm h3 (h1.trans h2), Subset.antisymm (h2.trans h3) h1⟩

/-- On any nontrivial real Hilbert space $H$, `ReversedMixedUnconditionalConvergenceConjecture H`
reduces to $S(\mathcal{A} \times \partial\mathcal{F}) = S^{(1)} \cup S^{(2)}$. -/
theorem reversedMixedUnconditionalConvergenceConjecture_iff_eq_union [Nontrivial H] :
    ReversedMixedUnconditionalConvergenceConjecture H ↔
      uncondConvRegion (maximalMonotoneSet H ×ˢ subdifferentialOpSet H) =
        paramRegionS1 ∪ paramRegionS2 := by
  have hsub := (uncondConvRegion_subdifferential_eq (H := H)).1
  rw [reversedMixedUnconditionalConvergenceConjecture_iff]
  exact ⟨fun h ↦ (h ‹_› ‹_›).1.trans hsub, fun h _ _ ↦ ⟨h.trans hsub.symm, hsub⟩⟩

end CounterexamplesAndMainTheorem

/-! ### One-Dimensional Rockafellar Theorem and Corollary 3.1 -/

section OneDimensionalCorollary

/-- **One-dimensional Rockafellar theorem**: on $\mathbb{R}$, every maximally monotone operator is
the convex subdifferential of a closed, proper, and convex function, so
$\mathcal{A}(\mathbb{R}) = \partial\mathcal{F}(\mathbb{R})$. -/
theorem maximalMonotoneSet_real_eq_subdifferentialOpSet :
    maximalMonotoneSet ℝ = subdifferentialOpSet ℝ := by
  refine Subset.antisymm ?_ (subdifferentialOpSet_subset_maximalMonotoneSet ℝ)
  rintro A hA
  rw [mem_maximalMonotoneSet_iff] at hA
  have hcyc : TauCeti.IsCyclicallyMonotone (TauCeti.pairingCost (innerₗ ℝ))
      (MonotoneOperator.graph A) := by
    rw [TauCeti.isCyclicallyMonotone_pairingCost_iff]
    intro n x y hy σ
    have hmono : MonovaryOn x y (Finset.univ : Finset (Fin n)) := by
      intro i _ j _ hij
      have hm := hA.isSetMonotone (hy i) (hy j)
      change 0 ≤ (y i - y j) * (x i - x j) at hm
      nlinarith
    have hsub_s : {i : Fin n | σ i ≠ i} ⊆ ↑(Finset.univ : Finset (Fin n)) := fun _ _ ↦ by simp
    have hrearr := hmono.sum_smul_comp_perm_le_sum_smul (σ := σ) hsub_s
    have h_inner : ∀ a b : ℝ, (innerₗ ℝ) a b = a * b := fun a b ↦ by
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    simpa only [h_inner, smul_eq_mul] using hrearr
  obtain ⟨g, hsub⟩ := hcyc.exists_fenchelConjugate_subset_subdifferential
  let f : ℝ → EReal := TauCeti.fenchelConjugate (innerₗ ℝ).flip g
  obtain ⟨⟨x₀, u₀⟩, hx₀⟩ := hA.graph_nonempty
  have hu₀ : u₀ ∈ TauCeti.subdifferential (innerₗ ℝ) f x₀ := hsub hx₀
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun w ↦ TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ ℝ) hu₀ w,
        ⟨x₀, TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu₀⟩⟩,
      TauCeti.lowerSemicontinuous_fenchelConjugate (innerₗ ℝ).flip
        (fun x ↦ ((innerₗ ℝ).flip x).continuous_of_finiteDimensional) g,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ).flip g⟩
  refine ⟨f, hf, ?_⟩
  funext x; apply Set.ext; intro u
  refine ⟨fun hu ↦ hsub (show (x, u) ∈ MonotoneOperator.graph A from hu),
    fun hu ↦ hA.mem_of_monotone fun y v hv ↦ ?_⟩
  exact (isMaximalMonotone_subdifferential_of_inGamma0 hf).isSetMonotone hu
    (hsub (show (y, v) ∈ MonotoneOperator.graph A from hv))

/-- **One-dimensional maximal-monotone characterization**: for $H = \mathbb{R}$,
$S(\mathcal{A} \times \mathcal{A}) = S(\partial\mathcal{F} \times \partial\mathcal{F}) =
S^{(1)} \cup S^{(2)}$. -/
theorem uncondConvRegion_real_maximalMonotone_eq :
    uncondConvRegion (maximalMonotoneSet ℝ ×ˢ maximalMonotoneSet ℝ) =
        paramRegionS1 ∪ paramRegionS2 ∧
      uncondConvRegion (subdifferentialOpSet ℝ ×ˢ subdifferentialOpSet ℝ) =
        paramRegionS1 ∪ paramRegionS2 := by
  have h := (uncondConvRegion_subdifferential_eq (H := ℝ)).1
  rw [← maximalMonotoneSet_real_eq_subdifferentialOpSet] at h
  exact ⟨h, (uncondConvRegion_subdifferential_eq (H := ℝ)).1⟩

private lemma nontrivial_of_finrank_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (hdim : Module.finrank ℝ H = 1) :
    Nontrivial H := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have h0 : Module.finrank ℝ H = 0 :=
    @Module.finrank_zero_of_subsingleton ℝ H _ _ _ inferInstance hnot
  omega

private lemma surjective_toSpanSingleton_of_finrank_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hdim : Module.finrank ℝ H = 1) {u : H} (hu : u ≠ 0) :
    Function.Surjective (LinearMap.toSpanSingleton ℝ H u) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.range_toSpanSingleton]
  have heq : Module.finrank ℝ ↥(ℝ ∙ u) = 1 := by
    rw [← (LinearEquiv.toSpanNonzeroSingleton ℝ H u hu).finrank_eq, Module.finrank_self]
  exact heq.trans hdim.symm

private noncomputable def linearIsometryEquivRealOfFinrankOne {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (hdim : Module.finrank ℝ H = 1) :
    ℝ ≃ₗᵢ[ℝ] H := by
  have instNontriv : Nontrivial H := nontrivial_of_finrank_eq_one hdim
  have instFin : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (hdim ▸ Nat.one_pos)
  let v : H := Classical.choose (@exists_ne H instNontriv 0)
  have hv : v ≠ 0 := Classical.choose_spec (@exists_ne H instNontriv 0)
  let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let L : ℝ →ₗ[ℝ] H := LinearMap.toSpanSingleton ℝ H u
  have hnorm : ∀ t : ℝ, ‖L t‖ = ‖t‖ := fun t ↦ by
    simp [L, LinearMap.toSpanSingleton_apply, norm_smul, hu_norm]
  have hinj : Function.Injective L := fun t₁ t₂ ht ↦ by
    have h0 : ‖L (t₁ - t₂)‖ = 0 := by rw [map_sub, ht, sub_self, norm_zero]
    rw [hnorm] at h0; exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective L :=
    @surjective_toSpanSingleton_of_finrank_eq_one H _ _ instFin hdim u hu_ne
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, hnorm⟩

/-- **One-dimensional Hilbert Rockafellar equivalence**: on any real Hilbert space $H$ with
$\dim H = 1$, every maximally monotone operator is the convex subdifferential of a closed, proper,
and convex function. -/
theorem maximalMonotoneSet_finrank_one_eq_subdifferentialOpSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : Module.finrank ℝ H = 1) :
    maximalMonotoneSet H = subdifferentialOpSet H := by
  refine Subset.antisymm ?_ (subdifferentialOpSet_subset_maximalMonotoneSet H)
  rintro A hA
  rw [mem_maximalMonotoneSet_iff] at hA
  let e : ℝ ≃ₗᵢ[ℝ] H := linearIsometryEquivRealOfFinrankOne hdim
  let A₀ : ℝ → Set ℝ := fun t ↦ e.symm '' A (e t)
  have hA₀ : MonotoneOperator.IsMaximalMonotone A₀ := by
    refine ⟨fun x y u v hu hv ↦ ?_, fun x u h ↦ ?_⟩
    · rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
      have hm := hA.isSetMonotone hu' hv'
      rwa [← e.symm.inner_map_map, map_sub, map_sub,
        e.symm_apply_apply, e.symm_apply_apply] at hm
    · refine ⟨e u, hA.mem_of_monotone fun y v hv ↦ ?_, e.symm_apply_apply u⟩
      have hv' : e.symm v ∈ A₀ (e.symm y) := ⟨v, by rw [e.apply_symm_apply]; exact hv, rfl⟩
      have hineq := h hv'
      have hinner : ⟪e x - y, e u - v⟫_ℝ = ⟪x - e.symm y, u - e.symm v⟫_ℝ := by
        calc ⟪e x - y, e u - v⟫_ℝ = ⟪e.symm (e x - y), e.symm (e u - v)⟫_ℝ :=
              (e.symm.inner_map_map _ _).symm
          _ = ⟪x - e.symm y, u - e.symm v⟫_ℝ := by simp
      rwa [hinner]
  have hA₀_sub : A₀ ∈ subdifferentialOpSet ℝ :=
    maximalMonotoneSet_real_eq_subdifferentialOpSet ▸ hA₀
  rcases hA₀_sub with ⟨g, hg, hg_eq⟩
  rw [mem_closedProperConvexSet_iff] at hg
  let f : H → EReal := fun x ↦ g (e.symm x)
  have hf_epi : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    have hcomb := hg.convex_epigraph (x := (e.symm x₁, r₁)) h₁ (y := (e.symm x₂, r₂)) h₂ ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, f,
      map_add, map_smul] using hcomb
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun x ↦ hg.ne_bot (e.symm x), let ⟨t₀, ht₀⟩ := hg.exists_ne_top; ⟨e t₀, by simpa [f]⟩⟩,
      hg.lowerSemicontinuous.comp e.symm.continuous, hf_epi⟩
  refine ⟨f, hf, ?_⟩
  funext x; apply Set.ext; intro u
  have heq_sub : u ∈ TauCeti.subdifferential (innerₗ H) f x ↔
      e.symm u ∈ TauCeti.subdifferential (innerₗ ℝ) g (e.symm x) := by
    simp only [TauCeti.mem_subdifferential_iff, f, innerₗ_apply_apply]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun t' ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x' ↦ ?_⟩⟩
    · have hle := h3 (e t')
      rw [e.symm_apply_apply, ← e.symm.inner_map_map, map_sub, e.symm_apply_apply] at hle
      exact hle
    · have hle := h3 (e.symm x')
      rw [← map_sub e.symm, e.symm.inner_map_map] at hle
      exact hle
  rw [heq_sub, ← hg_eq]
  simp only [A₀, Set.mem_image, e.apply_symm_apply]
  constructor
  · intro hu; exact ⟨u, hu, rfl⟩
  · rintro ⟨v, hv, hvu⟩; exact (e.symm.injective hvu) ▸ hv

/-- **General one-dimensional Hilbert characterization**: on any real Hilbert space $H$ with
$\dim H = 1$, $S(\mathcal{A} \times \mathcal{A}) = S(\partial\mathcal{F} \times \partial\mathcal{F})
= S^{(1)} \cup S^{(2)}$. -/
theorem uncondConvRegion_finrank_one_maximalMonotone_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : Module.finrank ℝ H = 1) :
    uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) =
        paramRegionS1 ∪ paramRegionS2 ∧
      uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) =
        paramRegionS1 ∪ paramRegionS2 := by
  have instNontriv : Nontrivial H := nontrivial_of_finrank_eq_one hdim
  have h := (@uncondConvRegion_subdifferential_eq H _ _ _ instNontriv).1
  rw [← maximalMonotoneSet_finrank_one_eq_subdifferentialOpSet hdim] at h
  exact ⟨h, (@uncondConvRegion_subdifferential_eq H _ _ _ instNontriv).1⟩

end OneDimensionalCorollary

end Papers.arxiv_2511_19637

end

