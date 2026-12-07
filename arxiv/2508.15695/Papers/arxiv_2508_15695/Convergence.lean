module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15695.Algorithms

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Boundedness, Convergence, and Intended-Domain Witness for CAPU

Formalization of the sharp penalty-parameter boundedness and asymptotic limit results, repaired
Lagrange-multiplier convergence theorems under
absolute summability and geometric constraint decay, and a
joint intended-domain non-vacuity witness on a smooth two-constraint nonlinear program from
`arXiv:2508.15695v2` (`main.tex:1733-1780`).

## Main declarations

- **Boundedness & convergence**: `capuMu_le_max`, `capuMu_le_of_sqrt_le`, `tendsto_capuMu`,
  `tendsto_capuMu_of_tendsto_zero`, `capuLambda_step_bound`, `tendsto_capuLambda_of_summable`,
  `tendsto_capuLambda_of_geometric_decay`.
- **Joint intended-domain non-vacuity witness**: `witnessQuadraticObj`,
  `witnessMixedConstraint`, `witnessHalvingStep`, `witnessMixedEta`,
  `capu_intended_domain_two_constraint_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`, Appendix C.2,
`main.tex:1733-1780`):
- Lemma 1 (`main.tex:1733-1741`): `capuMu_le_max`, `capuMu_le_of_sqrt_le`, `tendsto_capuMu`,
  `tendsto_capuMu_of_tendsto_zero`.
- Theorem 1 (`main.tex:1759-1780`): `capuLambda_step_bound`, `tendsto_capuLambda_of_summable`,
  `tendsto_capuLambda_of_geometric_decay`, `capu_intended_domain_two_constraint_witness`.

## Formalization notes

See `Papers/arxiv_2508_15695/ErrataCounterexamples.lean` and `Papers/arxiv_2508_15695/README.md`
(`## Formalization Notes`) for formal counterexamples documenting statement discrepancies in the
unsharpened statements of Theorem 1 and Lemma 1 (Appendix C.2).
-/

public section

namespace Papers.arxiv_2508_15695

open Filter Topology
open scoped BigOperators Real

section BoundednessAndConvergence

variable {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
variable (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E)

/-- **Unconditional boundedness of CAPU penalty parameters** (sharp form of
Lemma 1): whenever `ζ ∈ [0, 1]`, `0 ≤ η i`, and `0 < eps`,
`capuMu ... e i ≤ max 1 (η i / √eps)` for every epoch `e`. -/
theorem capuMu_le_max {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (heps : 0 < eps) {i : ι} (hη : 0 ≤ η i) (e : ℕ) :
    capuMu J C step θ₀ ζ ωt eps η e i ≤ max 1 (η i / Real.sqrt eps) := by
  induction e with
  | zero =>
    rw [capuMu_zero]
    exact le_max_left _ _
  | succ e ih =>
    rw [capuMu_succ]
    split_ifs
    · refine max_le ih ?_
      have hv : 0 ≤ capuV J C step θ₀ ζ ωt eps η (e + 1) i := by
        rw [capuV_eq_emaSeq]
        exact emaSeq_nonneg hζ0 hζ1 le_rfl _ _
      exact (rmspropPenalty_le_div_sqrt hη hv heps).trans (le_max_right _ _)
    · exact ih

/-- When `√eps ≤ η i` (which holds for default `eps = 10^{-16}` whenever `η i ≥ 10^{-8}`),
`capuMu ... e i ≤ η i / √eps` for all epochs `e`. -/
theorem capuMu_le_of_sqrt_le {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (heps : 0 < eps) {i : ι} (hη : Real.sqrt eps ≤ η i) (e : ℕ) :
    capuMu J C step θ₀ ζ ωt eps η e i ≤ η i / Real.sqrt eps := by
  have h1 : 1 ≤ η i / Real.sqrt eps := (one_le_div (Real.sqrt_pos.mpr heps)).mpr hη
  have hbound : capuMu J C step θ₀ ζ ωt eps η e i ≤ max 1 (η i / Real.sqrt eps) :=
    capuMu_le_max J C step θ₀ hζ0 hζ1 heps ((Real.sqrt_pos.mpr heps).le.trans hη) e
  rwa [max_eq_right h1] at hbound

/-- **Unconditional convergence of CAPU penalty parameters**: since `capuMu ... · i` is
monotone non-decreasing and bounded above, it converges unconditionally to a finite limit
`μLim ∈ [1, max 1 (η i / √eps)]`. -/
theorem tendsto_capuMu {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (heps : 0 < eps) {i : ι} (hη : 0 ≤ η i) :
    ∃ μLim : ℝ,
      Tendsto (fun e ↦ capuMu J C step θ₀ ζ ωt eps η e i) atTop (𝓝 μLim) ∧
        1 ≤ μLim ∧ μLim ≤ max 1 (η i / Real.sqrt eps) := by
  let f := fun e ↦ capuMu J C step θ₀ ζ ωt eps η e i
  have hmono : Monotone f := capuMu_monotone J C step θ₀ ζ ωt eps η i
  have hbdd : BddAbove (Set.range f) :=
    ⟨max 1 (η i / Real.sqrt eps),
      by rintro _ ⟨e, rfl⟩; exact capuMu_le_max J C step θ₀ hζ0 hζ1 heps hη e⟩
  refine ⟨⨆ e, f e, tendsto_atTop_ciSup hmono hbdd, ?_, ?_⟩
  · exact (capuMu_ge_one J C step θ₀ ζ ωt eps η 0 i).trans (le_ciSup hbdd 0)
  · exact ciSup_le fun e ↦ capuMu_le_max J C step θ₀ hζ0 hζ1 heps hη e

/-- **Sharp asymptotic limit for CAPU penalty boundedness**:
if `0 ≤ ζ < 1`, `0 < eps`, `√eps ≤ η i`, the constraint vanishes `C i (capuTheta ... e) → 0`,
and infinitely many conditional update triggers occur, then `capuMu ... e i → η i / √eps`. -/
theorem tendsto_capuMu_of_tendsto_zero {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (heps : 0 < eps) {i : ι} (hη : Real.sqrt eps ≤ η i)
    (hc : Tendsto (fun e ↦ C i (capuTheta J C step θ₀ ζ ωt eps η e)) atTop (𝓝 0))
    (htrig : ∀ N : ℕ, ∃ e ≥ N, capuTriggered J C step θ₀ ζ ωt eps η e) :
    Tendsto (fun e ↦ capuMu J C step θ₀ ζ ωt eps η e i) atTop (𝓝 (η i / Real.sqrt eps)) := by
  have hv0 : Tendsto (fun e ↦ capuV J C step θ₀ ζ ωt eps η e i) atTop (𝓝 0) := by
    simp_rw [capuV_eq_emaSeq]
    exact tendsto_emaSeq_zero hζ0 hζ1 le_rfl hc
  have hrms : Tendsto
      (fun e ↦ rmspropPenalty (η i) (capuV J C step θ₀ ζ ωt eps η e i) eps)
      atTop (𝓝 (η i / Real.sqrt eps)) := by
    have hsqrt :
        Tendsto (fun e ↦ Real.sqrt (capuV J C step θ₀ ζ ωt eps η e i + eps))
          atTop (𝓝 (Real.sqrt (0 + eps))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (hv0.add_const eps)
    have hdiv : Tendsto
        (fun e ↦ η i / Real.sqrt (capuV J C step θ₀ ζ ωt eps η e i + eps))
        atTop (𝓝 (η i / Real.sqrt (0 + eps))) :=
      tendsto_const_nhds.div hsqrt (by simpa only [zero_add] using (Real.sqrt_pos.mpr heps).ne')
    simp only [zero_add] at hdiv
    simpa only [rmspropPenalty_def] using hdiv
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hrms) δ hδ
  obtain ⟨e₀, he₀_ge, he₀_trig⟩ := htrig N₁
  refine ⟨e₀ + 1, fun e he ↦ ?_⟩
  have hle_top : capuMu J C step θ₀ ζ ωt eps η e i ≤ η i / Real.sqrt eps :=
    capuMu_le_of_sqrt_le J C step θ₀ hζ0 hζ1.le heps hη e
  have hge_trigger :
      rmspropPenalty (η i) (capuV J C step θ₀ ζ ωt eps η (e₀ + 1) i) eps ≤
        capuMu J C step θ₀ ζ ωt eps η (e₀ + 1) i := by
    rw [capuMu_succ, ite_eq_left he₀_trig]
    exact le_max_right _ _
  have hmono : capuMu J C step θ₀ ζ ωt eps η (e₀ + 1) i ≤
      capuMu J C step θ₀ ζ ωt eps η e i :=
    capuMu_monotone J C step θ₀ ζ ωt eps η i he
  have hdist := hN₁ (e₀ + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at hdist
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- One-step bound on the CAPU Lagrange multiplier increment:
`|λ^{e+1}_i - λ^e_i| ≤ max 1 (η_i / √ε) * |C_i(θ^{e+1})|`. -/
theorem capuLambda_step_bound {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (heps : 0 < eps) {i : ι} (hη : 0 ≤ η i) (e : ℕ) :
    |capuLambda J C step θ₀ ζ ωt eps η (e + 1) i -
        capuLambda J C step θ₀ ζ ωt eps η e i| ≤
      max 1 (η i / Real.sqrt eps) * |C i (capuTheta J C step θ₀ ζ ωt eps η (e + 1))| := by
  rw [capuLambda_succ]
  split_ifs
  · rw [add_sub_cancel_left, abs_mul]
    have hμ0 : 0 ≤ capuMu J C step θ₀ ζ ωt eps η e i :=
      (by linarith [capuMu_ge_one J C step θ₀ ζ ωt eps η e i] :
        0 ≤ capuMu J C step θ₀ ζ ωt eps η e i)
    rw [abs_of_nonneg hμ0]
    exact mul_le_mul_of_nonneg_right
      (capuMu_le_max J C step θ₀ hζ0 hζ1 heps hη e) (abs_nonneg _)
  · rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (abs_nonneg _)

/-- **Repaired convergence of Lagrange multipliers in CAPU**: under `ζ ∈ [0, 1]`, `0 ≤ η i`, `0
< eps`, and absolute
summability `Summable (fun e ↦ |C i (capuTheta ... (e + 1))|)` of the constraint violations,
`capuLambda ... e i` converges to a finite limit `lamLim` with explicit tail bound
`|λ^e_i - lamLim| ≤ max 1 (η_i / √ε) * ∑' k, |C_i(θ^{e + k + 1})|`. -/
theorem tendsto_capuLambda_of_summable {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (heps : 0 < eps) {i : ι} (hη : 0 ≤ η i)
    (hsum : Summable (fun e ↦ |C i (capuTheta J C step θ₀ ζ ωt eps η (e + 1))|)) :
    ∃ lamLim : ℝ,
      Tendsto (fun e ↦ capuLambda J C step θ₀ ζ ωt eps η e i) atTop (𝓝 lamLim) ∧
        ∀ e : ℕ, |capuLambda J C step θ₀ ζ ωt eps η e i - lamLim| ≤
          max 1 (η i / Real.sqrt eps) *
            ∑' k : ℕ, |C i (capuTheta J C step θ₀ ζ ωt eps η (e + k + 1))| := by
  let M : ℝ := max 1 (η i / Real.sqrt eps)
  let d : ℕ → ℝ := fun k ↦
    capuLambda J C step θ₀ ζ ωt eps η (k + 1) i - capuLambda J C step θ₀ ζ ωt eps η k i
  have hd_bound : ∀ k : ℕ, ‖d k‖ ≤ M * |C i (capuTheta J C step θ₀ ζ ωt eps η (k + 1))| := by
    intro k
    simpa only [Real.norm_eq_abs, d, M] using
      capuLambda_step_bound J C step θ₀ hζ0 hζ1 heps hη k
  have hd_summable : Summable d := Summable.of_norm_bounded (hsum.mul_left M) hd_bound
  refine ⟨capuLambda J C step θ₀ ζ ωt eps η 0 i + ∑' k, d k, ?_, ?_⟩
  · have htend : Tendsto (fun n ↦ capuLambda J C step θ₀ ζ ωt eps η 0 i +
        ∑ k ∈ Finset.range n, d k) atTop
        (𝓝 (capuLambda J C step θ₀ ζ ωt eps η 0 i + ∑' k, d k)) :=
      tendsto_const_nhds.add hd_summable.hasSum.tendsto_sum_nat
    have heq : ∀ n, capuLambda J C step θ₀ ζ ωt eps η 0 i + ∑ k ∈ Finset.range n, d k =
        capuLambda J C step θ₀ ζ ωt eps η n i := by
      intro n
      have htel := Finset.sum_range_sub (fun k ↦ capuLambda J C step θ₀ ζ ωt eps η k i) n
      change ∑ k ∈ Finset.range n, d k =
        capuLambda J C step θ₀ ζ ωt eps η n i - capuLambda J C step θ₀ ζ ωt eps η 0 i at htel
      linarith
    simpa only [heq] using htend
  · intro e
    have htel : ∑ k ∈ Finset.range e, d k =
        capuLambda J C step θ₀ ζ ωt eps η e i - capuLambda J C step θ₀ ζ ωt eps η 0 i :=
      Finset.sum_range_sub (fun k ↦ capuLambda J C step θ₀ ζ ωt eps η k i) e
    have hsplit : ∑' k, d k = (∑ k ∈ Finset.range e, d k) + ∑' k, d (e + k) := by
      have hs := hd_summable.sum_add_tsum_nat_add e
      simpa only [Nat.add_comm e] using hs.symm
    have hdiff : capuLambda J C step θ₀ ζ ωt eps η e i -
        (capuLambda J C step θ₀ ζ ωt eps η 0 i + ∑' k, d k) = -(∑' k, d (e + k)) := by
      linarith
    rw [hdiff, abs_neg]
    have hd_shift : Summable (fun k ↦ d (e + k)) := by
      simpa only [Nat.add_comm e] using (summable_nat_add_iff e).mpr hd_summable
    have hsum_shift :
        Summable (fun k ↦ M * |C i (capuTheta J C step θ₀ ζ ωt eps η (e + k + 1))|) := by
      simpa only [Nat.add_comm e] using (summable_nat_add_iff e).mpr (hsum.mul_left M)
    have hnorm_shift : Summable (fun k ↦ ‖d (e + k)‖) := hd_shift.norm
    have h1 : |∑' k, d (e + k)| ≤ ∑' k, ‖d (e + k)‖ := norm_tsum_le_tsum_norm hnorm_shift
    have h2 : ∑' k, ‖d (e + k)‖ ≤
        ∑' k, M * |C i (capuTheta J C step θ₀ ζ ωt eps η (e + k + 1))| :=
      hnorm_shift.tsum_le_tsum (fun k ↦ hd_bound (e + k)) hsum_shift
    have h3 : ∑' k, M * |C i (capuTheta J C step θ₀ ζ ωt eps η (e + k + 1))| =
        M * ∑' k, |C i (capuTheta J C step θ₀ ζ ωt eps η (e + k + 1))| := tsum_mul_left
    exact h1.trans (h2.trans_eq h3)

/-- Corollary of CAPU Lagrange-multiplier convergence under geometric constraint decay
`|C i (capuTheta ... (e + 1))| ≤ A * r ^ e` (`0 ≤ r < 1`): `capuLambda ... e i` converges
to a finite limit. -/
theorem tendsto_capuLambda_of_geometric_decay {ζ ωt eps : ℝ} {η : ι → ℝ} (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (heps : 0 < eps) {i : ι} (hη : 0 ≤ η i) {A r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hdecay : ∀ e : ℕ, |C i (capuTheta J C step θ₀ ζ ωt eps η (e + 1))| ≤ A * r ^ e) :
    ∃ lamLim : ℝ,
      Tendsto (fun e ↦ capuLambda J C step θ₀ ζ ωt eps η e i) atTop (𝓝 lamLim) := by
  have hsum : Summable (fun e ↦ |C i (capuTheta J C step θ₀ ζ ωt eps η (e + 1))|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdecay ?_
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left A
  obtain ⟨lamLim, hlim, _⟩ :=
    tendsto_capuLambda_of_summable J C step θ₀ hζ0 hζ1 heps hη hsum
  exact ⟨lamLim, hlim⟩

end BoundednessAndConvergence

section IntendedDomainWitness

/-- Smooth quadratic objective `(x - 1)^2 + (y - 1)^2` on `ℝ × ℝ` for the two-constraint CAPU
intended-domain witness. -/
def witnessQuadraticObj : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 1) ^ 2 + (p.2 - 1) ^ 2

/-- Two heterogeneous equality constraints `x = 0` and `y^2 = 0` on `ℝ × ℝ`. -/
def witnessMixedConstraint : Fin 2 → ℝ × ℝ → ℝ
  | 0, p => p.1
  | 1, p => p.2 ^ 2

/-- Contractive primal trajectory map `(x, y) ↦ (x / 2, y / 2)` for the CAPU witness. -/
noncomputable def witnessHalvingStep : ℝ × ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ × ℝ :=
  fun p _ _ ↦ (p.1 / 2, p.2 / 2)

/-- Distinct constraint-specific penalty scaling factors `(η_0, η_1) = (0.01, 1)` matching the
paper's heterogeneous Adam/L-BFGS scale settings. -/
noncomputable def witnessMixedEta : Fin 2 → ℝ
  | 0 => 1 / 100
  | 1 => 1

/-- **Joint intended-domain non-vacuity witness** for PECANN-CAPU:
on the smooth two-constraint nonlinear program `min (x - 1)^2 + (y - 1)^2` s.t. `x = 0` and
`y^2 = 0` over `ℝ × ℝ` (uniquely minimized at the feasible point `(0, 0)`), with default CAPU
hyperparameters and distinct scaling factors `η = (0.01, 1)` along `θ^e = ((1/2)^e, (1/2)^e)`:
- `(0, 0)` is feasible and globally minimal for
  `eqConstrainedProgram witnessQuadraticObj witnessMixedConstraint`;
- both constraints are absolutely summable along `capuTheta`;
- the CAPU conditional trigger fires for all sufficiently large epochs;
- the two penalty parameters converge to distinct exact limits `10^6` and `10^8`;
- both Lagrange multipliers converge to finite limits;
- the augmented Lagrangian loss denominator in `capuTriggered` stays strictly positive at every
  epoch `e + 1`. -/
theorem capu_intended_domain_two_constraint_witness :
    (eqConstrainedProgram witnessQuadraticObj witnessMixedConstraint).IsFeasible (0, 0) ∧
      (∀ z : ℝ × ℝ,
        (eqConstrainedProgram witnessQuadraticObj witnessMixedConstraint).IsFeasible z →
        witnessQuadraticObj (0, 0) ≤ witnessQuadraticObj z) ∧
      (∀ e : ℕ, capuTheta witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e =
        ((1 / 2 : ℝ) ^ e, (1 / 2 : ℝ) ^ e)) ∧
      (∀ i : Fin 2, Summable fun e ↦ |witnessMixedConstraint i (capuTheta witnessQuadraticObj
        witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps witnessMixedEta e)|) ∧
      (∃ N : ℕ, ∀ e ≥ N, capuTriggered witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
        (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e) ∧
      Tendsto (fun e ↦ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 0) atTop
        (𝓝 ((10 : ℝ) ^ (6 : ℕ))) ∧
      Tendsto (fun e ↦ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 1) atTop
        (𝓝 ((10 : ℝ) ^ (8 : ℕ))) ∧
      (∀ i : Fin 2, ∃ lamLim : ℝ,
        Tendsto (fun e ↦ capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
          (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i) atTop
          (𝓝 lamLim)) ∧
      (∀ e : ℕ, 0 < heteroAugLagrangian witnessQuadraticObj witnessMixedConstraint
        (capuTheta witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta (e + 1))
        (capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e)
        (capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e)) := by
  have heps : (0 : ℝ) < capuDefaultEps := by rw [capuDefaultEps_def]; positivity
  have hζ0 : 0 ≤ capuDefaultZeta := by rw [capuDefaultZeta_def]; norm_num
  have hζlt : capuDefaultZeta < 1 := by rw [capuDefaultZeta_def]; norm_num
  have hζ1 : capuDefaultZeta ≤ 1 := hζlt.le
  have hrt : Real.sqrt capuDefaultEps = (10 : ℝ) ^ (-8 : ℤ) := by
    rw [capuDefaultEps_def, show (10 : ℝ) ^ (-16 : ℤ) = ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hfeas : (eqConstrainedProgram witnessQuadraticObj witnessMixedConstraint).IsFeasible
      (0, 0) := by
    rw [isFeasible_eqConstrainedProgram_iff]
    intro i
    fin_cases i <;> simp [witnessMixedConstraint]
  have hmin : ∀ z : ℝ × ℝ,
      (eqConstrainedProgram witnessQuadraticObj witnessMixedConstraint).IsFeasible z →
      witnessQuadraticObj (0, 0) ≤ witnessQuadraticObj z := by
    intro z hz
    have hz' := (isFeasible_eqConstrainedProgram_iff _ _ _).mp hz
    have hz0 : z.1 = 0 := by simpa [witnessMixedConstraint] using hz' 0
    have hz1 : z.2 ^ 2 = 0 := by simpa [witnessMixedConstraint] using hz' 1
    have hz2 : z.2 = 0 := sq_eq_zero_iff.mp hz1
    simp [witnessQuadraticObj, hz0, hz2]
  have hθ : ∀ e : ℕ, capuTheta witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
      capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e =
      ((1 / 2 : ℝ) ^ e, (1 / 2 : ℝ) ^ e) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [capuTheta_succ, ih]
      dsimp only [witnessHalvingStep]
      ext <;> simp [pow_succ, div_eq_mul_inv]
  have hhalf_tend : Tendsto (fun e : ℕ ↦ (1 / 2 : ℝ) ^ e) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hC_decay : ∀ (i : Fin 2) (e : ℕ),
      |witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
        witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
        witnessMixedEta (e + 1))| ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ e := by
    intro i e
    rw [hθ (e + 1)]
    fin_cases i
    · dsimp [witnessMixedConstraint]
      rw [abs_of_nonneg (by positivity), pow_succ']
    · dsimp [witnessMixedConstraint]
      rw [abs_of_nonneg (by positivity)]
      have hsq_le : ((1 / 2 : ℝ) ^ (e + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ (e + 1) := by
        rw [sq]
        exact mul_le_of_le_one_left (pow_nonneg (by norm_num) _)
          (pow_le_one₀ (by norm_num) (by norm_num))
      exact hsq_le.trans_eq (pow_succ' (1 / 2 : ℝ) e)
  have hC_zero : ∀ i : Fin 2,
      Tendsto (fun e ↦ witnessMixedConstraint i (capuTheta witnessQuadraticObj
        witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps witnessMixedEta e)) atTop (𝓝 0) := by
    intro i
    have heq : (fun e ↦ witnessMixedConstraint i (capuTheta witnessQuadraticObj
        witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps witnessMixedEta e)) =
        fun e ↦ if i = 0 then (1 / 2 : ℝ) ^ e else ((1 / 2 : ℝ) ^ e) ^ 2 := by
      ext e
      rw [hθ e]
      fin_cases i <;> simp [witnessMixedConstraint]
    rw [heq]
    split_ifs
    · exact hhalf_tend
    · simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hhalf_tend.pow 2
  have hC_summable : ∀ i : Fin 2,
      Summable fun e ↦ |witnessMixedConstraint i (capuTheta witnessQuadraticObj
        witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps witnessMixedEta e)| := by
    intro i
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hC_decay i) ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  have hη_ge : ∀ i : Fin 2, Real.sqrt capuDefaultEps ≤ witnessMixedEta i := by
    intro i
    rw [hrt]
    fin_cases i <;> simp [witnessMixedEta] <;> norm_num
  have hlam : ∀ i : Fin 2, ∃ lamLim : ℝ,
      Tendsto (fun e ↦ capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
        (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i) atTop
        (𝓝 lamLim) := by
    intro i
    exact tendsto_capuLambda_of_geometric_decay witnessQuadraticObj witnessMixedConstraint
      witnessHalvingStep (1, 1) hζ0 hζ1 heps ((Real.sqrt_pos.mpr heps).le.trans (hη_ge i))
      (by norm_num) (by norm_num) (hC_decay i)
  choose lamLim hlamLim using hlam
  let LSeq : ℕ → ℝ := fun e ↦
    heteroAugLagrangian witnessQuadraticObj witnessMixedConstraint
      (capuTheta witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta (e + 1))
      (capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e)
      (capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e)
  have hC_shift_zero : ∀ i : Fin 2,
      Tendsto (fun e ↦ witnessMixedConstraint i (capuTheta witnessQuadraticObj
        witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps witnessMixedEta (e + 1))) atTop (𝓝 0) :=
    fun i ↦ (hC_zero i).comp (tendsto_add_atTop_nat 1)
  have hL_tend : Tendsto LSeq atTop (𝓝 2) := by
    have hJ_tend : Tendsto (fun e ↦ witnessQuadraticObj (capuTheta witnessQuadraticObj
        witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
        capuDefaultEps witnessMixedEta (e + 1))) atTop (𝓝 2) := by
      have heq : (fun e ↦ witnessQuadraticObj (capuTheta witnessQuadraticObj
          witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
          capuDefaultEps witnessMixedEta (e + 1))) =
          fun e ↦ ((1 / 2 : ℝ) ^ (e + 1) - 1) ^ 2 + ((1 / 2 : ℝ) ^ (e + 1) - 1) ^ 2 := by
        ext e
        rw [hθ (e + 1)]
        rfl
      rw [heq]
      have h1 : Tendsto (fun e ↦ ((1 / 2 : ℝ) ^ (e + 1) - 1) ^ 2) atTop (𝓝 1) := by
        have ht : Tendsto (fun e ↦ (1 / 2 : ℝ) ^ (e + 1) - 1) atTop (𝓝 (-1)) := by
          simpa only [Function.comp_apply, zero_sub] using
            (hhalf_tend.comp (tendsto_add_atTop_nat 1)).sub_const 1
        simpa only [neg_sq, one_pow] using ht.pow 2
      simpa only [one_add_one_eq_two] using h1.add h1
    have hlin_tend : Tendsto (fun e ↦ ∑ i : Fin 2,
        capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i *
        witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
          witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
          witnessMixedEta (e + 1))) atTop (𝓝 0) := by
      have hterm : ∀ i : Fin 2, Tendsto (fun e ↦
          capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i *
          witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
            witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
            witnessMixedEta (e + 1))) atTop (𝓝 0) := by
        intro i
        simpa only [mul_zero] using (hlamLim i).mul (hC_shift_zero i)
      simp_rw [Fin.sum_univ_two]
      simpa only [add_zero] using (hterm 0).add (hterm 1)
    have hquad_tend : Tendsto (fun e ↦ (1 / 2 : ℝ) * ∑ i : Fin 2,
        capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
          capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i *
        witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
          witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
          witnessMixedEta (e + 1)) ^ 2) atTop (𝓝 0) := by
      have hterm : ∀ i : Fin 2, Tendsto (fun e ↦
          capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i *
          witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
            witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
            witnessMixedEta (e + 1)) ^ 2) atTop (𝓝 0) := by
        intro i
        have hμ_le : ∀ e : ℕ, capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
            (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i ≤
            (10 : ℝ) ^ (8 : ℕ) := by
          intro e
          have hb : capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
              capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i ≤
              witnessMixedEta i / Real.sqrt capuDefaultEps :=
            capuMu_le_of_sqrt_le witnessQuadraticObj witnessMixedConstraint
              witnessHalvingStep (1, 1) hζ0 hζ1 heps (hη_ge i) e
          have hη_le : witnessMixedEta i / Real.sqrt capuDefaultEps ≤ (10 : ℝ) ^ (8 : ℕ) := by
            rw [hrt]
            fin_cases i <;> dsimp only [witnessMixedEta] <;> norm_num
          exact hb.trans hη_le
        have hup : Tendsto (fun e ↦ (10 : ℝ) ^ (8 : ℕ) *
            witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
              witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
              witnessMixedEta (e + 1)) ^ 2) atTop (𝓝 0) := by
          simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
            tendsto_const_nhds.mul ((hC_shift_zero i).pow 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
        · intro e
          have hμ0 : 0 ≤ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
              capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i :=
            zero_le_one.trans (capuMu_ge_one witnessQuadraticObj witnessMixedConstraint
              witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
              witnessMixedEta e i)
          exact mul_nonneg hμ0 (sq_nonneg _)
        · intro e
          exact mul_le_mul_of_nonneg_right (hμ_le e) (sq_nonneg _)
      simp_rw [Fin.sum_univ_two]
      simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul ((hterm 0).add (hterm 1))
    have hL_eq : LSeq = fun e ↦
        witnessQuadraticObj (capuTheta witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
          (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta (e + 1)) +
        (∑ i : Fin 2, capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
          (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i *
          witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
            witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
            witnessMixedEta (e + 1))) +
        (1 / 2 : ℝ) * ∑ i : Fin 2,
          capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i *
          witnessMixedConstraint i (capuTheta witnessQuadraticObj witnessMixedConstraint
            witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
            witnessMixedEta (e + 1)) ^ 2 := by
      ext e
      simp only [LSeq, heteroAugLagrangian_def]
    rw [hL_eq]
    simpa only [add_zero] using (hJ_tend.add hlin_tend).add hquad_tend
  have hratio : Tendsto (fun k ↦ LSeq (k + 1) / LSeq k) atTop (𝓝 1) := by
    have hnum : Tendsto (fun k ↦ LSeq (k + 1)) atTop (𝓝 2) :=
      hL_tend.comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto (fun k ↦ LSeq (k + 1) / LSeq k) atTop (𝓝 (2 / 2)) :=
      hnum.div hL_tend (by norm_num)
    simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hdiv
  have htrig_ev : ∃ N : ℕ, ∀ e ≥ N, capuTriggered witnessQuadraticObj witnessMixedConstraint
      witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
      witnessMixedEta e := by
    have hev_pos : ∀ᶠ k in atTop, 0 < LSeq k :=
      (tendsto_order.1 hL_tend).1 0 (by norm_num)
    have hev_rat : ∀ᶠ k in atTop, capuDefaultOmegaT < LSeq (k + 1) / LSeq k :=
      (tendsto_order.1 hratio).1 capuDefaultOmegaT (by rw [capuDefaultOmegaT_def]; norm_num)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hev_pos.and hev_rat)
    refine ⟨M + 1, fun e he ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    have hkm : M ≤ M + k := Nat.le_add_right M k
    rw [show M + 1 + k = (M + k) + 1 by omega, capuTriggered_succ]
    exact ⟨(hM (M + k) hkm).1, (hM (M + k) hkm).2.le⟩
  have htrig_inf : ∀ N : ℕ, ∃ e ≥ N, capuTriggered witnessQuadraticObj witnessMixedConstraint
      witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
      witnessMixedEta e := by
    obtain ⟨N₀, hN₀⟩ := htrig_ev
    intro N
    exact ⟨max N N₀, le_max_left _ _, hN₀ (max N N₀) (le_max_right _ _)⟩
  have hμ0 : Tendsto (fun e ↦ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
      (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 0) atTop
      (𝓝 ((10 : ℝ) ^ (6 : ℕ))) := by
    have hraw := tendsto_capuMu_of_tendsto_zero witnessQuadraticObj witnessMixedConstraint
      witnessHalvingStep (1, 1) hζ0 hζlt heps (hη_ge 0) (hC_zero 0) htrig_inf
    have hval : witnessMixedEta 0 / Real.sqrt capuDefaultEps = (10 : ℝ) ^ (6 : ℕ) := by
      rw [hrt]; dsimp only [witnessMixedEta]; norm_num
    rwa [hval] at hraw
  have hμ1 : Tendsto (fun e ↦ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep
      (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 1) atTop
      (𝓝 ((10 : ℝ) ^ (8 : ℕ))) := by
    have hraw := tendsto_capuMu_of_tendsto_zero witnessQuadraticObj witnessMixedConstraint
      witnessHalvingStep (1, 1) hζ0 hζlt heps (hη_ge 1) (hC_zero 1) htrig_inf
    have hval : witnessMixedEta 1 / Real.sqrt capuDefaultEps = (10 : ℝ) ^ (8 : ℕ) := by
      rw [hrt]; dsimp only [witnessMixedEta]; norm_num
    rwa [hval] at hraw
  have hlam_ge1 : ∀ (i : Fin 2) (e : ℕ), 1 ≤ capuLambda witnessQuadraticObj witnessMixedConstraint
      witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta
      e i := by
    intro i e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [capuLambda_succ]
      split_ifs
      · have hμ0' : 0 ≤ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
            capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e i :=
          zero_le_one.trans (capuMu_ge_one witnessQuadraticObj witnessMixedConstraint
            witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
            witnessMixedEta e i)
        have hC0' : 0 ≤ witnessMixedConstraint i (capuTheta witnessQuadraticObj
            witnessMixedConstraint witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT
            capuDefaultEps witnessMixedEta (e + 1)) := by
          rw [hθ (e + 1)]
          fin_cases i <;> dsimp [witnessMixedConstraint] <;> positivity
        nlinarith
      · exact ih
  have hL_pos : ∀ e : ℕ, 0 < heteroAugLagrangian witnessQuadraticObj witnessMixedConstraint
      (capuTheta witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta (e + 1))
      (capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e)
      (capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e) := by
    intro e
    simp only [heteroAugLagrangian_def, Fin.sum_univ_two, witnessQuadraticObj,
      witnessMixedConstraint, hθ (e + 1)]
    have hpow_le : (1 / 2 : ℝ) ^ (e + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hobj_pos :
        0 < ((1 / 2 : ℝ) ^ (e + 1) - 1) ^ 2 + ((1 / 2 : ℝ) ^ (e + 1) - 1) ^ 2 := by
      nlinarith
    have hlam0 : 0 ≤ capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 0 :=
      zero_le_one.trans (hlam_ge1 0 e)
    have hlam1 : 0 ≤ capuLambda witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 1 :=
      zero_le_one.trans (hlam_ge1 1 e)
    have hμ0' : 0 ≤ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 0 :=
      zero_le_one.trans (capuMu_ge_one witnessQuadraticObj witnessMixedConstraint
        witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
        witnessMixedEta e 0)
    have hμ1' : 0 ≤ capuMu witnessQuadraticObj witnessMixedConstraint witnessHalvingStep (1, 1)
        capuDefaultZeta capuDefaultOmegaT capuDefaultEps witnessMixedEta e 1 :=
      zero_le_one.trans (capuMu_ge_one witnessQuadraticObj witnessMixedConstraint
        witnessHalvingStep (1, 1) capuDefaultZeta capuDefaultOmegaT capuDefaultEps
        witnessMixedEta e 1)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (e + 1) := by positivity
    nlinarith [mul_nonneg hlam0 hpow_pos.le, mul_nonneg hlam1 (sq_nonneg ((1 / 2 : ℝ) ^ (e + 1))),
      mul_nonneg hμ0' (sq_nonneg ((1 / 2 : ℝ) ^ (e + 1))),
      mul_nonneg hμ1' (sq_nonneg (((1 / 2 : ℝ) ^ (e + 1)) ^ 2))]
  exact ⟨hfeas, hmin, hθ, hC_summable, htrig_ev, hμ0, hμ1,
    fun i ↦ ⟨lamLim i, hlamLim i⟩, hL_pos⟩

end IntendedDomainWitness

end Papers.arxiv_2508_15695
