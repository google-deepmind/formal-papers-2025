module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_12531.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Interacting Birth-Death-Migration Processes, Moments, and Independent Differences

Formalizes the introduction of Section 3 (state equations, probability generating function PDE,
and first-order moments) of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531v1`).

## Main declarations

- `bdmStateRHS`, `IsBirthDeathMigrationProcess`, `bdmGen`, `bdmPGF`,
  `IsBirthDeathMigrationProcess.hasDerivWithinAt_bdmPGF_of_ae_add_le`,
  `IsBirthDeathMigrationProcess.hasDerivWithinAt_bdmPGF_of_tail_le`
- `bdmL`, `bdmM`, `bdmR`, `bdmMean₁`, `bdmMean₂`, `bdmMean₁_def`, `bdmMean₂_def`,
  `eq_bdmMean_of_hasDerivWithinAt`,
  `IsBirthDeathMigrationProcess.expectation_eq_bdmMean_of_ae_add_le`,
  `IsBirthDeathMigrationProcess.expectation_eq_bdmMean_of_tail_le`,
  `hasDerivWithinAt_deriv_pgf_one`, `bdmMean₁_zero_migration`

## Source correspondence

- Equations `(3.1)`–`(3.3)`, `CinqueOrsingher_InteractingPointProcesses_03.tex` lines 455–494.
- Proposition 3.1 `(3.4)`–`(3.5)`, lines 497–520.

## Formalization Notes

- Line 457 (`arXiv:2510.12531v1`) assumes independent increments alongside linear rates `(3.1)`;
  `IsBirthDeathMigrationProcess` formalizes `(3.2)` without imposing independent increments.
- Line 519 (`arXiv:2510.12531v1`) omits the initial factor $n_1$ at $\eta_1 = \eta_2 = 0$;
  `bdmMean₁_zero_migration` proves $n_1 e^{(\lambda_1 - \mu_1)t}$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. State Equations, Discrete Generator, and Joint PGF PDE -/

/-- Right-hand side of the Kolmogorov forward state equation for a two-population
birth-death-migration process with birth rates `lam₁, lam₂`, death rates `mu₁, mu₂`, and migration
rates `eta₁` ($1 \to 2$) and `eta₂` ($2 \to 1$). -/
def bdmStateRHS (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ) (p : ℝ → ℕ → ℕ → ℝ) (t : ℝ) (h k : ℕ) : ℝ :=
  -((lam₁ t + mu₁ t + eta₁ t) * (h : ℝ) + (lam₂ t + mu₂ t + eta₂ t) * (k : ℝ)) * p t h k +
    (if h = 0 then 0 else lam₁ t * ((h - 1 : ℕ) : ℝ) * p t (h - 1) k) +
    (if k = 0 then 0 else lam₂ t * ((k - 1 : ℕ) : ℝ) * p t h (k - 1)) +
    mu₁ t * ((h + 1 : ℕ) : ℝ) * p t (h + 1) k + mu₂ t * ((k + 1 : ℕ) : ℝ) * p t h (k + 1) +
    (if k = 0 then 0 else eta₁ t * ((h + 1 : ℕ) : ℝ) * p t (h + 1) (k - 1)) +
    (if h = 0 then 0 else eta₂ t * ((k + 1 : ℕ) : ℝ) * p t (h - 1) (k + 1))

/-- Definitional unfolding of `bdmStateRHS`. -/
lemma bdmStateRHS_def (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ) (p : ℝ → ℕ → ℕ → ℝ) (t : ℝ) (h k : ℕ) :
    bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ p t h k =
      -((lam₁ t + mu₁ t + eta₁ t) * (h : ℝ) + (lam₂ t + mu₂ t + eta₂ t) * (k : ℝ)) * p t h k +
        (if h = 0 then 0 else lam₁ t * ((h - 1 : ℕ) : ℝ) * p t (h - 1) k) +
        (if k = 0 then 0 else lam₂ t * ((k - 1 : ℕ) : ℝ) * p t h (k - 1)) +
        mu₁ t * ((h + 1 : ℕ) : ℝ) * p t (h + 1) k + mu₂ t * ((k + 1 : ℕ) : ℝ) * p t h (k + 1) +
        (if k = 0 then 0 else eta₁ t * ((h + 1 : ℕ) : ℝ) * p t (h + 1) (k - 1)) +
        (if h = 0 then 0 else eta₂ t * ((k + 1 : ℕ) : ℝ) * p t (h - 1) (k + 1)) := by rfl

/-- A two-population **birth-death-migration process** on $(\Omega, P)$ starting almost surely at
$(n_1, n_2) \in \mathbb{N}^2$, whose state probabilities $p_{h,k}(t) = P(N_1(t)=h, N_2(t)=k)$
satisfy the forward differential system on $[0, \infty)$. -/
def IsBirthDeathMigrationProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N₁ N₂ : ℝ → Ω → ℕ) (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N₁ t) ∧ Measurable (N₂ t)) ∧
    (∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂) ∧
    ∀ (h k : ℕ) ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
        (bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
          (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t h k) (Ici 0) t

/-- Definitional characterization of `IsBirthDeathMigrationProcess`. -/
theorem isBirthDeathMigrationProcess_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N₁ N₂ : ℝ → Ω → ℕ) (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ) :
    IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ↔
      IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N₁ t) ∧ Measurable (N₂ t)) ∧
        (∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂) ∧
        ∀ (h k : ℕ) ⦃t : ℝ⦄, 0 ≤ t →
          HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
            (bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
              (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t h k) (Ici 0) t := by rfl

section BDMProcessAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
  {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}

/-- Probability-measure projection from `IsBirthDeathMigrationProcess`. -/
theorem IsBirthDeathMigrationProcess.isProbabilityMeasure
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂) :
    IsProbabilityMeasure P := hP.1

/-- Coordinate measurability for `t ≥ 0` from `IsBirthDeathMigrationProcess`. -/
theorem IsBirthDeathMigrationProcess.measurable_eval
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    {t : ℝ} (ht : 0 ≤ t) : Measurable (N₁ t) ∧ Measurable (N₂ t) := hP.2.1 ht

/-- Almost-sure initial state `(n₁, n₂)` at `t = 0`. -/
theorem IsBirthDeathMigrationProcess.ae_zero
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂) :
    ∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂ := hP.2.2.1

/-- State-probability derivative within `[0, ∞)` at `t ≥ 0`. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_prob
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    (h k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
      (bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
        (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t h k) (Ici 0) t :=
  hP.2.2.2 h k ht

/-- Two-sided derivative of the state probabilities on `(0, ∞)`. -/
theorem IsBirthDeathMigrationProcess.hasDerivAt_prob
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    (h k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
      (bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
        (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t h k) t :=
  (hP.hasDerivWithinAt_prob h k ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Initial state-probability distribution $p_{h,k}(0) = \delta_{(h,k),(n_1,n_2)}$. -/
theorem IsBirthDeathMigrationProcess.prob_zero
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂) (h k : ℕ) :
    P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = if h = n₁ ∧ k = n₂ then 1 else 0 := by
  have := hP.isProbabilityMeasure
  have hae : ({ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} : Set Ω) =ᵐ[P] {ω | h = n₁ ∧ k = n₂} := by
    filter_upwards [hP.ae_zero] with ω hω; simp [hω.1, hω.2, eq_comm]
  rw [measureReal_congr hae]; split_ifs with hkn
  · simp [hkn]
  · rw [show ({ω : Ω | h = n₁ ∧ k = n₂} : Set Ω) = ∅ by ext ω; simp [hkn], measureReal_empty]

end BDMProcessAPI

/-- Discrete backward generator associated with a birth-death-migration process on test functions
`φ : ℕ → ℕ → ℝ`. -/
def bdmGen (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (φ : ℕ → ℕ → ℝ) (h k : ℕ) : ℝ :=
  lam₁ * (h : ℝ) * (φ (h + 1) k - φ h k) + lam₂ * (k : ℝ) * (φ h (k + 1) - φ h k) +
    mu₁ * (h : ℝ) * (φ (h - 1) k - φ h k) + mu₂ * (k : ℝ) * (φ h (k - 1) - φ h k) +
    eta₁ * (h : ℝ) * (φ (h - 1) (k + 1) - φ h k) + eta₂ * (k : ℝ) * (φ (h + 1) (k - 1) - φ h k)

/-- Definitional unfolding of `bdmGen`. -/
lemma bdmGen_def (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (φ : ℕ → ℕ → ℝ) (h k : ℕ) :
    bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ φ h k =
      lam₁ * (h : ℝ) * (φ (h + 1) k - φ h k) + lam₂ * (k : ℝ) * (φ h (k + 1) - φ h k) +
        mu₁ * (h : ℝ) * (φ (h - 1) k - φ h k) + mu₂ * (k : ℝ) * (φ h (k - 1) - φ h k) +
        eta₁ * (h : ℝ) * (φ (h - 1) (k + 1) - φ h k) +
        eta₂ * (k : ℝ) * (φ (h + 1) (k - 1) - φ h k) := by rfl

/-- Joint probability generating function $G(t, u, v) = \mathbb{E}[u^{N_1(t)} v^{N_2(t)}]$ of a
two-population process. -/
def bdmPGF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ) (t u v : ℝ) : ℝ :=
  ∫ ω, u ^ N₁ t ω * v ^ N₂ t ω ∂P

/-- Definitional unfolding of `bdmPGF`. -/
lemma bdmPGF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ) (t u v : ℝ) :
    bdmPGF P N₁ N₂ t u v = ∫ ω, u ^ N₁ t ω * v ^ N₂ t ω ∂P := by rfl

/-- Initial condition $G(0, u, v) = u^{n_1} v^{n_2}$ of `bdmPGF`. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂) (u v : ℝ) :
    bdmPGF P N₁ N₂ 0 u v = u ^ n₁ * v ^ n₂ := by
  have := hP.isProbabilityMeasure; rw [bdmPGF_def]
  have hae : (fun ω ↦ u ^ N₁ 0 ω * v ^ N₂ 0 ω) =ᵐ[P] fun _ ↦ u ^ n₁ * v ^ n₂ := by
    filter_upwards [hP.ae_zero] with ω hω; rw [hω.1, hω.2]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

section Section1Helpers

private def bdmSideRHS (lam mu eta : ℝ) (q : ℕ → ℕ → ℝ) (h k : ℕ) : ℝ :=
  -(lam + mu + eta) * (h : ℝ) * q h k +
    (if h = 0 then 0 else lam * ((h - 1 : ℕ) : ℝ) * q (h - 1) k) +
    mu * ((h + 1 : ℕ) : ℝ) * q (h + 1) k +
    (if k = 0 then 0 else eta * ((h + 1 : ℕ) : ℝ) * q (h + 1) (k - 1))

private def bdmSideGen (lam mu eta : ℝ) (φ : ℕ → ℕ → ℝ) (h k : ℕ) : ℝ :=
  lam * (h : ℝ) * (φ (h + 1) k - φ h k) + mu * (h : ℝ) * (φ (h - 1) k - φ h k) +
    eta * (h : ℝ) * (φ (h - 1) (k + 1) - φ h k)

private lemma bdmStateRHS_eq_add_side (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ)
    (p : ℝ → ℕ → ℕ → ℝ) (t : ℝ) (h k : ℕ) :
    bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ p t h k =
      bdmSideRHS (lam₁ t) (mu₁ t) (eta₁ t) (p t) h k +
        bdmSideRHS (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap (p t)) k h := by
  rw [bdmStateRHS_def]; dsimp [bdmSideRHS, Function.swap]; ring

private lemma bdmGen_eq_add_side (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (φ : ℕ → ℕ → ℝ) (h k : ℕ) :
    bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ φ h k =
      bdmSideGen lam₁ mu₁ eta₁ φ h k + bdmSideGen lam₂ mu₂ eta₂ (Function.swap φ) k h := by
  rw [bdmGen_def]; dsimp [bdmSideGen, Function.swap]; ring

private lemma hasDerivWithinAt_tsum_of_convex {ι : Type*} {S : Set ℝ} (hS : Convex ℝ S)
    {g g' : ι → ℝ → ℝ} {B : ι → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ S) (hB : Summable B)
    (hg0 : Summable fun i ↦ g i x₀) (hgd : ∀ i, ∀ x ∈ S, HasDerivWithinAt (g i) (g' i x) S x)
    (hgb : ∀ i, ∀ x ∈ S, |g' i x| ≤ B i) :
    HasDerivWithinAt (fun x ↦ ∑' i, g i x) (∑' i, g' i x₀) S x₀ := by
  have hB_nn : ∀ i, 0 ≤ B i := fun i ↦ (abs_nonneg _).trans (hgb i x₀ hx₀)
  have hlip : ∀ i, ∀ x ∈ S, ‖g i x - g i x₀‖ ≤ B i * ‖x - x₀‖ := fun i x hx ↦
    hS.norm_image_sub_le_of_norm_hasDerivWithin_le (hgd i)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hgb i y hy) hx₀ hx
  have hsum_x : ∀ x ∈ S, Summable fun i ↦ g i x := fun x hx ↦ by
    simpa only [sub_add_cancel] using
      ((hB.mul_right ‖x - x₀‖).of_norm_bounded fun i ↦ hlip i x hx).add hg0
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_tsum_of_dominated_convergence hB
    (fun i ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hgd i x₀ hx₀)) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx i; rw [slope_def_field, norm_div]
    rcases eq_or_lt_of_le (norm_nonneg (x - x₀)) with h0 | hpos
    · simp [← h0, hB_nn i]
    · exact (div_le_iff₀ hpos).mpr (hlip i x hx.1)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [slope_def_field, ((hsum_x x hx.1).tsum_sub hg0).symm, tsum_div_const]

private lemma summable_prod_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (p.2 : ℝ) + 1) ^ d * r ^ (p.1 + p.2) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * r ^ n := by
    have hbin : ∀ n : ℕ, ((n : ℝ) + 1) ^ d * r ^ n =
        ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * ((n : ℝ) ^ j * r ^ n) := fun n ↦ by
      rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hbin]
    exact summable_sum fun j _ ↦ (summable_pow_mul_geometric_of_norm_lt_one j hnorm).mul_left _
  refine (h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun p ↦ ?_
  have hle : (p.1 : ℝ) + (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by
    nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1), (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
  have hrp : r ^ p.1 * r ^ p.2 = r ^ (p.1 + p.2) := (pow_add r p.1 p.2).symm
  calc ((p.1 : ℝ) + (p.2 : ℝ) + 1) ^ d * r ^ (p.1 + p.2)
      ≤ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ d * (r ^ p.1 * r ^ p.2) := by
        rw [hrp]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle d)
          (by positivity)
    _ = ((p.1 : ℝ) + 1) ^ d * r ^ p.1 * (((p.2 : ℝ) + 1) ^ d * r ^ p.2) := by
        rw [mul_pow]; ring

private lemma integrable_and_integral_eq_tsum_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y)
    (φ : ℕ → ℕ → ℝ)
    (hsum : Summable fun p : ℕ × ℕ ↦ |φ p.1 p.2| * P.real {ω | X ω = p.1 ∧ Y ω = p.2}) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P ∧
      ∫ ω, φ (X ω) (Y ω) ∂P = ∑' p : ℕ × ℕ, φ p.1 p.2 * P.real {ω | X ω = p.1 ∧ Y ω = p.2} := by
  let S : ℕ × ℕ → Set Ω := fun p ↦ {ω | X ω = p.1 ∧ Y ω = p.2}
  have hmS : ∀ p, MeasurableSet (S p) := fun p ↦
    (hX (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))
  let F : ℕ × ℕ → Ω → ℝ := fun p ↦ (S p).indicator fun _ ↦ φ p.1 p.2
  have hF_int : ∀ p, Integrable (F p) P := fun p ↦ (integrable_const _).indicator (hmS p)
  have hF_sum : Summable fun p ↦ ∫ ω, ‖F p ω‖ ∂P := hsum.congr fun p ↦ by
    have hn : (fun ω ↦ ‖F p ω‖) = (S p).indicator fun _ ↦ |φ p.1 p.2| := by
      ext ω; by_cases hω : ω ∈ S p <;> simp [F, hω]
    rw [hn, integral_indicator_const _ (hmS p), smul_eq_mul, mul_comm]
  have hpt : (fun ω ↦ ∑' p : ℕ × ℕ, F p ω) = fun ω ↦ φ (X ω) (Y ω) := by
    ext ω; rw [tsum_eq_single (X ω, Y ω)]
    · simp [F, S]
    · intro p hp; simp [F, show ω ∉ S p from fun hω ↦ hp (Prod.ext hω.1.symm hω.2.symm)]
  have hint : Integrable (fun ω ↦ φ (X ω) (Y ω)) P := by
    rw [← integrableOn_univ, show (Set.univ : Set Ω) = ⋃ p, S p by ext ω; simp [S]]
    refine integrableOn_iUnion_of_summable_integral_norm (fun p ↦ (integrable_indicator_iff
      (hmS p)).mp ((hF_int p).congr (Eventually.of_forall fun ω ↦ by
        by_cases hω : X ω = p.1 ∧ Y ω = p.2 <;> simp [F, S, hω]))) (hF_sum.congr fun p ↦ ?_)
    rw [← integral_indicator (hmS p)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      by_cases hω : X ω = p.1 ∧ Y ω = p.2 <;> simp [F, S, hω])
  have h1 := integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [hpt] at h1
  exact ⟨hint, h1.symm.trans (tsum_congr fun p ↦ by
    rw [integral_indicator_const _ (hmS p), smul_eq_mul, mul_comm])⟩

private lemma tsum_shift_fst {g : ℕ → ℕ → ℝ} (hg0 : ∀ k, g 0 k = 0)
    (hsum : Summable fun p : ℕ × ℕ ↦ g (p.1 + 1) p.2) :
    Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) ∧
      (∑' p : ℕ × ℕ, g p.1 p.2) = ∑' p : ℕ × ℕ, g (p.1 + 1) p.2 := by
  let f1 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.2)
  have hf1 : Function.Injective f1 := fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by simpa [f1] using h
  have hsupp : ∀ p ∉ Set.range f1, g p.1 p.2 = 0 := by
    rintro ⟨_ | h, k⟩ hp; · exact hg0 k
    · exact False.elim (hp ⟨(h, k), rfl⟩)
  exact ⟨(hf1.summable_iff hsupp).mp hsum,
    (hf1.tsum_eq fun p hp ↦ by by_contra hnr; exact hp (hsupp p hnr)).symm⟩

private lemma tsum_shift_snd {g : ℕ → ℕ → ℝ} (hg0 : ∀ h, g h 0 = 0)
    (hsum : Summable fun p : ℕ × ℕ ↦ g p.1 (p.2 + 1)) :
    Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) ∧
      (∑' p : ℕ × ℕ, g p.1 p.2) = ∑' p : ℕ × ℕ, g p.1 (p.2 + 1) := by
  let f2 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 1)
  have hf2 : Function.Injective f2 := fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by simpa [f2] using h
  have hsupp : ∀ p ∉ Set.range f2, g p.1 p.2 = 0 := by
    rintro ⟨h, _ | k⟩ hp; · exact hg0 h
    · exact False.elim (hp ⟨(h, k), rfl⟩)
  exact ⟨(hf2.summable_iff hsupp).mp hsum,
    (hf2.tsum_eq fun p hp ↦ by by_contra hnr; exact hp (hsupp p hnr)).symm⟩

private lemma tsum_bdmSideRHS_eq (lam mu eta : ℝ) (q φ : ℕ → ℕ → ℝ)
    (hs_0 : Summable fun p : ℕ × ℕ ↦ |φ p.1 p.2| * (p.1 : ℝ) * |q p.1 p.2|)
    (hs_b : Summable fun p : ℕ × ℕ ↦ |φ (p.1 + 1) p.2| * (p.1 : ℝ) * |q p.1 p.2|)
    (hs_d : Summable fun p : ℕ × ℕ ↦ |φ (p.1 - 1) p.2| * (p.1 : ℝ) * |q p.1 p.2|)
    (hs_m : Summable fun p : ℕ × ℕ ↦ |φ (p.1 - 1) (p.2 + 1)| * (p.1 : ℝ) * |q p.1 p.2|) :
    Summable (fun p : ℕ × ℕ ↦ φ p.1 p.2 * bdmSideRHS lam mu eta q p.1 p.2) ∧
      Summable (fun p : ℕ × ℕ ↦ bdmSideGen lam mu eta φ p.1 p.2 * q p.1 p.2) ∧
      (∑' p : ℕ × ℕ, φ p.1 p.2 * bdmSideRHS lam mu eta q p.1 p.2) =
        ∑' p : ℕ × ℕ, bdmSideGen lam mu eta φ p.1 p.2 * q p.1 p.2 := by
  have mk : ∀ (c : ℝ) (ψ : ℕ → ℕ → ℝ),
      (Summable fun p : ℕ × ℕ ↦ |ψ p.1 p.2| * (p.1 : ℝ) * |q p.1 p.2|) →
      Summable fun p : ℕ × ℕ ↦ c * (p.1 : ℝ) * ψ p.1 p.2 * q p.1 p.2 :=
    fun c ψ hs ↦ (hs.mul_left |c|).of_norm_bounded fun p ↦ by
      rw [Real.norm_eq_abs]; simp only [abs_mul, Nat.abs_cast]; exact le_of_eq (by ring)
  have h0_rhs : Summable fun p : ℕ × ℕ ↦ φ p.1 p.2 * (-(lam + mu + eta) * (p.1 : ℝ) * q p.1 p.2) :=
    (mk (-(lam + mu + eta)) φ hs_0).congr fun _ ↦ by ring
  have hb_rhs := mk lam (fun h k ↦ φ (h + 1) k) hs_b
  have hd_rhs := mk mu (fun h k ↦ φ (h - 1) k) hs_d
  have hm_rhs := mk eta (fun h k ↦ φ (h - 1) (k + 1)) hs_m
  obtain ⟨hb_sum, hb_eq⟩ := tsum_shift_fst
    (g := fun h k ↦ φ h k * (if h = 0 then 0 else lam * ((h - 1 : ℕ) : ℝ) * q (h - 1) k))
    (fun _ ↦ by simp) (hb_rhs.congr fun _ ↦ by dsimp; ring)
  have hd_sum : Summable fun p : ℕ × ℕ ↦ φ p.1 p.2 * (mu * ((p.1 + 1 : ℕ) : ℝ) * q (p.1 + 1) p.2) :=
    (hd_rhs.comp_injective (i := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2))
      fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by simpa using h).congr fun _ ↦ by dsimp; ring
  obtain ⟨_, hd_eq0⟩ := tsum_shift_fst (g := fun h k ↦ mu * (h : ℝ) * φ (h - 1) k * q h k)
    (fun _ ↦ by simp) (hd_sum.congr fun _ ↦ by dsimp; ring)
  have hm_mid := hm_rhs.comp_injective (i := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2))
    fun ⟨a1, a2⟩ ⟨b1, b2⟩ h ↦ by simpa using h
  obtain ⟨hm_sum, hm_eq0⟩ := tsum_shift_snd
    (g := fun h k ↦ φ h k * (if k = 0 then 0 else eta * ((h + 1 : ℕ) : ℝ) * q (h + 1) (k - 1)))
    (fun _ ↦ by simp) (hm_mid.congr fun _ ↦ by dsimp; ring)
  obtain ⟨_, hm_eq1⟩ := tsum_shift_fst (g := fun h k ↦ eta * (h : ℝ) * φ (h - 1) (k + 1) * q h k)
    (fun _ ↦ by simp) (hm_mid.congr fun _ ↦ rfl)
  have hb_eq' : (∑' p : ℕ × ℕ, φ p.1 p.2 *
      (if p.1 = 0 then 0 else lam * ((p.1 - 1 : ℕ) : ℝ) * q (p.1 - 1) p.2)) =
      ∑' p : ℕ × ℕ, lam * (p.1 : ℝ) * φ (p.1 + 1) p.2 * q p.1 p.2 :=
    hb_eq.trans (tsum_congr fun _ ↦ by dsimp; ring)
  have hd_eq : (∑' p : ℕ × ℕ, φ p.1 p.2 * (mu * ((p.1 + 1 : ℕ) : ℝ) * q (p.1 + 1) p.2)) =
      ∑' p : ℕ × ℕ, mu * (p.1 : ℝ) * φ (p.1 - 1) p.2 * q p.1 p.2 :=
    (hd_eq0.trans (tsum_congr fun _ ↦ by dsimp; ring)).symm
  have hm_eq : (∑' p : ℕ × ℕ, φ p.1 p.2 *
      (if p.2 = 0 then 0 else eta * ((p.1 + 1 : ℕ) : ℝ) * q (p.1 + 1) (p.2 - 1))) =
      ∑' p : ℕ × ℕ, eta * (p.1 : ℝ) * φ (p.1 - 1) (p.2 + 1) * q p.1 p.2 :=
    (hm_eq0.trans (tsum_congr fun _ ↦ by dsimp; ring)).trans hm_eq1.symm
  refine ⟨(((h0_rhs.add hb_sum).add hd_sum).add hm_sum).congr fun _ ↦ by dsimp [bdmSideRHS]; ring,
    (((h0_rhs.add hb_rhs).add hd_rhs).add hm_rhs).congr fun _ ↦ by dsimp [bdmSideGen]; ring, ?_⟩
  simp_rw [show ∀ p : ℕ × ℕ, φ p.1 p.2 * bdmSideRHS lam mu eta q p.1 p.2 =
      φ p.1 p.2 * (-(lam + mu + eta) * (p.1 : ℝ) * q p.1 p.2) +
      φ p.1 p.2 * (if p.1 = 0 then 0 else lam * ((p.1 - 1 : ℕ) : ℝ) * q (p.1 - 1) p.2) +
      φ p.1 p.2 * (mu * ((p.1 + 1 : ℕ) : ℝ) * q (p.1 + 1) p.2) +
      φ p.1 p.2 * (if p.2 = 0 then 0 else eta * ((p.1 + 1 : ℕ) : ℝ) * q (p.1 + 1) (p.2 - 1)) from
    fun _ ↦ by dsimp [bdmSideRHS]; ring]
  rw [((h0_rhs.add hb_sum).add hd_sum).tsum_add hm_sum, (h0_rhs.add hb_sum).tsum_add hd_sum,
    h0_rhs.tsum_add hb_sum, hb_eq', hd_eq, hm_eq, ← h0_rhs.tsum_add hb_rhs,
    ← (h0_rhs.add hb_rhs).tsum_add hd_rhs, ← ((h0_rhs.add hb_rhs).add hd_rhs).tsum_add hm_rhs]
  exact tsum_congr fun _ ↦ by dsimp [bdmSideGen]; ring

private lemma tsum_bdmStateRHS_eq_tsum_bdmGen
    (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ) (q : ℝ → ℕ → ℕ → ℝ) (t : ℝ) (φ : ℕ → ℕ → ℝ)
    (hs_h : Summable fun p : ℕ × ℕ ↦ |φ p.1 p.2| * (p.1 : ℝ) * |q t p.1 p.2|)
    (hs_k : Summable fun p : ℕ × ℕ ↦ |φ p.1 p.2| * (p.2 : ℝ) * |q t p.1 p.2|)
    (hs_b1 : Summable fun p : ℕ × ℕ ↦ |φ (p.1 + 1) p.2| * (p.1 : ℝ) * |q t p.1 p.2|)
    (hs_b2 : Summable fun p : ℕ × ℕ ↦ |φ p.1 (p.2 + 1)| * (p.2 : ℝ) * |q t p.1 p.2|)
    (hs_d1 : Summable fun p : ℕ × ℕ ↦ |φ (p.1 - 1) p.2| * (p.1 : ℝ) * |q t p.1 p.2|)
    (hs_d2 : Summable fun p : ℕ × ℕ ↦ |φ p.1 (p.2 - 1)| * (p.2 : ℝ) * |q t p.1 p.2|)
    (hs_m1 : Summable fun p : ℕ × ℕ ↦ |φ (p.1 - 1) (p.2 + 1)| * (p.1 : ℝ) * |q t p.1 p.2|)
    (hs_m2 : Summable fun p : ℕ × ℕ ↦ |φ (p.1 + 1) (p.2 - 1)| * (p.2 : ℝ) * |q t p.1 p.2|) :
    (∑' p : ℕ × ℕ, φ p.1 p.2 * bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ q t p.1 p.2) =
      ∑' p : ℕ × ℕ,
        bdmGen (lam₁ t) (lam₂ t) (mu₁ t) (mu₂ t) (eta₁ t) (eta₂ t) φ p.1 p.2 * q t p.1 p.2 := by
  obtain ⟨hL1, hR1, heq1⟩ := tsum_bdmSideRHS_eq (lam₁ t) (mu₁ t) (eta₁ t) (q t) φ
    hs_h hs_b1 hs_d1 hs_m1
  obtain ⟨hL2', hR2', heq2'⟩ := tsum_bdmSideRHS_eq (lam₂ t) (mu₂ t) (eta₂ t)
    (Function.swap (q t)) (Function.swap φ)
    ((Equiv.prodComm ℕ ℕ).summable_iff.mp hs_k) ((Equiv.prodComm ℕ ℕ).summable_iff.mp hs_b2)
    ((Equiv.prodComm ℕ ℕ).summable_iff.mp hs_d2) ((Equiv.prodComm ℕ ℕ).summable_iff.mp hs_m2)
  have hL2 : Summable fun p : ℕ × ℕ ↦
      φ p.1 p.2 * bdmSideRHS (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap (q t)) p.2 p.1 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hL2'
  have hR2 : Summable fun p : ℕ × ℕ ↦
      bdmSideGen (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap φ) p.2 p.1 * q t p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hR2'
  have ha : (∑' p : ℕ × ℕ, φ p.1 p.2 *
      bdmSideRHS (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap (q t)) p.2 p.1) =
      ∑' p : ℕ × ℕ, Function.swap φ p.1 p.2 *
        bdmSideRHS (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap (q t)) p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
      φ p.1 p.2 * bdmSideRHS (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap (q t)) p.2 p.1) |>.symm
  have hb : (∑' p : ℕ × ℕ, bdmSideGen (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap φ) p.1 p.2 *
      Function.swap (q t) p.1 p.2) =
      ∑' p : ℕ × ℕ, bdmSideGen (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap φ) p.2 p.1 * q t p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ ↦
      bdmSideGen (lam₂ t) (mu₂ t) (eta₂ t) (Function.swap φ) p.2 p.1 * q t p.1 p.2
  simp_rw [bdmStateRHS_eq_add_side, mul_add]
  rw [hL1.tsum_add hL2, heq1, ha.trans (heq2'.trans hb), ← hR1.tsum_add hR2]
  exact tsum_congr fun p ↦ by rw [← add_mul, ← bdmGen_eq_add_side]

private lemma bdmGen_pow_mul_pow (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ u v : ℝ) (h k : ℕ) :
    bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun i j ↦ u ^ i * v ^ j) h k =
      (lam₁ * u ^ 2 - (lam₁ + mu₁ + eta₁) * u + mu₁ + eta₁ * v) *
        ((h : ℝ) * u ^ (h - 1) * v ^ k) +
      (lam₂ * v ^ 2 - (lam₂ + mu₂ + eta₂) * v + mu₂ + eta₂ * u) *
        ((k : ℝ) * u ^ h * v ^ (k - 1)) := by
  rw [bdmGen_def]; rcases h with _ | h <;> rcases k with _ | k <;> simp [pow_succ] <;> ring

private lemma prob_eq_zero_of_ae_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} {M h k : ℕ} (hM : ∀ᵐ ω ∂P, X ω + Y ω ≤ M) (hgt : M < h + k) :
    P.real {ω | X ω = h ∧ Y ω = k} = 0 := by
  have hae : ({ω | X ω = h ∧ Y ω = k} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [hM] with ω hω
    simp only [mem_empty_iff_false, iff_false]; rintro ⟨rfl, rfl⟩; omega
  rw [measureReal_congr hae, measureReal_empty]

private lemma tail_le_of_ae_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} {M : ℕ} (hM : ∀ᵐ ω ∂P, X ω + Y ω ≤ M)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (h k : ℕ) :
    P.real {ω | X ω = h ∧ Y ω = k} ≤ r⁻¹ ^ M * r ^ (h + k) := by
  by_cases hle : h + k ≤ M
  · refine ((measureReal_mono (Set.subset_univ _)).trans probReal_univ.le).trans ?_
    rw [show (1 : ℝ) = r⁻¹ ^ M * r ^ M by rw [← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 hle) (by positivity)
  · rw [prob_eq_zero_of_ae_add_le hM (by omega)]; positivity

private lemma pow_shift_le {r : ℝ} (hr : 0 < r) {m n : ℕ} (h1 : m ≤ n + 1) (h2 : n ≤ m + 1) :
    r ^ m ≤ (1 + r + r⁻¹) * r ^ n := by
  have hr_nn : 0 ≤ r ^ n := pow_nonneg hr.le n
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  rcases eq_or_lt_of_le h1 with hm | hm
  · rw [hm, pow_succ]; nlinarith
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
    · nlinarith
    · rw [show r ^ m = r⁻¹ * r ^ n by
        rw [show n = m + 1 by omega, pow_succ', inv_mul_cancel_left₀ hr.ne']]; nlinarith

private lemma abs_bdmSideRHS_le {L C r' : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hr' : 0 < r')
    {lam mu eta : ℝ} (hl : |lam| ≤ L) (hm : |mu| ≤ L) (he : |eta| ≤ L)
    {q : ℕ → ℕ → ℝ} (hq_nn : ∀ h k, 0 ≤ q h k) (hq_bd : ∀ h k, q h k ≤ C * r' ^ (h + k))
    (h k : ℕ) :
    |bdmSideRHS lam mu eta q h k| ≤
      9 * L * C * (1 + r' + r'⁻¹) * ((h : ℝ) + (k : ℝ) + 1) * r' ^ (h + k) := by
  let D : ℝ := C * (1 + r' + r'⁻¹) * r' ^ (h + k)
  let H : ℝ := (h : ℝ) + (k : ℝ) + 1
  have hq_sh : ∀ h' k', h' + k' ≤ h + k + 1 → h + k ≤ h' + k' + 1 → q h' k' ≤ D :=
    fun h' k' ha hb ↦ (hq_bd h' k').trans
      (by dsimp [D]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (pow_shift_le hr' ha hb) hC)
  have hb_t : ∀ (rate : ℝ) (c h' k' : ℕ), |rate| ≤ L → (c : ℝ) ≤ 2 * H →
      h' + k' ≤ h + k + 1 → h + k ≤ h' + k' + 1 → |rate * (c : ℝ) * q h' k'| ≤ 2 * L * H * D := by
    intro rate c h' k' hrate hc ha hb
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hq_nn h' k')]
    exact (mul_le_mul (mul_le_mul hrate hc (Nat.cast_nonneg c) hL) (hq_sh h' k' ha hb)
      (hq_nn h' k') (by positivity)).trans_eq (by ring)
  have ht0 : |-(lam + mu + eta) * (h : ℝ) * q h k| ≤ 3 * L * H * D := by
    rw [abs_mul, abs_mul, abs_neg, Nat.abs_cast, abs_of_nonneg (hq_nn h k)]
    have hs : |lam + mu + eta| ≤ 3 * L := by linarith [abs_add_le (lam + mu) eta, abs_add_le lam mu]
    have hh : (h : ℝ) ≤ H := by dsimp [H]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact mul_le_mul (mul_le_mul hs hh (Nat.cast_nonneg h) (by positivity))
      (hq_sh h k (by omega) (by omega)) (hq_nn h k) (by positivity)
  have ht1 : |if h = 0 then 0 else lam * ((h - 1 : ℕ) : ℝ) * q (h - 1) k| ≤ 2 * L * H * D := by
    split_ifs; · rw [abs_zero]; positivity
    · exact hb_t _ _ _ _ hl (by dsimp [H]; exact_mod_cast (by omega : h - 1 ≤ 2 * (h + k + 1)))
        (by omega) (by omega)
  have ht2 := hb_t mu (h + 1) (h + 1) k hm
    (by dsimp [H]; exact_mod_cast (by omega : h + 1 ≤ 2 * (h + k + 1))) (by omega) (by omega)
  have ht3 : |if k = 0 then 0 else eta * ((h + 1 : ℕ) : ℝ) * q (h + 1) (k - 1)| ≤
      2 * L * H * D := by
    split_ifs; · rw [abs_zero]; positivity
    · exact hb_t _ _ _ _ he (by dsimp [H]; exact_mod_cast (by omega : h + 1 ≤ 2 * (h + k + 1)))
        (by omega) (by omega)
  dsimp [bdmSideRHS]
  let a0 := -(lam + mu + eta) * (h : ℝ) * q h k
  let a1 := if h = 0 then 0 else lam * ((h - 1 : ℕ) : ℝ) * q (h - 1) k
  let a2 := mu * ((h + 1 : ℕ) : ℝ) * q (h + 1) k
  let a3 := if k = 0 then 0 else eta * ((h + 1 : ℕ) : ℝ) * q (h + 1) (k - 1)
  have htot : |a0 + a1 + a2 + a3| ≤ 9 * L * H * D := by
    linarith [abs_add_le a0 a1, abs_add_le (a0 + a1) a2, abs_add_le (a0 + a1 + a2) a3,
      ht0, ht1, ht2, ht3]
  exact htot.trans (by dsimp [D, H]; exact le_of_eq (by ring))

private lemma abs_bdmStateRHS_le {L C r' : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hr' : 0 < r')
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ} {q : ℝ → ℕ → ℕ → ℝ} {τ : ℝ}
    (hr : |lam₁ τ| ≤ L ∧ |lam₂ τ| ≤ L ∧ |mu₁ τ| ≤ L ∧ |mu₂ τ| ≤ L ∧ |eta₁ τ| ≤ L ∧ |eta₂ τ| ≤ L)
    (hq_nn : ∀ h k, 0 ≤ q τ h k) (hq_bd : ∀ h k, q τ h k ≤ C * r' ^ (h + k)) (h k : ℕ) :
    |bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ q τ h k| ≤
      18 * L * C * (1 + r' + r'⁻¹) * ((h : ℝ) + (k : ℝ) + 1) * r' ^ (h + k) := by
  rcases hr with ⟨hl1, hl2, hm1, hm2, he1, he2⟩; rw [bdmStateRHS_eq_add_side]
  have h1 := abs_bdmSideRHS_le hL hC hr' hl1 hm1 he1 hq_nn hq_bd h k
  have h2 := abs_bdmSideRHS_le hL hC hr' hl2 hm2 he2 (fun a b ↦ hq_nn b a)
    (fun a b ↦ by rw [add_comm]; exact hq_bd b a) k h
  rw [add_comm k h] at h2
  linarith [abs_add_le (bdmSideRHS (lam₁ τ) (mu₁ τ) (eta₁ τ) (q τ) h k)
    (bdmSideRHS (lam₂ τ) (mu₂ τ) (eta₂ τ) (Function.swap (q τ)) k h)]

private lemma abs_bdmSideGen_le {L Mφ : ℝ} (hL : 0 ≤ L) {lam mu eta : ℝ}
    (hl : |lam| ≤ L) (hm : |mu| ≤ L) (he : |eta| ≤ L) {φ : ℕ → ℕ → ℝ} {h k : ℕ}
    (hφ_sh : ∀ h' k', h' + k' ≤ h + k + 1 → h + k ≤ h' + k' + 1 → |φ h' k'| ≤ Mφ) :
    |bdmSideGen lam mu eta φ h k| ≤ 6 * L * ((h : ℝ) + (k : ℝ) + 1) * Mφ := by
  have hMφ : 0 ≤ Mφ := (abs_nonneg _).trans (hφ_sh h k (by omega) (by omega))
  let H : ℝ := (h : ℝ) + (k : ℝ) + 1
  have h0 := hφ_sh h k (by omega) (by omega)
  have hh : (h : ℝ) ≤ H := by dsimp [H]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have ht : ∀ (rate : ℝ) (h' k' : ℕ), |rate| ≤ L → h' + k' ≤ h + k + 1 → h + k ≤ h' + k' + 1 →
      |rate * (h : ℝ) * (φ h' k' - φ h k)| ≤ 2 * L * H * Mφ := fun rate h' k' hr ha hb ↦ by
    rw [abs_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (mul_le_mul hr hh (Nat.cast_nonneg h) hL)
      (show |φ h' k' - φ h k| ≤ 2 * Mφ from (abs_sub _ _).trans (by linarith [hφ_sh h' k' ha hb]))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  dsimp [bdmSideGen]
  let g1 := lam * (h : ℝ) * (φ (h + 1) k - φ h k)
  let g2 := mu * (h : ℝ) * (φ (h - 1) k - φ h k)
  let g3 := eta * (h : ℝ) * (φ (h - 1) (k + 1) - φ h k)
  linarith [abs_add_le g1 g2, abs_add_le (g1 + g2) g3, ht lam (h + 1) k hl (by omega) (by omega),
    ht mu (h - 1) k hm (by omega) (by omega), ht eta (h - 1) (k + 1) he (by omega) (by omega)]

private lemma abs_bdmGen_le {L Mφ : ℝ} (hL : 0 ≤ L) {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hr : |lam₁| ≤ L ∧ |lam₂| ≤ L ∧ |mu₁| ≤ L ∧ |mu₂| ≤ L ∧ |eta₁| ≤ L ∧ |eta₂| ≤ L)
    {φ : ℕ → ℕ → ℝ} {h k : ℕ}
    (hφ_sh : ∀ h' k', h' + k' ≤ h + k + 1 → h + k ≤ h' + k' + 1 → |φ h' k'| ≤ Mφ) :
    |bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ φ h k| ≤ 12 * L * ((h : ℝ) + (k : ℝ) + 1) * Mφ := by
  rcases hr with ⟨hl1, hl2, hm1, hm2, he1, he2⟩; rw [bdmGen_eq_add_side]
  have h1 := abs_bdmSideGen_le hL hl1 hm1 he1 hφ_sh
  have h2 := abs_bdmSideGen_le (φ := Function.swap φ) (h := k) (k := h) hL hl2 hm2 he2
    fun a b ha hb ↦ hφ_sh b a (by omega) (by omega)
  rw [add_comm (k : ℝ) (h : ℝ)] at h2
  linarith [abs_add_le (bdmSideGen lam₁ mu₁ eta₁ φ h k)
    (bdmSideGen lam₂ mu₂ eta₂ (Function.swap φ) k h)]

private lemma exists_radius_of_mul_lt_one {r u v : ℝ} (hr : 0 ≤ r) (huv : max |u| |v| * r < 1) :
    ∃ R > 0, max |u| |v| < R ∧ R * r < 1 := by
  refine ⟨if r = 0 then max |u| |v| + 1 else (max |u| |v| + r⁻¹) / 2, ?_, ?_⟩
  · split_ifs with hr0
    · linarith [le_max_left |u| |v|, abs_nonneg u]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hinv : max |u| |v| < r⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hr_pos).mpr huv
      linarith [le_max_left |u| |v|, abs_nonneg u]
  · constructor
    · split_ifs with hr0
      · linarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        linarith [show max |u| |v| < r⁻¹ by rw [← one_div]; exact (lt_div_iff₀ hr_pos).mpr huv]
    · split_ifs with hr0
      · simp [hr0]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        calc (max |u| |v| + r⁻¹) / 2 * r = (max |u| |v| * r + 1) / 2 := by field_simp [hr_pos.ne']
          _ < 1 := by linarith

private lemma deriv_bdmPGF_fst_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y)
    {C r R u v : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hR : 0 < R) (hRr : R * r < 1)
    (hu : |u| < R) (hv : |v| ≤ R)
    (htail : ∀ h k, P.real {ω | X ω = h ∧ Y ω = k} ≤ C * r ^ (h + k)) :
    deriv (fun x ↦ ∫ ω, x ^ X ω * v ^ Y ω ∂P) u =
      ∫ ω, (X ω : ℝ) * u ^ (X ω - 1) * v ^ Y ω ∂P ∧
      Integrable (fun ω ↦ (X ω : ℝ) * u ^ (X ω - 1) * v ^ Y ω) P := by
  let s : ℝ := R * r
  have hs0 : 0 ≤ s := by positivity
  let δ : ℝ := (R - |u|) / 2
  let Su : Set ℝ := Icc (u - δ) (u + δ)
  have hu_mem : u ∈ Su := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hSu_bd : ∀ x ∈ Su, |x| ≤ R := fun x hx ↦ by
    rw [abs_le]
    constructor <;> dsimp [Su, δ] at hx <;> linarith [hx.1, hx.2, neg_abs_le u, le_abs_self u]
  have hsum_x : ∀ {x : ℝ}, |x| ≤ R →
      Summable fun p : ℕ × ℕ ↦ |x ^ p.1 * v ^ p.2| * P.real {ω | X ω = p.1 ∧ Y ω = p.2} :=
    fun {x} hx ↦ ((summable_prod_poly_geom hs0 hRr 0).mul_left C).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ by
        rw [abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
          (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity))
          (htail p.1 p.2) measureReal_nonneg (by positivity)).trans_eq
          (by dsimp [s]; rw [← pow_add, mul_pow]; ring)
  let B : ℕ × ℕ → ℝ := fun p ↦ (C * R⁻¹) * (((p.1 : ℝ) + (p.2 : ℝ) + 1) ^ 1 * s ^ (p.1 + p.2))
  have hB_sum : Summable B := (summable_prod_poly_geom hs0 hRr 1).mul_left _
  have hderiv_bd : ∀ (p : ℕ × ℕ) (x : ℝ), x ∈ Su →
      |(p.1 : ℝ) * x ^ (p.1 - 1) * v ^ p.2 * P.real {ω | X ω = p.1 ∧ Y ω = p.2}| ≤ B p := by
    intro ⟨h, k⟩ x hx; rcases h with _ | h
    · simp only [Nat.cast_zero, zero_mul, abs_zero]; dsimp [B]; positivity
    · rw [Nat.add_sub_cancel, abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_pow,
        abs_of_nonneg measureReal_nonneg]
      have hxR : |x| ^ h * |v| ^ k ≤ R⁻¹ * R ^ (h + 1 + k) :=
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hSu_bd x hx) _)
          (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity)).trans_eq
          (by rw [← pow_add, show h + 1 + k = (h + k) + 1 by omega, pow_succ',
                inv_mul_cancel_left₀ hR.ne'])
      have hh1 : ((h + 1 : ℕ) : ℝ) ≤ ((h + 1 : ℕ) : ℝ) + (k : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [mul_assoc ((h + 1 : ℕ) : ℝ)]
      exact (mul_le_mul (mul_le_mul hh1 hxR (by positivity) (by positivity))
        (htail (h + 1) k) measureReal_nonneg (by positivity)).trans_eq
        (by dsimp [B, s]; rw [pow_one, mul_pow]; ring)
  have hg0 : Summable fun p : ℕ × ℕ ↦ u ^ p.1 * v ^ p.2 * P.real {ω | X ω = p.1 ∧ Y ω = p.2} :=
    (hsum_x hu.le).of_norm_bounded fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  have hd_piece : ∀ (p : ℕ × ℕ) (x : ℝ), x ∈ Su →
      HasDerivWithinAt (fun y ↦ y ^ p.1 * v ^ p.2 * P.real {ω | X ω = p.1 ∧ Y ω = p.2})
        ((p.1 : ℝ) * x ^ (p.1 - 1) * v ^ p.2 * P.real {ω | X ω = p.1 ∧ Y ω = p.2}) Su x := by
    intro p x _
    refine (((hasDerivWithinAt_pow p.1 x (s := Su)).const_smul
      (v ^ p.2 * P.real {ω | X ω = p.1 ∧ Y ω = p.2})).congr_deriv
        (by simp only [smul_eq_mul]; ring)).congr
      (fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have hd_Su := hasDerivWithinAt_tsum_of_convex (convex_Icc _ _) hu_mem hB_sum hg0
    hd_piece hderiv_bd
  have hnhds : Su ∈ 𝓝 u := Icc_mem_nhds (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
  have hd_at : HasDerivAt (fun x ↦ ∫ ω, x ^ X ω * v ^ Y ω ∂P)
      (∑' p : ℕ × ℕ, (p.1 : ℝ) * u ^ (p.1 - 1) * v ^ p.2 *
        P.real {ω | X ω = p.1 ∧ Y ω = p.2}) u :=
    (hd_Su.hasDerivAt hnhds).congr_of_eventuallyEq (by
      filter_upwards [hnhds] with x hx
      exact (integrable_and_integral_eq_tsum_prob hX hY (fun h k ↦ x ^ h * v ^ k)
        (hsum_x (hSu_bd x hx))).2)
  have hsum_du : Summable fun p : ℕ × ℕ ↦
      |(p.1 : ℝ) * u ^ (p.1 - 1) * v ^ p.2| * P.real {ω | X ω = p.1 ∧ Y ω = p.2} :=
    hB_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ by
      have hb := hderiv_bd p u hu_mem; rwa [abs_mul, abs_of_nonneg measureReal_nonneg] at hb
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_tsum_prob hX hY
    (fun h k ↦ (h : ℝ) * u ^ (h - 1) * v ^ k) hsum_du
  exact ⟨by rw [hd_at.deriv, heq], hint⟩

private lemma deriv_bdmPGF_both_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₁ N₂ : ℝ → Ω → ℕ} {t C r u v : ℝ}
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (htail : ∀ h k, P.real {ω | N₁ t ω = h ∧ N₂ t ω = k} ≤ C * r ^ (h + k))
    (huv : max |u| |v| * r < 1) :
    (deriv (fun x ↦ bdmPGF P N₁ N₂ t x v) u =
        ∫ ω, (N₁ t ω : ℝ) * u ^ (N₁ t ω - 1) * v ^ N₂ t ω ∂P ∧
      Integrable (fun ω ↦ (N₁ t ω : ℝ) * u ^ (N₁ t ω - 1) * v ^ N₂ t ω) P) ∧
    (deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) v =
        ∫ ω, (N₂ t ω : ℝ) * u ^ N₁ t ω * v ^ (N₂ t ω - 1) ∂P ∧
      Integrable (fun ω ↦ (N₂ t ω : ℝ) * u ^ N₁ t ω * v ^ (N₂ t ω - 1)) P) := by
  obtain ⟨R, hR_pos, hmax_lt, hRr⟩ := exists_radius_of_mul_lt_one hr huv
  have huR : |u| < R := lt_of_le_of_lt (le_max_left _ _) hmax_lt
  have hvR : |v| < R := lt_of_le_of_lt (le_max_right _ _) hmax_lt
  obtain ⟨hdu, hint1⟩ := deriv_bdmPGF_fst_of_tail_le hm1 hm2 hC hr hR_pos hRr huR hvR.le htail
  have htail_swap : ∀ k h, P.real {ω | N₂ t ω = k ∧ N₁ t ω = h} ≤ C * r ^ (k + h) := fun k h ↦ by
    rw [show ({ω | N₂ t ω = k ∧ N₁ t ω = h} : Set Ω) = {ω | N₁ t ω = h ∧ N₂ t ω = k} by
      ext ω; exact and_comm, add_comm]
    exact htail h k
  obtain ⟨hdv0, hint2'⟩ := deriv_bdmPGF_fst_of_tail_le hm2 hm1 hC hr hR_pos hRr hvR huR.le
    htail_swap
  have heq : (fun y ↦ bdmPGF P N₁ N₂ t u y) = fun y ↦ ∫ ω, y ^ N₂ t ω * u ^ N₁ t ω ∂P := by
    ext y; rw [bdmPGF_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  exact ⟨⟨hdu, hint1⟩, ⟨by rw [heq, hdv0]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    ring), hint2'.congr (Eventually.of_forall fun _ ↦ by ring)⟩⟩

end Section1Helpers

/-- Master expectation-evolution equation for a **bounded-total-population**
`IsBirthDeathMigrationProcess`: for any test function `φ : ℕ → ℕ → ℝ` and `t ≥ 0`,
$\frac{d}{dt}\mathbb{E}[\varphi(N_1(t), N_2(t))] =
\mathbb{E}[(\mathcal{L}_t\varphi)(N_1(t), N_2(t))]$. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_integral_of_ae_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ M : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    (hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ M)
    (φ : ℕ → ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ ω, φ (N₁ τ ω) (N₂ τ ω) ∂P)
      (∫ ω, bdmGen (lam₁ t) (lam₂ t) (mu₁ t) (mu₂ t) (eta₁ t) (eta₂ t) φ
        (N₁ t ω) (N₂ t ω) ∂P) (Ici 0) t := by
  have := hP.isProbabilityMeasure
  let S2 : Finset (ℕ × ℕ) := Finset.range (M + 2) ×ˢ Finset.range (M + 2)
  have hgt_S2 : ∀ p : ℕ × ℕ, p ∉ S2 → M + 1 < p.1 + p.2 := fun p hp ↦ by
    simp only [S2, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rcases hp with h1 | h2 <;> omega
  have hq_S2 : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ p : ℕ × ℕ, p ∉ S2 →
      P.real {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} = 0 := fun τ hτ p hp ↦
    prob_eq_zero_of_ae_add_le (hM hτ) (by have := hgt_S2 p hp; omega)
  have hint_eq : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ ψ : ℕ → ℕ → ℝ,
      ∫ ω, ψ (N₁ τ ω) (N₂ τ ω) ∂P =
        ∑ p ∈ S2, ψ p.1 p.2 * P.real {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} := fun τ hτ ψ ↦ by
    have hm := hP.measurable_eval hτ
    rw [(integrable_and_integral_eq_tsum_prob hm.1 hm.2 ψ
      (summable_of_ne_finset_zero (s := S2) fun p hp ↦ by rw [hq_S2 hτ p hp, mul_zero])).2]
    exact tsum_eq_sum fun p hp ↦ by rw [hq_S2 hτ p hp, mul_zero]
  have hrhs_zero : ∀ p : ℕ × ℕ, p ∉ S2 →
      bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
        (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t p.1 p.2 = 0 := fun p hp ↦ by
    have hgt := hgt_S2 p hp
    have hz : ∀ h' k', M < h' + k' → P.real {ω | N₁ t ω = h' ∧ N₂ t ω = k'} = 0 :=
      fun _ _ h ↦ prob_eq_zero_of_ae_add_le (hM ht) h
    simp [bdmStateRHS_def, hz p.1 p.2 (by omega), hz (p.1 - 1) p.2 (by omega),
      hz p.1 (p.2 - 1) (by omega), hz (p.1 + 1) p.2 (by omega), hz p.1 (p.2 + 1) (by omega),
      hz (p.1 + 1) (p.2 - 1) (by omega), hz (p.1 - 1) (p.2 + 1) (by omega)]
  have hd_sum := HasDerivWithinAt.fun_sum (u := S2) fun p _ ↦
    (hP.hasDerivWithinAt_prob p.1 p.2 ht).const_mul (φ p.1 p.2)
  have hfin : ∀ (ψ : ℕ → ℕ → ℝ) (f : ℕ × ℕ → ℕ),
      Summable fun p : ℕ × ℕ ↦ |ψ p.1 p.2| * (f p : ℝ) *
        |P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2}| := fun _ _ ↦
    summable_of_ne_finset_zero (s := S2) fun p hp ↦ by rw [hq_S2 ht p hp, abs_zero, mul_zero]
  have hts1 : (∑ p ∈ S2, φ p.1 p.2 * bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t p.1 p.2) =
      ∑' p : ℕ × ℕ, φ p.1 p.2 * bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
        (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t p.1 p.2 :=
    (tsum_eq_sum fun p hp ↦ by rw [hrhs_zero p hp, mul_zero]).symm
  have hsum_adj : (∑ p ∈ S2, φ p.1 p.2 * bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t p.1 p.2) =
      ∫ ω, bdmGen (lam₁ t) (lam₂ t) (mu₁ t) (mu₂ t) (eta₁ t) (eta₂ t) φ (N₁ t ω) (N₂ t ω) ∂P := by
    rw [hts1, tsum_bdmStateRHS_eq_tsum_bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t φ
      (hfin φ Prod.fst) (hfin φ Prod.snd)
      (hfin (fun h k ↦ φ (h + 1) k) Prod.fst) (hfin (fun h k ↦ φ h (k + 1)) Prod.snd)
      (hfin (fun h k ↦ φ (h - 1) k) Prod.fst) (hfin (fun h k ↦ φ h (k - 1)) Prod.snd)
      (hfin (fun h k ↦ φ (h - 1) (k + 1)) Prod.fst) (hfin (fun h k ↦ φ (h + 1) (k - 1)) Prod.snd),
      hint_eq ht]
    exact tsum_eq_sum fun p hp ↦ by rw [hq_S2 ht p hp, mul_zero]
  rw [← hsum_adj]
  refine hd_sum.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ); exact hint_eq hτ φ

/-- Series representation of `bdmPGF` under geometric tail domination when
$\max(|u|, |v|) \cdot r < 1$. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_eq_tsum_of_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    {t C r u v : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (htail : ∀ h k, P.real {ω | N₁ t ω = h ∧ N₂ t ω = k} ≤ C * r ^ (h + k))
    (huv : max |u| |v| * r < 1) :
    bdmPGF P N₁ N₂ t u v =
      ∑' p : ℕ × ℕ, u ^ p.1 * v ^ p.2 * P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2} := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  refine (integrable_and_integral_eq_tsum_prob hm.1 hm.2 (fun h k ↦ u ^ h * v ^ k) ?_).2
  refine ((summable_prod_poly_geom (by positivity) huv 0).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun p ↦ ?_
  rw [abs_mul, abs_pow, abs_pow]
  exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left |u| |v|) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right |u| |v|) _) (by positivity) (by positivity))
    (htail p.1 p.2) measureReal_nonneg (by positivity)).trans_eq (by rw [← pow_add, mul_pow]; ring)

/-- Series representation of `bdmPGF` for a bounded-total-population process. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_eq_tsum_of_ae_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ M : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    (hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    bdmPGF P N₁ N₂ t u v =
      ∑' p : ℕ × ℕ, u ^ p.1 * v ^ p.2 * P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2} := by
  have := hP.isProbabilityMeasure
  let r₀ : ℝ := 1 / (2 * (max |u| |v| + 1))
  have hge1 : 1 ≤ max |u| |v| + 1 := by linarith [le_max_left |u| |v|, abs_nonneg u]
  exact hP.bdmPGF_eq_tsum_of_tail_le ht (r := r₀) (by positivity)
    (tail_le_of_ae_add_le (hM ht) (by positivity)
      (by dsimp [r₀]; rw [div_le_one (by positivity)]; linarith))
    (by dsimp [r₀]; rw [mul_one_div, div_lt_one (by positivity)]; linarith)

/-- **Joint PGF partial differential equation for bounded-total-population processes**: if
$N_1(t) + N_2(t) \le M$ almost surely for all $t \ge 0$, then $G(t, u, v) = \mathrm{bdmPGF}$
satisfies the first-order PDE for all $t \ge 0$ and all $u, v \in \mathbb{R}$. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_bdmPGF_of_ae_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ M : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    (hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ u v)
      ((lam₁ t * u ^ 2 - (lam₁ t + mu₁ t + eta₁ t) * u + mu₁ t + eta₁ t * v) *
          deriv (fun x ↦ bdmPGF P N₁ N₂ t x v) u +
        (lam₂ t * v ^ 2 - (lam₂ t + mu₂ t + eta₂ t) * v + mu₂ t + eta₂ t * u) *
          deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) v) (Ici 0) t := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  let r₀ : ℝ := 1 / (2 * (max |u| |v| + 1))
  have hge1 : 1 ≤ max |u| |v| + 1 := by linarith [le_max_left |u| |v|, abs_nonneg u]
  obtain ⟨⟨hdu, hint1⟩, ⟨hdv, hint2⟩⟩ := deriv_bdmPGF_both_of_tail_le hm.1 hm.2
    (C := r₀⁻¹ ^ M) (r := r₀) (by positivity) (by positivity)
    (tail_le_of_ae_add_le (hM ht) (by positivity)
      (by dsimp [r₀]; rw [div_le_one (by positivity)]; linarith))
    (by dsimp [r₀]; rw [mul_one_div, div_lt_one (by positivity)]; linarith)
  refine (hP.hasDerivWithinAt_integral_of_ae_add_le hM (fun h k ↦ u ^ h * v ^ k) ht).congr_deriv ?_
  simp_rw [bdmGen_pow_mul_pow]
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
    hdu, hdv]

/-- Master expectation-evolution equation for **infinite-support processes** under local geometric
tail domination on $[0, t + 1]$ and polynomial-exponential growth of `φ`. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_integral_of_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    {t C r K R L : ℝ} {d : ℕ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hK : 0 ≤ K) (hR : 0 < R) (hRr : R * r < 1) (hL : 0 ≤ L)
    (hrates : ∀ τ ∈ Icc 0 (t + 1),
      |lam₁ τ| ≤ L ∧ |lam₂ τ| ≤ L ∧ |mu₁ τ| ≤ L ∧ |mu₂ τ| ≤ L ∧ |eta₁ τ| ≤ L ∧ |eta₂ τ| ≤ L)
    (htail : ∀ τ ∈ Icc 0 (t + 1), ∀ h k, P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} ≤ C * r ^ (h + k))
    {φ : ℕ → ℕ → ℝ} (hφ : ∀ h k, |φ h k| ≤ K * ((h : ℝ) + (k : ℝ) + 1) ^ d * R ^ (h + k)) :
    HasDerivWithinAt (fun τ ↦ ∫ ω, φ (N₁ τ ω) (N₂ τ ω) ∂P)
      (∫ ω, bdmGen (lam₁ t) (lam₂ t) (mu₁ t) (mu₂ t) (eta₁ t) (eta₂ t) φ
        (N₁ t ω) (N₂ t ω) ∂P) (Ici 0) t := by
  have := hP.isProbabilityMeasure
  let r' : ℝ := max r (1 / (2 * R))
  have hr'_pos : 0 < r' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let s : ℝ := R * r'
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 := by
    dsimp [s, r']; rw [mul_max_of_nonneg _ _ hR.le]; exact max_lt hRr (by field_simp; norm_num)
  have hq_bd : ∀ τ ∈ Icc 0 (t + 1), ∀ h k,
      P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} ≤ C * r' ^ (h + k) := fun τ hτ h k ↦
    (htail τ hτ h k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_max_left _ _) _) hC)
  have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  let C_sh : ℝ := K * 2 ^ d * (1 + R + R⁻¹)
  have hφ_sh : ∀ (h' k' h k : ℕ), h' + k' ≤ h + k + 1 → h + k ≤ h' + k' + 1 →
      |φ h' k'| ≤ C_sh * (((h : ℝ) + (k : ℝ) + 1) ^ d * R ^ (h + k)) := fun h' k' h k ha hb ↦ by
    have hp : (h' : ℝ) + (k' : ℝ) + 1 ≤ 2 * ((h : ℝ) + (k : ℝ) + 1) := by
      exact_mod_cast (by omega : h' + k' + 1 ≤ 2 * (h + k + 1))
    exact (hφ h' k').trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp d) hK)
      (pow_shift_le hR ha hb) (by positivity) (by positivity)).trans_eq
      (by dsimp [C_sh]; rw [mul_pow]; ring))
  have hshift_sum : ∀ (ψ : ℕ → ℕ → ℝ) (f : ℕ × ℕ → ℕ), (∀ p, (f p : ℝ) ≤ p.1 + p.2 + 1) →
      (∀ h k, |ψ h k| ≤ C_sh * (((h : ℝ) + (k : ℝ) + 1) ^ d * R ^ (h + k))) →
      Summable fun p : ℕ × ℕ ↦
        |ψ p.1 p.2| * (f p : ℝ) * |P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2}| :=
    fun ψ f hf hψ ↦ ((summable_prod_poly_geom hs_pos.le hs_lt (d + 1)).mul_left
      (C_sh * C)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (mul_le_mul (mul_le_mul (hψ p.1 p.2) (hf p) (Nat.cast_nonneg _) (by positivity))
        (hq_bd t ht_mem p.1 p.2) measureReal_nonneg (by positivity)).trans_eq
        (by dsimp [s]; rw [pow_succ, mul_pow]; ring)
  let B : ℕ × ℕ → ℝ := fun p ↦ (18 * K * L * C * (1 + r' + r'⁻¹)) *
    (((p.1 : ℝ) + (p.2 : ℝ) + 1) ^ (d + 1) * s ^ (p.1 + p.2))
  have hB_sum : Summable B := (summable_prod_poly_geom hs_pos.le hs_lt (d + 1)).mul_left _
  have hrhs_bd : ∀ p : ℕ × ℕ, ∀ τ ∈ Icc 0 (t + 1),
      |φ p.1 p.2 * bdmStateRHS lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
        (fun τ' h' k' ↦ P.real {ω | N₁ τ' ω = h' ∧ N₂ τ' ω = k'}) τ p.1 p.2| ≤ B p :=
    fun ⟨h, k⟩ τ hτ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hφ h k) (abs_bdmStateRHS_le hL hC hr'_pos (hrates τ hτ)
        (fun _ _ ↦ measureReal_nonneg) (hq_bd τ hτ) h k) (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp [B, s]; rw [pow_succ, mul_pow]; ring)
  have hsum_val : ∀ τ ∈ Icc 0 (t + 1),
      Summable fun p : ℕ × ℕ ↦ |φ p.1 p.2| * P.real {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} :=
    fun τ hτ ↦ ((summable_prod_poly_geom hs_pos.le hs_lt d).mul_left (K * C)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ (mul_le_mul (hφ p.1 p.2) (hq_bd τ hτ p.1 p.2)
        measureReal_nonneg (by positivity)).trans_eq (by dsimp [s]; rw [mul_pow]; ring)
  have hg0 : Summable fun p : ℕ × ℕ ↦ φ p.1 p.2 * P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2} :=
    (hsum_val t ht_mem).of_norm_bounded fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  have hd_Icc := hasDerivWithinAt_tsum_of_convex (convex_Icc 0 (t + 1)) ht_mem hB_sum hg0
    (fun p τ hτ ↦ ((hP.hasDerivWithinAt_prob p.1 p.2 hτ.1).const_mul (φ p.1 p.2)).mono
      Icc_subset_Ici_self) hrhs_bd
  have hmem_nhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one t))]
      with x hx1 hx2; exact ⟨hx1, hx2⟩
  have hgen_sum : Summable fun p : ℕ × ℕ ↦
      |bdmGen (lam₁ t) (lam₂ t) (mu₁ t) (mu₂ t) (eta₁ t) (eta₂ t) φ p.1 p.2| *
        P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2} :=
    ((summable_prod_poly_geom hs_pos.le hs_lt (d + 1)).mul_left (12 * L * C_sh * C)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun ⟨h, k⟩ ↦
        (mul_le_mul (abs_bdmGen_le hL (hrates t ht_mem) fun h' k' ha hb ↦ hφ_sh h' k' h k ha hb)
          (hq_bd t ht_mem h k) measureReal_nonneg (by positivity)).trans_eq
          (by dsimp [s]; rw [pow_succ, mul_pow]; ring)
  have hf1 : ∀ p : ℕ × ℕ, (p.1 : ℝ) ≤ p.1 + p.2 + 1 := fun p ↦ by
    linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
  have hf2 : ∀ p : ℕ × ℕ, (p.2 : ℝ) ≤ p.1 + p.2 + 1 := fun p ↦ by
    linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]
  have hm_t := hP.measurable_eval ht
  have hadj := (tsum_bdmStateRHS_eq_tsum_bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) t φ
      (hshift_sum φ Prod.fst hf1 fun h k ↦ hφ_sh h k h k (by omega) (by omega))
      (hshift_sum φ Prod.snd hf2 fun h k ↦ hφ_sh h k h k (by omega) (by omega))
      (hshift_sum (fun h k ↦ φ (h + 1) k) Prod.fst hf1
        fun h k ↦ hφ_sh (h + 1) k h k (by omega) (by omega))
      (hshift_sum (fun h k ↦ φ h (k + 1)) Prod.snd hf2
        fun h k ↦ hφ_sh h (k + 1) h k (by omega) (by omega))
      (hshift_sum (fun h k ↦ φ (h - 1) k) Prod.fst hf1
        fun h k ↦ hφ_sh (h - 1) k h k (by omega) (by omega))
      (hshift_sum (fun h k ↦ φ h (k - 1)) Prod.snd hf2
        fun h k ↦ hφ_sh h (k - 1) h k (by omega) (by omega))
      (hshift_sum (fun h k ↦ φ (h - 1) (k + 1)) Prod.fst hf1
        fun h k ↦ hφ_sh (h - 1) (k + 1) h k (by omega) (by omega))
      (hshift_sum (fun h k ↦ φ (h + 1) (k - 1)) Prod.snd hf2
        fun h k ↦ hφ_sh (h + 1) (k - 1) h k (by omega) (by omega))).trans
      (integrable_and_integral_eq_tsum_prob hm_t.1 hm_t.2
        (bdmGen (lam₁ t) (lam₂ t) (mu₁ t) (mu₂ t) (eta₁ t) (eta₂ t) φ) hgen_sum).2.symm
  rw [← hadj]
  refine (hd_Icc.mono_of_mem_nhdsWithin hmem_nhds).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [hmem_nhds] with τ hτ
  have hm := hP.measurable_eval hτ.1
  exact (integrable_and_integral_eq_tsum_prob hm.1 hm.2 φ (hsum_val τ hτ)).2

/-- **Joint PGF partial differential equation for general infinite-support processes** under local
geometric tail domination on $[0, t + 1]$ whenever $\max(|u|, |v|) \cdot r < 1$. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_bdmPGF_of_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    {t C r L u v : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hrates : ∀ τ ∈ Icc 0 (t + 1),
      |lam₁ τ| ≤ L ∧ |lam₂ τ| ≤ L ∧ |mu₁ τ| ≤ L ∧ |mu₂ τ| ≤ L ∧ |eta₁ τ| ≤ L ∧ |eta₂ τ| ≤ L)
    (htail : ∀ τ ∈ Icc 0 (t + 1), ∀ h k, P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} ≤ C * r ^ (h + k))
    (huv : max |u| |v| * r < 1) :
    HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ u v)
      ((lam₁ t * u ^ 2 - (lam₁ t + mu₁ t + eta₁ t) * u + mu₁ t + eta₁ t * v) *
          deriv (fun x ↦ bdmPGF P N₁ N₂ t x v) u +
        (lam₂ t * v ^ 2 - (lam₂ t + mu₂ t + eta₂ t) * v + mu₂ t + eta₂ t * u) *
          deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) v) (Ici 0) t := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  obtain ⟨⟨hdu, hint1⟩, ⟨hdv, hint2⟩⟩ :=
    deriv_bdmPGF_both_of_tail_le hm.1 hm.2 hC hr (htail t ⟨ht, by linarith⟩) huv
  obtain ⟨R, hR_pos, hmax_lt, hRr⟩ := exists_radius_of_mul_lt_one hr huv
  have hmain := hP.hasDerivWithinAt_integral_of_tail_le
    (φ := fun h k ↦ u ^ h * v ^ k) (d := 0) (K := 1) (R := R)
    ht hC hr zero_le_one hR_pos hRr hL hrates htail fun h k ↦ by
      simp only [abs_mul, abs_pow, pow_zero, one_mul, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((le_max_left |u| |v|).trans hmax_lt.le) _)
        (pow_le_pow_left₀ (abs_nonneg _) ((le_max_right |u| |v|).trans hmax_lt.le) _)
        (by positivity) (by positivity)
  refine hmain.congr_deriv ?_; simp_rw [bdmGen_pow_mul_pow]
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
    hdu, hdv]

/-! ### 2. First-Order Moments of Homogeneous Birth-Death-Migration Processes -/

/-- Total net damping parameter $L = -\lambda_1 + \mu_1 + \eta_1 - \lambda_2 + \mu_2 + \eta_2$. -/
def bdmL (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) : ℝ :=
  -lam₁ + mu₁ + eta₁ - lam₂ + mu₂ + eta₂

/-- Definitional unfolding of `bdmL`. -/
lemma bdmL_def (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) :
    bdmL lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ = -lam₁ + mu₁ + eta₁ - lam₂ + mu₂ + eta₂ := by rfl

/-- Net damping asymmetry $M = (-\lambda_1 + \mu_1 + \eta_1) - (-\lambda_2 + \mu_2 + \eta_2)$. -/
def bdmM (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) : ℝ :=
  (-lam₁ + mu₁ + eta₁) - (-lam₂ + mu₂ + eta₂)

/-- Definitional unfolding of `bdmM`. -/
lemma bdmM_def (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) :
    bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ = (-lam₁ + mu₁ + eta₁) - (-lam₂ + mu₂ + eta₂) := by rfl

/-- Spectral gap parameter $R = \sqrt{M^2 + 4\eta_1\eta_2}$. -/
def bdmR (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) : ℝ :=
  Real.sqrt (bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂)

/-- Definitional unfolding of `bdmR`. -/
lemma bdmR_def (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) :
    bdmR lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ =
      Real.sqrt (bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂) := by rfl

/-- Closed-form first-order moment $\mathbb{E}[N_1(t)]$ of a homogeneous birth-death-migration
process starting at $(n_1, n_2)$, including the confluent $R = 0$ limit. -/
def bdmMean₁ (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t : ℝ) : ℝ :=
  let L := bdmL lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
  let M := bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
  let R := bdmR lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
  if R = 0 then
    Real.exp (-L * t / 2) * ((n₁ : ℝ) + ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) * t)
  else
    (n₁ : ℝ) * Real.exp (-L * t / 2) / 2 * (Real.exp (R * t / 2) + Real.exp (-R * t / 2)) +
      Real.exp (-L * t / 2) / R * ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) *
        (Real.exp (R * t / 2) - Real.exp (-R * t / 2))

/-- Definitional unfolding of `bdmMean₁`. -/
lemma bdmMean₁_def (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t =
      let L := bdmL lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      let M := bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      let R := bdmR lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
      if R = 0 then
        Real.exp (-L * t / 2) * ((n₁ : ℝ) + ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) * t)
      else
        (n₁ : ℝ) * Real.exp (-L * t / 2) / 2 * (Real.exp (R * t / 2) + Real.exp (-R * t / 2)) +
          Real.exp (-L * t / 2) / R * ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) *
            (Real.exp (R * t / 2) - Real.exp (-R * t / 2)) := by rfl

/-- Closed-form first-order moment $\mathbb{E}[N_2(t)]$,
obtained by swapping subscripts $1 \leftrightarrow 2$. -/
def bdmMean₂ (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t : ℝ) : ℝ :=
  bdmMean₁ n₂ n₁ lam₂ lam₁ mu₂ mu₁ eta₂ eta₁ t

/-- Definitional unfolding of `bdmMean₂`. -/
lemma bdmMean₂_def (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t =
      bdmMean₁ n₂ n₁ lam₂ lam₁ mu₂ mu₁ eta₂ eta₁ t := by rfl

/-- Initial value `bdmMean₁ ... 0 = n₁`. -/
@[simp]
theorem bdmMean₁_zero (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) :
    bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ 0 = n₁ := by
  rw [bdmMean₁_def]; dsimp; split_ifs <;> simp; ring

/-- Initial value `bdmMean₂ ... 0 = n₂`. -/
@[simp]
theorem bdmMean₂_zero (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) :
    bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ 0 = n₂ :=
  bdmMean₁_zero n₂ n₁ lam₂ lam₁ mu₂ mu₁ eta₂ eta₁

section Section2Helpers

private lemma eq_zero_of_hasDerivWithinAt_Ici_linear {u : ℝ → ℝ} {c : ℝ} (hu0 : u 0 = 0)
    (hdu : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (c * u t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : u t = 0 := by
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-c * s)
  have hgd : ∀ ⦃s : ℝ⦄, 0 ≤ s → HasDerivWithinAt g 0 (Ici s) s := fun s hs ↦ by
    have he : HasDerivWithinAt (fun τ ↦ Real.exp (-c * τ)) (-c * Real.exp (-c * s)) (Ici s) s :=
      (((Real.hasDerivAt_exp (-c * s)).comp s ((hasDerivAt_id s).const_mul (-c))).congr_deriv
        (by ring)).hasDerivWithinAt
    exact (((hdu hs).mono (Ici_subset_Ici.mpr hs)).mul he).congr_deriv (by ring)
  have huc : ContinuousOn u (Icc 0 t) := fun s hs ↦
    (hdu hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hgc : ContinuousOn g (Icc 0 t) :=
    huc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hgt : g t = g 0 := eq_const_of_hasDerivWithinAt_Ici_zero ht hgc fun s hs ↦ hgd hs.1
  dsimp [g] at hgt; rw [hu0, zero_mul] at hgt
  exact (mul_eq_zero.mp hgt).resolve_right (Real.exp_ne_zero _)

private lemma hasDerivAt_exp_linear (a t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (a * τ)) (a * Real.exp (a * t)) t :=
  ((Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)

private lemma integrable_poly_of_ae_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} {M : ℕ} (hmX : Measurable X) (hmY : Measurable Y)
    (hM : ∀ᵐ ω ∂P, X ω + Y ω ≤ M) (φ : ℕ → ℕ → ℝ) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P :=
  (integrable_and_integral_eq_tsum_prob hmX hmY φ
    (summable_of_ne_finset_zero (s := Finset.range (M + 1) ×ˢ Finset.range (M + 1)) fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rw [prob_eq_zero_of_ae_add_le hM (by rcases hp with h1 | h2 <;> omega), mul_zero])).1

private lemma integrable_poly_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hmX : Measurable X) (hmY : Measurable Y)
    {C r K : ℝ} {d : ℕ} (_hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htail : ∀ h k, P.real {ω | X ω = h ∧ Y ω = k} ≤ C * r ^ (h + k))
    {φ : ℕ → ℕ → ℝ} (hφ : ∀ h k, |φ h k| ≤ K * ((h : ℝ) + (k : ℝ) + 1) ^ d) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg (φ 0 0)).trans (hφ 0 0)
  exact (integrable_and_integral_eq_tsum_prob hmX hmY φ
    (((summable_prod_poly_geom hr0 hr1 d).mul_left (K * C)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ (mul_le_mul (hφ p.1 p.2) (htail p.1 p.2)
        measureReal_nonneg (mul_nonneg hK (by positivity))).trans_eq (by ring))).1

end Section2Helpers

/-- Exact two-sided time derivative of `bdmMean₁` when $M^2 + 4\eta_1\eta_2 \ge 0$. -/
theorem hasDerivAt_bdmMean₁ {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂) (t : ℝ) :
    HasDerivAt (bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
      ((lam₁ - mu₁ - eta₁) * bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t +
        eta₂ * bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t) t := by
  let L := bdmL lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
  let M := bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
  let R := bdmR lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
  have hLM : lam₁ - mu₁ - eta₁ = -(L + M) / 2 := by dsimp [L, M, bdmL, bdmM]; ring
  have hL_sw : bdmL lam₂ lam₁ mu₂ mu₁ eta₂ eta₁ = L := by dsimp [L, bdmL]; ring
  have hM_sw : bdmM lam₂ lam₁ mu₂ mu₁ eta₂ eta₁ = -M := by dsimp [M, bdmM]; ring
  have hR_sw : bdmR lam₂ lam₁ mu₂ mu₁ eta₂ eta₁ = R := by
    dsimp [R, bdmR]; rw [hM_sw]; congr 1; ring
  have hR_sq : R ^ 2 = M ^ 2 + 4 * eta₁ * eta₂ := Real.sq_sqrt hdisc
  by_cases hR0 : R = 0
  · have hfn : bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ = fun τ ↦
        Real.exp (-L / 2 * τ) * ((n₁ : ℝ) + ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) * τ) := by
      ext τ; rw [bdmMean₁_def]; dsimp only
      change (if R = 0 then _ else _) = _
      simp only [hR0, ↓reduceIte]
      rw [show -L * τ / 2 = -L / 2 * τ by ring]
    have hm2 : bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t =
        Real.exp (-L / 2 * t) * ((n₂ : ℝ) + ((n₁ : ℝ) * eta₁ + (n₂ : ℝ) * M / 2) * t) := by
      rw [bdmMean₂_def, bdmMean₁_def]; dsimp only
      rw [hL_sw, hM_sw, hR_sw]
      simp only [hR0, ↓reduceIte]
      rw [show -L * t / 2 = -L / 2 * t by ring]; ring_nf
    rw [hfn]
    have hd1 := hasDerivAt_exp_linear (-L / 2) t
    have hd2 : HasDerivAt (fun τ ↦ (n₁ : ℝ) + ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) * τ)
        ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2)).const_add
        (n₁ : ℝ)
    refine (hd1.mul hd2).congr_deriv ?_
    rw [hm2, hLM]; rw [hR0] at hR_sq
    linear_combination (n₁ : ℝ) * t * Real.exp (-L / 2 * t) / 4 * hR_sq
  · have hfn : bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ = fun τ ↦
        ((n₁ : ℝ) / 2 + ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) / R) *
            Real.exp ((-L + R) / 2 * τ) +
          ((n₁ : ℝ) / 2 - ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) / R) *
            Real.exp ((-L - R) / 2 * τ) := by
      ext τ; rw [bdmMean₁_def]; dsimp only
      change (if R = 0 then _ else _) = _
      simp only [hR0, ↓reduceIte]
      have hp : Real.exp (-L * τ / 2) * Real.exp (R * τ / 2) = Real.exp ((-L + R) / 2 * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm : Real.exp (-L * τ / 2) * Real.exp (-R * τ / 2) = Real.exp ((-L - R) / 2 * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination ((n₁ : ℝ) / 2 + ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) / R) * hp +
        ((n₁ : ℝ) / 2 - ((n₂ : ℝ) * eta₂ - (n₁ : ℝ) * M / 2) / R) * hm
    have hm2 : bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t =
        ((n₂ : ℝ) / 2 + ((n₁ : ℝ) * eta₁ + (n₂ : ℝ) * M / 2) / R) *
            Real.exp ((-L + R) / 2 * t) +
          ((n₂ : ℝ) / 2 - ((n₁ : ℝ) * eta₁ + (n₂ : ℝ) * M / 2) / R) *
            Real.exp ((-L - R) / 2 * t) := by
      rw [bdmMean₂_def, bdmMean₁_def]; dsimp only
      rw [hL_sw, hM_sw, hR_sw]
      simp only [hR0, ↓reduceIte]
      have hp : Real.exp (-L * t / 2) * Real.exp (R * t / 2) = Real.exp ((-L + R) / 2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm : Real.exp (-L * t / 2) * Real.exp (-R * t / 2) = Real.exp ((-L - R) / 2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination ((n₂ : ℝ) / 2 + ((n₁ : ℝ) * eta₁ + (n₂ : ℝ) * M / 2) / R) * hp +
        ((n₂ : ℝ) / 2 - ((n₁ : ℝ) * eta₁ + (n₂ : ℝ) * M / 2) / R) * hm
    rw [hfn]
    refine (((hasDerivAt_exp_linear ((-L + R) / 2) t).const_mul _).add
      ((hasDerivAt_exp_linear ((-L - R) / 2) t).const_mul _)).congr_deriv ?_
    rw [hm2, hLM, show ((-L + R) / 2) * t = (-L + R) * t / 2 by ring]
    field_simp [hR0]
    rw [show ((-L + R) * t / 2) = (-L + R) / 2 * t by ring,
      show t * (-L - R) / 2 = (-L - R) / 2 * t by ring]
    linear_combination (n₁ : ℝ) * (Real.exp ((-L + R) / 2 * t) - Real.exp ((-L - R) / 2 * t)) *
      hR_sq

/-- Exact two-sided time derivative of `bdmMean₂` when $M^2 + 4\eta_1\eta_2 \ge 0$. -/
theorem hasDerivAt_bdmMean₂ {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂) (t : ℝ) :
    HasDerivAt (bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
      ((lam₂ - mu₂ - eta₂) * bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t +
        eta₁ * bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t) t := by
  have hdisc' : 0 ≤ bdmM lam₂ lam₁ mu₂ mu₁ eta₂ eta₁ ^ 2 + 4 * eta₂ * eta₁ := by
    convert hdisc using 1; dsimp [bdmM]; ring
  exact hasDerivAt_bdmMean₁ hdisc' t

/-- **Uniqueness and exact closed form for the first-order moment ODE system**: any functions
`m₁, m₂` starting at `(n₁, n₂)` and solving the linear system on `[0, ∞)` equal `bdmMean₁` and
`bdmMean₂`. -/
theorem eq_bdmMean_of_hasDerivWithinAt {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂)
    {m₁ m₂ : ℝ → ℝ} (hm₁0 : m₁ 0 = n₁) (hm₂0 : m₂ 0 = n₂)
    (hdm₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt m₁ ((lam₁ - mu₁ - eta₁) * m₁ t + eta₂ * m₂ t) (Ici 0) t)
    (hdm₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt m₂ ((lam₂ - mu₂ - eta₂) * m₂ t + eta₁ * m₁ t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    m₁ t = bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t ∧
      m₂ t = bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t := by
  let x₁ : ℝ → ℝ := fun s ↦ m₁ s - bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ s
  let x₂ : ℝ → ℝ := fun s ↦ m₂ s - bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ s
  let a₁ := lam₁ - mu₁ - eta₁
  let a₂ := lam₂ - mu₂ - eta₂
  have hx₁0 : x₁ 0 = 0 := by dsimp [x₁]; rw [hm₁0, bdmMean₁_zero, sub_self]
  have hx₂0 : x₂ 0 = 0 := by dsimp [x₂]; rw [hm₂0, bdmMean₂_zero, sub_self]
  have hdx₁ : ∀ ⦃s : ℝ⦄, 0 ≤ s → HasDerivWithinAt x₁ (a₁ * x₁ s + eta₂ * x₂ s) (Ici 0) s :=
    fun s hs ↦ ((hdm₁ hs).sub (hasDerivAt_bdmMean₁ hdisc s).hasDerivWithinAt).congr_deriv
      (by dsimp [x₁, x₂, a₁]; ring)
  have hdx₂ : ∀ ⦃s : ℝ⦄, 0 ≤ s → HasDerivWithinAt x₂ (a₂ * x₂ s + eta₁ * x₁ s) (Ici 0) s :=
    fun s hs ↦ ((hdm₂ hs).sub (hasDerivAt_bdmMean₂ hdisc s).hasDerivWithinAt).congr_deriv
      (by dsimp [x₁, x₂, a₂]; ring)
  suffices h0 : x₁ t = 0 ∧ x₂ t = 0 by exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
  by_cases he₂ : eta₂ = 0
  · have hx₁_z : ∀ ⦃s : ℝ⦄, 0 ≤ s → x₁ s = 0 := fun s hs ↦
      eq_zero_of_hasDerivWithinAt_Ici_linear (c := a₁) hx₁0
        (fun τ hτ ↦ (hdx₁ hτ).congr_deriv (by rw [he₂, zero_mul, add_zero])) hs
    have hx₂_z : x₂ t = 0 := eq_zero_of_hasDerivWithinAt_Ici_linear (c := a₂) hx₂0
      (fun τ hτ ↦ (hdx₂ hτ).congr_deriv (by rw [hx₁_z hτ, mul_zero, add_zero])) ht
    exact ⟨hx₁_z ht, hx₂_z⟩
  · let r := bdmR lam₁ lam₂ mu₁ mu₂ eta₁ eta₂
    have hM_eq : bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ = a₂ - a₁ := by dsimp [bdmM, a₁, a₂]; ring
    have hr_sq : r ^ 2 = (a₂ - a₁) ^ 2 + 4 * eta₁ * eta₂ := by
      dsimp [r, bdmR]; rw [← hM_eq]; exact Real.sq_sqrt hdisc
    let lam_p := (a₁ + a₂ + r) / 2
    let u : ℝ → ℝ := fun s ↦ (lam_p - a₂) * x₁ s + eta₂ * x₂ s
    have hu_alg : ∀ s, (lam_p - a₂) * (a₁ * x₁ s + eta₂ * x₂ s) + eta₂ * (a₂ * x₂ s + eta₁ * x₁ s) =
        lam_p * ((lam_p - a₂) * x₁ s + eta₂ * x₂ s) := fun s ↦ by
      dsimp [lam_p, a₁, a₂, x₁, x₂] at hr_sq ⊢
      linear_combination -(m₁ s - bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ s) / 4 * hr_sq
    have hu_z : ∀ ⦃s : ℝ⦄, 0 ≤ s → u s = 0 := fun s hs ↦
      eq_zero_of_hasDerivWithinAt_Ici_linear (by dsimp [u]; rw [hx₁0, hx₂0]; ring)
        (fun τ hτ ↦ (((hdx₁ hτ).const_mul (lam_p - a₂)).add ((hdx₂ hτ).const_mul eta₂)).congr_deriv
          (hu_alg τ)) hs
    have hx₁_z : x₁ t = 0 := eq_zero_of_hasDerivWithinAt_Ici_linear hx₁0
      (c := (a₁ + a₂ - r) / 2)
      (fun τ hτ ↦ (hdx₁ hτ).congr_deriv (by
        have huτ := hu_z hτ; dsimp [u, lam_p] at huτ; linarith)) ht
    have hut := hu_z ht; dsimp [u] at hut; rw [hx₁_z, mul_zero, zero_add] at hut
    exact ⟨hx₁_z, (mul_eq_zero.mp hut).resolve_left he₂⟩

/-- **First-order moments of a bounded-total-population homogeneous birth-death-migration
process**. -/
theorem IsBirthDeathMigrationProcess.expectation_eq_bdmMean_of_ae_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ M : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂)
    (hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (N₁ t ω : ℝ) ∂P) = bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t ∧
      (∫ ω, (N₂ t ω : ℝ) ∂P) = bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t := by
  have := hP.isProbabilityMeasure
  have h01 : (∫ ω, (N₁ 0 ω : ℝ) ∂P) = n₁ := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.1]), integral_const, probReal_univ,
      one_smul]
  have h02 : (∫ ω, (N₂ 0 ω : ℝ) ∂P) = n₂ := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.2]), integral_const, probReal_univ,
      one_smul]
  refine eq_bdmMean_of_hasDerivWithinAt (m₁ := fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) ∂P)
    (m₂ := fun τ ↦ ∫ ω, (N₂ τ ω : ℝ) ∂P) hdisc h01 h02 (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht
  · have hm := hP.measurable_eval hs
    have hi1 := integrable_poly_of_ae_add_le hm.1 hm.2 (hM hs) fun h _ ↦ (h : ℝ)
    have hi2 := integrable_poly_of_ae_add_le hm.1 hm.2 (hM hs) fun _ k ↦ (k : ℝ)
    refine (hP.hasDerivWithinAt_integral_of_ae_add_le hM (fun h _ ↦ (h : ℝ)) hs).congr_deriv ?_
    have hgen : ∀ h k : ℕ, bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun i _ ↦ (i : ℝ)) h k =
        (lam₁ - mu₁ - eta₁) * (h : ℝ) + eta₂ * (k : ℝ) := fun h k ↦ by
      rw [bdmGen_def]; rcases h with _ | h <;> push_cast <;> ring
    simp_rw [hgen]; rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul]
  · have hm := hP.measurable_eval hs
    have hi1 := integrable_poly_of_ae_add_le hm.1 hm.2 (hM hs) fun h _ ↦ (h : ℝ)
    have hi2 := integrable_poly_of_ae_add_le hm.1 hm.2 (hM hs) fun _ k ↦ (k : ℝ)
    refine (hP.hasDerivWithinAt_integral_of_ae_add_le hM (fun _ k ↦ (k : ℝ)) hs).congr_deriv ?_
    have hgen : ∀ h k : ℕ, bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun _ j ↦ (j : ℝ)) h k =
        (lam₂ - mu₂ - eta₂) * (k : ℝ) + eta₁ * (h : ℝ) := fun h k ↦ by
      rw [bdmGen_def]; rcases k with _ | k <;> push_cast <;> ring
    simp_rw [hgen]; rw [integral_add (hi2.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul]

/-- **First-order moments of an infinite-support homogeneous birth-death-migration process** under
local geometric tail domination. -/
theorem IsBirthDeathMigrationProcess.expectation_eq_bdmMean_of_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂)
    (htail : ∀ T ≥ 0, ∃ C ≥ 0, ∃ r ≥ 0, r < 1 ∧
      ∀ τ ∈ Icc 0 T, ∀ h k, P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} ≤ C * r ^ (h + k))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (N₁ t ω : ℝ) ∂P) = bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t ∧
      (∫ ω, (N₂ t ω : ℝ) ∂P) = bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t := by
  have := hP.isProbabilityMeasure
  let Lr : ℝ := |lam₁| + |lam₂| + |mu₁| + |mu₂| + |eta₁| + |eta₂|
  have hLr : |lam₁| ≤ Lr ∧ |lam₂| ≤ Lr ∧ |mu₁| ≤ Lr ∧ |mu₂| ≤ Lr ∧ |eta₁| ≤ Lr ∧ |eta₂| ≤ Lr := by
    dsimp [Lr]
    have := abs_nonneg lam₁; have := abs_nonneg lam₂; have := abs_nonneg mu₁
    have := abs_nonneg mu₂; have := abs_nonneg eta₁; have := abs_nonneg eta₂
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h01 : (∫ ω, (N₁ 0 ω : ℝ) ∂P) = n₁ := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.1]), integral_const, probReal_univ,
      one_smul]
  have h02 : (∫ ω, (N₂ 0 ω : ℝ) ∂P) = n₂ := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.2]), integral_const, probReal_univ,
      one_smul]
  refine eq_bdmMean_of_hasDerivWithinAt (m₁ := fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) ∂P)
    (m₂ := fun τ ↦ ∫ ω, (N₂ τ ω : ℝ) ∂P) hdisc h01 h02 (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht
  · obtain ⟨C, hC, r, hr0, hr1, hts⟩ := htail (s + 1) (by linarith)
    have hm := hP.measurable_eval hs; have hs_mem : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
    have hb1 : ∀ h k : ℕ, |(h : ℝ)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 1 := fun h k ↦ by
      rw [Nat.abs_cast, one_mul, pow_one]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hb2 : ∀ h k : ℕ, |(k : ℝ)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 1 := fun h k ↦ by
      rw [Nat.abs_cast, one_mul, pow_one]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hi1 := integrable_poly_of_tail_le hm.1 hm.2 hC hr0 hr1 (hts s hs_mem) hb1
    have hi2 := integrable_poly_of_tail_le hm.1 hm.2 hC hr0 hr1 (hts s hs_mem) hb2
    refine (hP.hasDerivWithinAt_integral_of_tail_le (φ := fun h _ ↦ (h : ℝ)) (d := 1) (K := 1)
      (R := 1) (L := Lr) hs hC hr0 zero_le_one zero_lt_one (by linarith) (by dsimp [Lr]; positivity)
      (fun _ _ ↦ hLr) hts fun h k ↦ by simpa using hb1 h k).congr_deriv ?_
    have hgen : ∀ h k : ℕ, bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun i _ ↦ (i : ℝ)) h k =
        (lam₁ - mu₁ - eta₁) * (h : ℝ) + eta₂ * (k : ℝ) := fun h k ↦ by
      rw [bdmGen_def]; rcases h with _ | h <;> push_cast <;> ring
    simp_rw [hgen]; rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul]
  · obtain ⟨C, hC, r, hr0, hr1, hts⟩ := htail (s + 1) (by linarith)
    have hm := hP.measurable_eval hs; have hs_mem : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
    have hb1 : ∀ h k : ℕ, |(h : ℝ)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 1 := fun h k ↦ by
      rw [Nat.abs_cast, one_mul, pow_one]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hb2 : ∀ h k : ℕ, |(k : ℝ)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 1 := fun h k ↦ by
      rw [Nat.abs_cast, one_mul, pow_one]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hi1 := integrable_poly_of_tail_le hm.1 hm.2 hC hr0 hr1 (hts s hs_mem) hb1
    have hi2 := integrable_poly_of_tail_le hm.1 hm.2 hC hr0 hr1 (hts s hs_mem) hb2
    refine (hP.hasDerivWithinAt_integral_of_tail_le (φ := fun _ k ↦ (k : ℝ)) (d := 1) (K := 1)
      (R := 1) (L := Lr) hs hC hr0 zero_le_one zero_lt_one (by linarith) (by dsimp [Lr]; positivity)
      (fun _ _ ↦ hLr) hts fun h k ↦ by simpa using hb2 h k).congr_deriv ?_
    have hgen : ∀ h k : ℕ, bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun _ j ↦ (j : ℝ)) h k =
        (lam₂ - mu₂ - eta₂) * (k : ℝ) + eta₁ * (h : ℝ) := fun h k ↦ by
      rw [bdmGen_def]; rcases k with _ | k <;> push_cast <;> ring
    simp_rw [hgen]; rw [integral_add (hi2.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul]

/-- **Smooth PGF derivation of the first-order moment ODE system**: if a jointly $C^2$ generating
function $G(t, u, v)$ satisfies the joint PGF PDE near $(u, v) = (1, 1)$ at $t \ge 0$, then its
partial derivatives $\partial_u G(t, 1, 1)$ and $\partial_v G(t, 1, 1)$ satisfy the first-order
moment system. -/
theorem hasDerivWithinAt_deriv_pgf_one {G : ℝ → ℝ → ℝ → ℝ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t : ℝ} (ht : 0 ≤ t)
    (hG : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1),
      HasDerivWithinAt (fun τ ↦ G τ p.1 p.2)
        ((lam₁ * p.1 ^ 2 - (lam₁ + mu₁ + eta₁) * p.1 + mu₁ + eta₁ * p.2) *
            deriv (fun x ↦ G t x p.2) p.1 +
          (lam₂ * p.2 ^ 2 - (lam₂ + mu₂ + eta₂) * p.2 + mu₂ + eta₂ * p.1) *
            deriv (fun y ↦ G t p.1 y) p.2) (Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ deriv (fun u ↦ G τ u 1) 1)
      ((lam₁ - mu₁ - eta₁) * deriv (fun u ↦ G t u 1) 1 +
        eta₂ * deriv (fun v ↦ G t 1 v) 1) (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ deriv (fun v ↦ G τ 1 v) 1)
      ((lam₂ - mu₂ - eta₂) * deriv (fun v ↦ G t 1 v) 1 +
        eta₁ * deriv (fun u ↦ G t u 1) 1) (Ici 0) t := by
  have one_side : ∀ {H : ℝ → ℝ → ℝ → ℝ} {l1 l2 m1 m2 e1 e2 : ℝ},
      (ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) →
      (∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1),
        HasDerivWithinAt (fun τ ↦ H τ p.1 p.2)
          ((l1 * p.1 ^ 2 - (l1 + m1 + e1) * p.1 + m1 + e1 * p.2) *
              deriv (fun x ↦ H t x p.2) p.1 +
            (l2 * p.2 ^ 2 - (l2 + m2 + e2) * p.2 + m2 + e2 * p.1) *
              deriv (fun y ↦ H t p.1 y) p.2) (Ici 0) t) →
      HasDerivWithinAt (fun τ ↦ deriv (fun u ↦ H τ u 1) 1)
        ((l1 - m1 - e1) * deriv (fun u ↦ H t u 1) 1 +
          e2 * deriv (fun v ↦ H t 1 v) 1) (Ici 0) t := by
    intro H l1 l2 m1 m2 e1 e2 hH hpH
    let g₁ : ℝ × ℝ → ℝ := fun q ↦ H q.1 q.2 1
    have hg₁ : ContDiff ℝ 2 g₁ :=
      hH.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have hg₁_at : ContDiffAt ℝ 2 g₁ (t, 1) := hg₁.contDiffAt
    have hd_lhs : HasDerivWithinAt (fun τ ↦ deriv (fun u ↦ H τ u 1) 1)
        (deriv (fun τ ↦ deriv (fun u ↦ H τ u 1) 1) t) (Ici 0) t :=
      hg₁_at.differentiableAt_deriv_snd.hasDerivAt.hasDerivWithinAt
    have hcomm : deriv (fun τ ↦ deriv (fun u ↦ H τ u 1) 1) t =
        deriv (fun u ↦ deriv (fun τ ↦ H τ u 1) t) 1 :=
      deriv_deriv_comm (g := g₁) (by rwa [minSmoothness_of_isRCLikeNormedField])
    have hev : (fun u ↦ deriv (fun τ ↦ H τ u 1) t) =ᶠ[𝓝 1] fun u ↦
        (l1 * u ^ 2 - (l1 + m1 + e1) * u + m1 + e1) * deriv (fun x ↦ H t x 1) u +
        (l2 * 1 ^ 2 - (l2 + m2 + e2) * 1 + m2 + e2 * u) * deriv (fun y ↦ H t u y) 1 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hpH] with u hu
      have hdiff_τ : DifferentiableAt ℝ (fun τ ↦ H τ u 1) t :=
        ((hg₁.differentiable (by norm_num)).differentiableAt (x := (t, u))).comp
          (f := fun τ : ℝ ↦ (τ, u)) t (differentiableAt_id.prodMk (differentiableAt_const u))
      exact (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) hdiff_τ.hasDerivAt.hasDerivWithinAt
        (hu.congr_deriv (by simp [id]))
    have hp1 : HasDerivAt (fun u ↦ l1 * u ^ 2 - (l1 + m1 + e1) * u + m1 + e1) (l1 - m1 - e1) 1 := by
      have hsq := (hasDerivAt_pow 2 (1 : ℝ)).const_mul l1
      have hlin := (hasDerivAt_id (1 : ℝ)).const_mul (l1 + m1 + e1)
      exact (((hsq.sub hlin).add_const m1).add_const e1).congr_deriv (by ring)
    have hq1 : HasDerivAt (fun u ↦ l2 * 1 ^ 2 - (l2 + m2 + e2) * 1 + m2 + e2 * u) e2 1 := by
      simpa [mul_one] using ((hasDerivAt_id (1 : ℝ)).const_mul e2).const_add
        (l2 * 1 ^ 2 - (l2 + m2 + e2) * 1 + m2)
    have hf1 : DifferentiableAt ℝ (deriv fun x ↦ H t x 1) 1 := by
      have hu_slice : ContDiff ℝ 2 (fun x ↦ H t x 1) :=
        hH.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      exact (((hu_slice.contDiffAt (x := 1)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ)) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hf2 : DifferentiableAt ℝ (fun u ↦ deriv (fun y ↦ H t u y) 1) 1 := by
      have huv : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ H t q.1 q.2) :=
        hH.comp (contDiff_const.prodMk contDiff_id)
      exact (huv.contDiffAt (x := (1, 1))).differentiableAt_deriv_snd
    have hrhs := ((hp1.mul hf1.hasDerivAt).add (hq1.mul hf2.hasDerivAt)).deriv
    refine hd_lhs.congr_deriv ?_
    rw [hcomm, hev.deriv_eq]
    rw [show deriv (fun u ↦ (l1 * u ^ 2 - (l1 + m1 + e1) * u + m1 + e1) *
        deriv (fun x ↦ H t x 1) u +
        (l2 * 1 ^ 2 - (l2 + m2 + e2) * 1 + m2 + e2 * u) *
          deriv (fun y ↦ H t u y) 1) 1 = _ from hrhs]
    ring
  refine ⟨one_side hG hpde, ?_⟩
  have hG_sw : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.2 p.2.1 :=
    hG.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have hpde_sw : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1),
      HasDerivWithinAt (fun τ ↦ G τ p.2 p.1)
        ((lam₂ * p.1 ^ 2 - (lam₂ + mu₂ + eta₂) * p.1 + mu₂ + eta₂ * p.2) *
            deriv (fun x ↦ G t p.2 x) p.1 +
          (lam₁ * p.2 ^ 2 - (lam₁ + mu₁ + eta₁) * p.2 + mu₁ + eta₁ * p.1) *
            deriv (fun y ↦ G t y p.1) p.2) (Ici 0) t := by
    have hsw : ContinuousAt (Prod.swap : ℝ × ℝ → ℝ × ℝ) (1, 1) := continuous_swap.continuousAt
    filter_upwards [hsw.eventually hpde] with p hp
    exact hp.congr_deriv (by dsimp [Prod.swap]; ring)
  exact one_side (H := fun τ u v ↦ G τ v u) hG_sw hpde_sw

/-- Zero-migration specialization ($\eta_1 = \eta_2 = 0$, repaired line 519):
$\mathrm{bdmMean}_1(n_1, n_2, \lambda_1, \lambda_2, \mu_1, \mu_2, 0, 0, t) =
n_1 e^{(\lambda_1 - \mu_1)t}$ for all real rates and all $t \in \mathbb{R}$. -/
theorem bdmMean₁_zero_migration (n₁ n₂ : ℕ) (lam₁ lam₂ mu₁ mu₂ t : ℝ) :
    bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0 t = (n₁ : ℝ) * Real.exp ((lam₁ - mu₁) * t) := by
  have h0 := bdmMean₁_zero n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0
  have hd : ∀ s, HasDerivAt (bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0)
      ((lam₁ - mu₁) * bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0 s) s := fun s ↦
    (hasDerivAt_bdmMean₁ (by positivity) s).congr_deriv (by ring)
  let g : ℝ → ℝ := fun s ↦ bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0 s * Real.exp (-(lam₁ - mu₁) * s)
  have hgd : ∀ s, HasDerivAt g 0 s := fun s ↦
    ((hd s).mul (hasDerivAt_exp_linear (-(lam₁ - mu₁)) s)).congr_deriv (by ring)
  have hgc : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hgd s).differentiableAt)
    (fun s ↦ (hgd s).deriv) t 0
  have hmul := congrArg (· * Real.exp ((lam₁ - mu₁) * t)) hgc
  change bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0 t * Real.exp (-(lam₁ - mu₁) * t) *
      Real.exp ((lam₁ - mu₁) * t) =
      bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ 0 0 0 * Real.exp (-(lam₁ - mu₁) * 0) *
      Real.exp ((lam₁ - mu₁) * t) at hmul
  rw [h0] at hmul
  rwa [mul_assoc, ← Real.exp_add, show -(lam₁ - mu₁) * t + (lam₁ - mu₁) * t = 0 by ring,
    Real.exp_zero, mul_one, mul_zero, Real.exp_zero, mul_one] at hmul

end Papers.arxiv_2510_12531
