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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_12531.BirthDeathMigration

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_12531.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Second-Order Moments of Birth-Death-Migration Processes (Remark 3.1)

Formalizes Remark 3.1 (`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 521–575) of
Cinque and Orsingher (*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean
axioms:
- derivation of the coupled first-order linear differential system `(3.6)` for the factorial and
  crossed second moments $\sigma(t) = \mathbb{E}[N_1(t) N_2(t)]$,
  $\sigma_1(t) = \mathbb{E}[N_1(t)(N_1(t) - 1)]$, and
  $\sigma_2(t) = \mathbb{E}[N_2(t)(N_2(t) - 1)]$, both directly via the discrete generator
  (`IsBirthDeathMigrationProcess.secondMoments_hasDerivWithinAt_of_ae_add_le`,
  `IsBirthDeathMigrationProcess.secondMoments_hasDerivWithinAt_of_tail_le`) and via $C^3$ joint
  PGF differentiation at $(u, v) = (1, 1)$ (`hasDerivWithinAt_second_pgf_one`);
- the reduced regime $\lambda_1 - \mu_1 = \lambda_2 - \mu_2 = \alpha$, $\eta_1 = \eta_2 = \eta$
  (`(3.7)`), the second-order ODE `(3.8)` for $\sigma(t)$ (`hasDerivAt_bdmSigma_secondOrder`),
  the particular solution `bdmSigmaParticular`, and the repaired closed-form solutions
  `bdmSigma`, `bdmSigma₁`, and `bdmSigma₂` (`(3.10)`–`(3.12)`);
- uniqueness and exact closed-form characterization for both bounded-total-population processes
  and infinite-support tail-dominated processes (`eq_bdmSigma_of_hasDerivWithinAt`,
  `IsBirthDeathMigrationProcess.secondMoments_eq_bdmSigma_of_ae_add_le`,
  `IsBirthDeathMigrationProcess.secondMoments_eq_bdmSigma_of_tail_le`).

## Main declarations

- `IsBirthDeathMigrationProcess.secondMoments_hasDerivWithinAt_of_ae_add_le`,
  `IsBirthDeathMigrationProcess.secondMoments_hasDerivWithinAt_of_tail_le`,
  `hasDerivWithinAt_second_pgf_one`

## Source correspondence

- Remark 3.1, Eqs. `(3.6)`–`(3.12)`, `CinqueOrsingher_InteractingPointProcesses_03.tex`
  lines 521–575.

## Formalization Notes

- Equation `(3.7)` (line 538): prints $2(\alpha - \eta_2)\sigma_2(t)$ instead of
  $2(\alpha - \eta)\sigma_2(t)$.
- Equation `(3.11)` (lines 561–562): prints reversed signs
  $-\frac{n_1(n_1-1)+n_2(n_2-1)}{4}$ in $A$ and $+\frac{n_1(n_1-1)+n_2(n_2-1)}{4}$ in $B$.
- Equation `(3.12)` (line 570): places $+2\lambda_1[n_1(\alpha-\eta)+n_2\eta]$ inside the
  $\frac{2\eta^2}{\alpha(\alpha-2\eta)}(\cdots)$ parenthesis.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. General Second-Order Factorial Moment ODE System `(3.6)` -/

section SecondMomentSystem

private lemma bdmGen_mul (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (h k : ℕ) :
    bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun i j ↦ (i : ℝ) * (j : ℝ)) h k =
      (lam₁ - mu₁ - eta₁ + lam₂ - mu₂ - eta₂) * ((h : ℝ) * (k : ℝ)) +
        eta₁ * ((h : ℝ) * ((h : ℝ) - 1)) + eta₂ * ((k : ℝ) * ((k : ℝ) - 1)) := by
  rw [bdmGen_def]
  rcases h with _ | h <;> rcases k with _ | k <;> push_cast <;> ring

private lemma bdmGen_fst_sq_sub (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (h k : ℕ) :
    bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun i _ ↦ (i : ℝ) * ((i : ℝ) - 1)) h k =
      2 * (lam₁ - mu₁ - eta₁) * ((h : ℝ) * ((h : ℝ) - 1)) +
        2 * eta₂ * ((h : ℝ) * (k : ℝ)) + 2 * lam₁ * (h : ℝ) := by
  rw [bdmGen_def]
  rcases h with _ | _ | h <;> push_cast <;> ring

private lemma bdmGen_snd_sq_sub (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (h k : ℕ) :
    bdmGen lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ (fun _ j ↦ (j : ℝ) * ((j : ℝ) - 1)) h k =
      2 * (lam₂ - mu₂ - eta₂) * ((k : ℝ) * ((k : ℝ) - 1)) +
        2 * eta₁ * ((h : ℝ) * (k : ℝ)) + 2 * lam₂ * (k : ℝ) := by
  rw [bdmGen_def]
  rcases k with _ | _ | k <;> push_cast <;> ring

private lemma integrable_of_ae_add_le_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} {M : ℕ} (hmX : Measurable X) (hmY : Measurable Y)
    (hM : ∀ᵐ ω ∂P, X ω + Y ω ≤ M) (φ : ℕ → ℕ → ℝ) (B : ℝ)
    (hB : ∀ h k : ℕ, h + k ≤ M → |φ h k| ≤ B) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P := by
  refine Integrable.of_bound ?_ B ?_
  · exact (Measurable.of_discrete (f := Function.uncurry φ) |>.comp (hmX.prodMk hmY))
      |>.aestronglyMeasurable
  · filter_upwards [hM] with ω hω
    simpa [Real.norm_eq_abs] using hB (X ω) (Y ω) hω

private lemma integrable_quad_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hmX : Measurable X) (hmY : Measurable Y)
    {C r K : ℝ} {d : ℕ} (_hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htail : ∀ h k, P.real {ω | X ω = h ∧ Y ω = k} ≤ C * r ^ (h + k))
    {φ : ℕ → ℕ → ℝ} (hφ : ∀ h k, |φ h k| ≤ K * ((h : ℝ) + (k : ℝ) + 1) ^ d) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg (φ 0 0)).trans (hφ 0 0)
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * r ^ n := by
    have hbin : ∀ n : ℕ, ((n : ℝ) + 1) ^ d * r ^ n =
        ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * ((n : ℝ) ^ j * r ^ n) := fun n ↦ by
      rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hbin]
    exact summable_sum fun j _ ↦ (summable_pow_mul_geometric_of_norm_lt_one j hnorm).mul_left _
  have h2 : Summable fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (p.2 : ℝ) + 1) ^ d * r ^ (p.1 + p.2) := by
    refine (h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_
    have hle : (p.1 : ℝ) + (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by
      nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1), (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
    calc ((p.1 : ℝ) + (p.2 : ℝ) + 1) ^ d * r ^ (p.1 + p.2)
        ≤ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ d * (r ^ p.1 * r ^ p.2) := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle d) (by positivity)
      _ = ((p.1 : ℝ) + 1) ^ d * r ^ p.1 * (((p.2 : ℝ) + 1) ^ d * r ^ p.2) := by
          rw [mul_pow]; ring
  let S : ℕ × ℕ → Set Ω := fun p ↦ {ω | X ω = p.1 ∧ Y ω = p.2}
  have hmS : ∀ p, MeasurableSet (S p) := fun p ↦
    (hmX (measurableSet_singleton p.1)).inter (hmY (measurableSet_singleton p.2))
  let F : ℕ × ℕ → Ω → ℝ := fun p ↦ (S p).indicator fun _ ↦ φ p.1 p.2
  have hF_sum : Summable fun p ↦ ∫ ω, ‖F p ω‖ ∂P := by
    have hbd : Summable fun p : ℕ × ℕ ↦ |φ p.1 p.2| * P.real (S p) := by
      refine (h2.mul_left (K * C)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
      have h1' := mul_le_mul (hφ p.1 p.2) (htail p.1 p.2) measureReal_nonneg
        (mul_nonneg hK (by positivity))
      exact h1'.trans_eq (by ring)
    refine hbd.congr fun p ↦ ?_
    have hn : (fun ω ↦ ‖F p ω‖) = (S p).indicator fun _ ↦ |φ p.1 p.2| := by
      ext ω; by_cases hω : ω ∈ S p <;> simp [F, hω]
    rw [hn, integral_indicator_const _ (hmS p), smul_eq_mul, mul_comm]
  rw [← integrableOn_univ, show (Set.univ : Set Ω) = ⋃ p, S p by ext ω; simp [S]]
  have hpiece : ∀ p : ℕ × ℕ, IntegrableOn (fun ω ↦ φ (X ω) (Y ω)) (S p) P := fun p ↦
    (integrableOn_const (C := φ p.1 p.2) (hs := (measure_lt_top P _).ne)).congr_fun
      (fun ω hω ↦ by simp [hω.1, hω.2]) (hmS p)
  refine integrableOn_iUnion_of_summable_integral_norm hpiece (hF_sum.congr fun p ↦ ?_)
  rw [← integral_indicator (hmS p)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ S p
  · simp [F, Set.indicator_of_mem hω, Real.norm_eq_abs, hω.1, hω.2]
  · simp [F, Set.indicator_of_notMem hω]

private lemma abs_nat_le_sq_poly (h k : ℕ) :
    |(h : ℝ)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 2 := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Nat.abs_cast, one_mul]
  nlinarith

private lemma abs_mul_le_sq_poly (h k : ℕ) :
    |(h : ℝ) * (k : ℝ)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 2 := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg (mul_nonneg hh hk), one_mul]
  nlinarith

private lemma abs_sub_one_mul_le_sq_poly (h k : ℕ) :
    |(h : ℝ) * ((h : ℝ) - 1)| ≤ 1 * ((h : ℝ) + (k : ℝ) + 1) ^ 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases h with _ | h
  · rw [Nat.cast_zero, zero_mul, abs_zero, one_mul]; positivity
  · push_cast
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    rw [abs_of_nonneg (by nlinarith), one_mul]
    nlinarith

private lemma integral_add3_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P)
    (a b c : ℝ) :
    (∫ ω, a * f ω + b * g ω + c * h ω ∂P) =
      a * ∫ ω, f ω ∂P + b * ∫ ω, g ω ∂P + c * ∫ ω, h ω ∂P := by
  calc
    (∫ ω, a * f ω + b * g ω + c * h ω ∂P)
      = (∫ ω, a * f ω + b * g ω ∂P) + ∫ ω, c * h ω ∂P :=
        integral_add ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c)
    _ = ((∫ ω, a * f ω ∂P) + ∫ ω, b * g ω ∂P) + ∫ ω, c * h ω ∂P := by
        rw [integral_add (hf.const_mul a) (hg.const_mul b)]
    _ = a * ∫ ω, f ω ∂P + b * ∫ ω, g ω ∂P + c * ∫ ω, h ω ∂P := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]

/-- Second-order moment ODE system `(3.6)` for bounded-total-population processes. -/
theorem IsBirthDeathMigrationProcess.secondMoments_hasDerivWithinAt_of_ae_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ M : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    (hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    let σ : ℝ → ℝ := fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * (N₂ τ ω : ℝ) ∂P
    let σ₁ : ℝ → ℝ := fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * ((N₁ τ ω : ℝ) - 1) ∂P
    let σ₂ : ℝ → ℝ := fun τ ↦ ∫ ω, (N₂ τ ω : ℝ) * ((N₂ τ ω : ℝ) - 1) ∂P
    HasDerivWithinAt σ
      ((lam₁ t - mu₁ t - eta₁ t + lam₂ t - mu₂ t - eta₂ t) * σ t +
        eta₁ t * σ₁ t + eta₂ t * σ₂ t) (Ici 0) t ∧
    HasDerivWithinAt σ₁
      (2 * (lam₁ t - mu₁ t - eta₁ t) * σ₁ t + 2 * eta₂ t * σ t +
        2 * lam₁ t * ∫ ω, (N₁ t ω : ℝ) ∂P) (Ici 0) t ∧
    HasDerivWithinAt σ₂
      (2 * (lam₂ t - mu₂ t - eta₂ t) * σ₂ t + 2 * eta₁ t * σ t +
        2 * lam₂ t * ∫ ω, (N₂ t ω : ℝ) ∂P) (Ici 0) t := by
  have := hP.isProbabilityMeasure
  have hm := hP.measurable_eval ht
  let Mr : ℝ := (M : ℝ)
  have hi_n1 : Integrable (fun ω ↦ (N₁ t ω : ℝ)) P :=
    integrable_of_ae_add_le_aux hm.1 hm.2 (hM ht) (fun h _ ↦ (h : ℝ)) Mr fun h k hhk ↦ by
      rw [Nat.abs_cast]; exact Nat.cast_le.mpr (by omega)
  have hi_n2 : Integrable (fun ω ↦ (N₂ t ω : ℝ)) P :=
    integrable_of_ae_add_le_aux hm.1 hm.2 (hM ht) (fun _ k ↦ (k : ℝ)) Mr fun h k hhk ↦ by
      rw [Nat.abs_cast]; exact Nat.cast_le.mpr (by omega)
  have hi_σ : Integrable (fun ω ↦ (N₁ t ω : ℝ) * (N₂ t ω : ℝ)) P :=
    integrable_of_ae_add_le_aux hm.1 hm.2 (hM ht) (fun h k ↦ (h : ℝ) * (k : ℝ)) (Mr * Mr)
      fun h k hhk ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi_σ1 : Integrable (fun ω ↦ (N₁ t ω : ℝ) * ((N₁ t ω : ℝ) - 1)) P :=
    integrable_of_ae_add_le_aux hm.1 hm.2 (hM ht) (fun h _ ↦ (h : ℝ) * ((h : ℝ) - 1))
      (Mr * (Mr + 1)) fun h k hhk ↦ by
        rcases h with _ | h
        · rw [Nat.cast_zero, zero_mul, abs_zero]; positivity
        · push_cast; rw [abs_of_nonneg (by nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])]
          have hle : ((h : ℝ) + 1) ≤ Mr := by
            have : h + 1 ≤ M := by omega
            simpa [Mr] using (Nat.cast_le (α := ℝ)).mpr this
          nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hi_σ2 : Integrable (fun ω ↦ (N₂ t ω : ℝ) * ((N₂ t ω : ℝ) - 1)) P :=
    integrable_of_ae_add_le_aux hm.1 hm.2 (hM ht) (fun _ k ↦ (k : ℝ) * ((k : ℝ) - 1))
      (Mr * (Mr + 1)) fun h k hhk ↦ by
        rcases k with _ | k
        · rw [Nat.cast_zero, zero_mul, abs_zero]; positivity
        · push_cast; rw [abs_of_nonneg (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
          have hle : ((k : ℝ) + 1) ≤ Mr := by
            have : k + 1 ≤ M := by omega
            simpa [Mr] using (Nat.cast_le (α := ℝ)).mpr this
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨?_, ?_, ?_⟩
  · refine (hP.hasDerivWithinAt_integral_of_ae_add_le hM (fun h k ↦ (h : ℝ) * (k : ℝ))
      ht).congr_deriv ?_
    simp_rw [bdmGen_mul]
    exact integral_add3_const_mul hi_σ hi_σ1 hi_σ2 _ _ _
  · refine (hP.hasDerivWithinAt_integral_of_ae_add_le hM
      (fun h _ ↦ (h : ℝ) * ((h : ℝ) - 1)) ht).congr_deriv ?_
    simp_rw [bdmGen_fst_sq_sub]
    exact integral_add3_const_mul hi_σ1 hi_σ hi_n1 _ _ _
  · refine (hP.hasDerivWithinAt_integral_of_ae_add_le hM
      (fun _ k ↦ (k : ℝ) * ((k : ℝ) - 1)) ht).congr_deriv ?_
    simp_rw [bdmGen_snd_sq_sub]
    exact integral_add3_const_mul hi_σ2 hi_σ hi_n2 _ _ _

/-- Second-order moment ODE system `(3.6)` for infinite-support tail-dominated processes. -/
theorem IsBirthDeathMigrationProcess.secondMoments_hasDerivWithinAt_of_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    {t C r L : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hL : 0 ≤ L)
    (hrates : ∀ τ ∈ Icc 0 (t + 1),
      |lam₁ τ| ≤ L ∧ |lam₂ τ| ≤ L ∧ |mu₁ τ| ≤ L ∧ |mu₂ τ| ≤ L ∧ |eta₁ τ| ≤ L ∧ |eta₂ τ| ≤ L)
    (htail : ∀ τ ∈ Icc 0 (t + 1), ∀ h k, P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} ≤ C * r ^ (h + k)) :
    let σ : ℝ → ℝ := fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * (N₂ τ ω : ℝ) ∂P
    let σ₁ : ℝ → ℝ := fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * ((N₁ τ ω : ℝ) - 1) ∂P
    let σ₂ : ℝ → ℝ := fun τ ↦ ∫ ω, (N₂ τ ω : ℝ) * ((N₂ τ ω : ℝ) - 1) ∂P
    HasDerivWithinAt σ
      ((lam₁ t - mu₁ t - eta₁ t + lam₂ t - mu₂ t - eta₂ t) * σ t +
        eta₁ t * σ₁ t + eta₂ t * σ₂ t) (Ici 0) t ∧
    HasDerivWithinAt σ₁
      (2 * (lam₁ t - mu₁ t - eta₁ t) * σ₁ t + 2 * eta₂ t * σ t +
        2 * lam₁ t * ∫ ω, (N₁ t ω : ℝ) ∂P) (Ici 0) t ∧
    HasDerivWithinAt σ₂
      (2 * (lam₂ t - mu₂ t - eta₂ t) * σ₂ t + 2 * eta₁ t * σ t +
        2 * lam₂ t * ∫ ω, (N₂ t ω : ℝ) ∂P) (Ici 0) t := by
  have := hP.isProbabilityMeasure
  have hm := hP.measurable_eval ht
  have hts := htail t ⟨ht, by linarith⟩
  have hi_n1 : Integrable (fun ω ↦ (N₁ t ω : ℝ)) P :=
    integrable_quad_of_tail_le hm.1 hm.2 hC hr0 hr1 hts (d := 2) (K := 1) fun h k ↦
      abs_nat_le_sq_poly h k
  have hi_n2 : Integrable (fun ω ↦ (N₂ t ω : ℝ)) P :=
    integrable_quad_of_tail_le hm.1 hm.2 hC hr0 hr1 hts (d := 2) (K := 1) fun h k ↦ by
      rw [add_comm (h : ℝ) (k : ℝ)]
      exact abs_nat_le_sq_poly k h
  have hi_σ : Integrable (fun ω ↦ (N₁ t ω : ℝ) * (N₂ t ω : ℝ)) P :=
    integrable_quad_of_tail_le hm.1 hm.2 hC hr0 hr1 hts (d := 2) (K := 1) fun h k ↦
      abs_mul_le_sq_poly h k
  have hi_σ1 : Integrable (fun ω ↦ (N₁ t ω : ℝ) * ((N₁ t ω : ℝ) - 1)) P :=
    integrable_quad_of_tail_le hm.1 hm.2 hC hr0 hr1 hts (d := 2) (K := 1) fun h k ↦
      abs_sub_one_mul_le_sq_poly h k
  have hi_σ2 : Integrable (fun ω ↦ (N₂ t ω : ℝ) * ((N₂ t ω : ℝ) - 1)) P :=
    integrable_quad_of_tail_le hm.1 hm.2 hC hr0 hr1 hts (d := 2) (K := 1) fun h k ↦ by
      rw [add_comm (h : ℝ) (k : ℝ)]
      exact abs_sub_one_mul_le_sq_poly k h
  refine ⟨?_, ?_, ?_⟩
  · refine (hP.hasDerivWithinAt_integral_of_tail_le (φ := fun h k ↦ (h : ℝ) * (k : ℝ))
      (d := 2) (K := 1) (R := 1) (L := L) ht hC hr0 zero_le_one zero_lt_one
      (by linarith) hL hrates htail fun h k ↦ by
        simpa using abs_mul_le_sq_poly h k).congr_deriv ?_
    simp_rw [bdmGen_mul]
    exact integral_add3_const_mul hi_σ hi_σ1 hi_σ2 _ _ _
  · refine (hP.hasDerivWithinAt_integral_of_tail_le
      (φ := fun h _ ↦ (h : ℝ) * ((h : ℝ) - 1)) (d := 2) (K := 1) (R := 1) (L := L)
      ht hC hr0 zero_le_one zero_lt_one (by linarith) hL hrates htail fun h k ↦ by
        simpa using abs_sub_one_mul_le_sq_poly h k).congr_deriv ?_
    simp_rw [bdmGen_fst_sq_sub]
    exact integral_add3_const_mul hi_σ1 hi_σ hi_n1 _ _ _
  · refine (hP.hasDerivWithinAt_integral_of_tail_le
      (φ := fun _ k ↦ (k : ℝ) * ((k : ℝ) - 1)) (d := 2) (K := 1) (R := 1) (L := L)
      ht hC hr0 zero_le_one zero_lt_one (by linarith) hL hrates htail fun h k ↦ by
        simpa [add_comm] using abs_sub_one_mul_le_sq_poly k h).congr_deriv ?_
    simp_rw [bdmGen_snd_sq_sub]
    exact integral_add3_const_mul hi_σ2 hi_σ hi_n2 _ _ _

private lemma contDiff_partial_fst_2 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 3 fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) :
    ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ G p.1 x p.2.2) p.2.1 := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) p
  have hF : ContDiff ℝ 2 F := hG.fderiv_right (m := 2) (by norm_num)
  have hL : (fun p : ℝ × ℝ × ℝ ↦ F p (0, 1, 0)) =
      fun p : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ G p.1 x p.2.2) p.2.1 := by
    ext ⟨τ, u, v⟩
    have hd := hG.differentiable (by norm_num) (τ, u, v)
    have hcomp := (hd.hasFDerivAt.comp u ((hasDerivAt_const u τ).hasFDerivAt.prodMk
      ((hasDerivAt_id u).hasFDerivAt.prodMk (hasDerivAt_const u v).hasFDerivAt))).hasDerivAt
    have hd1 : HasDerivAt (fun x ↦ G τ x v) (F (τ, u, v) (0, 1, 0)) u := by
      simpa [F, Function.comp_def] using hcomp
    exact hd1.deriv.symm
  rw [← hL]
  exact hF.clm_apply contDiff_const

private lemma contDiff_partial_snd_2 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 3 fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) :
    ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ G p.1 p.2.1 y) p.2.2 := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) p
  have hF : ContDiff ℝ 2 F := hG.fderiv_right (m := 2) (by norm_num)
  have hL : (fun p : ℝ × ℝ × ℝ ↦ F p (0, 0, 1)) =
      fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ G p.1 p.2.1 y) p.2.2 := by
    ext ⟨τ, u, v⟩
    have hd := hG.differentiable (by norm_num) (τ, u, v)
    have hcomp := (hd.hasFDerivAt.comp v ((hasDerivAt_const v τ).hasFDerivAt.prodMk
      ((hasDerivAt_const v u).hasFDerivAt.prodMk (hasDerivAt_id v).hasFDerivAt))).hasDerivAt
    have hd1 : HasDerivAt (fun y ↦ G τ u y) (F (τ, u, v) (0, 0, 1)) v := by
      simpa [F, Function.comp_def] using hcomp
    exact hd1.deriv.symm
  rw [← hL]
  exact hF.clm_apply contDiff_const

private lemma deriv_time_comm_1 {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ K q.1 q.2)
    (t x₀ : ℝ) :
    HasDerivWithinAt (fun τ ↦ deriv (fun x ↦ K τ x) x₀)
      (deriv (fun x ↦ deriv (fun τ ↦ K τ x) t) x₀) (Ici 0) t := by
  have hK_at : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ K q.1 q.2) (t, x₀) := hK.contDiffAt
  have hd : HasDerivAt (fun τ ↦ deriv (fun x ↦ K τ x) x₀)
      (deriv (fun τ ↦ deriv (fun x ↦ K τ x) x₀) t) t :=
    hK_at.differentiableAt_deriv_snd.hasDerivAt
  have hcomm : deriv (fun τ ↦ deriv (fun x ↦ K τ x) x₀) t =
      deriv (fun x ↦ deriv (fun τ ↦ K τ x) t) x₀ :=
    deriv_deriv_comm (g := fun q : ℝ × ℝ ↦ K q.1 q.2)
      (by rwa [minSmoothness_of_isRCLikeNormedField])
  exact hcomm ▸ hd.hasDerivWithinAt

/-- Smooth PGF derivation of the second-order factorial moment ODE system `(3.6)`: if a jointly
$C^3$ generating function $G(t, u, v)$ satisfies the joint PGF PDE `(3.3)` near $(u, v) = (1, 1)$,
then $\partial_u \partial_v G(t, 1, 1)$, $\partial_u^2 G(t, 1, 1)$, and
$\partial_v^2 G(t, 1, 1)$ satisfy the system `(3.6)`. -/
theorem hasDerivWithinAt_second_pgf_one {G : ℝ → ℝ → ℝ → ℝ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ t : ℝ} (ht : 0 ≤ t)
    (hG : ContDiff ℝ 3 fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1),
      HasDerivWithinAt (fun τ ↦ G τ p.1 p.2)
        ((lam₁ * p.1 ^ 2 - (lam₁ + mu₁ + eta₁) * p.1 + mu₁ + eta₁ * p.2) *
            deriv (fun x ↦ G t x p.2) p.1 +
          (lam₂ * p.2 ^ 2 - (lam₂ + mu₂ + eta₂) * p.2 + mu₂ + eta₂ * p.1) *
            deriv (fun y ↦ G t p.1 y) p.2) (Ici 0) t) :
    let m₁ : ℝ → ℝ := fun τ ↦ deriv (fun u ↦ G τ u 1) 1
    let m₂ : ℝ → ℝ := fun τ ↦ deriv (fun v ↦ G τ 1 v) 1
    let σ : ℝ → ℝ := fun τ ↦ deriv (fun u ↦ deriv (fun v ↦ G τ u v) 1) 1
    let σ₁ : ℝ → ℝ := fun τ ↦ deriv (fun u ↦ deriv (fun x ↦ G τ x 1) u) 1
    let σ₂ : ℝ → ℝ := fun τ ↦ deriv (fun v ↦ deriv (fun y ↦ G τ 1 y) v) 1
    HasDerivWithinAt σ
      ((lam₁ - mu₁ - eta₁ + lam₂ - mu₂ - eta₂) * σ t + eta₁ * σ₁ t + eta₂ * σ₂ t) (Ici 0) t ∧
    HasDerivWithinAt σ₁
      (2 * (lam₁ - mu₁ - eta₁) * σ₁ t + 2 * eta₂ * σ t + 2 * lam₁ * m₁ t) (Ici 0) t ∧
    HasDerivWithinAt σ₂
      (2 * (lam₂ - mu₂ - eta₂) * σ₂ t + 2 * eta₁ * σ t + 2 * lam₂ * m₂ t) (Ici 0) t := by
  let Gu : ℝ → ℝ → ℝ → ℝ := fun τ u v ↦ deriv (fun x ↦ G τ x v) u
  let Gv : ℝ → ℝ → ℝ → ℝ := fun τ u v ↦ deriv (fun y ↦ G τ u y) v
  have hGu : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ Gu p.1 p.2.1 p.2.2 := contDiff_partial_fst_2 hG
  have hGv : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ ↦ Gv p.1 p.2.1 p.2.2 := contDiff_partial_snd_2 hG
  have hev_uv : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ G τ p.1 p.2) t) =ᶠ[𝓝 (1, 1)]
      fun p : ℝ × ℝ ↦
        (lam₁ * p.1 ^ 2 - (lam₁ + mu₁ + eta₁) * p.1 + mu₁ + eta₁ * p.2) * Gu t p.1 p.2 +
          (lam₂ * p.2 ^ 2 - (lam₂ + mu₂ + eta₂) * p.2 + mu₂ + eta₂ * p.1) * Gv t p.1 p.2 := by
    filter_upwards [hpde] with p hp
    have hdiff : DifferentiableAt ℝ (fun τ ↦ G τ p.1 p.2) t := by
      have hd := (hG.differentiable (by norm_num) (t, p.1, p.2)).hasFDerivAt.comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t p).hasFDerivAt)
      exact hd.differentiableAt
    exact (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) hdiff.hasDerivAt.hasDerivWithinAt hp
  have hclairaut : ∀ τ : ℝ, deriv (fun v ↦ Gu τ 1 v) 1 = deriv (fun u ↦ Gv τ u 1) 1 := fun τ ↦ by
    have hG_uv : ContDiff ℝ 3 fun p : ℝ × ℝ ↦ G τ p.1 p.2 :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    exact (deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ G τ p.1 p.2)
      ((hG_uv.contDiffAt (x := (1, 1))).of_le (by norm_num))).symm
  have hDt_comm_u : (fun v ↦ deriv (fun τ ↦ Gu τ 1 v) t) =
      fun v ↦ deriv (fun u ↦ deriv (fun τ ↦ G τ u v) t) 1 := by
    ext v
    have hK : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ G q.1 q.2 v :=
      hG.of_le (by norm_num) |>.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have hc := deriv_time_comm_1 (K := fun τ u ↦ G τ u v) hK t 1
    have hd : DifferentiableAt ℝ (fun τ ↦ Gu τ 1 v) t :=
      (hGu.differentiable (by norm_num) (t, (1 : ℝ), v)).comp
        (f := fun τ : ℝ ↦ (τ, (1 : ℝ), v)) t
        (differentiableAt_id.prodMk (differentiableAt_const ((1 : ℝ), v)))
    exact (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) hd.hasDerivAt.hasDerivWithinAt hc
  let P₁ : ℝ → ℝ → ℝ := fun u v ↦ lam₁ * u ^ 2 - (lam₁ + mu₁ + eta₁) * u + mu₁ + eta₁ * v
  let P₂ : ℝ → ℝ → ℝ := fun u v ↦ lam₂ * v ^ 2 - (lam₂ + mu₂ + eta₂) * v + mu₂ + eta₂ * u
  have hP₁_1 : P₁ 1 1 = 0 := by dsimp [P₁]; ring
  have hP₂_1 : P₂ 1 1 = 0 := by dsimp [P₂]; ring
  have hP₁_du : ∀ v, HasDerivAt (fun u ↦ P₁ u v) (lam₁ - mu₁ - eta₁) 1 := fun v ↦
    (((hasDerivAt_pow 2 (1 : ℝ)).const_mul lam₁).sub
      ((hasDerivAt_id 1).const_mul (lam₁ + mu₁ + eta₁)) |>.add_const mu₁ |>.add_const
      (eta₁ * v)).congr_deriv (by ring)
  have hP₁_dv : ∀ u, HasDerivAt (fun v ↦ P₁ u v) eta₁ 1 := fun u ↦ by
    have h := ((hasDerivAt_id (1 : ℝ)).const_mul eta₁).const_add
      (lam₁ * u ^ 2 - (lam₁ + mu₁ + eta₁) * u + mu₁)
    simpa [P₁] using h
  have hP₂_du : ∀ v, HasDerivAt (fun u ↦ P₂ u v) eta₂ 1 := fun v ↦ by
    have h := ((hasDerivAt_id (1 : ℝ)).const_mul eta₂).const_add
      (lam₂ * v ^ 2 - (lam₂ + mu₂ + eta₂) * v + mu₂)
    simpa [P₂] using h
  have hP₂_dv : ∀ u, HasDerivAt (fun v ↦ P₂ u v) (lam₂ - mu₂ - eta₂) 1 := fun u ↦
    (((hasDerivAt_pow 2 (1 : ℝ)).const_mul lam₂).sub
      ((hasDerivAt_id 1).const_mul (lam₂ + mu₂ + eta₂)) |>.add_const mu₂ |>.add_const
      (eta₂ * u)).congr_deriv (by ring)
  have hGu_cd : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Gu t p.1 p.2 :=
    hGu.comp (contDiff_const.prodMk contDiff_id)
  have hGv_cd : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Gv t p.1 p.2 :=
    hGv.comp (contDiff_const.prodMk contDiff_id)
  have hGu_u : ∀ v, DifferentiableAt ℝ (fun u ↦ Gu t u v) 1 := fun v ↦
    (hGu_cd.differentiable (by norm_num) ((1 : ℝ), v)).comp
      (f := fun u : ℝ ↦ (u, v)) (1 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const v))
  have hGu_v : ∀ u, DifferentiableAt ℝ (fun v ↦ Gu t u v) 1 := fun u ↦
    (hGu_cd.differentiable (by norm_num) (u, (1 : ℝ))).comp
      (f := fun v : ℝ ↦ (u, v)) (1 : ℝ)
      ((differentiableAt_const u).prodMk differentiableAt_id)
  have hGv_u : ∀ v, DifferentiableAt ℝ (fun u ↦ Gv t u v) 1 := fun v ↦
    (hGv_cd.differentiable (by norm_num) ((1 : ℝ), v)).comp
      (f := fun u : ℝ ↦ (u, v)) (1 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const v))
  have hGv_v : ∀ u, DifferentiableAt ℝ (fun v ↦ Gv t u v) 1 := fun u ↦
    (hGv_cd.differentiable (by norm_num) (u, (1 : ℝ))).comp
      (f := fun v : ℝ ↦ (u, v)) (1 : ℝ)
      ((differentiableAt_const u).prodMk differentiableAt_id)
  have hGu_u_cd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ deriv (fun u ↦ Gu t u p.2) p.1 := by
    let F : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Gu t q.1 q.2) p
    have hF : ContDiff ℝ 1 F := hGu_cd.fderiv_right (m := 1) (by norm_num)
    have hL : (fun p : ℝ × ℝ ↦ F p (1, 0)) = fun p : ℝ × ℝ ↦ deriv (fun u ↦ Gu t u p.2) p.1 := by
      ext ⟨u, v⟩
      have hd := hGu_cd.differentiable (by norm_num) (u, v)
      have hcomp := (hd.hasFDerivAt.comp u ((hasDerivAt_id u).hasFDerivAt.prodMk
        (hasDerivAt_const u v).hasFDerivAt)).hasDerivAt
      have hc : HasDerivAt (fun x ↦ Gu t x v) (F (u, v) (1, 0)) u := by
        simpa [F, Function.comp_def] using hcomp
      exact hc.deriv.symm
    rw [← hL]; exact hF.clm_apply contDiff_const
  have hGv_u_cd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ deriv (fun u ↦ Gv t u p.2) p.1 := by
    let F : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Gv t q.1 q.2) p
    have hF : ContDiff ℝ 1 F := hGv_cd.fderiv_right (m := 1) (by norm_num)
    have hL : (fun p : ℝ × ℝ ↦ F p (1, 0)) = fun p : ℝ × ℝ ↦ deriv (fun u ↦ Gv t u p.2) p.1 := by
      ext ⟨u, v⟩
      have hd := hGv_cd.differentiable (by norm_num) (u, v)
      have hcomp := (hd.hasFDerivAt.comp u ((hasDerivAt_id u).hasFDerivAt.prodMk
        (hasDerivAt_const u v).hasFDerivAt)).hasDerivAt
      have hc : HasDerivAt (fun x ↦ Gv t x v) (F (u, v) (1, 0)) u := by
        simpa [F, Function.comp_def] using hcomp
      exact hc.deriv.symm
    rw [← hL]; exact hF.clm_apply contDiff_const
  have hGv_v_cd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ deriv (fun v ↦ Gv t p.1 v) p.2 := by
    let F : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Gv t q.1 q.2) p
    have hF : ContDiff ℝ 1 F := hGv_cd.fderiv_right (m := 1) (by norm_num)
    have hL : (fun p : ℝ × ℝ ↦ F p (0, 1)) = fun p : ℝ × ℝ ↦ deriv (fun v ↦ Gv t p.1 v) p.2 := by
      ext ⟨u, v⟩
      have hd := hGv_cd.differentiable (by norm_num) (u, v)
      have hcomp := (hd.hasFDerivAt.comp v ((hasDerivAt_const v u).hasFDerivAt.prodMk
        (hasDerivAt_id v).hasFDerivAt)).hasDerivAt
      have hc : HasDerivAt (fun y ↦ Gv t u y) (F (u, v) (0, 1)) v := by
        simpa [F, Function.comp_def] using hcomp
      exact hc.deriv.symm
    rw [← hL]; exact hF.clm_apply contDiff_const
  have hGu_v_cd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ deriv (fun v ↦ Gu t p.1 v) p.2 := by
    let F : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Gu t q.1 q.2) p
    have hF : ContDiff ℝ 1 F := hGu_cd.fderiv_right (m := 1) (by norm_num)
    have hL : (fun p : ℝ × ℝ ↦ F p (0, 1)) = fun p : ℝ × ℝ ↦ deriv (fun v ↦ Gu t p.1 v) p.2 := by
      ext ⟨u, v⟩
      have hd := hGu_cd.differentiable (by norm_num) (u, v)
      have hcomp := (hd.hasFDerivAt.comp v ((hasDerivAt_const v u).hasFDerivAt.prodMk
        (hasDerivAt_id v).hasFDerivAt)).hasDerivAt
      have hc : HasDerivAt (fun y ↦ Gu t u y) (F (u, v) (0, 1)) v := by
        simpa [F, Function.comp_def] using hcomp
      exact hc.deriv.symm
    rw [← hL]; exact hF.clm_apply contDiff_const
  have hGv_u_diff_v : DifferentiableAt ℝ (fun v ↦ deriv (fun u ↦ Gv t u v) 1) 1 :=
    (hGv_u_cd.differentiable (by norm_num) ((1 : ℝ), (1 : ℝ))).comp
      (f := fun v : ℝ ↦ ((1 : ℝ), v)) (1 : ℝ)
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hGu_u_diff_u : DifferentiableAt ℝ (fun u ↦ deriv (fun x ↦ Gu t x 1) u) 1 :=
    (hGu_u_cd.differentiable (by norm_num) ((1 : ℝ), (1 : ℝ))).comp
      (f := fun u : ℝ ↦ (u, (1 : ℝ))) (1 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ)))
  have hGu_u_diff_v : DifferentiableAt ℝ (fun v ↦ deriv (fun x ↦ Gu t x v) 1) 1 :=
    (hGu_u_cd.differentiable (by norm_num) ((1 : ℝ), (1 : ℝ))).comp
      (f := fun v : ℝ ↦ ((1 : ℝ), v)) (1 : ℝ)
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hGv_v_diff_v : DifferentiableAt ℝ (fun v ↦ deriv (fun y ↦ Gv t 1 y) v) 1 :=
    (hGv_v_cd.differentiable (by norm_num) ((1 : ℝ), (1 : ℝ))).comp
      (f := fun v : ℝ ↦ ((1 : ℝ), v)) (1 : ℝ)
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hev_1v : ∀ v, (∀ᶠ u in 𝓝 (1 : ℝ),
      deriv (fun τ ↦ G τ u v) t = P₁ u v * Gu t u v + P₂ u v * Gv t u v) →
      deriv (fun u ↦ deriv (fun τ ↦ G τ u v) t) 1 =
        (lam₁ - mu₁ - eta₁) * Gu t 1 v + P₁ 1 v * deriv (fun x ↦ Gu t x v) 1 +
          eta₂ * Gv t 1 v + P₂ 1 v * deriv (fun u ↦ Gv t u v) 1 := by
    intro v hv_u
    have hd1 : HasDerivAt (fun u ↦ P₁ u v * Gu t u v)
        ((lam₁ - mu₁ - eta₁) * Gu t 1 v + P₁ 1 v * deriv (fun x ↦ Gu t x v) 1) 1 :=
      (hP₁_du v).mul (hGu_u v).hasDerivAt
    have hd2 : HasDerivAt (fun u ↦ P₂ u v * Gv t u v)
        (eta₂ * Gv t 1 v + P₂ 1 v * deriv (fun u ↦ Gv t u v) 1) 1 :=
      (hP₂_du v).mul (hGv_u v).hasDerivAt
    have hsum : HasDerivAt (fun u ↦ P₁ u v * Gu t u v + P₂ u v * Gv t u v)
        (((lam₁ - mu₁ - eta₁) * Gu t 1 v + P₁ 1 v * deriv (fun x ↦ Gu t x v) 1) +
          (eta₂ * Gv t 1 v + P₂ 1 v * deriv (fun u ↦ Gv t u v) 1)) 1 :=
      hd1.add hd2
    rw [Filter.EventuallyEq.deriv_eq hv_u, hsum.deriv]
    ring
  have h_all_v : ∀ᶠ v in 𝓝 (1 : ℝ), ∀ᶠ u in 𝓝 (1 : ℝ),
      deriv (fun τ ↦ G τ u v) t = P₁ u v * Gu t u v + P₂ u v * Gv t u v := by
    rcases eventually_nhds_iff.mp hev_uv with ⟨S, hS_sub, hS_open, hS_mem⟩
    have hV_nhd : {v : ℝ | ((1 : ℝ), v) ∈ S} ∈ 𝓝 (1 : ℝ) :=
      (hS_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hS_mem
    filter_upwards [hV_nhd] with v hv
    have hU_nhd : {u : ℝ | (u, v) ∈ S} ∈ 𝓝 (1 : ℝ) :=
      (hS_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hv
    filter_upwards [hU_nhd] with u hu
    exact hS_sub (u, v) hu
  have hev_v_eq : (fun v ↦ deriv (fun u ↦ deriv (fun τ ↦ G τ u v) t) 1) =ᶠ[𝓝 1]
      fun v ↦ (lam₁ - mu₁ - eta₁) * Gu t 1 v + P₁ 1 v * deriv (fun x ↦ Gu t x v) 1 +
        eta₂ * Gv t 1 v + P₂ 1 v * deriv (fun u ↦ Gv t u v) 1 := by
    filter_upwards [h_all_v] with v hv using hev_1v v hv
  have hσ_lhs : HasDerivWithinAt (fun τ ↦ deriv (fun u ↦ deriv (fun v ↦ G τ u v) 1) 1)
      (deriv (fun v ↦ deriv (fun u ↦ deriv (fun τ ↦ G τ u v) t) 1) 1) (Ici 0) t := by
    have heq_mix : (fun τ ↦ deriv (fun u ↦ deriv (fun v ↦ G τ u v) 1) 1) =
        fun τ ↦ deriv (fun v ↦ Gu τ 1 v) 1 := funext fun τ ↦ (hclairaut τ).symm
    rw [heq_mix]
    have hK_cd : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ Gu q.1 1 q.2 :=
      hGu.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hdc := deriv_time_comm_1 (K := fun τ v ↦ Gu τ 1 v) hK_cd t 1
    refine hdc.congr_deriv ?_
    rw [hDt_comm_u]
  have hσ_rhs : deriv (fun v ↦ (lam₁ - mu₁ - eta₁) * Gu t 1 v +
      P₁ 1 v * deriv (fun x ↦ Gu t x v) 1 +
      eta₂ * Gv t 1 v + P₂ 1 v * deriv (fun u ↦ Gv t u v) 1) 1 =
      (lam₁ - mu₁ - eta₁ + lam₂ - mu₂ - eta₂) * deriv (fun u ↦ Gv t u 1) 1 +
        eta₁ * deriv (fun u ↦ Gu t u 1) 1 + eta₂ * deriv (fun v ↦ Gv t 1 v) 1 := by
    have d1 : HasDerivAt (fun v ↦ (lam₁ - mu₁ - eta₁) * Gu t 1 v)
        ((lam₁ - mu₁ - eta₁) * deriv (fun v ↦ Gu t 1 v) 1) 1 :=
      (hGu_v 1).hasDerivAt.const_mul _
    have d2 : HasDerivAt (fun v ↦ P₁ 1 v * deriv (fun x ↦ Gu t x v) 1)
        (eta₁ * deriv (fun x ↦ Gu t x 1) 1 +
          P₁ 1 1 * deriv (fun v ↦ deriv (fun x ↦ Gu t x v) 1) 1) 1 :=
      (hP₁_dv 1).mul hGu_u_diff_v.hasDerivAt
    have d3 : HasDerivAt (fun v ↦ eta₂ * Gv t 1 v)
        (eta₂ * deriv (fun v ↦ Gv t 1 v) 1) 1 :=
      (hGv_v 1).hasDerivAt.const_mul _
    have d4 : HasDerivAt (fun v ↦ P₂ 1 v * deriv (fun u ↦ Gv t u v) 1)
        ((lam₂ - mu₂ - eta₂) * deriv (fun u ↦ Gv t u 1) 1 +
          P₂ 1 1 * deriv (fun v ↦ deriv (fun u ↦ Gv t u v) 1) 1) 1 :=
      (hP₂_dv 1).mul hGv_u_diff_v.hasDerivAt
    have hsum : HasDerivAt (fun v ↦ (lam₁ - mu₁ - eta₁) * Gu t 1 v +
        P₁ 1 v * deriv (fun x ↦ Gu t x v) 1 +
        eta₂ * Gv t 1 v + P₂ 1 v * deriv (fun u ↦ Gv t u v) 1)
        (((lam₁ - mu₁ - eta₁) * deriv (fun v ↦ Gu t 1 v) 1 +
          (eta₁ * deriv (fun x ↦ Gu t x 1) 1 +
            P₁ 1 1 * deriv (fun v ↦ deriv (fun x ↦ Gu t x v) 1) 1)) +
          eta₂ * deriv (fun v ↦ Gv t 1 v) 1 +
          ((lam₂ - mu₂ - eta₂) * deriv (fun u ↦ Gv t u 1) 1 +
            P₂ 1 1 * deriv (fun v ↦ deriv (fun u ↦ Gv t u v) 1) 1)) 1 :=
      ((d1.add d2).add d3).add d4
    rw [hsum.deriv, hP₁_1, hP₂_1, hclairaut t]
    ring
  have hσ_eq : HasDerivWithinAt (fun τ ↦ deriv (fun u ↦ deriv (fun v ↦ G τ u v) 1) 1)
      ((lam₁ - mu₁ - eta₁ + lam₂ - mu₂ - eta₂) * deriv (fun u ↦ Gv t u 1) 1 +
        eta₁ * deriv (fun u ↦ Gu t u 1) 1 + eta₂ * deriv (fun v ↦ Gv t 1 v) 1) (Ici 0) t := by
    refine hσ_lhs.congr_deriv ?_
    rw [hev_v_eq.deriv_eq, hσ_rhs]
  have hσ₁_eq : HasDerivWithinAt (fun τ ↦ deriv (fun u ↦ Gu τ u 1) 1)
      (2 * (lam₁ - mu₁ - eta₁) * deriv (fun u ↦ Gu t u 1) 1 +
        2 * eta₂ * deriv (fun u ↦ Gv t u 1) 1 + 2 * lam₁ * Gu t 1 1) (Ici 0) t := by
    have hK_cd : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ Gu q.1 q.2 1 :=
      hGu.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have hdc := deriv_time_comm_1 (K := fun τ u ↦ Gu τ u 1) hK_cd t 1
    have hcomm_u : (fun u ↦ deriv (fun τ ↦ Gu τ u 1) t) =
        fun u ↦ deriv (fun x ↦ deriv (fun τ ↦ G τ x 1) t) u := by
      ext u
      have hK : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ G q.1 q.2 1 :=
        hG.of_le (by norm_num) |>.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      have hc := deriv_time_comm_1 (K := fun τ x ↦ G τ x 1) hK t u
      have hd : DifferentiableAt ℝ (fun τ ↦ Gu τ u 1) t :=
        (hGu.differentiable (by norm_num) (t, u, (1 : ℝ))).comp
          (f := fun τ : ℝ ↦ (τ, u, (1 : ℝ))) t
          (differentiableAt_id.prodMk (differentiableAt_const (u, (1 : ℝ))))
      exact (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) hd.hasDerivAt.hasDerivWithinAt hc
    have h_all_u : ∀ᶠ u in 𝓝 (1 : ℝ), ∀ᶠ x in 𝓝 u,
        deriv (fun τ ↦ G τ x 1) t = P₁ x 1 * Gu t x 1 + P₂ x 1 * Gv t x 1 := by
      rcases eventually_nhds_iff.mp hev_uv with ⟨S, hS_sub, hS_open, hS_mem⟩
      have hU_nhd : {u : ℝ | (u, (1 : ℝ)) ∈ S} ∈ 𝓝 (1 : ℝ) :=
        (hS_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hS_mem
      filter_upwards [hU_nhd] with u hu
      have hX_nhd : {x : ℝ | (x, (1 : ℝ)) ∈ S} ∈ 𝓝 u :=
        (hS_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hu
      filter_upwards [hX_nhd] with x hx
      exact hS_sub (x, 1) hx
    have hev_u_eq : (fun u ↦ deriv (fun x ↦ deriv (fun τ ↦ G τ x 1) t) u) =ᶠ[𝓝 1]
        fun u ↦ (2 * lam₁ * u - (lam₁ + mu₁ + eta₁)) * Gu t u 1 +
          P₁ u 1 * deriv (fun x ↦ Gu t x 1) u + eta₂ * Gv t u 1 +
          P₂ u 1 * deriv (fun x ↦ Gv t x 1) u := by
      filter_upwards [h_all_u] with u hu
      have hd_p1 : HasDerivAt (fun x ↦ P₁ x 1) (2 * lam₁ * u - (lam₁ + mu₁ + eta₁)) u :=
        (((hasDerivAt_pow 2 u).const_mul lam₁).sub
          ((hasDerivAt_id u).const_mul (lam₁ + mu₁ + eta₁)) |>.add_const mu₁ |>.add_const
          (eta₁ * 1)).congr_deriv (by ring)
      have hd_p2 : HasDerivAt (fun x ↦ P₂ x 1) eta₂ u := by
        have h := ((hasDerivAt_id u).const_mul eta₂).const_add
          (lam₂ * 1 ^ 2 - (lam₂ + mu₂ + eta₂) * 1 + mu₂)
        simpa [P₂] using h
      have hd_Gu : DifferentiableAt ℝ (fun x ↦ Gu t x 1) u :=
        (hGu_cd.differentiable (by norm_num) (u, (1 : ℝ))).comp
          (f := fun x : ℝ ↦ (x, (1 : ℝ))) u
          (differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ)))
      have hd_Gv : DifferentiableAt ℝ (fun x ↦ Gv t x 1) u :=
        (hGv_cd.differentiable (by norm_num) (u, (1 : ℝ))).comp
          (f := fun x : ℝ ↦ (x, (1 : ℝ))) u
          (differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ)))
      have hsum : HasDerivAt (fun x ↦ P₁ x 1 * Gu t x 1 + P₂ x 1 * Gv t x 1)
          (((2 * lam₁ * u - (lam₁ + mu₁ + eta₁)) * Gu t u 1 +
            P₁ u 1 * deriv (fun x ↦ Gu t x 1) u) +
            (eta₂ * Gv t u 1 + P₂ u 1 * deriv (fun x ↦ Gv t x 1) u)) u :=
        (hd_p1.mul hd_Gu.hasDerivAt).add (hd_p2.mul hd_Gv.hasDerivAt)
      rw [Filter.EventuallyEq.deriv_eq hu, hsum.deriv]
      ring
    have d1 : HasDerivAt (fun u ↦ (2 * lam₁ * u - (lam₁ + mu₁ + eta₁)) * Gu t u 1)
        (2 * lam₁ * Gu t 1 1 + (lam₁ - mu₁ - eta₁) * deriv (fun x ↦ Gu t x 1) 1) 1 := by
      have dl : HasDerivAt (fun u ↦ 2 * lam₁ * u - (lam₁ + mu₁ + eta₁)) (2 * lam₁) 1 := by
        have h := ((hasDerivAt_id (1 : ℝ)).const_mul (2 * lam₁)).sub_const (lam₁ + mu₁ + eta₁)
        simpa using h
      exact (dl.mul (hGu_u 1).hasDerivAt).congr_deriv (by ring)
    have d2 : HasDerivAt (fun u ↦ P₁ u 1 * deriv (fun x ↦ Gu t x 1) u)
        ((lam₁ - mu₁ - eta₁) * deriv (fun x ↦ Gu t x 1) 1 +
          P₁ 1 1 * deriv (fun u ↦ deriv (fun x ↦ Gu t x 1) u) 1) 1 :=
      (hP₁_du 1).mul hGu_u_diff_u.hasDerivAt
    have d3 : HasDerivAt (fun u ↦ eta₂ * Gv t u 1) (eta₂ * deriv (fun x ↦ Gv t x 1) 1) 1 :=
      (hGv_u 1).hasDerivAt.const_mul _
    have d4 : HasDerivAt (fun u ↦ P₂ u 1 * deriv (fun x ↦ Gv t x 1) u)
        (eta₂ * deriv (fun x ↦ Gv t x 1) 1 +
          P₂ 1 1 * deriv (fun u ↦ deriv (fun x ↦ Gv t x 1) u) 1) 1 := by
      have hd_gvu : DifferentiableAt ℝ (fun u ↦ deriv (fun x ↦ Gv t x 1) u) 1 :=
        (hGv_u_cd.differentiable (by norm_num) ((1 : ℝ), (1 : ℝ))).comp
          (f := fun u : ℝ ↦ (u, (1 : ℝ))) (1 : ℝ)
          (differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ)))
      exact (hP₂_du 1).mul hd_gvu.hasDerivAt
    have hsum : HasDerivAt (fun u ↦ (2 * lam₁ * u - (lam₁ + mu₁ + eta₁)) * Gu t u 1 +
        P₁ u 1 * deriv (fun x ↦ Gu t x 1) u + eta₂ * Gv t u 1 +
        P₂ u 1 * deriv (fun x ↦ Gv t x 1) u)
        (2 * lam₁ * Gu t 1 1 + (lam₁ - mu₁ - eta₁) * deriv (fun x ↦ Gu t x 1) 1 +
          ((lam₁ - mu₁ - eta₁) * deriv (fun x ↦ Gu t x 1) 1 +
            P₁ 1 1 * deriv (fun u ↦ deriv (fun x ↦ Gu t x 1) u) 1) +
          eta₂ * deriv (fun x ↦ Gv t x 1) 1 +
          (eta₂ * deriv (fun x ↦ Gv t x 1) 1 +
            P₂ 1 1 * deriv (fun u ↦ deriv (fun x ↦ Gv t x 1) u) 1)) 1 :=
      ((d1.add d2).add d3).add d4
    refine hdc.congr_deriv ?_
    rw [hcomm_u, hev_u_eq.deriv_eq, hsum.deriv, hP₁_1, hP₂_1]
    ring
  have hσ₂_eq : HasDerivWithinAt (fun τ ↦ deriv (fun v ↦ Gv τ 1 v) 1)
      (2 * (lam₂ - mu₂ - eta₂) * deriv (fun v ↦ Gv t 1 v) 1 +
        2 * eta₁ * deriv (fun u ↦ Gv t u 1) 1 + 2 * lam₂ * Gv t 1 1) (Ici 0) t := by
    have hK_cd : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ Gv q.1 1 q.2 :=
      hGv.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hdc := deriv_time_comm_1 (K := fun τ v ↦ Gv τ 1 v) hK_cd t 1
    have hcomm_v : (fun v ↦ deriv (fun τ ↦ Gv τ 1 v) t) =
        fun v ↦ deriv (fun y ↦ deriv (fun τ ↦ G τ 1 y) t) v := by
      ext v
      have hK : ContDiff ℝ 2 fun q : ℝ × ℝ ↦ G q.1 1 q.2 :=
        hG.of_le (by norm_num) |>.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
      have hc := deriv_time_comm_1 (K := fun τ y ↦ G τ 1 y) hK t v
      have hd : DifferentiableAt ℝ (fun τ ↦ Gv τ 1 v) t :=
        (hGv.differentiable (by norm_num) (t, (1 : ℝ), v)).comp
          (f := fun τ : ℝ ↦ (τ, (1 : ℝ), v)) t
          (differentiableAt_id.prodMk (differentiableAt_const ((1 : ℝ), v)))
      exact (uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici 0) hd.hasDerivAt.hasDerivWithinAt hc
    have h_all_v2 : ∀ᶠ v in 𝓝 (1 : ℝ), ∀ᶠ y in 𝓝 v,
        deriv (fun τ ↦ G τ 1 y) t = P₁ 1 y * Gu t 1 y + P₂ 1 y * Gv t 1 y := by
      rcases eventually_nhds_iff.mp hev_uv with ⟨S, hS_sub, hS_open, hS_mem⟩
      have hV_nhd : {v : ℝ | ((1 : ℝ), v) ∈ S} ∈ 𝓝 (1 : ℝ) :=
        (hS_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hS_mem
      filter_upwards [hV_nhd] with v hv
      have hY_nhd : {y : ℝ | ((1 : ℝ), y) ∈ S} ∈ 𝓝 v :=
        (hS_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hv
      filter_upwards [hY_nhd] with y hy
      exact hS_sub (1, y) hy
    have hev_v_eq2 : (fun v ↦ deriv (fun y ↦ deriv (fun τ ↦ G τ 1 y) t) v) =ᶠ[𝓝 1]
        fun v ↦ eta₁ * Gu t 1 v + P₁ 1 v * deriv (fun y ↦ Gu t 1 y) v +
          (2 * lam₂ * v - (lam₂ + mu₂ + eta₂)) * Gv t 1 v +
          P₂ 1 v * deriv (fun y ↦ Gv t 1 y) v := by
      filter_upwards [h_all_v2] with v hv
      have hd_p1 : HasDerivAt (fun y ↦ P₁ 1 y) eta₁ v := by
        have h := ((hasDerivAt_id v).const_mul eta₁).const_add
          (lam₁ * 1 ^ 2 - (lam₁ + mu₁ + eta₁) * 1 + mu₁)
        simpa [P₁] using h
      have hd_p2 : HasDerivAt (fun y ↦ P₂ 1 y) (2 * lam₂ * v - (lam₂ + mu₂ + eta₂)) v :=
        (((hasDerivAt_pow 2 v).const_mul lam₂).sub
          ((hasDerivAt_id v).const_mul (lam₂ + mu₂ + eta₂)) |>.add_const mu₂ |>.add_const
          (eta₂ * 1)).congr_deriv (by ring)
      have hd_Gu : DifferentiableAt ℝ (fun y ↦ Gu t 1 y) v :=
        (hGu_cd.differentiable (by norm_num) ((1 : ℝ), v)).comp
          (f := fun y : ℝ ↦ ((1 : ℝ), y)) v
          ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
      have hd_Gv : DifferentiableAt ℝ (fun y ↦ Gv t 1 y) v :=
        (hGv_cd.differentiable (by norm_num) ((1 : ℝ), v)).comp
          (f := fun y : ℝ ↦ ((1 : ℝ), y)) v
          ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
      have hsum : HasDerivAt (fun y ↦ P₁ 1 y * Gu t 1 y + P₂ 1 y * Gv t 1 y)
          ((eta₁ * Gu t 1 v + P₁ 1 v * deriv (fun y ↦ Gu t 1 y) v) +
            ((2 * lam₂ * v - (lam₂ + mu₂ + eta₂)) * Gv t 1 v +
              P₂ 1 v * deriv (fun y ↦ Gv t 1 y) v)) v :=
        (hd_p1.mul hd_Gu.hasDerivAt).add (hd_p2.mul hd_Gv.hasDerivAt)
      rw [Filter.EventuallyEq.deriv_eq hv, hsum.deriv]
      ring
    have d1 : HasDerivAt (fun v ↦ eta₁ * Gu t 1 v) (eta₁ * deriv (fun y ↦ Gu t 1 y) 1) 1 :=
      (hGu_v 1).hasDerivAt.const_mul _
    have d2 : HasDerivAt (fun v ↦ P₁ 1 v * deriv (fun y ↦ Gu t 1 y) v)
        (eta₁ * deriv (fun y ↦ Gu t 1 y) 1 +
          P₁ 1 1 * deriv (fun v ↦ deriv (fun y ↦ Gu t 1 y) v) 1) 1 := by
      have hd_guv : DifferentiableAt ℝ (fun v ↦ deriv (fun y ↦ Gu t 1 y) v) 1 :=
        (hGu_v_cd.differentiable (by norm_num) ((1 : ℝ), (1 : ℝ))).comp
          (f := fun v : ℝ ↦ ((1 : ℝ), v)) (1 : ℝ)
          ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
      exact (hP₁_dv 1).mul hd_guv.hasDerivAt
    have d3 : HasDerivAt (fun v ↦ (2 * lam₂ * v - (lam₂ + mu₂ + eta₂)) * Gv t 1 v)
        (2 * lam₂ * Gv t 1 1 + (lam₂ - mu₂ - eta₂) * deriv (fun y ↦ Gv t 1 y) 1) 1 := by
      have dl : HasDerivAt (fun v ↦ 2 * lam₂ * v - (lam₂ + mu₂ + eta₂)) (2 * lam₂) 1 := by
        have h := ((hasDerivAt_id (1 : ℝ)).const_mul (2 * lam₂)).sub_const (lam₂ + mu₂ + eta₂)
        simpa using h
      exact (dl.mul (hGv_v 1).hasDerivAt).congr_deriv (by ring)
    have d4 : HasDerivAt (fun v ↦ P₂ 1 v * deriv (fun y ↦ Gv t 1 y) v)
        ((lam₂ - mu₂ - eta₂) * deriv (fun y ↦ Gv t 1 y) 1 +
          P₂ 1 1 * deriv (fun v ↦ deriv (fun y ↦ Gv t 1 y) v) 1) 1 :=
      (hP₂_dv 1).mul hGv_v_diff_v.hasDerivAt
    have hsum : HasDerivAt (fun v ↦ eta₁ * Gu t 1 v + P₁ 1 v * deriv (fun y ↦ Gu t 1 y) v +
        (2 * lam₂ * v - (lam₂ + mu₂ + eta₂)) * Gv t 1 v +
        P₂ 1 v * deriv (fun y ↦ Gv t 1 y) v)
        (eta₁ * deriv (fun y ↦ Gu t 1 y) 1 +
          (eta₁ * deriv (fun y ↦ Gu t 1 y) 1 +
            P₁ 1 1 * deriv (fun v ↦ deriv (fun y ↦ Gu t 1 y) v) 1) +
          (2 * lam₂ * Gv t 1 1 + (lam₂ - mu₂ - eta₂) * deriv (fun y ↦ Gv t 1 y) 1) +
          ((lam₂ - mu₂ - eta₂) * deriv (fun y ↦ Gv t 1 y) 1 +
            P₂ 1 1 * deriv (fun v ↦ deriv (fun y ↦ Gv t 1 y) v) 1)) 1 :=
      ((d1.add d2).add d3).add d4
    refine hdc.congr_deriv ?_
    rw [hcomm_v, hev_v_eq2.deriv_eq, hsum.deriv, hP₁_1, hP₂_1, hclairaut t]
    ring
  refine ⟨hσ_eq, hσ₁_eq, ?_⟩
  simpa only [hclairaut t] using hσ₂_eq

end SecondMomentSystem

/-! ### 2. Reduced Regime $\lambda_1 - \mu_1 = \lambda_2 - \mu_2 = \alpha$,
$\eta_1 = \eta_2 = \eta$ `(3.7)`–`(3.12)` -/

section ReducedRegime

/-- Combination coefficient $a = (\lambda_1 + \lambda_2)(n_1 + n_2)$ from `(3.9)`. -/
def bdmCoeffA (n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  (lam₁ + lam₂) * ((n₁ : ℝ) + (n₂ : ℝ))

/-- Definitional unfolding of `bdmCoeffA`. -/
lemma bdmCoeffA_def (n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    bdmCoeffA n₁ n₂ lam₁ lam₂ = (lam₁ + lam₂) * ((n₁ : ℝ) + (n₂ : ℝ)) := by rfl

/-- Combination coefficient $b = (\lambda_1 - \lambda_2)(n_1 - n_2)$ from `(3.9)`. -/
def bdmCoeffB (n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  (lam₁ - lam₂) * ((n₁ : ℝ) - (n₂ : ℝ))

/-- Definitional unfolding of `bdmCoeffB`. -/
lemma bdmCoeffB_def (n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    bdmCoeffB n₁ n₂ lam₁ lam₂ = (lam₁ - lam₂) * ((n₁ : ℝ) - (n₂ : ℝ)) := by rfl

/-- Particular solution $f(t)$ of the second-order reduced ODE `(3.8)`. -/
def bdmSigmaParticular (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) : ℝ :=
  let a := bdmCoeffA n₁ n₂ lam₁ lam₂
  let b := bdmCoeffB n₁ n₂ lam₁ lam₂
  a * eta / (alpha * (alpha - 4 * eta)) * Real.exp (alpha * t) +
    b * eta / (alpha ^ 2 - 4 * eta ^ 2) * Real.exp ((alpha - 2 * eta) * t)

/-- Definitional unfolding of `bdmSigmaParticular`. -/
lemma bdmSigmaParticular_def (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) :
    bdmSigmaParticular n₁ n₂ lam₁ lam₂ alpha eta t =
      bdmCoeffA n₁ n₂ lam₁ lam₂ * eta / (alpha * (alpha - 4 * eta)) * Real.exp (alpha * t) +
        bdmCoeffB n₁ n₂ lam₁ lam₂ * eta / (alpha ^ 2 - 4 * eta ^ 2) *
          Real.exp ((alpha - 2 * eta) * t) := by rfl

/-- Repaired coefficient $A$ of `(3.11)` matching initial conditions $\sigma(0) = n_1 n_2$ and
$\sigma'(0) = 2 n_1 n_2 (\alpha - \eta) + \eta (n_1 (n_1 - 1) + n_2 (n_2 - 1))$. -/
def bdmSigmaCoeffA (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) : ℝ :=
  let a := bdmCoeffA n₁ n₂ lam₁ lam₂
  let b := bdmCoeffB n₁ n₂ lam₁ lam₂
  (n₁ : ℝ) * (n₂ : ℝ) / 2 +
    ((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 4 +
    a / (4 * alpha) + b / (4 * (alpha + 2 * eta))

/-- Definitional unfolding of `bdmSigmaCoeffA`. -/
lemma bdmSigmaCoeffA_def (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) :
    bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta =
      (n₁ : ℝ) * (n₂ : ℝ) / 2 +
        ((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 4 +
        bdmCoeffA n₁ n₂ lam₁ lam₂ / (4 * alpha) +
        bdmCoeffB n₁ n₂ lam₁ lam₂ / (4 * (alpha + 2 * eta)) := by rfl

/-- Repaired coefficient $B$ of `(3.11)` matching initial conditions. -/
def bdmSigmaCoeffB (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) : ℝ :=
  let a := bdmCoeffA n₁ n₂ lam₁ lam₂
  let b := bdmCoeffB n₁ n₂ lam₁ lam₂
  (n₁ : ℝ) * (n₂ : ℝ) / 2 -
    ((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 4 -
    a / (4 * (alpha - 4 * eta)) - b / (4 * (alpha - 2 * eta))

/-- Definitional unfolding of `bdmSigmaCoeffB`. -/
lemma bdmSigmaCoeffB_def (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) :
    bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta =
      (n₁ : ℝ) * (n₂ : ℝ) / 2 -
        ((n₁ : ℝ) * ((n₁ : ℝ) - 1) + (n₂ : ℝ) * ((n₂ : ℝ) - 1)) / 4 -
        bdmCoeffA n₁ n₂ lam₁ lam₂ / (4 * (alpha - 4 * eta)) -
        bdmCoeffB n₁ n₂ lam₁ lam₂ / (4 * (alpha - 2 * eta)) := by rfl

/-- Closed-form crossed second moment $\sigma(t) = \mathbb{E}[N_1(t) N_2(t)]$ `(3.10)` in the
reduced regime $\lambda_1 - \mu_1 = \lambda_2 - \mu_2 = \alpha$, $\eta_1 = \eta_2 = \eta$. -/
def bdmSigma (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) : ℝ :=
  bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * t) +
    bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * t) +
    bdmSigmaParticular n₁ n₂ lam₁ lam₂ alpha eta t

/-- Definitional unfolding of `bdmSigma`. -/
lemma bdmSigma_def (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) :
    bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t =
      bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * t) +
        bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * t) +
        bdmSigmaParticular n₁ n₂ lam₁ lam₂ alpha eta t := by rfl

/-- Repaired closed-form second factorial moment $\sigma_1(t) = \mathbb{E}[N_1(t)(N_1(t) - 1)]$
`(3.12)` in the reduced regime. -/
def bdmSigma₁ (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) : ℝ :=
  -(2 * bdmCoeffA n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha * (alpha - 4 * eta)) +
      lam₁ * ((n₁ : ℝ) + (n₂ : ℝ))) / (alpha - 2 * eta) * Real.exp (alpha * t) +
    bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * t) -
    (2 * bdmCoeffB n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha ^ 2 - 4 * eta ^ 2) +
      lam₁ * ((n₁ : ℝ) - (n₂ : ℝ))) / alpha * Real.exp ((alpha - 2 * eta) * t) -
    bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * t) +
    (-bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta +
        bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta +
        2 * eta ^ 2 / (alpha * (alpha - 2 * eta)) *
          (bdmCoeffA n₁ n₂ lam₁ lam₂ / (alpha - 4 * eta) +
            bdmCoeffB n₁ n₂ lam₁ lam₂ / (alpha + 2 * eta)) +
        2 * lam₁ / (alpha * (alpha - 2 * eta)) *
          ((n₁ : ℝ) * (alpha - eta) + (n₂ : ℝ) * eta) +
        (n₁ : ℝ) * ((n₁ : ℝ) - 1)) *
      Real.exp (2 * (alpha - eta) * t)

/-- Definitional unfolding of `bdmSigma₁`. -/
lemma bdmSigma₁_def (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) :
    bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta t =
      -(2 * bdmCoeffA n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha * (alpha - 4 * eta)) +
          lam₁ * ((n₁ : ℝ) + (n₂ : ℝ))) / (alpha - 2 * eta) * Real.exp (alpha * t) +
        bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * t) -
        (2 * bdmCoeffB n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha ^ 2 - 4 * eta ^ 2) +
          lam₁ * ((n₁ : ℝ) - (n₂ : ℝ))) / alpha * Real.exp ((alpha - 2 * eta) * t) -
        bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * t) +
        (-bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta +
            bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta +
            2 * eta ^ 2 / (alpha * (alpha - 2 * eta)) *
              (bdmCoeffA n₁ n₂ lam₁ lam₂ / (alpha - 4 * eta) +
                bdmCoeffB n₁ n₂ lam₁ lam₂ / (alpha + 2 * eta)) +
            2 * lam₁ / (alpha * (alpha - 2 * eta)) *
              ((n₁ : ℝ) * (alpha - eta) + (n₂ : ℝ) * eta) +
            (n₁ : ℝ) * ((n₁ : ℝ) - 1)) *
          Real.exp (2 * (alpha - eta) * t) := by rfl

/-- Repaired closed-form second factorial moment $\sigma_2(t) = \mathbb{E}[N_2(t)(N_2(t) - 1)]$,
obtained from `bdmSigma₁` by swapping subscripts $1 \leftrightarrow 2$. -/
def bdmSigma₂ (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) : ℝ :=
  bdmSigma₁ n₂ n₁ lam₂ lam₁ alpha eta t

/-- Definitional unfolding of `bdmSigma₂`. -/
lemma bdmSigma₂_def (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta t : ℝ) :
    bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta t =
      bdmSigma₁ n₂ n₁ lam₂ lam₁ alpha eta t := by rfl

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private lemma bdmMean_reduced_eq {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta) (t : ℝ) :
    bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t =
      ((n₁ : ℝ) + (n₂ : ℝ)) / 2 * Real.exp (alpha * t) +
        ((n₁ : ℝ) - (n₂ : ℝ)) / 2 * Real.exp ((alpha - 2 * eta) * t) ∧
    bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t =
      ((n₁ : ℝ) + (n₂ : ℝ)) / 2 * Real.exp (alpha * t) +
        ((n₂ : ℝ) - (n₁ : ℝ)) / 2 * Real.exp ((alpha - 2 * eta) * t) := by
  have hL : bdmL lam₁ lam₂ mu₁ mu₂ eta eta = -2 * (alpha - eta) := by
    rw [bdmL_def]; linarith
  have hM : bdmM lam₁ lam₂ mu₁ mu₂ eta eta = 0 := by
    rw [bdmM_def]; linarith
  have hR : bdmR lam₁ lam₂ mu₁ mu₂ eta eta = 2 * eta := by
    rw [bdmR_def, hM, zero_pow two_ne_zero, zero_add]
    have h4 : 4 * eta * eta = (2 * eta) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by linarith)]
  have hR0 : bdmR lam₁ lam₂ mu₁ mu₂ eta eta ≠ 0 := by rw [hR]; linarith
  have hL_sw : bdmL lam₂ lam₁ mu₂ mu₁ eta eta = -2 * (alpha - eta) := by
    rw [bdmL_def]; linarith
  have hM_sw : bdmM lam₂ lam₁ mu₂ mu₁ eta eta = 0 := by
    rw [bdmM_def]; linarith
  have hR_sw : bdmR lam₂ lam₁ mu₂ mu₁ eta eta = 2 * eta := by
    rw [bdmR_def, hM_sw, zero_pow two_ne_zero, zero_add]
    have h4 : 4 * eta * eta = (2 * eta) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by linarith)]
  have hR0_sw : bdmR lam₂ lam₁ mu₂ mu₁ eta eta ≠ 0 := by rw [hR_sw]; linarith
  have hp : Real.exp (-(-2 * (alpha - eta)) * t / 2) * Real.exp (2 * eta * t / 2) =
      Real.exp (alpha * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-(-2 * (alpha - eta)) * t / 2) * Real.exp (-(2 * eta) * t / 2) =
      Real.exp ((alpha - 2 * eta) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · rw [bdmMean₁_def]; dsimp only
    simp only [hR0, ↓reduceIte]; rw [hL, hM, hR]
    have hnum : (n₁ : ℝ) * Real.exp (-(-2 * (alpha - eta)) * t / 2) / 2 *
          (Real.exp (2 * eta * t / 2) + Real.exp (-2 * eta * t / 2)) +
        Real.exp (-(-2 * (alpha - eta)) * t / 2) / (2 * eta) *
          ((n₂ : ℝ) * eta - (n₁ : ℝ) * 0 / 2) *
          (Real.exp (2 * eta * t / 2) - Real.exp (-2 * eta * t / 2)) =
        ((n₁ : ℝ) + (n₂ : ℝ)) / 2 * Real.exp (alpha * t) +
          ((n₁ : ℝ) - (n₂ : ℝ)) / 2 * Real.exp ((alpha - 2 * eta) * t) := by
      have hdiv : Real.exp (-(-2 * (alpha - eta)) * t / 2) / (2 * eta) * ((n₂ : ℝ) * eta) =
          Real.exp (-(-2 * (alpha - eta)) * t / 2) * (n₂ : ℝ) / 2 := by
        field_simp [heta.ne']
      rw [mul_zero, zero_div, sub_zero, hdiv,
        show -(2 * eta) * t / 2 = -2 * eta * t / 2 by ring] at *
      linear_combination ((n₁ : ℝ) + (n₂ : ℝ)) / 2 * hp + ((n₁ : ℝ) - (n₂ : ℝ)) / 2 * hm
    simpa [show -2 * eta * t / 2 = -(2 * eta) * t / 2 by ring] using hnum
  · rw [bdmMean₂_def, bdmMean₁_def]; dsimp only
    simp only [hR0_sw, ↓reduceIte]; rw [hL_sw, hM_sw, hR_sw]
    have hnum : (n₂ : ℝ) * Real.exp (-(-2 * (alpha - eta)) * t / 2) / 2 *
          (Real.exp (2 * eta * t / 2) + Real.exp (-2 * eta * t / 2)) +
        Real.exp (-(-2 * (alpha - eta)) * t / 2) / (2 * eta) *
          ((n₁ : ℝ) * eta - (n₂ : ℝ) * 0 / 2) *
          (Real.exp (2 * eta * t / 2) - Real.exp (-2 * eta * t / 2)) =
        ((n₁ : ℝ) + (n₂ : ℝ)) / 2 * Real.exp (alpha * t) +
          ((n₂ : ℝ) - (n₁ : ℝ)) / 2 * Real.exp ((alpha - 2 * eta) * t) := by
      have hdiv : Real.exp (-(-2 * (alpha - eta)) * t / 2) / (2 * eta) * ((n₁ : ℝ) * eta) =
          Real.exp (-(-2 * (alpha - eta)) * t / 2) * (n₁ : ℝ) / 2 := by
        field_simp [heta.ne']
      rw [mul_zero, zero_div, sub_zero, hdiv,
        show -(2 * eta) * t / 2 = -2 * eta * t / 2 by ring] at *
      linear_combination ((n₁ : ℝ) + (n₂ : ℝ)) / 2 * hp + ((n₂ : ℝ) - (n₁ : ℝ)) / 2 * hm
    simpa [show -2 * eta * t / 2 = -(2 * eta) * t / 2 by ring] using hnum

private lemma bdmCoeffA_symm (n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    bdmCoeffA n₂ n₁ lam₂ lam₁ = bdmCoeffA n₁ n₂ lam₁ lam₂ := by
  rw [bdmCoeffA_def, bdmCoeffA_def]; ring

private lemma bdmCoeffB_symm (n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    bdmCoeffB n₂ n₁ lam₂ lam₁ = bdmCoeffB n₁ n₂ lam₁ lam₂ := by
  rw [bdmCoeffB_def, bdmCoeffB_def]; ring

private lemma bdmSigmaCoeffA_symm (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) :
    bdmSigmaCoeffA n₂ n₁ lam₂ lam₁ alpha eta =
      bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta := by
  rw [bdmSigmaCoeffA_def, bdmSigmaCoeffA_def, bdmCoeffA_symm, bdmCoeffB_symm]; ring

private lemma bdmSigmaCoeffB_symm (n₁ n₂ : ℕ) (lam₁ lam₂ alpha eta : ℝ) :
    bdmSigmaCoeffB n₂ n₁ lam₂ lam₁ alpha eta =
      bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta := by
  rw [bdmSigmaCoeffB_def, bdmSigmaCoeffB_def, bdmCoeffA_symm, bdmCoeffB_symm]; ring

/-- Initial condition $\sigma(0) = n_1 n_2$ for `bdmSigma`. -/
@[simp]
theorem bdmSigma_zero {n₁ n₂ : ℕ} {lam₁ lam₂ alpha eta : ℝ}
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0)
    (hm4 : alpha - 4 * eta ≠ 0) :
    bdmSigma n₁ n₂ lam₁ lam₂ alpha eta 0 = (n₁ : ℝ) * (n₂ : ℝ) := by
  have hsq : alpha ^ 2 - 4 * eta ^ 2 ≠ 0 := by
    rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
    exact mul_ne_zero hm2 hp
  rw [bdmSigma_def, bdmSigmaParticular_def, bdmSigmaCoeffA_def, bdmSigmaCoeffB_def,
    bdmCoeffA_def, bdmCoeffB_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [ha, hp, hm2, hm4, hsq]
  ring

/-- Initial condition $\sigma_1(0) = n_1 (n_1 - 1)$ for `bdmSigma₁`. -/
@[simp]
theorem bdmSigma₁_zero {n₁ n₂ : ℕ} {lam₁ lam₂ alpha eta : ℝ}
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0) :
    bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta 0 = (n₁ : ℝ) * ((n₁ : ℝ) - 1) := by
  have hsq : alpha ^ 2 - 4 * eta ^ 2 ≠ 0 := by
    rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
    exact mul_ne_zero hm2 hp
  rw [bdmSigma₁_def]
  rw [bdmSigmaCoeffA_def, bdmSigmaCoeffB_def, bdmCoeffA_def, bdmCoeffB_def]
  rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [ha, hp, hm2, hsq]
  ring

/-- Initial condition $\sigma_2(0) = n_2 (n_2 - 1)$ for `bdmSigma₂`. -/
@[simp]
theorem bdmSigma₂_zero {n₁ n₂ : ℕ} {lam₁ lam₂ alpha eta : ℝ}
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0) :
    bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta 0 = (n₂ : ℝ) * ((n₂ : ℝ) - 1) :=
  bdmSigma₁_zero ha hp hm2

/-- Exact derivative of `bdmSigma` solving the first equation of `(3.7)`. -/
theorem hasDerivAt_bdmSigma {n₁ n₂ : ℕ} {lam₁ lam₂ alpha eta : ℝ}
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0)
    (hm4 : alpha - 4 * eta ≠ 0) (t : ℝ) :
    HasDerivAt (bdmSigma n₁ n₂ lam₁ lam₂ alpha eta)
      (2 * (alpha - eta) * bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t +
        eta * (bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta t +
          bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta t)) t := by
  have hsq : alpha ^ 2 - 4 * eta ^ 2 ≠ 0 := by
    rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
    exact mul_ne_zero hm2 hp
  have hfn : bdmSigma n₁ n₂ lam₁ lam₂ alpha eta = fun τ ↦
      bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * τ) +
        bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * τ) +
        (bdmCoeffA n₁ n₂ lam₁ lam₂ * eta / (alpha * (alpha - 4 * eta)) * Real.exp (alpha * τ) +
          bdmCoeffB n₁ n₂ lam₁ lam₂ * eta / (alpha ^ 2 - 4 * eta ^ 2) *
            Real.exp ((alpha - 2 * eta) * τ)) := by
    ext τ; rw [bdmSigma_def, bdmSigmaParticular_def]
  rw [hfn]
  have hd := (((hasDerivAt_exp_mul (2 * alpha) t).const_mul
        (bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta)).add
      ((hasDerivAt_exp_mul (2 * (alpha - 2 * eta)) t).const_mul
        (bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta))).add
    (((hasDerivAt_exp_mul alpha t).const_mul
        (bdmCoeffA n₁ n₂ lam₁ lam₂ * eta / (alpha * (alpha - 4 * eta)))).add
      ((hasDerivAt_exp_mul (alpha - 2 * eta) t).const_mul
        (bdmCoeffB n₁ n₂ lam₁ lam₂ * eta / (alpha ^ 2 - 4 * eta ^ 2))))
  refine hd.congr_deriv ?_
  rw [← hfn, bdmSigma_def, bdmSigmaParticular_def, bdmSigma₂_def, bdmSigma₁_def, bdmSigma₁_def]
  rw [bdmSigmaCoeffA_symm, bdmSigmaCoeffB_symm, bdmCoeffA_symm, bdmCoeffB_symm,
    bdmSigmaCoeffA_def, bdmSigmaCoeffB_def, bdmCoeffA_def, bdmCoeffB_def]
  rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
  field_simp [ha, hp, hm2, hm4, hsq]
  ring

/-- Exact derivative of `bdmSigma₁` solving the second equation of `(3.7)`. -/
theorem hasDerivAt_bdmSigma₁ {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta)
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0) (t : ℝ) :
    HasDerivAt (bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta)
      (2 * (alpha - eta) * bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta t +
        2 * eta * bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t +
        2 * lam₁ * bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t) t := by
  have hsq : alpha ^ 2 - 4 * eta ^ 2 ≠ 0 := by
    rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
    exact mul_ne_zero hm2 hp
  have hm := (@bdmMean_reduced_eq n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta h1 h2 heta t).1
  have hd := ((((hasDerivAt_exp_mul alpha t).const_mul
          (-(2 * bdmCoeffA n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha * (alpha - 4 * eta)) +
              lam₁ * ((n₁ : ℝ) + (n₂ : ℝ))) / (alpha - 2 * eta))).add
        ((hasDerivAt_exp_mul (2 * alpha) t).const_mul
          (bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta))).sub
      ((hasDerivAt_exp_mul (alpha - 2 * eta) t).const_mul
        ((2 * bdmCoeffB n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha ^ 2 - 4 * eta ^ 2) +
            lam₁ * ((n₁ : ℝ) - (n₂ : ℝ))) / alpha))).sub
    ((hasDerivAt_exp_mul (2 * (alpha - 2 * eta)) t).const_mul
      (bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta)) |>.add
    ((hasDerivAt_exp_mul (2 * (alpha - eta)) t).const_mul
      (-bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta +
        bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta +
        2 * eta ^ 2 / (alpha * (alpha - 2 * eta)) *
          (bdmCoeffA n₁ n₂ lam₁ lam₂ / (alpha - 4 * eta) +
            bdmCoeffB n₁ n₂ lam₁ lam₂ / (alpha + 2 * eta)) +
        2 * lam₁ / (alpha * (alpha - 2 * eta)) *
          ((n₁ : ℝ) * (alpha - eta) + (n₂ : ℝ) * eta) +
        (n₁ : ℝ) * ((n₁ : ℝ) - 1)))
  have hfn : bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta = fun τ ↦
      -(2 * bdmCoeffA n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha * (alpha - 4 * eta)) +
          lam₁ * ((n₁ : ℝ) + (n₂ : ℝ))) / (alpha - 2 * eta) * Real.exp (alpha * τ) +
        bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * alpha * τ) -
        (2 * bdmCoeffB n₁ n₂ lam₁ lam₂ * eta ^ 2 / (alpha ^ 2 - 4 * eta ^ 2) +
          lam₁ * ((n₁ : ℝ) - (n₂ : ℝ))) / alpha * Real.exp ((alpha - 2 * eta) * τ) -
        bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta * Real.exp (2 * (alpha - 2 * eta) * τ) +
        (-bdmSigmaCoeffA n₁ n₂ lam₁ lam₂ alpha eta +
          bdmSigmaCoeffB n₁ n₂ lam₁ lam₂ alpha eta +
          2 * eta ^ 2 / (alpha * (alpha - 2 * eta)) *
            (bdmCoeffA n₁ n₂ lam₁ lam₂ / (alpha - 4 * eta) +
              bdmCoeffB n₁ n₂ lam₁ lam₂ / (alpha + 2 * eta)) +
          2 * lam₁ / (alpha * (alpha - 2 * eta)) *
            ((n₁ : ℝ) * (alpha - eta) + (n₂ : ℝ) * eta) +
          (n₁ : ℝ) * ((n₁ : ℝ) - 1)) * Real.exp (2 * (alpha - eta) * τ) := by
    ext τ; rw [bdmSigma₁_def]
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [← hfn, hm, bdmSigma₁_def, bdmSigma_def, bdmSigmaParticular_def]
  rw [bdmSigmaCoeffA_def, bdmSigmaCoeffB_def, bdmCoeffA_def, bdmCoeffB_def]
  rw [show alpha ^ 2 - 4 * eta ^ 2 = (alpha - 2 * eta) * (alpha + 2 * eta) by ring]
  field_simp [ha, hp, hm2, hsq]
  ring

/-- Exact derivative of `bdmSigma₂` solving the third equation of `(3.7)`. -/
theorem hasDerivAt_bdmSigma₂ {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta)
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0) (t : ℝ) :
    HasDerivAt (bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta)
      (2 * (alpha - eta) * bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta t +
        2 * eta * bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t +
        2 * lam₂ * bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t) t := by
  have hs := @hasDerivAt_bdmSigma₁ n₂ n₁ lam₂ lam₁ mu₂ mu₁ alpha eta h2 h1 heta ha hp hm2 t
  have hfn : bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta = bdmSigma₁ n₂ n₁ lam₂ lam₁ alpha eta := by
    ext τ; rw [bdmSigma₂_def]
  have heq : bdmSigma n₂ n₁ lam₂ lam₁ alpha eta t =
      bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t := by
    rw [bdmSigma_def, bdmSigma_def, bdmSigmaParticular_def, bdmSigmaParticular_def,
      bdmSigmaCoeffA_symm, bdmSigmaCoeffB_symm, bdmCoeffA_symm, bdmCoeffB_symm]
  have hm : bdmMean₁ n₂ n₁ lam₂ lam₁ mu₂ mu₁ eta eta t =
      bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t := by rw [bdmMean₂_def]
  rw [hfn, ← heq, ← hm]
  exact hs

/-- Second-order linear differential equation `(3.8)` satisfied by `bdmSigma`:
$\sigma''(t) + 4(\eta - \alpha)\sigma'(t) + 4\alpha(\alpha - 2\eta)\sigma(t)
= 2\eta(\lambda_1 \mathbb{E}N_1(t) + \lambda_2 \mathbb{E}N_2(t))$. -/
theorem hasDerivAt_bdmSigma_secondOrder {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta)
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0)
    (hm4 : alpha - 4 * eta ≠ 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ deriv (bdmSigma n₁ n₂ lam₁ lam₂ alpha eta) τ)
      (-4 * (eta - alpha) * deriv (bdmSigma n₁ n₂ lam₁ lam₂ alpha eta) t -
        4 * alpha * (alpha - 2 * eta) * bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t +
        2 * eta * (lam₁ * bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t +
          lam₂ * bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t)) t := by
  have hd_eq : (fun τ ↦ deriv (bdmSigma n₁ n₂ lam₁ lam₂ alpha eta) τ) =
      fun τ ↦ 2 * (alpha - eta) * bdmSigma n₁ n₂ lam₁ lam₂ alpha eta τ +
        eta * (bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta τ +
          bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta τ) :=
    funext fun τ ↦ (@hasDerivAt_bdmSigma n₁ n₂ lam₁ lam₂ alpha eta ha hp hm2 hm4 τ).deriv
  rw [hd_eq]
  have hd0 := (@hasDerivAt_bdmSigma n₁ n₂ lam₁ lam₂ alpha eta ha hp hm2 hm4 t).const_mul
    (2 * (alpha - eta))
  have hd1 := @hasDerivAt_bdmSigma₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta h1 h2 heta ha hp hm2 t
  have hd2 := @hasDerivAt_bdmSigma₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta h1 h2 heta ha hp hm2 t
  have hcomb := hd0.add ((hd1.add hd2).const_mul eta)
  refine hcomb.congr_deriv ?_
  rw [(@hasDerivAt_bdmSigma n₁ n₂ lam₁ lam₂ alpha eta ha hp hm2 hm4 t).deriv]
  ring

private lemma eq_zero_of_hasDerivWithinAt_Ici_exp {u : ℝ → ℝ} {c : ℝ} (hu0 : u 0 = 0)
    (hdu : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (c * u t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : u t = 0 := by
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-c * s)
  have hgd : ∀ ⦃s : ℝ⦄, 0 ≤ s → HasDerivWithinAt g 0 (Ici s) s := fun s hs ↦ by
    have he := (hasDerivAt_exp_mul (-c) s).hasDerivWithinAt (s := Ici s)
    exact (((hdu hs).mono (Ici_subset_Ici.mpr hs)).mul he).congr_deriv (by ring)
  have huc : ContinuousOn u (Icc 0 t) := fun s hs ↦
    (hdu hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hgc : ContinuousOn g (Icc 0 t) :=
    huc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hgt : g t = g 0 := eq_const_of_hasDerivWithinAt_Ici_zero ht hgc fun s hs ↦ hgd hs.1
  dsimp [g] at hgt; rw [hu0, zero_mul] at hgt
  exact (mul_eq_zero.mp hgt).resolve_right (Real.exp_ne_zero _)

/-- **Uniqueness and exact closed form for the reduced second-order system `(3.7)`**: any solution
`(s, s₁, s₂)` on `[0, ∞)` with initial values `(n₁ * n₂, n₁ * (n₁ - 1), n₂ * (n₂ - 1))` equals
`(bdmSigma, bdmSigma₁, bdmSigma₂)`. -/
theorem eq_bdmSigma_of_hasDerivWithinAt {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta)
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0)
    (hm4 : alpha - 4 * eta ≠ 0) {s s₁ s₂ : ℝ → ℝ}
    (hs0 : s 0 = (n₁ : ℝ) * (n₂ : ℝ))
    (hs10 : s₁ 0 = (n₁ : ℝ) * ((n₁ : ℝ) - 1))
    (hs20 : s₂ 0 = (n₂ : ℝ) * ((n₂ : ℝ) - 1))
    (hds : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt s (2 * (alpha - eta) * s t + eta * (s₁ t + s₂ t)) (Ici 0) t)
    (hds1 : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt s₁
        (2 * (alpha - eta) * s₁ t + 2 * eta * s t +
          2 * lam₁ * bdmMean₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t) (Ici 0) t)
    (hds2 : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt s₂
        (2 * (alpha - eta) * s₂ t + 2 * eta * s t +
          2 * lam₂ * bdmMean₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ eta eta t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    s t = bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t ∧
      s₁ t = bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta t ∧
      s₂ t = bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta t := by
  let x : ℝ → ℝ := fun τ ↦ s τ - bdmSigma n₁ n₂ lam₁ lam₂ alpha eta τ
  let x₁ : ℝ → ℝ := fun τ ↦ s₁ τ - bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta τ
  let x₂ : ℝ → ℝ := fun τ ↦ s₂ τ - bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta τ
  have hx0 : x 0 = 0 := by dsimp [x]; rw [hs0, bdmSigma_zero ha hp hm2 hm4, sub_self]
  have hx10 : x₁ 0 = 0 := by dsimp [x₁]; rw [hs10, bdmSigma₁_zero ha hp hm2, sub_self]
  have hx20 : x₂ 0 = 0 := by dsimp [x₂]; rw [hs20, bdmSigma₂_zero ha hp hm2, sub_self]
  have hdx : ∀ ⦃τ : ℝ⦄, 0 ≤ τ →
      HasDerivWithinAt x (2 * (alpha - eta) * x τ + eta * (x₁ τ + x₂ τ)) (Ici 0) τ := fun τ hτ ↦
    ((hds hτ).sub (@hasDerivAt_bdmSigma n₁ n₂ lam₁ lam₂ alpha eta ha hp hm2 hm4
      τ).hasDerivWithinAt).congr_deriv (by dsimp [x, x₁, x₂]; ring)
  have hdx1 : ∀ ⦃τ : ℝ⦄, 0 ≤ τ →
      HasDerivWithinAt x₁ (2 * (alpha - eta) * x₁ τ + 2 * eta * x τ) (Ici 0) τ := fun τ hτ ↦
    ((hds1 hτ).sub (@hasDerivAt_bdmSigma₁ n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta h1 h2 heta ha hp hm2
      τ).hasDerivWithinAt).congr_deriv (by dsimp [x, x₁]; ring)
  have hdx2 : ∀ ⦃τ : ℝ⦄, 0 ≤ τ →
      HasDerivWithinAt x₂ (2 * (alpha - eta) * x₂ τ + 2 * eta * x τ) (Ici 0) τ := fun τ hτ ↦
    ((hds2 hτ).sub (@hasDerivAt_bdmSigma₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta h1 h2 heta ha hp hm2
      τ).hasDerivWithinAt).congr_deriv (by dsimp [x, x₂]; ring)
  let u : ℝ → ℝ := fun τ ↦ 2 * x τ + (x₁ τ + x₂ τ)
  let v : ℝ → ℝ := fun τ ↦ 2 * x τ - (x₁ τ + x₂ τ)
  have hu0 : u 0 = 0 := by dsimp [u]; rw [hx0, hx10, hx20]; ring
  have hv0 : v 0 = 0 := by dsimp [v]; rw [hx0, hx10, hx20]; ring
  have hdu : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → HasDerivWithinAt u (2 * alpha * u τ) (Ici 0) τ := fun τ hτ ↦
    (((hdx hτ).const_mul 2).add ((hdx1 hτ).add (hdx2 hτ))).congr_deriv (by dsimp [u]; ring)
  have hdv : ∀ ⦃τ : ℝ⦄, 0 ≤ τ →
      HasDerivWithinAt v (2 * (alpha - 2 * eta) * v τ) (Ici 0) τ := fun τ hτ ↦
    (((hdx hτ).const_mul 2).sub ((hdx1 hτ).add (hdx2 hτ))).congr_deriv (by dsimp [v]; ring)
  have hxt_sum : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → x τ = 0 ∧ x₁ τ + x₂ τ = 0 := fun τ hτ ↦ by
    have huτ := eq_zero_of_hasDerivWithinAt_Ici_exp hu0 hdu hτ
    have hvτ := eq_zero_of_hasDerivWithinAt_Ici_exp hv0 hdv hτ
    dsimp [u, v] at huτ hvτ
    exact ⟨by linarith, by linarith⟩
  have hx1_z : x₁ t = 0 := eq_zero_of_hasDerivWithinAt_Ici_exp hx10 (c := 2 * (alpha - eta))
    (fun τ hτ ↦ (hdx1 hτ).congr_deriv (by rw [(hxt_sum hτ).1, mul_zero, add_zero])) ht
  have hx2_z : x₂ t = 0 := eq_zero_of_hasDerivWithinAt_Ici_exp hx20 (c := 2 * (alpha - eta))
    (fun τ hτ ↦ (hdx2 hτ).congr_deriv (by rw [(hxt_sum hτ).1, mul_zero, add_zero])) ht
  exact ⟨sub_eq_zero.mp (hxt_sum ht).1, sub_eq_zero.mp hx1_z, sub_eq_zero.mp hx2_z⟩

/-- **Remark 3.1 (`(3.10)`–`(3.12)`) for bounded-total-population homogeneous
birth-death-migration processes**. -/
theorem IsBirthDeathMigrationProcess.secondMoments_eq_bdmSigma_of_ae_add_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ M : ℕ}
    {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta) (fun _ ↦ eta))
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta)
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0)
    (hm4 : alpha - 4 * eta ≠ 0)
    (hM : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (N₁ t ω : ℝ) * (N₂ t ω : ℝ) ∂P) = bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t ∧
      (∫ ω, (N₁ t ω : ℝ) * ((N₁ t ω : ℝ) - 1) ∂P) = bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta t ∧
      (∫ ω, (N₂ t ω : ℝ) * ((N₂ t ω : ℝ) - 1) ∂P) = bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta t := by
  have := hP.isProbabilityMeasure
  have hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta eta ^ 2 + 4 * eta * eta := by
    rw [bdmM_def, show (-lam₁ + mu₁ + eta) - (-lam₂ + mu₂ + eta) = 0 by linarith]
    positivity
  have h0 : (∫ ω, (N₁ 0 ω : ℝ) * (N₂ 0 ω : ℝ) ∂P) = (n₁ : ℝ) * (n₂ : ℝ) := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.1, h.2]), integral_const,
      probReal_univ, one_smul]
  have h01 : (∫ ω, (N₁ 0 ω : ℝ) * ((N₁ 0 ω : ℝ) - 1) ∂P) = (n₁ : ℝ) * ((n₁ : ℝ) - 1) := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.1]), integral_const,
      probReal_univ, one_smul]
  have h02 : (∫ ω, (N₂ 0 ω : ℝ) * ((N₂ 0 ω : ℝ) - 1) ∂P) = (n₂ : ℝ) * ((n₂ : ℝ) - 1) := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.2]), integral_const,
      probReal_univ, one_smul]
  refine @eq_bdmSigma_of_hasDerivWithinAt n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta
    h1 h2 heta ha hp hm2 hm4
    (fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * (N₂ τ ω : ℝ) ∂P)
    (fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * ((N₁ τ ω : ℝ) - 1) ∂P)
    (fun τ ↦ ∫ ω, (N₂ τ ω : ℝ) * ((N₂ τ ω : ℝ) - 1) ∂P)
    h0 h01 h02 (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) t ht
  · refine (hP.secondMoments_hasDerivWithinAt_of_ae_add_le hM hs).1.congr_deriv ?_
    rw [show lam₁ - mu₁ - eta + lam₂ - mu₂ - eta = 2 * (alpha - eta) by linarith]; ring
  · have hm := (hP.expectation_eq_bdmMean_of_ae_add_le hdisc hM hs).1
    refine (hP.secondMoments_hasDerivWithinAt_of_ae_add_le hM hs).2.1.congr_deriv ?_
    rw [hm, show lam₁ - mu₁ - eta = alpha - eta by linarith]
  · have hm := (hP.expectation_eq_bdmMean_of_ae_add_le hdisc hM hs).2
    refine (hP.secondMoments_hasDerivWithinAt_of_ae_add_le hM hs).2.2.congr_deriv ?_
    rw [hm, show lam₂ - mu₂ - eta = alpha - eta by linarith]

/-- **Remark 3.1 (`(3.10)`–`(3.12)`) for infinite-support tail-dominated homogeneous
birth-death-migration processes**. -/
theorem IsBirthDeathMigrationProcess.secondMoments_eq_bdmSigma_of_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ alpha eta : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta) (fun _ ↦ eta))
    (h1 : lam₁ - mu₁ = alpha) (h2 : lam₂ - mu₂ = alpha) (heta : 0 < eta)
    (ha : alpha ≠ 0) (hp : alpha + 2 * eta ≠ 0) (hm2 : alpha - 2 * eta ≠ 0)
    (hm4 : alpha - 4 * eta ≠ 0)
    (htail : ∀ T ≥ 0, ∃ C ≥ 0, ∃ r ≥ 0, r < 1 ∧
      ∀ τ ∈ Icc 0 T, ∀ h k, P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} ≤ C * r ^ (h + k))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (N₁ t ω : ℝ) * (N₂ t ω : ℝ) ∂P) = bdmSigma n₁ n₂ lam₁ lam₂ alpha eta t ∧
      (∫ ω, (N₁ t ω : ℝ) * ((N₁ t ω : ℝ) - 1) ∂P) = bdmSigma₁ n₁ n₂ lam₁ lam₂ alpha eta t ∧
      (∫ ω, (N₂ t ω : ℝ) * ((N₂ t ω : ℝ) - 1) ∂P) = bdmSigma₂ n₁ n₂ lam₁ lam₂ alpha eta t := by
  have := hP.isProbabilityMeasure
  have hdisc : 0 ≤ bdmM lam₁ lam₂ mu₁ mu₂ eta eta ^ 2 + 4 * eta * eta := by
    rw [bdmM_def, show (-lam₁ + mu₁ + eta) - (-lam₂ + mu₂ + eta) = 0 by linarith]
    positivity
  let Lr : ℝ := |lam₁| + |lam₂| + |mu₁| + |mu₂| + |eta|
  have hLr : |lam₁| ≤ Lr ∧ |lam₂| ≤ Lr ∧ |mu₁| ≤ Lr ∧ |mu₂| ≤ Lr ∧ |eta| ≤ Lr ∧ |eta| ≤ Lr := by
    dsimp [Lr]
    have := abs_nonneg lam₁; have := abs_nonneg lam₂; have := abs_nonneg mu₁
    have := abs_nonneg mu₂; have := abs_nonneg eta
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h0 : (∫ ω, (N₁ 0 ω : ℝ) * (N₂ 0 ω : ℝ) ∂P) = (n₁ : ℝ) * (n₂ : ℝ) := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.1, h.2]), integral_const,
      probReal_univ, one_smul]
  have h01 : (∫ ω, (N₁ 0 ω : ℝ) * ((N₁ 0 ω : ℝ) - 1) ∂P) = (n₁ : ℝ) * ((n₁ : ℝ) - 1) := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.1]), integral_const,
      probReal_univ, one_smul]
  have h02 : (∫ ω, (N₂ 0 ω : ℝ) * ((N₂ 0 ω : ℝ) - 1) ∂P) = (n₂ : ℝ) * ((n₂ : ℝ) - 1) := by
    rw [integral_congr_ae (hP.ae_zero.mono fun _ h ↦ by rw [h.2]), integral_const,
      probReal_univ, one_smul]
  refine @eq_bdmSigma_of_hasDerivWithinAt n₁ n₂ lam₁ lam₂ mu₁ mu₂ alpha eta
    h1 h2 heta ha hp hm2 hm4
    (fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * (N₂ τ ω : ℝ) ∂P)
    (fun τ ↦ ∫ ω, (N₁ τ ω : ℝ) * ((N₁ τ ω : ℝ) - 1) ∂P)
    (fun τ ↦ ∫ ω, (N₂ τ ω : ℝ) * ((N₂ τ ω : ℝ) - 1) ∂P)
    h0 h01 h02 (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) t ht
  · obtain ⟨C, hC, r, hr0, hr1, hts⟩ := htail (s + 1) (by linarith)
    refine (hP.secondMoments_hasDerivWithinAt_of_tail_le hs hC hr0 hr1
      (by dsimp [Lr]; positivity) (fun _ _ ↦ hLr) hts).1.congr_deriv ?_
    rw [show lam₁ - mu₁ - eta + lam₂ - mu₂ - eta = 2 * (alpha - eta) by linarith]; ring
  · obtain ⟨C, hC, r, hr0, hr1, hts⟩ := htail (s + 1) (by linarith)
    have hm := (hP.expectation_eq_bdmMean_of_tail_le hdisc htail hs).1
    refine (hP.secondMoments_hasDerivWithinAt_of_tail_le hs hC hr0 hr1
      (by dsimp [Lr]; positivity) (fun _ _ ↦ hLr) hts).2.1.congr_deriv ?_
    rw [hm, show lam₁ - mu₁ - eta = alpha - eta by linarith]
  · obtain ⟨C, hC, r, hr0, hr1, hts⟩ := htail (s + 1) (by linarith)
    have hm := (hP.expectation_eq_bdmMean_of_tail_le hdisc htail hs).2
    refine (hP.secondMoments_hasDerivWithinAt_of_tail_le hs hC hr0 hr1
      (by dsimp [Lr]; positivity) (fun _ _ ↦ hLr) hts).2.2.congr_deriv ?_
    rw [hm, show lam₂ - mu₂ - eta = alpha - eta by linarith]

end ReducedRegime

end Papers.arxiv_2510_12531
