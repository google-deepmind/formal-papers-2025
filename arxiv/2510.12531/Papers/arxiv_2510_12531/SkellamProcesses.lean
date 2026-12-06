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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Probability.GeneratingFunction.Laurent.Multivariate
public import Papers.arxiv_2510_12531.Basic
public import TauCeti.Probability.Distributions.Skellam.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Skellam Mass Identities, Generalized Skellam, and Interacting Skellam Definitions

Canonical Skellam-family process definitions and non-degenerate witnesses for Sections 1–2 of
Cinque and Orsingher (*Interacting point processes*, `arXiv:2510.12531`):
- modified Bessel representation `(2.7)` of the Skellam mass function
  (`skellamMeasure_real_singleton_eq_besselI`);
- non-homogeneous classical Skellam processes (`IsNonhomogeneousSkellamProcess`) and their
  Poisson-difference construction (`isNonhomogeneousSkellamProcess_of_indep_poisson`,
  `exists_isNonhomogeneousSkellamProcess`);
- non-homogeneous generalized Skellam processes (`IsGeneralizedSkellamProcess`) matching `(1.1)`
  and their Poisson-sum representation (`isGeneralizedSkellamProcess_of_iIndepFun_poisson`,
  `exists_isGeneralizedSkellamProcess`);
- two-group interacting Skellam-type processes (`IsInteractingSkellamProcess`) defined directly
  from the infinitesimal transition probabilities `(2.1)`, together with an explicit $8$-Poisson
  witness (`exists_isInteractingSkellamProcess`).

## Main declarations

- `skellamMeasure_real_singleton_eq_besselI`
- `IsNonhomogeneousSkellamProcess`, `isNonhomogeneousSkellamProcess_of_indep_poisson`,
  `exists_isNonhomogeneousSkellamProcess`
- `IsGeneralizedSkellamProcess`, `isGeneralizedSkellamProcess_of_iIndepFun_poisson`,
  `exists_isGeneralizedSkellamProcess`
- `interactingSkellamStep`, `interactingSkellamRate`, `interactingSkellamTotalRate`,
  `IsInteractingSkellamProcess`, `IsInteractingSkellamProcess.hasDerivWithinAt_other`,
  `exists_isInteractingSkellamProcess`

## Source correspondence

- Equation `(1.1)`, lines 155–160.
- Equation `(2.1)`, lines 189–209.
- Equation `(2.7)`, lines 250–254.

## Formalization Notes

None in the definitions formalized in this file.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Skellam Bessel mass identity `(2.7)` and non-homogeneous Skellam processes -/

private lemma skellamMeasure_real_singleton_natCast_eq_besselI {r₁ r₂ : ℝ≥0}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (m : ℕ) :
    (TauCeti.Probability.skellamMeasure r₁ r₂).real {(m : ℤ)} =
      Real.exp (-((r₁ : ℝ) + (r₂ : ℝ))) *
        (Real.sqrt ((r₁ : ℝ) / (r₂ : ℝ))) ^ (m : ℤ) *
        Real.besselI (m : ℝ) (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) := by
  have hr₁ : (0 : ℝ) < (r₁ : ℝ) := h₁
  have hr₂ : (0 : ℝ) < (r₂ : ℝ) := h₂
  have hsum_b := Real.hasSum_besselI (m : ℝ) (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)))
  have hsum_s := TauCeti.Probability.hasSum_skellamMeasure_mass r₁ r₂ m
  have hscaled := hsum_b.mul_left (Real.exp (-((r₁ : ℝ) + (r₂ : ℝ))) *
    (Real.sqrt ((r₁ : ℝ) / (r₂ : ℝ))) ^ (m : ℤ))
  refine hsum_s.unique ?_
  refine hscaled.congr_fun fun j ↦ ?_
  have hgamma : Real.Gamma ((j : ℝ) + (m : ℝ) + 1) = ((j + m).factorial : ℝ) := by
    rw [show (j : ℝ) + (m : ℝ) + 1 = ((j + m : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have harg : 2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / 2 = Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) := by
    ring
  rw [harg, hgamma]
  have hrpow : (Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) ^ (2 * (j : ℝ) + (m : ℝ)) =
      (Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) ^ (2 * j + m) := by
    rw [show 2 * (j : ℝ) + (m : ℝ) = ((2 * j + m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hpow2 : (Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) ^ (2 * j + m) =
      (r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j * (Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) ^ m := by
    rw [pow_add, pow_mul, Real.sq_sqrt (by positivity : 0 ≤ (r₁ : ℝ) * r₂), mul_pow]
  rw [hrpow, hpow2, zpow_natCast, Real.sqrt_div hr₁.le, Real.sqrt_mul hr₁.le]
  have hprod : Real.sqrt (r₁ : ℝ) / Real.sqrt (r₂ : ℝ) * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ)) =
      (r₁ : ℝ) := by
    have hsq2 : Real.sqrt (r₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr₂).ne'
    field_simp
    exact Real.sq_sqrt hr₁.le
  rw [show Real.exp (-((r₁ : ℝ) + (r₂ : ℝ))) = Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) by
    rw [← Real.exp_add]; congr 1; ring]
  have hnum : (Real.sqrt (r₁ : ℝ) / Real.sqrt (r₂ : ℝ)) ^ m *
      ((r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ)) ^ m) =
      (r₁ : ℝ) ^ (j + m) * (r₂ : ℝ) ^ j := by
    calc (Real.sqrt (r₁ : ℝ) / Real.sqrt (r₂ : ℝ)) ^ m *
          ((r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ)) ^ m)
        = (r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j *
          ((Real.sqrt (r₁ : ℝ) / Real.sqrt (r₂ : ℝ)) *
            (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ))) ^ m := by rw [mul_pow]; ring
      _ = (r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j * (r₁ : ℝ) ^ m := by rw [hprod]
      _ = (r₁ : ℝ) ^ (j + m) * (r₂ : ℝ) ^ j := by rw [pow_add]; ring
  symm
  calc Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) *
        (Real.sqrt (r₁ : ℝ) / Real.sqrt (r₂ : ℝ)) ^ m *
        ((r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ)) ^ m /
          ((j.factorial : ℝ) * ((j + m).factorial : ℝ)))
      = Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) *
          ((Real.sqrt (r₁ : ℝ) / Real.sqrt (r₂ : ℝ)) ^ m *
            ((r₁ : ℝ) ^ j * (r₂ : ℝ) ^ j * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ)) ^ m)) /
          ((j.factorial : ℝ) * ((j + m).factorial : ℝ)) := by ring
    _ = Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) *
          ((r₁ : ℝ) ^ (j + m) * (r₂ : ℝ) ^ j) /
          ((j.factorial : ℝ) * ((j + m).factorial : ℝ)) := by rw [hnum]
    _ = Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ (j + m) / ((j + m).factorial : ℝ) *
          (Real.exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ j / (j.factorial : ℝ)) := by ring

/-- **Modified Bessel representation of the Skellam mass function (Eq. `(2.7)`)**:
for strictly positive parameters $r_1, r_2 > 0$ and any $n \in \mathbb{Z}$,
$$\mathrm{Skellam}(r_1, r_2)(\{n\})
  = e^{-(r_1 + r_2)} \left(\sqrt{\frac{r_1}{r_2}}\right)^n I_n\!\left(2\sqrt{r_1 r_2}\right).$$ -/
theorem skellamMeasure_real_singleton_eq_besselI {r₁ r₂ : ℝ≥0}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (n : ℤ) :
    (TauCeti.Probability.skellamMeasure r₁ r₂).real {n} =
      Real.exp (-((r₁ : ℝ) + (r₂ : ℝ))) *
        (Real.sqrt ((r₁ : ℝ) / (r₂ : ℝ))) ^ n *
        Real.besselI (n : ℝ) (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) := by
  cases n with
  | ofNat m =>
    exact skellamMeasure_real_singleton_natCast_eq_besselI h₁ h₂ m
  | negSucc m =>
    have hmass : (TauCeti.Probability.skellamMeasure r₁ r₂).real {Int.negSucc m} =
        (TauCeti.Probability.skellamMeasure r₂ r₁).real {((m + 1 : ℕ) : ℤ)} := by
      simp only [measureReal_def, Int.negSucc_eq, TauCeti.Probability.skellamMeasure_singleton_neg,
        Nat.cast_add, Nat.cast_one]
    rw [hmass, skellamMeasure_real_singleton_natCast_eq_besselI h₂ h₁ (m + 1)]
    have hbessel : Real.besselI ((m + 1 : ℕ) : ℝ) (2 * Real.sqrt ((r₂ : ℝ) * (r₁ : ℝ))) =
        Real.besselI ((Int.negSucc m : ℤ) : ℝ) (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ))) := by
      rw [mul_comm (r₂ : ℝ) (r₁ : ℝ), show (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
      simpa using (Real.besselI_neg_int ((m + 1 : ℕ) : ℤ)
        (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)))).symm
    have hratio : (Real.sqrt ((r₂ : ℝ) / (r₁ : ℝ))) ^ ((m + 1 : ℕ) : ℤ) =
        (Real.sqrt ((r₁ : ℝ) / (r₂ : ℝ))) ^ (Int.negSucc m) := by
      rw [show (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg,
        ← inv_zpow, Real.sqrt_div (NNReal.coe_nonneg r₂), Real.sqrt_div (NNReal.coe_nonneg r₁),
        inv_div]
    rw [add_comm (r₂ : ℝ) (r₁ : ℝ), hratio, hbessel]

/-- A **non-homogeneous classical Skellam process** with initial state $n_0 \in \mathbb{Z}$ and
rate functions $(\lambda_1, \lambda_2)$ has independent increments with
$\mathrm{Skellam}(\Lambda_1(s, t), \Lambda_2(s, t))$ increment laws. -/
def IsNonhomogeneousSkellamProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℝ → Ω → ℤ) (n₀ : ℤ) (lam₁ lam₂ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (S t)) ∧
    (∀ᵐ ω ∂P, S 0 ω = n₀) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ S t) P ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      HasLaw (fun ω ↦ S t ω - S s ω)
        (TauCeti.Probability.skellamMeasure
          (cumulativeRate lam₁ s t).toNNReal (cumulativeRate lam₂ s t).toNNReal) P

theorem isNonhomogeneousSkellamProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℝ → Ω → ℤ) (n₀ : ℤ) (lam₁ lam₂ : ℝ → ℝ) :
    IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂ ↔
      IsProbabilityMeasure P ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (S t)) ∧
        (∀ᵐ ω ∂P, S 0 ω = n₀) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ S t) P ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
          HasLaw (fun ω ↦ S t ω - S s ω)
            (TauCeti.Probability.skellamMeasure
              (cumulativeRate lam₁ s t).toNNReal (cumulativeRate lam₂ s t).toNNReal) P := by rfl

theorem IsNonhomogeneousSkellamProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂) : IsProbabilityMeasure P := h.1

theorem IsNonhomogeneousSkellamProcess.measurable_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (S t) := h.2.1 ht

theorem IsNonhomogeneousSkellamProcess.ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂) : ∀ᵐ ω ∂P, S 0 ω = n₀ := h.2.2.1

theorem IsNonhomogeneousSkellamProcess.hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ S t) P := h.2.2.2.1

theorem IsNonhomogeneousSkellamProcess.hasLaw_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ S t ω - S s ω)
      (TauCeti.Probability.skellamMeasure
        (cumulativeRate lam₁ s t).toNNReal (cumulativeRate lam₂ s t).toNNReal) P :=
  h.2.2.2.2 hs hst

/-- Shifted marginal law of a non-homogeneous Skellam process at time `t ≥ 0`. -/
theorem IsNonhomogeneousSkellamProcess.hasLaw_sub_init {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ S t ω - n₀)
      (TauCeti.Probability.skellamMeasure
        (cumulativeRate lam₁ 0 t).toNNReal (cumulativeRate lam₂ 0 t).toNNReal) P := by
  refine (h.hasLaw_sub le_rfl ht).congr ?_
  filter_upwards [h.ae_zero] with ω hω
  simp [hω]

/-- Laurent PGF of `S t` for a non-homogeneous classical Skellam process (`t ≥ 0`, `u ≠ 0`). -/
theorem IsNonhomogeneousSkellamProcess.laurentPGF_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {lam₁ lam₂ : ℝ → ℝ}
    (h : IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : u ≠ 0) :
    laurentPGF (S t) P u =
      u ^ n₀ * Real.exp (-(cumulativeRate lam₁ 0 t * (1 - u) +
        cumulativeRate lam₂ 0 t * (1 - u⁻¹))) := by
  have hlaw := h.hasLaw_sub_init ht
  have hcongr : (fun ω ↦ u ^ (S t ω)) = fun ω ↦ u ^ n₀ * u ^ (S t ω - n₀) := by
    ext ω
    rw [← zpow_add₀ hu, add_sub_cancel]
  rw [laurentPGF_apply, hcongr, integral_const_mul, ← laurentPGF_apply,
    hlaw.laurentPGF_eq, laurentPGF_skellamMeasure _ _ hu,
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hlam₁ le_rfl t),
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hlam₂ le_rfl t)]
  congr 2
  ring

/-- Difference of two independent non-homogeneous Poisson processes (shifted by `n₀`) is a
non-homogeneous classical Skellam process. -/
theorem isNonhomogeneousSkellamProcess_of_indep_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {lam₁ lam₂ : ℝ → ℝ} (n₀ : ℤ)
    (h₁ : IsNonhomogeneousPoissonProcess P N₁ lam₁)
    (h₂ : IsNonhomogeneousPoissonProcess P N₂ lam₂)
    (hind : IndepFun (fun ω (t : ℝ≥0) ↦ N₁ t ω) (fun ω (t : ℝ≥0) ↦ N₂ t ω) P) :
    IsNonhomogeneousSkellamProcess P (fun t ω ↦ n₀ + (N₁ t ω : ℤ) - (N₂ t ω : ℤ))
      n₀ lam₁ lam₂ := by
  have := h₁.isProbabilityMeasure
  refine ⟨h₁.isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (measurable_const.add (Measurable.of_discrete.comp (h₁.measurable_eval ht))).sub
      (Measurable.of_discrete.comp (h₂.measurable_eval ht))
  · filter_upwards [h₁.ae_zero, h₂.ae_zero] with ω h01 h02
    simp [h01, h02]
  · have hind_int : IndepFun (fun ω (t : ℝ≥0) ↦ (N₁ t ω : ℤ))
        (fun ω (t : ℝ≥0) ↦ (N₂ t ω : ℤ)) P := by
      have hm : Measurable (fun (f : ℝ≥0 → ℕ) (t : ℝ≥0) ↦ (f t : ℤ)) :=
        measurable_pi_iff.mpr fun t ↦ Measurable.of_discrete.comp (measurable_pi_apply t)
      exact hind.comp hm hm
    have hprod := hasIndepIncrements_prod_of_indepFun
      (fun t ht ↦ Measurable.of_discrete.comp (h₁.measurable_eval ht))
      (fun t ht ↦ Measurable.of_discrete.comp (h₂.measurable_eval ht))
      h₁.hasIndepIncrements h₂.hasIndepIncrements hind_int
    let φ : (ℤ × ℤ) →+ ℤ :=
      { toFun := fun p ↦ p.1 - p.2
        map_zero' := by simp
        map_add' := fun p q ↦ by dsimp; ring }
    have hdiff := hprod.map' (f := φ) Measurable.of_discrete
    intro n t ht
    refine (hdiff n t ht).congr fun i ↦ Eventually.of_forall fun ω ↦ ?_
    dsimp [φ]; ring
  · intro s t hs hst
    have hind_st : IndepFun (fun ω ↦ N₁ t ω - N₁ s ω) (fun ω ↦ N₂ t ω - N₂ s ω) P := by
      let hs_nn : ℝ≥0 := ⟨s, hs⟩
      let ht_nn : ℝ≥0 := ⟨t, hs.trans hst⟩
      have hm : Measurable (fun f : ℝ≥0 → ℕ ↦ f ht_nn - f hs_nn) :=
        (measurable_pi_apply ht_nn).sub (measurable_pi_apply hs_nn)
      exact hind.comp hm hm
    have hsub := hind_st.hasLaw_sub_skellamMeasure (h₁.hasLaw_sub hs hst) (h₂.hasLaw_sub hs hst)
    refine hsub.congr ?_
    filter_upwards [h₁.ae_le hs hst, h₂.ae_le hs hst] with ω hle₁ hle₂
    rw [Int.ofNat_sub hle₁, Int.ofNat_sub hle₂]
    ring

/-- Every pair of nonnegative locally integrable rate functions admits a non-homogeneous
classical Skellam process with arbitrary initial value `n₀ : ℤ`. -/
theorem exists_isNonhomogeneousSkellamProcess (n₀ : ℤ) {lam₁ lam₂ : ℝ → ℝ}
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hint₁ : ∀ t ≥ 0, IntegrableOn lam₁ (Ioc 0 t))
    (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r) (hint₂ : ∀ t ≥ 0, IntegrableOn lam₂ (Ioc 0 t)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : ℝ → Ω → ℤ),
      IsNonhomogeneousSkellamProcess P S n₀ lam₁ lam₂ := by
  have := isProbabilityMeasure_unitPoissonLaw
  let lams : Fin 2 → ℝ → ℝ := ![lam₁, lam₂]
  have hl : ∀ j, ∀ r ≥ 0, 0 ≤ lams j r := fun j ↦ Fin.cases hlam₁ (Fin.cases hlam₂ finZeroElim) j
  have hi : ∀ j, ∀ t ≥ 0, IntegrableOn (lams j) (Ioc 0 t) :=
    fun j ↦ Fin.cases hint₁ (Fin.cases hint₂ finZeroElim) j
  let P : Measure (Fin 2 → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let N₁ : ℝ → (Fin 2 → Measure (ℝ × ℝ)) → ℕ := fun t ω ↦ unitPoissonTimeChange lam₁ t (ω 0)
  let N₂ : ℝ → (Fin 2 → Measure (ℝ × ℝ)) → ℕ := fun t ω ↦ unitPoissonTimeChange lam₂ t (ω 1)
  have hN₁ : IsNonhomogeneousPoissonProcess P N₁ lam₁ :=
    isNonhomogeneousPoissonProcess_comp_eval hl hi 0
  have hN₂ : IsNonhomogeneousPoissonProcess P N₂ lam₂ :=
    isNonhomogeneousPoissonProcess_comp_eval hl hi 1
  have hind_coord : IndepFun (fun ω : Fin 2 → Measure (ℝ × ℝ) ↦ ω 0)
      (fun ω : Fin 2 → Measure (ℝ × ℝ) ↦ ω 1) P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hind : IndepFun (fun ω (t : ℝ≥0) ↦ N₁ t ω) (fun ω (t : ℝ≥0) ↦ N₂ t ω) P :=
    hind_coord.comp
      (measurable_pi_iff.mpr fun t ↦
        (isNonhomogeneousPoissonProcess_unitPoissonTimeChange hlam₁ hint₁).measurable_eval t.2)
      (measurable_pi_iff.mpr fun t ↦
        (isNonhomogeneousPoissonProcess_unitPoissonTimeChange hlam₂ hint₂).measurable_eval t.2)
  exact ⟨Fin 2 → Measure (ℝ × ℝ), inferInstance, P,
    fun t ω ↦ n₀ + (N₁ t ω : ℤ) - (N₂ t ω : ℤ),
    isNonhomogeneousSkellamProcess_of_indep_poisson n₀ hN₁ hN₂ hind⟩

/-! ### 2. Non-homogeneous generalized Skellam processes `(1.1)` -/

/-- A **non-homogeneous generalized Skellam process** (`Eq. (1.1)`) with initial state `n₀ : ℤ`,
finite jump set `I : Finset ℤ`, and rate functions `lam : ℤ → ℝ → ℝ` has independent increments
and Laurent probability generating function
$\mathbb{E}[u^{S(t) - S(s)}] = \exp\!\bigl(-\sum_{i \in I} \Lambda_i(s, t)(1 - u^i)\bigr)$
for every $0 \le s \le t$ and $u \ne 0$. -/
def IsGeneralizedSkellamProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℝ → Ω → ℤ) (n₀ : ℤ) (I : Finset ℤ) (lam : ℤ → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (S t)) ∧
    (∀ᵐ ω ∂P, S 0 ω = n₀) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ S t) P ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ ⦃u : ℝ⦄, u ≠ 0 →
      Integrable (fun ω ↦ u ^ (S t ω - S s ω)) P ∧
        laurentPGF (fun ω ↦ S t ω - S s ω) P u =
          Real.exp (-∑ i ∈ I, cumulativeRate (lam i) s t * (1 - u ^ i))

theorem isGeneralizedSkellamProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℝ → Ω → ℤ) (n₀ : ℤ) (I : Finset ℤ) (lam : ℤ → ℝ → ℝ) :
    IsGeneralizedSkellamProcess P S n₀ I lam ↔
      IsProbabilityMeasure P ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (S t)) ∧
        (∀ᵐ ω ∂P, S 0 ω = n₀) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ S t) P ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ ⦃u : ℝ⦄, u ≠ 0 →
          Integrable (fun ω ↦ u ^ (S t ω - S s ω)) P ∧
            laurentPGF (fun ω ↦ S t ω - S s ω) P u =
              Real.exp (-∑ i ∈ I, cumulativeRate (lam i) s t * (1 - u ^ i)) := by rfl

/-- Marginal Laurent PGF `(1.1)` of a non-homogeneous generalized Skellam process at time `t ≥ 0`.
-/
theorem IsGeneralizedSkellamProcess.laurentPGF_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℤ} {n₀ : ℤ} {I : Finset ℤ} {lam : ℤ → ℝ → ℝ}
    (h : IsGeneralizedSkellamProcess P S n₀ I lam) {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : u ≠ 0) :
    laurentPGF (S t) P u =
      u ^ n₀ * Real.exp (-∑ i ∈ I, cumulativeRate (lam i) 0 t * (1 - u ^ i)) := by
  have h0 := (h.2.2.2.2 le_rfl ht hu).2
  have hcongr : (fun ω ↦ u ^ (S t ω)) =ᵐ[P] fun ω ↦ u ^ n₀ * u ^ (S t ω - S 0 ω) := by
    filter_upwards [h.2.2.1] with ω hω
    rw [hω, ← zpow_add₀ hu, add_sub_cancel]
  rw [laurentPGF_apply, integral_congr_ae hcongr, integral_const_mul, ← laurentPGF_apply, h0]

/-- Fundamental representation `(1.1)`: a linear combination $n_0 + \sum_{i \in I} i N_i(t)$ of
independent non-homogeneous Poisson processes is a non-homogeneous generalized Skellam process. -/
theorem isGeneralizedSkellamProcess_of_iIndepFun_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Finset ℤ} {lam : ℤ → ℝ → ℝ}
    {N : I → ℝ → Ω → ℕ} (n₀ : ℤ)
    (hlam : ∀ i ∈ I, ∀ r ≥ 0, 0 ≤ lam i r)
    (hN : ∀ i : I, IsNonhomogeneousPoissonProcess P (N i) (lam i))
    (hind : iIndepFun (fun (i : I) ω (t : ℝ≥0) ↦ N i t ω) P) :
    IsGeneralizedSkellamProcess P
      (fun t ω ↦ n₀ + ∑ i : I, (i : ℤ) * (N i t ω : ℤ)) n₀ I lam := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Measurable.of_discrete.comp ((hN i).measurable_eval ht)))
  · have hall : ∀ᵐ ω ∂P, ∀ i : I, N i 0 ω = 0 := ae_all_iff.mpr fun i ↦ (hN i).ae_zero
    filter_upwards [hall] with ω hω
    simp [hω]
  · have hind_int : iIndepFun (fun (i : I) ω (t : ℝ≥0) ↦ (N i t ω : ℤ)) P :=
      hind.comp (fun _ f t ↦ (f t : ℤ)) fun _ ↦
        measurable_pi_iff.mpr fun t ↦ Measurable.of_discrete.comp (measurable_pi_apply t)
    have hpi := hasIndepIncrements_pi_of_iIndepFun
      (fun i t ht ↦ Measurable.of_discrete.comp ((hN i).measurable_eval ht))
      (fun i ↦ (hN i).hasIndepIncrements) hind_int
    let φ : (I → ℤ) →+ ℤ :=
      { toFun := fun f ↦ ∑ i : I, (i : ℤ) * f i
        map_zero' := by simp
        map_add' := fun f g ↦ by simp [mul_add, Finset.sum_add_distrib] }
    have hsum := hpi.map' (f := φ) Measurable.of_discrete
    intro n t ht
    refine (hsum n t ht).congr fun j ↦ Eventually.of_forall fun ω ↦ ?_
    change (∑ i : I, (i : ℤ) * (N i (t j.succ) ω : ℤ)) -
        (∑ i : I, (i : ℤ) * (N i (t j.castSucc) ω : ℤ)) =
      (n₀ + ∑ i : I, (i : ℤ) * (N i (t j.succ) ω : ℤ)) -
        (n₀ + ∑ i : I, (i : ℤ) * (N i (t j.castSucc) ω : ℤ))
    ring
  · intro s t hs hst u hu
    let hs_nn : ℝ≥0 := ⟨s, hs⟩
    let ht_nn : ℝ≥0 := ⟨t, hs.trans hst⟩
    have hind_sub : iIndepFun (fun (i : I) ω ↦ (N i t ω : ℤ) - (N i s ω : ℤ)) P :=
      hind.comp (fun _ f ↦ (f ht_nn : ℤ) - (f hs_nn : ℤ)) fun _ ↦
        (Measurable.of_discrete.comp (measurable_pi_apply ht_nn)).sub
          (Measurable.of_discrete.comp (measurable_pi_apply hs_nn))
    have hterm_int : ∀ i : I,
        Integrable (fun ω ↦ u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))) P := fun i ↦ by
      have hlaw := (hN i).hasLaw_int_sub hs hst
      have hint_p := integrable_pow_poissonMeasure_real (cumulativeRate (lam i) s t).toNNReal
        (u ^ (i : ℤ))
      have hint_map : Integrable (fun k : ℤ ↦ u ^ ((i : ℤ) * k))
          ((poissonMeasure (cumulativeRate (lam i) s t).toNNReal).map (Nat.cast : ℕ → ℤ)) := by
        rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aemeasurable]
        refine hint_p.congr (Eventually.of_forall fun n ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [zpow_mul, zpow_natCast]
      rw [← hlaw.map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hlaw.aemeasurable] at hint_map
      exact hint_map
    have hterm_pgf : ∀ i : I,
        laurentPGF (fun ω ↦ (i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ))) P u =
          Real.exp (-(cumulativeRate (lam i) s t * (1 - u ^ (i : ℤ)))) := fun i ↦ by
      have hlaw := (hN i).hasLaw_sub hs hst
      have hcongr : (fun ω ↦ u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))) =ᵐ[P]
          fun ω ↦ (u ^ (i : ℤ)) ^ (N i t ω - N i s ω) := by
        filter_upwards [(hN i).ae_le hs hst] with ω hle
        rw [← Int.ofNat_sub hle, zpow_mul, zpow_natCast]
      rw [laurentPGF_apply, integral_congr_ae hcongr]
      change ∫ a, ((fun n : ℕ ↦ (u ^ (i : ℤ)) ^ n) ∘ fun ω ↦ N i t ω - N i s ω) a ∂P = _
      rw [hlaw.integral_comp Measurable.of_discrete.aestronglyMeasurable]
      have hlp := laurentPGF_natCast_poissonMeasure (cumulativeRate (lam i) s t).toNNReal
        (u ^ (i : ℤ))
      rw [laurentPGF_apply] at hlp
      simp only [zpow_natCast] at hlp
      rw [hlp, Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hlam i.1 i.2) hs t)]
      congr 1; ring
    have hdiff_eq : ∀ ω, (n₀ + ∑ i : I, (i : ℤ) * (N i t ω : ℤ)) -
          (n₀ + ∑ i : I, (i : ℤ) * (N i s ω : ℤ)) =
        ∑ i : I, (i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)) := fun ω ↦ by
      simp [mul_sub, Finset.sum_sub_distrib]
    have hprod_eq : (fun ω ↦ u ^ (∑ i : I, (i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))) =
        fun ω ↦ ∏ i : I, u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ))) := by
      ext ω
      have hzpow : ∀ (s : Finset I) (f : I → ℤ), u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hu, ih]
      exact hzpow Finset.univ _
    have hind_u : iIndepFun
        (fun (i : I) ω ↦ u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))) P :=
      hind_sub.comp (fun i k ↦ u ^ ((i : ℤ) * k)) fun _ ↦ Measurable.of_discrete
    dsimp only
    simp_rw [hdiff_eq]
    refine ⟨?_, ?_⟩
    · rw [hprod_eq]
      refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
        (hterm_int i).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hen : ∀ ω, ‖∏ i : I, u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))‖ₑ =
          ∏ i : I, ‖u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))‖ₑ := fun ω ↦ by
        have h : ∀ (s : Finset I) (f : I → ℝ), ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]
        exact h Finset.univ _
      simp_rw [hen]
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := P) (Finset.univ : Finset I)
        (fun (i : I) ω ↦ ‖u ^ ((i : ℤ) * ((N i t ω : ℤ) - (N i s ω : ℤ)))‖ₑ)
        (hind_u.comp (fun _ x ↦ ‖x‖ₑ) fun _ ↦ measurable_eNorm)
        (fun (i : I) ↦ (Measurable.of_discrete (f := fun k : ℤ ↦ ‖u ^ ((i : ℤ) * k)‖ₑ)).comp
          ((Measurable.of_discrete.comp ((hN i).measurable_eval (hs.trans hst))).sub
            (Measurable.of_discrete.comp ((hN i).measurable_eval hs))))]
      exact ENNReal.prod_lt_top fun i _ ↦ hasFiniteIntegral_iff_eNorm.mp (hterm_int i).2
    · rw [laurentPGF_apply, hprod_eq,
        hind_u.integral_fun_prod_eq_prod_integral fun i ↦ (hterm_int i).aestronglyMeasurable]
      simp_rw [← laurentPGF_apply, hterm_pgf, ← Real.exp_sum]
      rw [Finset.sum_coe_sort I fun i ↦ -(cumulativeRate (lam i) s t * (1 - u ^ i)),
        Finset.sum_neg_distrib]

/-- Existence of a non-homogeneous generalized Skellam process for any finite jump set `I` and
nonnegative locally integrable rates. -/
theorem exists_isGeneralizedSkellamProcess (n₀ : ℤ) (I : Finset ℤ) {lam : ℤ → ℝ → ℝ}
    (hlam : ∀ i ∈ I, ∀ r ≥ 0, 0 ≤ lam i r)
    (hint : ∀ i ∈ I, ∀ t ≥ 0, IntegrableOn (lam i) (Ioc 0 t)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : ℝ → Ω → ℤ),
      IsGeneralizedSkellamProcess P S n₀ I lam := by
  have := isProbabilityMeasure_unitPoissonLaw
  let P : Measure (I → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let N : I → ℝ → (I → Measure (ℝ × ℝ)) → ℕ :=
    fun i t ω ↦ unitPoissonTimeChange (lam i) t (ω i)
  have hN : ∀ i : I, IsNonhomogeneousPoissonProcess P (N i) (lam i) :=
    fun i ↦ isNonhomogeneousPoissonProcess_comp_eval (fun j ↦ hlam j.1 j.2)
      (fun j ↦ hint j.1 j.2) i
  have hind : iIndepFun (fun (i : I) ω (t : ℝ≥0) ↦ N i t ω) P :=
    (iIndepFun_pi (μ := fun _ : I ↦ unitPoissonLaw) fun _ ↦ aemeasurable_id).comp
      (fun (i : I) ω (t : ℝ≥0) ↦ unitPoissonTimeChange (lam i) t ω)
      (fun i ↦ measurable_pi_iff.mpr fun t ↦
        (isNonhomogeneousPoissonProcess_unitPoissonTimeChange
          (hlam i.1 i.2) (hint i.1 i.2)).measurable_eval t.2)
  exact ⟨I → Measure (ℝ × ℝ), inferInstance, P,
    fun t ω ↦ n₀ + ∑ i : I, (i : ℤ) * (N i t ω : ℤ),
    isGeneralizedSkellamProcess_of_iIndepFun_poisson n₀ hlam hN hind⟩

/-! ### 3. Two-group interacting Skellam-type processes `(2.1)` -/

/-- The $8$ nonzero unit jump directions in the two-group interacting Skellam model `(2.1)`. -/
@[expose]
def interactingSkellamStep : Fin 8 → ℤ × ℤ
  | 0 => (1, 1)
  | 1 => (-1, -1)
  | 2 => (1, -1)
  | 3 => (-1, 1)
  | 4 => (1, 0)
  | 5 => (0, 1)
  | 6 => (-1, 0)
  | 7 => (0, -1)

/-- The $8$ infinitesimal jump-rate functions corresponding to `interactingSkellamStep` in
Eq. `(2.1)`. -/
@[expose]
def interactingSkellamRate (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) :
    Fin 8 → ℝ → ℝ
  | 0 => fun t ↦ lam₁ t * lam₂ t
  | 1 => fun t ↦ mu₁ t * mu₂ t
  | 2 => fun t ↦ lam₁ t * mu₂ t + eta₂₁ t
  | 3 => fun t ↦ mu₁ t * lam₂ t + eta₁₂ t
  | 4 => fun t ↦ lam₁ t * delta₂ t
  | 5 => fun t ↦ delta₁ t * lam₂ t
  | 6 => fun t ↦ mu₁ t * delta₂ t
  | 7 => fun t ↦ delta₁ t * mu₂ t

/-- Total infinitesimal jump rate $\bar{\lambda}(t)$ appearing in the $(0, 0)$ transition of
Eq. `(2.1)`. -/
def interactingSkellamTotalRate (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (t : ℝ) :
    ℝ :=
  ∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j t

lemma interactingSkellamTotalRate_def (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ)
    (t : ℝ) :
    interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t =
      ∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j t := by rfl

/-- Explicit expanded formula for `interactingSkellamTotalRate` matching `(2.1)` and `(2.11)`. -/
theorem interactingSkellamTotalRate_eq (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ)
    (t : ℝ) :
    interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t =
      lam₁ t * lam₂ t + mu₁ t * mu₂ t + lam₁ t * mu₂ t + eta₂₁ t + mu₁ t * lam₂ t + eta₁₂ t +
        lam₁ t * delta₂ t + delta₁ t * lam₂ t + mu₁ t * delta₂ t + delta₁ t * mu₂ t := by
  rw [interactingSkellamTotalRate_def, Fin.sum_univ_eight]
  dsimp [interactingSkellamRate]
  ring

theorem interactingSkellamStep_injective : Function.Injective interactingSkellamStep := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [interactingSkellamStep]

theorem interactingSkellamStep_ne_zero (j : Fin 8) : interactingSkellamStep j ≠ (0, 0) := by
  fin_cases j <;> decide

/-- A **two-group interacting Skellam-type process** (`Eq. (2.1)`) is a $\mathbb{Z}^2$-valued
stochastic vector process $(N_1, N_2)$ starting a.s. at $(n_1, n_2)$, with independent
increments, left-continuity in probability, and the infinitesimal jump probabilities `(2.1)`. -/
def IsInteractingSkellamProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ) (n₁ n₂ : ℤ)
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N₁ t) ∧ Measurable (N₂ t)) ∧
    (∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ t ω, N₂ t ω)) P ∧
    (∀ ⦃t : ℝ⦄, 0 < t →
      Tendsto (fun s ↦ P.real {ω | N₁ t ω - N₁ s ω ≠ 0 ∨ N₂ t ω - N₂ s ω ≠ 0})
        (𝓝[<] t) (𝓝 0)) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t →
      (∀ j : Fin 8,
        HasDerivWithinAt
          (fun δ ↦ P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2})
          (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j t) (Ici 0) 0) ∧
      HasDerivWithinAt
        (fun δ ↦ P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω})
        (-(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t))
        (Ici 0) 0

theorem isInteractingSkellamProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ) (n₁ n₂ : ℤ)
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) :
    IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ ↔
      IsProbabilityMeasure P ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N₁ t) ∧ Measurable (N₂ t)) ∧
        (∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ t ω, N₂ t ω)) P ∧
        (∀ ⦃t : ℝ⦄, 0 < t →
          Tendsto (fun s ↦ P.real {ω | N₁ t ω - N₁ s ω ≠ 0 ∨ N₂ t ω - N₂ s ω ≠ 0})
            (𝓝[<] t) (𝓝 0)) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t →
          (∀ j : Fin 8,
            HasDerivWithinAt
              (fun δ ↦ P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
                N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2})
              (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j t)
              (Ici 0) 0) ∧
          HasDerivWithinAt
            (fun δ ↦ P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω})
            (-(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t))
            (Ici 0) 0 := by rfl

/-- The "otherwise" event in `(2.1)` automatically has right-derivative `0` (i.e., $o(dt)$). -/
theorem IsInteractingSkellamProcess.hasDerivWithinAt_other {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}
    (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun δ ↦ P.real {ω | (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ (0, 0) ∧
        ∀ j : Fin 8, (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ interactingSkellamStep j})
      0 (Ici 0) 0 := by
  have := h.1
  have hsum_d : HasDerivWithinAt
      (fun δ ↦ P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} +
        ∑ j : Fin 8, P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
          N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2})
      0 (Ici 0) 0 := by
    have h0 := (h.2.2.2.2.2 ht).2
    have h8 : HasDerivWithinAt
        (fun δ ↦ ∑ j : Fin 8, P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
          N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2})
        (∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j t)
        (Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (h.2.2.2.2.2 ht).1 j
    exact (h0.add h8).congr_deriv (by rw [interactingSkellamTotalRate_def, neg_add_cancel])
  have hsub := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub hsum_d).congr_deriv
    (sub_zero 0)
  refine hsub.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ)
  have hm1 := (h.2.1 (by linarith : 0 ≤ t + δ)).1
  have hm2 := (h.2.1 (by linarith : 0 ≤ t + δ)).2
  have hm1t := (h.2.1 ht).1
  have hm2t := (h.2.1 ht).2
  let D : Ω → ℤ × ℤ := fun ω ↦ (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω)
  have hmD : Measurable D := (hm1.sub hm1t).prodMk (hm2.sub hm2t)
  let A0 : Set Ω := D ⁻¹' {(0, 0)}
  let Aj : Fin 8 → Set Ω := fun j ↦ D ⁻¹' {interactingSkellamStep j}
  let Aother : Set Ω := {ω | D ω ≠ (0, 0) ∧ ∀ j : Fin 8, D ω ≠ interactingSkellamStep j}
  have hA0_eq : {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} = A0 := by
    ext ω; simp [A0, D, sub_eq_zero]
  have hAj_eq : ∀ j : Fin 8, {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
      N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2} = Aj j := fun j ↦ by
    ext ω; simp [Aj, D, Prod.ext_iff]
  have hdisj_j : Pairwise fun i j ↦ Disjoint (Aj i) (Aj j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω (hi : D ω = _) (hj : D ω = _) ↦
      hij (interactingSkellamStep_injective (hi.symm.trans hj))
  have hdisj_0 : Disjoint A0 (⋃ j : Fin 8, Aj j) :=
    Set.disjoint_left.mpr fun ω (h0 : D ω = (0, 0)) hj ↦ by
      rcases Set.mem_iUnion.mp hj with ⟨j, (hj' : D ω = _)⟩
      exact interactingSkellamStep_ne_zero j (hj'.symm.trans h0)
  have hcompl : Aother = (A0 ∪ ⋃ j : Fin 8, Aj j)ᶜ := by
    ext ω; simp [Aother, A0, Aj]
  have hmA0 : MeasurableSet A0 := hmD (measurableSet_singleton _)
  have hmAj : ∀ j : Fin 8, MeasurableSet (Aj j) := fun j ↦ hmD (measurableSet_singleton _)
  have hunion_real : P.real (A0 ∪ ⋃ j : Fin 8, Aj j) = P.real A0 + ∑ j : Fin 8, P.real (Aj j) := by
    rw [measureReal_union hdisj_0 (MeasurableSet.iUnion hmAj),
      measureReal_iUnion_fintype hdisj_j hmAj]
  have hcompl_real : P.real Aother = 1 - P.real (A0 ∪ ⋃ j : Fin 8, Aj j) := by
    rw [hcompl, measureReal_compl (hmA0.union (MeasurableSet.iUnion hmAj)), probReal_univ]
  rw [show {ω | (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ (0, 0) ∧
      ∀ j : Fin 8, (N₁ (t + δ) ω - N₁ t ω, N₂ (t + δ) ω - N₂ t ω) ≠ interactingSkellamStep j} =
      Aother from rfl, hcompl_real, hunion_real]
  dsimp only [Pi.sub_apply]
  rw [hA0_eq]
  simp_rw [hAj_eq]

/-- **Concrete $8$-Poisson non-vacuity witness for `IsInteractingSkellamProcess`**: for any
continuous nonnegative rate functions on $[0, \infty)$ and any initial state
$(n_1, n_2) \in \mathbb{Z}^2$, the linear combination of $8$ independent non-homogeneous Poisson
processes satisfies `(2.1)`. -/
theorem exists_isInteractingSkellamProcess (n₁ n₂ : ℤ)
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
        lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ := by
  have := isProbabilityMeasure_unitPoissonLaw
  let rates := interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
  have hr_nn : ∀ j : Fin 8, ∀ r ≥ 0, 0 ≤ rates j r := fun j r hr ↦ by
    fin_cases j <;> dsimp [rates, interactingSkellamRate] <;>
      first | exact mul_nonneg (hlam₁ r hr) (hlam₂ r hr)
            | exact mul_nonneg (hmu₁ r hr) (hmu₂ r hr)
            | exact add_nonneg (mul_nonneg (hlam₁ r hr) (hmu₂ r hr)) (heta₂₁ r hr)
            | exact add_nonneg (mul_nonneg (hmu₁ r hr) (hlam₂ r hr)) (heta₁₂ r hr)
            | exact mul_nonneg (hlam₁ r hr) (hdelta₂ r hr)
            | exact mul_nonneg (hdelta₁ r hr) (hlam₂ r hr)
            | exact mul_nonneg (hmu₁ r hr) (hdelta₂ r hr)
            | exact mul_nonneg (hdelta₁ r hr) (hmu₂ r hr)
  have hr_cont : ∀ j : Fin 8, ContinuousOn (rates j) (Ici 0) := fun j ↦ by
    fin_cases j <;> dsimp [rates, interactingSkellamRate] <;> fun_prop
  have hr_int : ∀ j : Fin 8, ∀ t ≥ 0, IntegrableOn (rates j) (Ioc 0 t) := fun j t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici (hr_cont j) t
  let P : Measure (Fin 8 → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let M : Fin 8 → ℝ → (Fin 8 → Measure (ℝ × ℝ)) → ℕ :=
    fun j t ω ↦ unitPoissonTimeChange (rates j) t (ω j)
  have hM : ∀ j : Fin 8, IsNonhomogeneousPoissonProcess P (M j) (rates j) :=
    fun j ↦ isNonhomogeneousPoissonProcess_comp_eval hr_nn hr_int j
  have hind_M : iIndepFun (fun (j : Fin 8) ω (t : ℝ≥0) ↦ (M j t ω : ℤ)) P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun j ω (t : ℝ≥0) ↦ (unitPoissonTimeChange (rates j) (t : ℝ) ω : ℤ))
      (fun j ↦ measurable_pi_iff.mpr fun t ↦ Measurable.of_discrete.comp
        ((isNonhomogeneousPoissonProcess_unitPoissonTimeChange
          (hr_nn j) (hr_int j)).measurable_eval t.2))
  let N₁ : ℝ → (Fin 8 → Measure (ℝ × ℝ)) → ℤ :=
    fun t ω ↦ n₁ + ∑ j : Fin 8, (interactingSkellamStep j).1 * (M j t ω : ℤ)
  let N₂ : ℝ → (Fin 8 → Measure (ℝ × ℝ)) → ℤ :=
    fun t ω ↦ n₂ + ∑ j : Fin 8, (interactingSkellamStep j).2 * (M j t ω : ℤ)
  refine ⟨Fin 8 → Measure (ℝ × ℝ), inferInstance, P, N₁, N₂, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (Measurable.of_discrete.comp ((hM j).measurable_eval ht))),
      measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (Measurable.of_discrete.comp ((hM j).measurable_eval ht)))⟩
  · filter_upwards [ae_all_iff.mpr fun j ↦ (hM j).ae_zero] with ω hω
    simp [N₁, N₂, hω]
  · have hpi := hasIndepIncrements_pi_of_iIndepFun
      (fun j t ht ↦ Measurable.of_discrete.comp ((hM j).measurable_eval ht))
      (fun j ↦ (hM j).hasIndepIncrements) hind_M
    let φ : (Fin 8 → ℤ) →+ ℤ × ℤ :=
      { toFun := fun f ↦ (∑ j : Fin 8, (interactingSkellamStep j).1 * f j,
          ∑ j : Fin 8, (interactingSkellamStep j).2 * f j)
        map_zero' := by simp
        map_add' := fun f g ↦ by
          apply Prod.ext <;> dsimp <;> simp [mul_add, Finset.sum_add_distrib] }
    have hmap := hpi.map' (f := φ) Measurable.of_discrete
    intro n t ht
    refine (hmap n t ht).congr fun i ↦ Eventually.of_forall fun ω ↦ ?_
    apply Prod.ext <;> dsimp [φ, N₁, N₂] <;> ring
  · intro t ht
    have hcont_sum : Tendsto
        (fun s ↦ ∑ j : Fin 8, (1 - Real.exp (-cumulativeRate (rates j) s t)))
        (𝓝[<] t) (𝓝 0) := by
      have hterm : ∀ j : Fin 8,
          Tendsto (fun s ↦ 1 - Real.exp (-cumulativeRate (rates j) s t)) (𝓝[<] t) (𝓝 0) := by
        intro j
        have hc := (continuousOn_cumulativeRate (hr_int j)).continuousWithinAt (mem_Ici.mpr ht.le)
        have hlim : Tendsto (fun s ↦ cumulativeRate (rates j) 0 t - cumulativeRate (rates j) 0 s)
            (𝓝[<] t) (𝓝 0) := by
          have hsub : Tendsto (fun s ↦ cumulativeRate (rates j) 0 t - cumulativeRate (rates j) 0 s)
              (𝓝[Ico 0 t] t) (𝓝 (cumulativeRate (rates j) 0 t - cumulativeRate (rates j) 0 t)) :=
            tendsto_const_nhds.sub (hc.mono fun s hs ↦ hs.1)
          rw [sub_self] at hsub
          have hIco : Ico 0 t ∈ 𝓝[<] t := by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s h1 h2
            exact ⟨le_of_lt h2, h1⟩
          exact hsub.mono_left (nhdsWithin_le_iff.mpr hIco)
        have heq : (fun s ↦ cumulativeRate (rates j) s t) =ᶠ[𝓝[<] t]
            fun s ↦ cumulativeRate (rates j) 0 t - cumulativeRate (rates j) 0 s := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s h1 h2
          exact (cumulativeRate_sub (le_of_lt h2) (le_of_lt h1) (hr_int j t ht.le)).symm
        have h0 := hlim.congr' heq.symm
        have h0neg : Tendsto (fun s ↦ -cumulativeRate (rates j) s t) (𝓝[<] t) (𝓝 0) := by
          simpa only [neg_zero] using h0.neg
        have hexp0 : Tendsto (fun s ↦ Real.exp (-cumulativeRate (rates j) s t))
            (𝓝[<] t) (𝓝 (Real.exp 0)) :=
          Real.continuous_exp.continuousAt.tendsto.comp h0neg
        have hexp1 : Tendsto (fun s ↦ Real.exp (-cumulativeRate (rates j) s t)) (𝓝[<] t) (𝓝 1) := by
          rwa [Real.exp_zero] at hexp0
        have h1sub : Tendsto (fun s ↦ (1 : ℝ) - Real.exp (-cumulativeRate (rates j) s t))
            (𝓝[<] t) (𝓝 (1 - 1)) := tendsto_const_nhds.sub hexp1
        rwa [sub_self] at h1sub
      have hsum : ∀ s : Finset (Fin 8),
          Tendsto (fun r ↦ ∑ j ∈ s, (1 - Real.exp (-cumulativeRate (rates j) r t)))
            (𝓝[<] t) (𝓝 0) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          simpa only [add_zero] using (hterm a).add ih
      exact hsum Finset.univ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcont_sum
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hst hs0
    have hhs : 0 ≤ s := le_of_lt hs0
    have hle : ∀ j : Fin 8, ∀ᵐ ω ∂P, M j s ω ≤ M j t ω := fun j ↦ (hM j).ae_le hhs hst.le
    have hsub_ae : {ω | N₁ t ω - N₁ s ω ≠ 0 ∨ N₂ t ω - N₂ s ω ≠ 0} ≤ᵐ[P]
        (⋃ j : Fin 8, {ω | M j t ω - M j s ω ≠ 0} : Set _) := by
      filter_upwards [ae_all_iff.mpr hle] with ω hω hne
      by_contra hnone
      simp only [Set.mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnone
      have heq_M : ∀ j : Fin 8, M j t ω = M j s ω := fun j ↦
        le_antisymm (Nat.sub_eq_zero_iff_le.mp (hnone j)) (hω j)
      rcases hne with h1 | h2
      · exact h1 (by simp [N₁, heq_M])
      · exact h2 (by simp [N₂, heq_M])
    calc P.real {ω | N₁ t ω - N₁ s ω ≠ 0 ∨ N₂ t ω - N₂ s ω ≠ 0}
        ≤ P.real (⋃ j : Fin 8, {ω | M j t ω - M j s ω ≠ 0}) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
      _ ≤ ∑ j : Fin 8, P.real {ω | M j t ω - M j s ω ≠ 0} :=
          measureReal_iUnion_fintype_le _
      _ = ∑ j : Fin 8, (1 - Real.exp (-cumulativeRate (rates j) s t)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlaw := (hM j).hasLaw_sub hhs hst.le
          have hcompl : {ω | M j t ω - M j s ω ≠ 0} = {ω | M j t ω - M j s ω = 0}ᶜ := by
            ext ω; simp
          have hm_sub : Measurable (fun ω ↦ M j t ω - M j s ω) :=
            ((hM j).measurable_eval ht.le).sub ((hM j).measurable_eval hhs)
          have hm0 : MeasurableSet {ω | M j t ω - M j s ω = 0} :=
            hm_sub (measurableSet_singleton 0)
          rw [hcompl, measureReal_compl hm0, probReal_univ]
          have hp0 : P.real {ω | M j t ω - M j s ω = 0} =
              Real.exp (-cumulativeRate (rates j) s t) := by
            have h1 : P.real ((fun ω ↦ M j t ω - M j s ω) ⁻¹' {0}) =
                (poissonMeasure (cumulativeRate (rates j) s t).toNNReal).real {0} := by
              rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
                Measure.map_apply hm_sub (measurableSet_singleton 0)]
            rw [show {ω | M j t ω - M j s ω = 0} = (fun ω ↦ M j t ω - M j s ω) ⁻¹' {0} from rfl,
              h1, TauCeti.Probability.poissonMeasure_real_singleton_zero,
              Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hr_nn j) hhs t)]
          rw [hp0]
  · intro t ht
    let q : Fin 8 → ℝ → ℝ := fun j δ ↦ cumulativeRate (rates j) t (t + δ)
    have hq0 : ∀ j, q j 0 = 0 := fun j ↦ by simp [q]
    have hq_nn : ∀ j δ, 0 ≤ δ → 0 ≤ q j δ := fun j δ _ ↦
      cumulativeRate_nonneg_of_nonnegOn (hr_nn j) ht (t + δ)
    have hq_d : ∀ j, HasDerivWithinAt (q j) (rates j t) (Ici 0) 0 := fun j ↦
      hasDerivWithinAt_cumulativeRate_add (hr_cont j) ht
    let Q : ℝ → ℝ := fun δ ↦ ∑ j : Fin 8, q j δ
    have hQ0 : Q 0 = 0 := by simp [Q, hq0]
    have hQ_d : HasDerivWithinAt Q (∑ j : Fin 8, rates j t) (Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun j _ ↦ hq_d j
    have hexp_d : HasDerivWithinAt (fun δ ↦ Real.exp (-Q δ))
        (-(∑ j : Fin 8, rates j t)) (Ici 0) 0 := by
      simpa [hQ0] using hQ_d.neg.exp
    have hF_d : HasDerivWithinAt (fun δ ↦ 1 - (1 + Q δ) * Real.exp (-Q δ)) 0 (Ici 0) 0 := by
      have h1Q : HasDerivWithinAt (fun δ ↦ 1 + Q δ) (∑ j : Fin 8, rates j t) (Ici 0) 0 :=
        ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).add hQ_d).congr_deriv (zero_add _)
      have hprod := h1Q.mul hexp_d
      have hsub := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub hprod
      exact hsub.congr_deriv (by simp [hQ0])
    have hprob_inc : ∀ (δ : ℝ), 0 ≤ δ → ∀ (k : Fin 8 → ℕ),
        P.real {ω | ∀ j : Fin 8, M j (t + δ) ω - M j t ω = k j} =
          ∏ j : Fin 8, (poissonMeasure (q j δ).toNNReal).real {k j} := by
      intro δ hδ k
      have hset : {ω : Fin 8 → Measure (ℝ × ℝ) | ∀ j : Fin 8, M j (t + δ) ω - M j t ω = k j} =
          Set.univ.pi fun j ↦ {ω : Measure (ℝ × ℝ) |
            unitPoissonTimeChange (rates j) (t + δ) ω -
              unitPoissonTimeChange (rates j) t ω = k j} := by
        ext ω; simp [M]
      rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hbase := isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hr_nn j) (hr_int j)
      have hlaw := hbase.hasLaw_sub ht (by linarith : t ≤ t + δ)
      have hm_sub : Measurable (fun ω ↦
          unitPoissonTimeChange (rates j) (t + δ) ω - unitPoissonTimeChange (rates j) t ω) :=
        (hbase.measurable_eval (by linarith)).sub (hbase.measurable_eval ht)
      rw [measureReal_def, ← hlaw.map_eq, Measure.map_apply hm_sub (measurableSet_singleton (k j))]
      rfl
    have hE0_prob : ∀ δ ≥ 0,
        P.real {ω | ∀ j : Fin 8, M j (t + δ) ω - M j t ω = 0} = Real.exp (-Q δ) := by
      intro δ hδ
      rw [hprob_inc δ hδ (fun _ ↦ 0)]
      simp_rw [TauCeti.Probability.poissonMeasure_real_singleton_zero,
        Real.coe_toNNReal _ (hq_nn _ δ hδ), ← Real.exp_sum]
      dsimp [Q]; rw [Finset.sum_neg_distrib]
    have hEj_prob : ∀ (j₀ : Fin 8) (δ : ℝ), 0 ≤ δ →
        P.real {ω | ∀ j : Fin 8, M j (t + δ) ω - M j t ω = if j = j₀ then 1 else 0} =
          q j₀ δ * Real.exp (-Q δ) := by
      intro j₀ δ hδ
      rw [hprob_inc δ hδ (fun j ↦ if j = j₀ then 1 else 0)]
      have hterm : ∀ j : Fin 8,
          (poissonMeasure (q j δ).toNNReal).real {if j = j₀ then 1 else 0} =
            (if j = j₀ then q j₀ δ else 1) * Real.exp (-q j δ) := fun j ↦ by
        split_ifs with hjj
        · subst hjj
          rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (hq_nn j δ hδ)]
          simp [mul_comm]
        · rw [TauCeti.Probability.poissonMeasure_real_singleton_zero,
            Real.coe_toNNReal _ (hq_nn j δ hδ), one_mul]
      simp only [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Real.exp_sum]
      dsimp [Q]; rw [Finset.sum_neg_distrib]
    have hF_prob : ∀ δ ≥ 0,
        P.real {ω | ¬ (∀ j : Fin 8, M j (t + δ) ω - M j t ω = 0) ∧
          ∀ j₀ : Fin 8, ¬ (∀ j : Fin 8, M j (t + δ) ω - M j t ω = if j = j₀ then 1 else 0)} =
          1 - (1 + Q δ) * Real.exp (-Q δ) := by
      intro δ hδ
      let E0 : Set (Fin 8 → Measure (ℝ × ℝ)) := {ω | ∀ j, M j (t + δ) ω - M j t ω = 0}
      let Ej : Fin 8 → Set (Fin 8 → Measure (ℝ × ℝ)) :=
        fun j₀ ↦ {ω | ∀ j, M j (t + δ) ω - M j t ω = if j = j₀ then 1 else 0}
      have hmE0 : MeasurableSet E0 := by
        rw [show E0 = ⋂ j : Fin 8, (fun ω ↦ M j (t + δ) ω - M j t ω) ⁻¹' {0} by
          ext ω; simp [E0]]
        exact MeasurableSet.iInter fun j ↦
          (((hM j).measurable_eval (by linarith)).sub ((hM j).measurable_eval ht))
            (measurableSet_singleton 0)
      have hmEj : ∀ j₀, MeasurableSet (Ej j₀) := fun j₀ ↦ by
        rw [show Ej j₀ = ⋂ j : Fin 8,
            (fun ω ↦ M j (t + δ) ω - M j t ω) ⁻¹' {if j = j₀ then 1 else 0} by
          ext ω; simp [Ej]]
        exact MeasurableSet.iInter fun j ↦
          (((hM j).measurable_eval (by linarith)).sub ((hM j).measurable_eval ht))
            (measurableSet_singleton _)
      have hdisj_j : Pairwise fun i j ↦ Disjoint (Ej i) (Ej j) := fun i j hij ↦
        Set.disjoint_left.mpr fun ω (hi : ∀ _, _) (hj : ∀ _, _) ↦ by
          have := (hi i).symm.trans (hj i); simp [hij] at this
      have hdisj_0 : Disjoint E0 (⋃ j₀, Ej j₀) :=
        Set.disjoint_left.mpr fun ω (h0 : ∀ _, _) h1 ↦ by
          rcases Set.mem_iUnion.mp h1 with ⟨j₀, (hj₀ : ∀ _, _)⟩
          have := (h0 j₀).symm.trans (hj₀ j₀); simp at this
      have hcompl : {ω | ¬ (∀ j : Fin 8, M j (t + δ) ω - M j t ω = 0) ∧
          ∀ j₀ : Fin 8, ¬ (∀ j : Fin 8, M j (t + δ) ω - M j t ω = if j = j₀ then 1 else 0)} =
          (E0 ∪ ⋃ j₀, Ej j₀)ᶜ := by
        ext ω; simp [E0, Ej]
      rw [hcompl, measureReal_compl (hmE0.union (MeasurableSet.iUnion hmEj)), probReal_univ,
        measureReal_union hdisj_0 (MeasurableSet.iUnion hmEj),
        measureReal_iUnion_fintype hdisj_j hmEj, hE0_prob δ hδ]
      dsimp only [Ej]
      simp_rw [hEj_prob _ δ hδ, ← Finset.sum_mul]
      dsimp [Q]; ring
    have hstep_le : ∀ j₀ : Fin 8, ∀ δ ≥ 0,
        q j₀ δ * Real.exp (-Q δ) ≤
          P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j₀).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j₀).2} ∧
        P.real {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j₀).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j₀).2} ≤
          q j₀ δ * Real.exp (-Q δ) + (1 - (1 + Q δ) * Real.exp (-Q δ)) := by
      intro j₀ δ hδ
      let E0 := {ω : Fin 8 → Measure (ℝ × ℝ) | ∀ j, M j (t + δ) ω - M j t ω = 0}
      let Ej : Fin 8 → Set _ := fun i ↦ {ω | ∀ j, M j (t + δ) ω - M j t ω = if j = i then 1 else 0}
      let F := {ω : Fin 8 → Measure (ℝ × ℝ) | ¬ (∀ j, M j (t + δ) ω - M j t ω = 0) ∧
        ∀ i, ¬ (∀ j, M j (t + δ) ω - M j t ω = if j = i then 1 else 0)}
      let A := {ω : Fin 8 → Measure (ℝ × ℝ) |
        N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j₀).1 ∧
        N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j₀).2}
      have hle_M : ∀ᵐ ω ∂P, ∀ j : Fin 8, M j t ω ≤ M j (t + δ) ω :=
        ae_all_iff.mpr fun j ↦ (hM j).ae_le ht (by linarith)
      have hlo : Ej j₀ ≤ᵐ[P] A := by
        filter_upwards [hle_M] with ω hle hEj
        have hdiff : ∀ j, (M j (t + δ) ω : ℤ) - (M j t ω : ℤ) =
            if j = j₀ then 1 else 0 := fun j ↦ by
          rw [← Int.ofNat_sub (hle j), hEj j]; split_ifs <;> rfl
        constructor <;> simp [N₁, N₂, ← Finset.sum_sub_distrib, ← mul_sub, hdiff]
      have hhi : A ≤ᵐ[P] (Ej j₀ ∪ F : Set _) := by
        filter_upwards [hle_M] with ω hle hA
        by_cases h0 : ω ∈ E0
        · exfalso
          have hdiff : ∀ j, (M j (t + δ) ω : ℤ) - (M j t ω : ℤ) = 0 := fun j ↦ by
            rw [← Int.ofNat_sub (hle j), h0 j]; rfl
          have h1 : N₁ (t + δ) ω - N₁ t ω = 0 := by
            simp [N₁, ← Finset.sum_sub_distrib, ← mul_sub, hdiff]
          have h2 : N₂ (t + δ) ω - N₂ t ω = 0 := by
            simp [N₂, ← Finset.sum_sub_distrib, ← mul_sub, hdiff]
          exact interactingSkellamStep_ne_zero j₀
            (Prod.ext (hA.1.symm.trans h1) (hA.2.symm.trans h2))
        · by_cases h1 : ∃ i, ω ∈ Ej i
          · obtain ⟨i, hi⟩ := h1
            have hdiff : ∀ j, (M j (t + δ) ω : ℤ) - (M j t ω : ℤ) =
                if j = i then 1 else 0 := fun j ↦ by
              rw [← Int.ofNat_sub (hle j), hi j]; split_ifs <;> rfl
            have hstep_eq : interactingSkellamStep i = interactingSkellamStep j₀ := by
              apply Prod.ext
              · simpa [N₁, ← Finset.sum_sub_distrib, ← mul_sub, hdiff] using hA.1
              · simpa [N₂, ← Finset.sum_sub_distrib, ← mul_sub, hdiff] using hA.2
            have hij : i = j₀ := interactingSkellamStep_injective hstep_eq
            exact Or.inl (hij ▸ hi)
          · push Not at h1
            exact Or.inr ⟨h0, h1⟩
      refine ⟨?_, ?_⟩
      · rw [← hEj_prob j₀ δ hδ]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hlo)
      · have hle1 := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hhi)).trans
          (measureReal_union_le (Ej j₀) F)
        rwa [hEj_prob j₀ δ hδ, hF_prob δ hδ] at hle1
    refine ⟨fun j₀ ↦ ?_, ?_⟩
    · have hg_d : HasDerivWithinAt (fun δ ↦ q j₀ δ * Real.exp (-Q δ)) (rates j₀ t) (Ici 0) 0 := by
        exact ((hq_d j₀).mul hexp_d).congr_deriv (by simp [hq0, hQ0])
      have hh_d : HasDerivWithinAt
          (fun δ ↦ q j₀ δ * Real.exp (-Q δ) + (1 - (1 + Q δ) * Real.exp (-Q δ)))
          (rates j₀ t) (Ici 0) 0 := (hg_d.add hF_d).congr_deriv (add_zero _)
      have hf0 : P.real {ω | N₁ (t + 0) ω - N₁ t ω = (interactingSkellamStep j₀).1 ∧
          N₂ (t + 0) ω - N₂ t ω = (interactingSkellamStep j₀).2} = 0 := by
        have hempty : {ω : Fin 8 → Measure (ℝ × ℝ) |
            N₁ (t + 0) ω - N₁ t ω = (interactingSkellamStep j₀).1 ∧
            N₂ (t + 0) ω - N₂ t ω = (interactingSkellamStep j₀).2} = ∅ := by
          ext ω; simp only [add_zero, sub_self, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          exact interactingSkellamStep_ne_zero j₀ (Prod.ext h1.symm h2.symm)
        rw [hempty, measureReal_empty]
      exact hasDerivWithinAt_Ici_of_squeeze
        (by rw [hf0]; simp [hq0]) (by rw [hf0]; simp [hq0, hQ0])
        (fun δ hδ ↦ (hstep_le j₀ δ hδ).1) (fun δ hδ ↦ (hstep_le j₀ δ hδ).2) hg_d hh_d
    · have h0_le : ∀ δ ≥ 0,
          Real.exp (-Q δ) ≤ P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} ∧
          P.real {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} ≤
            Real.exp (-Q δ) + (1 - (1 + Q δ) * Real.exp (-Q δ)) := by
        intro δ hδ
        let E0 := {ω : Fin 8 → Measure (ℝ × ℝ) | ∀ j, M j (t + δ) ω - M j t ω = 0}
        let Ej : Fin 8 → Set _ :=
          fun i ↦ {ω | ∀ j, M j (t + δ) ω - M j t ω = if j = i then 1 else 0}
        let F := {ω : Fin 8 → Measure (ℝ × ℝ) | ¬ (∀ j, M j (t + δ) ω - M j t ω = 0) ∧
          ∀ i, ¬ (∀ j, M j (t + δ) ω - M j t ω = if j = i then 1 else 0)}
        let A0 := {ω : Fin 8 → Measure (ℝ × ℝ) | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω}
        have hle_M : ∀ᵐ ω ∂P, ∀ j : Fin 8, M j t ω ≤ M j (t + δ) ω :=
          ae_all_iff.mpr fun j ↦ (hM j).ae_le ht (by linarith)
        have hlo : E0 ≤ᵐ[P] A0 := by
          filter_upwards [hle_M] with ω hle hE0
          have heq : ∀ j, M j (t + δ) ω = M j t ω := fun j ↦
            le_antisymm (Nat.sub_eq_zero_iff_le.mp (hE0 j)) (hle j)
          exact ⟨by simp [N₁, heq], by simp [N₂, heq]⟩
        have hhi : A0 ≤ᵐ[P] (E0 ∪ F : Set _) := by
          filter_upwards [hle_M] with ω hle hA0
          by_cases h0 : ω ∈ E0
          · exact Or.inl h0
          · by_cases h1 : ∃ i, ω ∈ Ej i
            · exfalso
              obtain ⟨i, hi⟩ := h1
              have hdiff : ∀ j, (M j (t + δ) ω : ℤ) - (M j t ω : ℤ) =
                  if j = i then 1 else 0 := fun j ↦ by
                rw [← Int.ofNat_sub (hle j), hi j]; split_ifs <;> rfl
              have hs1 : (interactingSkellamStep i).1 = 0 := by
                simpa [N₁, ← Finset.sum_sub_distrib, ← mul_sub, hdiff] using sub_eq_zero.mpr hA0.1
              have hs2 : (interactingSkellamStep i).2 = 0 := by
                simpa [N₂, ← Finset.sum_sub_distrib, ← mul_sub, hdiff] using sub_eq_zero.mpr hA0.2
              exact interactingSkellamStep_ne_zero i (Prod.ext hs1 hs2)
            · push Not at h1
              exact Or.inr ⟨h0, h1⟩
        refine ⟨?_, ?_⟩
        · rw [← hE0_prob δ hδ]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hlo)
        · have hle1 := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hhi)).trans
            (measureReal_union_le E0 F)
          rwa [hE0_prob δ hδ, hF_prob δ hδ] at hle1
      have hexp_d' : HasDerivWithinAt (fun δ ↦ Real.exp (-Q δ))
          (-(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t))
          (Ici 0) 0 := by
        rwa [interactingSkellamTotalRate_def]
      have hh_d : HasDerivWithinAt
          (fun δ ↦ Real.exp (-Q δ) + (1 - (1 + Q δ) * Real.exp (-Q δ)))
          (-(interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t))
          (Ici 0) 0 := (hexp_d'.add hF_d).congr_deriv (add_zero _)
      have hf0 : P.real {ω | N₁ (t + 0) ω = N₁ t ω ∧ N₂ (t + 0) ω = N₂ t ω} = 1 := by
        simp [probReal_univ]
      exact hasDerivWithinAt_Ici_of_squeeze
        (by rw [hf0]; simp [hQ0]) (by rw [hf0]; simp [hQ0])
        (fun δ hδ ↦ (h0_le δ hδ).1) (fun δ hδ ↦ (h0_le δ hδ).2) hexp_d' hh_d

end Papers.arxiv_2510_12531
