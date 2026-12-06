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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2510_12531.BirthDeathMigration
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_12531.Basic
import TauCeti.Probability.Distributions.Multinomial.Aggregation
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Interacting Death-Migration Processes: Joint PGF and Theorem 3.1 (Section 3.1)

Formalizes the core theory of Section 3.1 of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531v1`, `CinqueOrsingher_InteractingPointProcesses_03.tex` lines 582–669):
- **Automatic total-population bounds** (`ae_add_le_of_zero_birth`, `ae_add_eq_of_zero_birth_death`)
  and **joint PGF PDE `(3.13)`** (`hasDerivWithinAt_bdmPGF_of_zero_birth`);
- **Joint PGF `(3.21)`–`(3.25)`** (`dmA₁`, `dmB₁`, `dmA₂`, `dmB₂`, `bdmPGF_deathMigration`);
- **Theorem 3.1**: multinomial decomposition (`identDistrib_deathMigration_multinomial`), covariance
  (`covariance_deathMigration`, `covariance_deathMigration_nonpos`), and binomial total sum
  (`hasLaw_add_deathMigration_binomial`).

Extinction probabilities, symmetric/non-homogeneous reductions, pure migration, and the explicit
particle witness (Remarks 3.2–3.4) are formalized in `DeathMigrationLimits.lean`.

## Formalization Notes

None in lines 582–669 (see `DeathMigrationLimits.lean` for Remarks 3.2–3.4).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Automatic Total-Population Bounds and PGF PDE `(3.13)` -/

section PopulationBounds

private lemma sum_mig_fst_cancel (e₁ : ℝ) (q : ℕ → ℕ → ℝ) (s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), (-e₁ * ((s - k : ℕ) : ℝ) * q (s - k) k +
      if k = 0 then 0 else e₁ * ((s - k + 1 : ℕ) : ℝ) * q (s - k + 1) (k - 1)) = 0 := by
  let f : ℕ → ℝ := fun k ↦ e₁ * ((s - k : ℕ) : ℝ) * q (s - k) k
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k ∈ Finset.range (s + 1), -e₁ * ((s - k : ℕ) : ℝ) * q (s - k) k) =
      -∑ k ∈ Finset.range s, f k := by
    rw [Finset.sum_range_succ, show -e₁ * ((s - s : ℕ) : ℝ) * q (s - s) s = 0 by simp, add_zero,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; ring
  have h2 : (∑ k ∈ Finset.range (s + 1), if k = 0 then 0
      else e₁ * ((s - k + 1 : ℕ) : ℝ) * q (s - k + 1) (k - 1)) = ∑ k ∈ Finset.range s, f k := by
    rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_lt : k < s := Finset.mem_range.mp hk
      simp [show s - (k + 1) + 1 = s - k by omega, f]
  rw [h1, h2, neg_add_cancel]

private lemma sum_bdmStateRHS_pure_mig_eq_zero (e₁ e₂ : ℝ) (q : ℕ → ℕ → ℝ) (s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ q) 0 (s - k) k = 0 := by
  have hterm : ∀ k ∈ Finset.range (s + 1), bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ q) 0 (s - k) k =
      (-e₁ * ((s - k : ℕ) : ℝ) * q (s - k) k +
        if k = 0 then 0 else e₁ * ((s - k + 1 : ℕ) : ℝ) * q (s - k + 1) (k - 1)) +
      (-e₂ * (k : ℝ) * q (s - k) k +
        if s - k = 0 then 0 else e₂ * ((k + 1 : ℕ) : ℝ) * q (s - k - 1) (k + 1)) :=
    fun k _ ↦ by rw [bdmStateRHS_def]; simp only [zero_add, add_zero, zero_mul, ite_self]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_mig_fst_cancel e₁ q s, zero_add]
  have hrev : (∑ k ∈ Finset.range (s + 1), (-e₂ * (k : ℝ) * q (s - k) k +
      if s - k = 0 then 0 else e₂ * ((k + 1 : ℕ) : ℝ) * q (s - k - 1) (k + 1))) =
      ∑ k ∈ Finset.range (s + 1), (-e₂ * ((s - k : ℕ) : ℝ) * q k (s - k) +
        if k = 0 then 0 else e₂ * ((s - k + 1 : ℕ) : ℝ) * q (k - 1) (s - k + 1)) := by
    rw [← Finset.sum_range_reflect (fun k ↦ -e₂ * (k : ℝ) * q (s - k) k +
      if s - k = 0 then 0 else e₂ * ((k + 1 : ℕ) : ℝ) * q (s - k - 1) (k + 1)) (s + 1)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show s + 1 - 1 - k = s - k by omega, show s - (s - k) = k by omega]
  rw [hrev, sum_mig_fst_cancel e₂ (fun a b ↦ q b a) s]

private lemma sum_death_fst_telescope (m₁ : ℝ) (q : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
      (m₁ * (((s - k + 1 : ℕ) : ℝ) * q (s - k + 1) k) - m₁ * (((s - k : ℕ) : ℝ) * q (s - k) k)) =
      ∑ k ∈ Finset.range (M + 1), m₁ * (((M - k + 1 : ℕ) : ℝ) * q (M - k + 1) k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_sub_distrib]
    have hsub : (∑ k ∈ Finset.range (M + 2),
        m₁ * (((M + 1 - k : ℕ) : ℝ) * q (M + 1 - k) k)) =
        ∑ k ∈ Finset.range (M + 1), m₁ * (((M - k + 1 : ℕ) : ℝ) * q (M - k + 1) k) := by
      rw [Finset.sum_range_succ, show M + 1 - (M + 1) = 0 by omega]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show M + 1 - k = M - k + 1 by omega]
    rw [hsub]; ring

private lemma sum_death_snd_telescope (m₂ : ℝ) (q : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
      (m₂ * (((k + 1 : ℕ) : ℝ) * q (s - k) (k + 1)) - m₂ * ((k : ℝ) * q (s - k) k)) =
      ∑ k ∈ Finset.range (M + 1), m₂ * (((k + 1 : ℕ) : ℝ) * q (M - k) (k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_sub_distrib,
      show (∑ k ∈ Finset.range (M + 2), m₂ * ((k : ℝ) * q (M + 1 - k) k)) =
        ∑ k ∈ Finset.range (M + 1), m₂ * (((k + 1 : ℕ) : ℝ) * q (M - k) (k + 1)) by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_add_right]]
    ring

private lemma sum_bdmStateRHS_death_mig_nonneg {m₁ m₂ e₁ e₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    {q : ℕ → ℕ → ℝ} (hq : ∀ h k, 0 ≤ q h k) (M : ℕ) :
    0 ≤ ∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
      bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m₁) (fun _ ↦ m₂)
        (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ q) 0 (s - k) k := by
  have hsplit : ∀ s ∈ Finset.range (M + 1), ∀ k ∈ Finset.range (s + 1),
      bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ m₁) (fun _ ↦ m₂)
        (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ q) 0 (s - k) k =
      bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ e₁) (fun _ ↦ e₂) (fun _ ↦ q) 0 (s - k) k +
      (m₁ * (((s - k + 1 : ℕ) : ℝ) * q (s - k + 1) k) - m₁ * (((s - k : ℕ) : ℝ) * q (s - k) k)) +
      (m₂ * (((k + 1 : ℕ) : ℝ) * q (s - k) (k + 1)) - m₂ * ((k : ℝ) * q (s - k) k)) :=
    fun s _ k _ ↦ by rw [bdmStateRHS_def, bdmStateRHS_def]; simp [zero_add, add_zero]; ring
  simp_rw [Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl (hsplit s hs),
    Finset.sum_add_distrib, sum_bdmStateRHS_pure_mig_eq_zero, Finset.sum_const_zero, zero_add,
    sum_death_fst_telescope, sum_death_snd_telescope]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hm₁ (mul_nonneg (Nat.cast_nonneg _) (hq _ _)))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hm₂ (mul_nonneg (Nat.cast_nonneg _) (hq _ _)))

private lemma prob_add_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y) (s : ℕ) :
    P.real {ω | X ω + Y ω = s} =
      ∑ k ∈ Finset.range (s + 1), P.real {ω | X ω = s - k ∧ Y ω = k} := by
  have hunion : {ω | X ω + Y ω = s} = ⋃ k ∈ Finset.range (s + 1), {ω | X ω = s - k ∧ Y ω = k} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨Y ω, by omega, by omega, rfl⟩, fun ⟨k, _, _, _⟩ ↦ by omega⟩
  have hdisj : Set.Pairwise (↑(Finset.range (s + 1)) : Set ℕ)
      (fun a b ↦ Disjoint {ω | X ω = s - a ∧ Y ω = a} {ω | X ω = s - b ∧ Y ω = b}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun ω ⟨_, ha⟩ ⟨_, hb⟩ ↦ hab (ha.symm.trans hb)
  rw [hunion, measureReal_biUnion_finset hdisj fun k _ ↦
    (hX (measurableSet_singleton _)).inter (hY (measurableSet_singleton _))]

private lemma prob_add_le_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y) (M : ℕ) :
    P.real {ω | X ω + Y ω ≤ M} =
      ∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
        P.real {ω | X ω = s - k ∧ Y ω = k} := by
  have hunion : {ω | X ω + Y ω ≤ M} = ⋃ s ∈ Finset.range (M + 1), {ω | X ω + Y ω = s} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨X ω + Y ω, by omega, rfl⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  have hdisj : Set.Pairwise (↑(Finset.range (M + 1)) : Set ℕ)
      (fun a b ↦ Disjoint {ω | X ω + Y ω = a} {ω | X ω + Y ω = b}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
  rw [hunion, measureReal_biUnion_finset hdisj fun s _ ↦ (hX.add hY) (measurableSet_singleton s)]
  exact Finset.sum_congr rfl fun s _ ↦ prob_add_eq_sum hX hY s

private lemma ae_of_probReal_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) (h1 : P.real s = 1) :
    ∀ᵐ ω ∂P, ω ∈ s := by
  have h0 : P.real sᶜ = 0 := by rw [measureReal_compl hs, probReal_univ, h1, sub_self]
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at h0
  exact mem_ae_iff.mpr h0

/-- **Automatic total-population bound for zero-birth processes**: any
`IsBirthDeathMigrationProcess` with $\lambda_1 = \lambda_2 = 0$ and $\mu_1, \mu_2 \ge 0$
satisfies $N_1(t) + N_2(t) \le n_1 + n_2$ almost surely for all $t \ge 0$. -/
theorem IsBirthDeathMigrationProcess.ae_add_le_of_zero_birth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0) mu₁ mu₂ eta₁ eta₂)
    (hmu₁ : ∀ t ≥ 0, 0 ≤ mu₁ t) (hmu₂ : ∀ t ≥ 0, 0 ≤ mu₂ t)
    {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω ≤ n₁ + n₂ := by
  have := hP.isProbabilityMeasure; let M := n₁ + n₂
  let S : ℝ → ℝ := fun τ ↦ ∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
    P.real {ω | N₁ τ ω = s - k ∧ N₂ τ ω = k}
  have hSd : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → HasDerivWithinAt S (∑ s ∈ Finset.range (M + 1),
      ∑ k ∈ Finset.range (s + 1), bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) mu₁ mu₂ eta₁ eta₂
        (fun τ' h' k' ↦ P.real {ω | N₁ τ' ω = h' ∧ N₂ τ' ω = k'}) τ (s - k) k) (Ici 0) τ :=
    fun τ hτ ↦ HasDerivWithinAt.fun_sum fun s _ ↦ HasDerivWithinAt.fun_sum fun k _ ↦
      hP.hasDerivWithinAt_prob (s - k) k hτ
  have hS0 : S 0 = 1 := by
    have hm := hP.measurable_eval le_rfl; dsimp only [S]
    have h0 : ({ω | N₁ 0 ω + N₂ 0 ω ≤ M} : Set Ω) =ᵐ[P] Set.univ := by
      filter_upwards [hP.ae_zero] with ω hω; simp [M, hω.1, hω.2]
    rw [← prob_add_le_eq_sum hm.1 hm.2 M, measureReal_congr h0, probReal_univ]
  have hS_ge : 1 ≤ S t := by
    have hle := image_le_of_deriv_right_le_deriv_boundary
      (fun τ hτ ↦ ((hSd hτ.1).neg.continuousWithinAt).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ ((hSd hτ.1).mono (Ici_subset_Ici.mpr hτ.1)).neg)
      (B := fun _ ↦ (-1 : ℝ)) (B' := fun _ ↦ 0) (by simp only [Pi.neg_apply, hS0, le_refl])
      continuousOn_const (fun x _ ↦ hasDerivWithinAt_const x _ (-1))
      (fun τ hτ ↦ neg_nonpos.mpr <| by
        have hrhs : (∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
            bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) mu₁ mu₂ eta₁ eta₂
              (fun τ' h' k' ↦ P.real {ω | N₁ τ' ω = h' ∧ N₂ τ' ω = k'}) τ (s - k) k) =
            ∑ s ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (s + 1),
              bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁ τ) (fun _ ↦ mu₂ τ)
                (fun _ ↦ eta₁ τ) (fun _ ↦ eta₂ τ)
                (fun _ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) 0 (s - k) k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [bdmStateRHS_def, bdmStateRHS_def]
        rw [hrhs]; exact sum_bdmStateRHS_death_mig_nonneg (hmu₁ τ hτ.1) (hmu₂ τ hτ.1)
          (fun _ _ ↦ measureReal_nonneg) M) ⟨ht, le_rfl⟩
    simpa only [Pi.neg_apply, neg_le_neg_iff] using hle
  have hm := hP.measurable_eval ht
  exact ae_of_probReal_eq_one ((hm.1.add hm.2) measurableSet_Iic)
    (le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      (by rw [show (N₁ t + N₂ t) ⁻¹' Iic M = {ω | N₁ t ω + N₂ t ω ≤ M} from rfl,
            prob_add_le_eq_sum hm.1 hm.2 M]; exact hS_ge))

/-- **Total-population conservation for pure migration**: when $\lambda_1 = \lambda_2 = \mu_1 =
\mu_2 = 0$, $N_1(t) + N_2(t) = n_1 + n_2$ almost surely for all $t \ge 0$. -/
theorem IsBirthDeathMigrationProcess.ae_add_eq_of_zero_birth_death {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) eta₁ eta₂)
    {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ ω ∂P, N₁ t ω + N₂ t ω = n₁ + n₂ := by
  have := hP.isProbabilityMeasure; let M := n₁ + n₂
  let S : ℝ → ℝ := fun τ ↦ ∑ k ∈ Finset.range (M + 1), P.real {ω | N₁ τ ω = M - k ∧ N₂ τ ω = k}
  have hSd : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → HasDerivWithinAt S 0 (Ici 0) τ := fun τ hτ ↦ by
    refine (HasDerivWithinAt.fun_sum (u := Finset.range (M + 1)) fun k _ ↦
      hP.hasDerivWithinAt_prob (M - k) k hτ).congr_deriv ?_
    have hrhs : (∑ k ∈ Finset.range (M + 1), bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) eta₁ eta₂ (fun τ' h' k' ↦ P.real {ω | N₁ τ' ω = h' ∧ N₂ τ' ω = k'}) τ
        (M - k) k) = ∑ k ∈ Finset.range (M + 1), bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ eta₁ τ) (fun _ ↦ eta₂ τ)
        (fun _ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'}) 0 (M - k) k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [bdmStateRHS_def, bdmStateRHS_def]
    rw [hrhs, sum_bdmStateRHS_pure_mig_eq_zero]
  have hS_eq := eq_const_of_hasDerivWithinAt_Ici_zero ht
    (fun τ hτ ↦ ((hSd hτ.1).continuousWithinAt).mono Icc_subset_Ici_self)
    fun τ hτ ↦ (hSd hτ.1).mono (Ici_subset_Ici.mpr hτ.1)
  have hm0 := hP.measurable_eval le_rfl; have hmt := hP.measurable_eval ht
  have hS0 : S 0 = 1 := by
    dsimp only [S]
    have h0 : ({ω | N₁ 0 ω + N₂ 0 ω = M} : Set Ω) =ᵐ[P] Set.univ := by
      filter_upwards [hP.ae_zero] with ω hω; simp [M, hω.1, hω.2]
    rw [← prob_add_eq_sum hm0.1 hm0.2 M, measureReal_congr h0, probReal_univ]
  exact ae_of_probReal_eq_one ((hmt.1.add hmt.2) (measurableSet_singleton M))
    (by rw [show (N₁ t + N₂ t) ⁻¹' {M} = {ω | N₁ t ω + N₂ t ω = M} from rfl,
          prob_add_eq_sum hmt.1 hmt.2 M]; exact hS_eq.trans hS0)

/-- **Death-migration joint PGF PDE `(3.13)`**: derived automatically from
`IsBirthDeathMigrationProcess` whenever $\lambda_1 = \lambda_2 = 0$ and $\mu_1, \mu_2 \ge 0$. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_bdmPGF_of_zero_birth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0) mu₁ mu₂ eta₁ eta₂)
    (hmu₁ : ∀ τ ≥ 0, 0 ≤ mu₁ τ) (hmu₂ : ∀ τ ≥ 0, 0 ≤ mu₂ τ) {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ u v)
      ((mu₁ t * (1 - u) + eta₁ t * (v - u)) * deriv (fun x ↦ bdmPGF P N₁ N₂ t x v) u +
        (mu₂ t * (1 - v) + eta₂ t * (u - v)) * deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) v)
      (Ici 0) t :=
  (hP.hasDerivWithinAt_bdmPGF_of_ae_add_le
    (fun _ hτ ↦ hP.ae_add_le_of_zero_birth hmu₁ hmu₂ hτ) ht u v).congr_deriv (by ring)

end PopulationBounds

/-! ### 2. PGF Parameters `(3.18)`, `(3.24)` and Exact PGF Solution `(3.21)`–`(3.22)` -/

section PGFParameters

/-- Total death-migration rate sum $L = \mu_1 + \mu_2 + \eta_1 + \eta_2$. -/
def dmL (mu₁ mu₂ eta₁ eta₂ : ℝ) : ℝ := mu₁ + mu₂ + eta₁ + eta₂
lemma dmL_def (mu₁ mu₂ eta₁ eta₂ : ℝ) : dmL mu₁ mu₂ eta₁ eta₂ = mu₁ + mu₂ + eta₁ + eta₂ := by rfl

/-- Death-migration rate asymmetry $M = \mu_1 - \mu_2 + \eta_1 - \eta_2$. -/
def dmM (mu₁ mu₂ eta₁ eta₂ : ℝ) : ℝ := mu₁ - mu₂ + eta₁ - eta₂
lemma dmM_def (mu₁ mu₂ eta₁ eta₂ : ℝ) : dmM mu₁ mu₂ eta₁ eta₂ = mu₁ - mu₂ + eta₁ - eta₂ := by rfl

/-- Spectral gap $R = \sqrt{M^2 + 4\eta_1\eta_2}$ of the death-migration process `(3.18)`. -/
def dmR (mu₁ mu₂ eta₁ eta₂ : ℝ) : ℝ :=
  Real.sqrt (dmM mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂)
lemma dmR_def (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmR mu₁ mu₂ eta₁ eta₂ = Real.sqrt (dmM mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂) := by rfl

lemma dmL_eq_bdmL (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmL mu₁ mu₂ eta₁ eta₂ = bdmL 0 0 mu₁ mu₂ eta₁ eta₂ := by rw [dmL_def, bdmL_def]; ring
lemma dmM_eq_bdmM (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmM mu₁ mu₂ eta₁ eta₂ = bdmM 0 0 mu₁ mu₂ eta₁ eta₂ := by rw [dmM_def, bdmM_def]; ring
lemma dmR_eq_bdmR (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmR mu₁ mu₂ eta₁ eta₂ = bdmR 0 0 mu₁ mu₂ eta₁ eta₂ := by rw [dmR_def, bdmR_def, ← dmM_eq_bdmM]

/-- Multinomial cell weight $A_1(t)$ from Eq. `(3.24)` (including the confluent $R = 0$ limit). -/
def dmA₁ (mu₁ mu₂ eta₁ eta₂ t : ℝ) : ℝ :=
  let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
  if R = 0 then Real.exp (-L * t / 2)
  else Real.exp (-L * t / 2) / (2 * R) *
    ((R - M) * Real.exp (R * t / 2) + (R + M) * Real.exp (-R * t / 2))

lemma dmA₁_def (mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    dmA₁ mu₁ mu₂ eta₁ eta₂ t =
      let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
      if R = 0 then Real.exp (-L * t / 2)
      else Real.exp (-L * t / 2) / (2 * R) *
        ((R - M) * Real.exp (R * t / 2) + (R + M) * Real.exp (-R * t / 2)) := by rfl

/-- Multinomial cell weight $B_1(t)$ from Eq. `(3.24)` (including the confluent $R = 0$ limit). -/
def dmB₁ (mu₁ mu₂ eta₁ eta₂ t : ℝ) : ℝ :=
  let L := dmL mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
  if R = 0 then eta₁ * t * Real.exp (-L * t / 2)
  else Real.exp (-L * t / 2) / R * eta₁ * (Real.exp (R * t / 2) - Real.exp (-R * t / 2))

lemma dmB₁_def (mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    dmB₁ mu₁ mu₂ eta₁ eta₂ t =
      let L := dmL mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
      if R = 0 then eta₁ * t * Real.exp (-L * t / 2)
      else Real.exp (-L * t / 2) / R * eta₁ *
        (Real.exp (R * t / 2) - Real.exp (-R * t / 2)) := by rfl

/-- Multinomial cell weight $A_2(t)$ from Eq. `(3.24)`. -/
def dmA₂ (mu₁ mu₂ eta₁ eta₂ t : ℝ) : ℝ := dmB₁ mu₂ mu₁ eta₂ eta₁ t
private lemma dmA₂_def (mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    dmA₂ mu₁ mu₂ eta₁ eta₂ t = dmB₁ mu₂ mu₁ eta₂ eta₁ t := by rfl

/-- Multinomial cell weight $B_2(t)$ from Eq. `(3.24)`. -/
def dmB₂ (mu₁ mu₂ eta₁ eta₂ t : ℝ) : ℝ := dmA₁ mu₂ mu₁ eta₂ eta₁ t
private lemma dmB₂_def (mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    dmB₂ mu₁ mu₂ eta₁ eta₂ t = dmA₁ mu₂ mu₁ eta₂ eta₁ t := by rfl

@[simp] lemma dmA₁_zero (mu₁ mu₂ eta₁ eta₂ : ℝ) : dmA₁ mu₁ mu₂ eta₁ eta₂ 0 = 1 := by
  rw [dmA₁_def]; dsimp; split_ifs with hR
  · simp
  · simp only [mul_zero, zero_div, Real.exp_zero]; field_simp [hR]; ring
@[simp] lemma dmB₁_zero (mu₁ mu₂ eta₁ eta₂ : ℝ) : dmB₁ mu₁ mu₂ eta₁ eta₂ 0 = 0 := by
  rw [dmB₁_def]; dsimp; split_ifs <;> simp
@[simp] lemma dmA₂_zero (mu₁ mu₂ eta₁ eta₂ : ℝ) : dmA₂ mu₁ mu₂ eta₁ eta₂ 0 = 0 :=
  dmB₁_zero mu₂ mu₁ eta₂ eta₁
@[simp] lemma dmB₂_zero (mu₁ mu₂ eta₁ eta₂ : ℝ) : dmB₂ mu₁ mu₂ eta₁ eta₂ 0 = 1 :=
  dmA₁_zero mu₂ mu₁ eta₂ eta₁

lemma dmL_swap (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmL mu₂ mu₁ eta₂ eta₁ = dmL mu₁ mu₂ eta₁ eta₂ := by rw [dmL_def, dmL_def]; ring
lemma dmM_swap (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmM mu₂ mu₁ eta₂ eta₁ = -dmM mu₁ mu₂ eta₁ eta₂ := by rw [dmM_def, dmM_def]; ring
lemma dmR_swap (mu₁ mu₂ eta₁ eta₂ : ℝ) :
    dmR mu₂ mu₁ eta₂ eta₁ = dmR mu₁ mu₂ eta₁ eta₂ := by
  rw [dmR_def, dmR_def, dmM_swap]; congr 1; ring

lemma dmA₁_of_pos {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmA₁ mu₁ mu₂ eta₁ eta₂ t =
      Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) / (2 * dmR mu₁ mu₂ eta₁ eta₂) *
        ((dmR mu₁ mu₂ eta₁ eta₂ - dmM mu₁ mu₂ eta₁ eta₂) *
            Real.exp (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) +
          (dmR mu₁ mu₂ eta₁ eta₂ + dmM mu₁ mu₂ eta₁ eta₂) *
            Real.exp (-dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmA₁_def]; dsimp only; simp only [hR.ne', ↓reduceIte]
lemma dmB₁_of_pos {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmB₁ mu₁ mu₂ eta₁ eta₂ t =
      Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) / dmR mu₁ mu₂ eta₁ eta₂ * eta₁ *
        (Real.exp (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) -
          Real.exp (-dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmB₁_def]; dsimp only; simp only [hR.ne', ↓reduceIte]
lemma dmA₂_of_pos {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmA₂ mu₁ mu₂ eta₁ eta₂ t =
      Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) / dmR mu₁ mu₂ eta₁ eta₂ * eta₂ *
        (Real.exp (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) -
          Real.exp (-dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmA₂_def, dmB₁_of_pos (dmR_swap mu₁ mu₂ eta₁ eta₂ ▸ hR), dmL_swap, dmR_swap]
lemma dmB₂_of_pos {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmB₂ mu₁ mu₂ eta₁ eta₂ t =
      Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) / (2 * dmR mu₁ mu₂ eta₁ eta₂) *
        ((dmR mu₁ mu₂ eta₁ eta₂ + dmM mu₁ mu₂ eta₁ eta₂) *
            Real.exp (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) +
          (dmR mu₁ mu₂ eta₁ eta₂ - dmM mu₁ mu₂ eta₁ eta₂) *
            Real.exp (-dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmB₂_def, dmA₁_of_pos (dmR_swap mu₁ mu₂ eta₁ eta₂ ▸ hR), dmL_swap, dmM_swap, dmR_swap]
  ring_nf

lemma dmA₁_cosh_sinh {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmA₁ mu₁ mu₂ eta₁ eta₂ t = Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
      (Real.cosh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) -
        dmM mu₁ mu₂ eta₁ eta₂ / dmR mu₁ mu₂ eta₁ eta₂ *
          Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmA₁_of_pos hR, Real.cosh_eq, Real.sinh_eq]; field_simp [hR.ne']; ring
lemma dmB₁_sinh {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmB₁ mu₁ mu₂ eta₁ eta₂ t = Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
      (2 * eta₁ / dmR mu₁ mu₂ eta₁ eta₂ * Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmB₁_of_pos hR, Real.sinh_eq]; field_simp [hR.ne']
lemma dmA₂_sinh {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmA₂ mu₁ mu₂ eta₁ eta₂ t = Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
      (2 * eta₂ / dmR mu₁ mu₂ eta₁ eta₂ * Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmA₂_of_pos hR, Real.sinh_eq]; field_simp [hR.ne']
lemma dmB₂_cosh_sinh {mu₁ mu₂ eta₁ eta₂ : ℝ} (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) (t : ℝ) :
    dmB₂ mu₁ mu₂ eta₁ eta₂ t = Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
      (Real.cosh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) +
        dmM mu₁ mu₂ eta₁ eta₂ / dmR mu₁ mu₂ eta₁ eta₂ *
          Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) := by
  rw [dmB₂_of_pos hR, Real.cosh_eq, Real.sinh_eq]; field_simp [hR.ne']; ring

private lemma eta₁_mul_dmA₂ (mu₁ mu₂ eta₁ eta₂ t : ℝ) :
    eta₁ * dmA₂ mu₁ mu₂ eta₁ eta₂ t = eta₂ * dmB₁ mu₁ mu₂ eta₁ eta₂ t := by
  rw [dmA₂_def, dmB₁_def, dmB₁_def]; dsimp only; rw [dmL_swap, dmR_swap]; split_ifs <;> ring
lemma hasDerivAt_exp_lin (a t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (a * τ)) (a * Real.exp (a * t)) t :=
  ((Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)
private lemma exp_half_mul (a b t : ℝ) :
    Real.exp (-a * t / 2) * Real.exp (b * t / 2) = Real.exp ((-a + b) / 2 * t) := by
  rw [← Real.exp_add]; congr 1; ring
private lemma exp_half_sub (a b t : ℝ) :
    Real.exp (-a * t / 2) * Real.exp (-b * t / 2) = Real.exp ((-a - b) / 2 * t) := by
  rw [← Real.exp_add]; congr 1; ring

lemma hasDerivAt_dmA₁ {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    HasDerivAt (dmA₁ mu₁ mu₂ eta₁ eta₂)
      (-(mu₁ + eta₁) * dmA₁ mu₁ mu₂ eta₁ eta₂ t + eta₂ * dmB₁ mu₁ mu₂ eta₁ eta₂ t) t := by
  let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
  have hR_sq : R ^ 2 = M ^ 2 + 4 * eta₁ * eta₂ := Real.sq_sqrt (by positivity)
  have hL_eq : mu₁ + eta₁ = (L + M) / 2 := by dsimp [L, M]; rw [dmL_def, dmM_def]; ring
  by_cases hR0 : R = 0
  · have he12 : eta₁ * eta₂ = 0 := by nlinarith [sq_nonneg M, mul_nonneg he₁ he₂]
    have hM0 : M = 0 := by nlinarith [sq_nonneg M, mul_nonneg he₁ he₂]
    have hfn : dmA₁ mu₁ mu₂ eta₁ eta₂ = fun τ ↦ Real.exp (-L / 2 * τ) := funext fun τ ↦ by
      rw [dmA₁_def]; dsimp only; change (if R = 0 then _ else _) = _
      simp only [hR0, ↓reduceIte]; congr 1; ring
    have hB1 : dmB₁ mu₁ mu₂ eta₁ eta₂ t = eta₁ * t * Real.exp (-L / 2 * t) := by
      rw [dmB₁_def]; dsimp only; change (if R = 0 then _ else _) = _
      simp only [hR0, ↓reduceIte]; congr 2; ring
    rw [hfn]; refine (hasDerivAt_exp_lin (-L / 2) t).congr_deriv ?_
    rw [hB1, hL_eq, hM0]; dsimp only; linear_combination -t * Real.exp (-L / 2 * t) * he12
  · have hfn : dmA₁ mu₁ mu₂ eta₁ eta₂ = fun τ ↦ (R - M) / (2 * R) * Real.exp ((-L + R) / 2 * τ) +
        (R + M) / (2 * R) * Real.exp ((-L - R) / 2 * τ) := funext fun τ ↦ by
      rw [dmA₁_def]; dsimp only; change (if R = 0 then _ else _) = _; simp only [hR0, ↓reduceIte]
      linear_combination (R - M) / (2 * R) * exp_half_mul L R τ +
        (R + M) / (2 * R) * exp_half_sub L R τ
    have hB1 : dmB₁ mu₁ mu₂ eta₁ eta₂ t =
        eta₁ / R * (Real.exp ((-L + R) / 2 * t) - Real.exp ((-L - R) / 2 * t)) := by
      rw [dmB₁_def]; dsimp only; change (if R = 0 then _ else _) = _; simp only [hR0, ↓reduceIte]
      linear_combination eta₁ / R * (exp_half_mul L R t - exp_half_sub L R t)
    rw [hfn]; refine (((hasDerivAt_exp_lin ((-L + R) / 2) t).const_mul _).add
      ((hasDerivAt_exp_lin ((-L - R) / 2) t).const_mul _)).congr_deriv ?_
    rw [hB1, hL_eq]; dsimp only; field_simp [hR0]
    rw [show (-L + R) * t / 2 = (-L + R) / 2 * t by ring,
      show t * (-L - R) / 2 = (-L - R) / 2 * t by ring]
    linear_combination (Real.exp ((-L + R) / 2 * t) - Real.exp ((-L - R) / 2 * t)) * hR_sq

lemma hasDerivAt_dmB₁ {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    HasDerivAt (dmB₁ mu₁ mu₂ eta₁ eta₂)
      (eta₁ * dmA₁ mu₁ mu₂ eta₁ eta₂ t - (mu₂ + eta₂) * dmB₁ mu₁ mu₂ eta₁ eta₂ t) t := by
  let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
  have hR_sq : R ^ 2 = M ^ 2 + 4 * eta₁ * eta₂ := Real.sq_sqrt (by positivity)
  have hL_eq : mu₂ + eta₂ = (L - M) / 2 := by dsimp [L, M]; rw [dmL_def, dmM_def]; ring
  by_cases hR0 : R = 0
  · have hM0 : M = 0 := by nlinarith [sq_nonneg M, mul_nonneg he₁ he₂]
    have hfn : dmB₁ mu₁ mu₂ eta₁ eta₂ = fun τ ↦ eta₁ * τ * Real.exp (-L / 2 * τ) :=
      funext fun τ ↦ by
        rw [dmB₁_def]; dsimp only; change (if R = 0 then _ else _) = _
        simp only [hR0, ↓reduceIte]; congr 2; ring
    have hA1 : dmA₁ mu₁ mu₂ eta₁ eta₂ t = Real.exp (-L / 2 * t) := by
      rw [dmA₁_def]; dsimp only; change (if R = 0 then _ else _) = _
      simp only [hR0, ↓reduceIte]; congr 1; ring
    rw [hfn]
    refine (((hasDerivAt_id t).const_mul eta₁).mul (hasDerivAt_exp_lin (-L / 2) t)).congr_deriv ?_
    rw [hA1, hL_eq, hM0]; simp only [id_eq]; ring
  · have hfn : dmB₁ mu₁ mu₂ eta₁ eta₂ = fun τ ↦
        eta₁ / R * (Real.exp ((-L + R) / 2 * τ) - Real.exp ((-L - R) / 2 * τ)) := funext fun τ ↦ by
      rw [dmB₁_def]; dsimp only; change (if R = 0 then _ else _) = _; simp only [hR0, ↓reduceIte]
      linear_combination eta₁ / R * (exp_half_mul L R τ - exp_half_sub L R τ)
    have hA1 : dmA₁ mu₁ mu₂ eta₁ eta₂ t = (R - M) / (2 * R) * Real.exp ((-L + R) / 2 * t) +
        (R + M) / (2 * R) * Real.exp ((-L - R) / 2 * t) := by
      rw [dmA₁_def]; dsimp only; change (if R = 0 then _ else _) = _; simp only [hR0, ↓reduceIte]
      linear_combination (R - M) / (2 * R) * exp_half_mul L R t +
        (R + M) / (2 * R) * exp_half_sub L R t
    rw [hfn]
    refine ((hasDerivAt_exp_lin ((-L + R) / 2) t).sub
      (hasDerivAt_exp_lin ((-L - R) / 2) t)).const_mul (eta₁ / R) |>.congr_deriv ?_
    rw [hA1, hL_eq]; dsimp only; field_simp [hR0]; ring

lemma hasDerivAt_dmA₂ {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    HasDerivAt (dmA₂ mu₁ mu₂ eta₁ eta₂)
      (eta₂ * dmB₂ mu₁ mu₂ eta₁ eta₂ t - (mu₁ + eta₁) * dmA₂ mu₁ mu₂ eta₁ eta₂ t) t :=
  hasDerivAt_dmB₁ he₂ he₁ t

lemma hasDerivAt_dmB₂ {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    HasDerivAt (dmB₂ mu₁ mu₂ eta₁ eta₂)
      (-(mu₂ + eta₂) * dmB₂ mu₁ mu₂ eta₁ eta₂ t + eta₁ * dmA₂ mu₁ mu₂ eta₁ eta₂ t) t :=
  hasDerivAt_dmA₁ he₂ he₁ t

private lemma dmB₂_sub_dmA₁ {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    eta₁ * (dmB₂ mu₁ mu₂ eta₁ eta₂ t - dmA₁ mu₁ mu₂ eta₁ eta₂ t) =
      dmM mu₁ mu₂ eta₁ eta₂ * dmB₁ mu₁ mu₂ eta₁ eta₂ t := by
  by_cases hR0 : dmR mu₁ mu₂ eta₁ eta₂ = 0
  · have hM0 : dmM mu₁ mu₂ eta₁ eta₂ = 0 := by
      have hsq : dmR mu₁ mu₂ eta₁ eta₂ ^ 2 = dmM mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂ :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (dmM mu₁ mu₂ eta₁ eta₂), mul_nonneg he₁ he₂]
    rw [dmB₂_def, dmA₁_def, dmA₁_def]; dsimp only; rw [dmL_swap, dmR_swap, hR0]; simp [hM0]
  · have hR : 0 < dmR mu₁ mu₂ eta₁ eta₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    rw [dmB₂_of_pos hR, dmA₁_of_pos hR, dmB₁_of_pos hR]; field_simp [hR.ne']; ring

lemma dmA₁_nonneg {mu₁ mu₂ eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    0 ≤ dmA₁ mu₁ mu₂ eta₁ eta₂ t := by
  rw [dmA₁_def]; dsimp only; split_ifs with hR0
  · exact (Real.exp_pos _).le
  · have hR_pos : 0 < dmR mu₁ mu₂ eta₁ eta₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hsq : dmM mu₁ mu₂ eta₁ eta₂ ^ 2 ≤ dmR mu₁ mu₂ eta₁ eta₂ ^ 2 := by
      rw [dmR_def, Real.sq_sqrt (by positivity)]; linarith [mul_nonneg he₁ he₂]
    have habs : |dmM mu₁ mu₂ eta₁ eta₂| ≤ dmR mu₁ mu₂ eta₁ eta₂ := by
      rw [← abs_of_pos hR_pos]; exact sq_le_sq.mp hsq
    have h1 : 0 ≤ dmR mu₁ mu₂ eta₁ eta₂ - dmM mu₁ mu₂ eta₁ eta₂ := by linarith [(abs_le.mp habs).2]
    have h2 : 0 ≤ dmR mu₁ mu₂ eta₁ eta₂ + dmM mu₁ mu₂ eta₁ eta₂ := by linarith [(abs_le.mp habs).1]
    positivity

lemma dmB₁_nonneg {mu₁ mu₂ eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (ht : 0 ≤ t) :
    0 ≤ dmB₁ mu₁ mu₂ eta₁ eta₂ t := by
  rw [dmB₁_def]; dsimp only; split_ifs with hR0
  · positivity
  · have hR_pos : 0 < dmR mu₁ mu₂ eta₁ eta₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hR_pos.le) he₁)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [mul_nonneg hR_pos.le ht])))

lemma dmA₂_nonneg {mu₁ mu₂ eta₁ eta₂ t : ℝ} (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    0 ≤ dmA₂ mu₁ mu₂ eta₁ eta₂ t := dmB₁_nonneg he₂ ht

lemma dmB₂_nonneg {mu₁ mu₂ eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    0 ≤ dmB₂ mu₁ mu₂ eta₁ eta₂ t := dmA₁_nonneg he₂ he₁

lemma dmA₁_add_dmB₁_le_one {mu₁ mu₂ eta₁ eta₂ t : ℝ}
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    dmA₁ mu₁ mu₂ eta₁ eta₂ t + dmB₁ mu₁ mu₂ eta₁ eta₂ t ≤ 1 := by
  let f : ℝ → ℝ := fun τ ↦ dmA₁ mu₁ mu₂ eta₁ eta₂ τ + dmB₁ mu₁ mu₂ eta₁ eta₂ τ
  have hfd : ∀ τ, HasDerivAt f
      (-(mu₁ * dmA₁ mu₁ mu₂ eta₁ eta₂ τ + mu₂ * dmB₁ mu₁ mu₂ eta₁ eta₂ τ)) τ := fun τ ↦
    ((hasDerivAt_dmA₁ he₁ he₂ τ).add (hasDerivAt_dmB₁ he₁ he₂ τ)).congr_deriv (by ring)
  exact image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (fun τ _ ↦ (hfd τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hfd τ).hasDerivWithinAt)
    (B := fun _ ↦ (1 : ℝ)) (B' := fun _ ↦ 0) (by simp [f])
    (fun _ _ ↦ continuousWithinAt_const) (fun x _ ↦ hasDerivWithinAt_const x _ 1)
    (fun τ hτ ↦ by
      linarith [mul_nonneg hm₁ (dmA₁_nonneg (mu₁ := mu₁) (mu₂ := mu₂) (t := τ) he₁ he₂),
        mul_nonneg hm₂ (dmB₁_nonneg (mu₁ := mu₁) (mu₂ := mu₂) (eta₂ := eta₂) (t := τ) he₁ hτ.1)])
    ⟨ht, le_rfl⟩

private lemma dmA₂_add_dmB₂_le_one {mu₁ mu₂ eta₁ eta₂ t : ℝ}
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    dmA₂ mu₁ mu₂ eta₁ eta₂ t + dmB₂ mu₁ mu₂ eta₁ eta₂ t ≤ 1 := by
  rw [dmA₂_def, dmB₂_def, add_comm]; exact dmA₁_add_dmB₁_le_one hm₂ hm₁ he₂ he₁ ht

/-- Construct a `Fin 3` standard simplex from `(a, b)` with `0 ≤ a`, `0 ≤ b`, `a + b ≤ 1`. -/
def mkFin3Simplex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    Convexity.StdSimplex NNReal (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a.toNNReal, b.toNNReal, (1 - a - b).toNNReal]
  nonneg _ := by positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; apply NNReal.coe_injective
    rw [NNReal.coe_sum, Fin.sum_univ_three, NNReal.coe_one]
    change (a.toNNReal : ℝ) + (b.toNNReal : ℝ) + ((1 - a - b).toNNReal : ℝ) = 1
    rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, Real.coe_toNNReal _ (by linarith)]; ring

@[simp] lemma mkFin3Simplex_weights_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ((mkFin3Simplex ha hb hab).weights 0 : ℝ) = a := Real.coe_toNNReal a ha
@[simp] lemma mkFin3Simplex_weights_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ((mkFin3Simplex ha hb hab).weights 1 : ℝ) = b := Real.coe_toNNReal b hb
@[simp] lemma mkFin3Simplex_weights_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ((mkFin3Simplex ha hb hab).weights 2 : ℝ) = 1 - a - b := Real.coe_toNNReal _ (by linarith)

/-- Standard `Fin 3` simplex parameter `(A₁(t), B₁(t), 1 - A₁(t) - B₁(t))` of Theorem 3.1. -/
def dmSimplex₁ {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) : Convexity.StdSimplex NNReal (Fin 3) :=
  mkFin3Simplex (dmA₁_nonneg he₁ he₂) (dmB₁_nonneg he₁ ht)
    (dmA₁_add_dmB₁_le_one hm₁ hm₂ he₁ he₂ ht)

/-- Standard `Fin 3` simplex parameter `(A₂(t), B₂(t), 1 - A₂(t) - B₂(t))` of Theorem 3.1. -/
def dmSimplex₂ {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) : Convexity.StdSimplex NNReal (Fin 3) :=
  mkFin3Simplex (dmA₂_nonneg he₂ ht) (dmB₂_nonneg he₁ he₂)
    (dmA₂_add_dmB₂_le_one hm₁ hm₂ he₁ he₂ ht)

@[simp] lemma dmSimplex₁_weights_zero {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    ((dmSimplex₁ hm₁ hm₂ he₁ he₂ ht).weights 0 : ℝ) = dmA₁ mu₁ mu₂ eta₁ eta₂ t :=
  mkFin3Simplex_weights_zero _ _ _
@[simp] lemma dmSimplex₁_weights_one {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    ((dmSimplex₁ hm₁ hm₂ he₁ he₂ ht).weights 1 : ℝ) = dmB₁ mu₁ mu₂ eta₁ eta₂ t :=
  mkFin3Simplex_weights_one _ _ _
@[simp] lemma dmSimplex₂_weights_zero {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    ((dmSimplex₂ hm₁ hm₂ he₁ he₂ ht).weights 0 : ℝ) = dmA₂ mu₁ mu₂ eta₁ eta₂ t :=
  mkFin3Simplex_weights_zero _ _ _
@[simp] lemma dmSimplex₂_weights_one {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    ((dmSimplex₂ hm₁ hm₂ he₁ he₂ ht).weights 1 : ℝ) = dmB₂ mu₁ mu₂ eta₁ eta₂ t :=
  mkFin3Simplex_weights_one _ _ _

/-- Finite-sum representation of `bdmPGF` for bounded-total-population processes. -/
lemma bdmPGF_eq_sum_of_ae_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₁ N₂ : ℝ → Ω → ℕ} {M : ℕ}
    (hm : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → Measurable (N₁ τ) ∧ Measurable (N₂ τ))
    (hM : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ᵐ ω ∂P, N₁ τ ω + N₂ τ ω ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) (x y : ℝ) :
    bdmPGF P N₁ N₂ τ x y =
      ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + p.2 ≤ M),
        P.real {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} * x ^ p.1 * y ^ p.2 := by
  let S2 := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + p.2 ≤ M)
  have hunion : {ω | N₁ τ ω + N₂ τ ω ≤ M} = ⋃ p ∈ S2, {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} := by
    ext ω; simp only [S2, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨(N₁ τ ω, N₂ τ ω), ⟨⟨by omega, by omega⟩, h⟩, rfl, rfl⟩,
      fun ⟨_, ⟨⟨_, _⟩, _⟩, _, _⟩ ↦ by omega⟩
  have hdisj : Set.Pairwise (↑S2 : Set (ℕ × ℕ)) (fun a b ↦
      Disjoint {ω | N₁ τ ω = a.1 ∧ N₂ τ ω = a.2} {ω | N₁ τ ω = b.1 ∧ N₂ τ ω = b.2}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun ω ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
      hab (Prod.ext (ha1.symm.trans hb1) (ha2.symm.trans hb2))
  have hm_set : ∀ p : ℕ × ℕ, MeasurableSet {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} := fun p ↦
    ((hm hτ).1 (measurableSet_singleton p.1)).inter ((hm hτ).2 (measurableSet_singleton p.2))
  have hint : Integrable (fun ω ↦ x ^ N₁ τ ω * y ^ N₂ τ ω) P :=
    (integrable_const ((max |x| 1) ^ M * (max |y| 1) ^ M)).mono'
      ((Measurable.of_discrete.comp (hm hτ).1).mul
        (Measurable.of_discrete.comp (hm hτ).2)).aestronglyMeasurable
      (by filter_upwards [hM hτ] with ω hω
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _).trans
              (pow_le_pow_right₀ (le_max_right _ _) (by omega)))
            ((pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _).trans
              (pow_le_pow_right₀ (le_max_right _ _) (by omega))) (by positivity) (by positivity))
  have hae_univ : ({ω | N₁ τ ω + N₂ τ ω ≤ M} : Set Ω) =ᵐ[P] Set.univ := by
    rw [ae_eq_univ]; convert ae_iff.mp (hM hτ)
  rw [bdmPGF_def, ← setIntegral_univ, ← setIntegral_congr_set hae_univ,
    hunion, integral_biUnion_finset S2 (fun p _ ↦ hm_set p) hdisj fun _ _ ↦ hint.integrableOn]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc : Set.EqOn (fun ω ↦ x ^ N₁ τ ω * y ^ N₂ τ ω) (fun _ ↦ x ^ p.1 * y ^ p.2)
      {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2} := fun ω hω ↦ by dsimp only; rw [hω.1, hω.2]
  rw [setIntegral_congr_fun (hm_set p) hc, setIntegral_const, smul_eq_mul]; ring

/-- Method-of-characteristics evaluation of `bdmPGF` for zero-birth processes. -/
lemma bdmPGF_eq_of_characteristic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {mu₁ mu₂ eta₁ eta₂ : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0) mu₁ mu₂ eta₁ eta₂)
    (hmu₁ : ∀ τ ≥ 0, 0 ≤ mu₁ τ) (hmu₂ : ∀ τ ≥ 0, 0 ≤ mu₂ τ) {t u v : ℝ} (ht : 0 ≤ t) {U V : ℝ → ℝ}
    (hU_cont : ContinuousOn U (Icc 0 t)) (hV_cont : ContinuousOn V (Icc 0 t))
    (hUt : U t = u) (hVt : V t = v)
    (hdU : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt U (-(mu₁ s * (1 - U s) + eta₁ s * (V s - U s))) (Ici s) s)
    (hdV : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt V (-(mu₂ s * (1 - V s) + eta₂ s * (U s - V s))) (Ici s) s) :
    bdmPGF P N₁ N₂ t u v = U 0 ^ n₁ * V 0 ^ n₂ := by
  have := hP.isProbabilityMeasure; let M := n₁ + n₂
  let S2 := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + p.2 ≤ M)
  have hM : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ᵐ ω ∂P, N₁ τ ω + N₂ τ ω ≤ M := fun _ hτ ↦
    hP.ae_add_le_of_zero_birth hmu₁ hmu₂ hτ
  let F : ℝ → ℝ := fun τ ↦ bdmPGF P N₁ N₂ τ (U τ) (V τ)
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    refine ContinuousOn.congr (continuousOn_finsetSum S2 fun p _ ↦ ?_)
      fun τ hτ ↦ bdmPGF_eq_sum_of_ae_add_le (fun _ hs ↦ hP.measurable_eval hs) hM hτ.1 (U τ) (V τ)
    have hp : ContinuousOn (fun τ ↦ P.real {ω | N₁ τ ω = p.1 ∧ N₂ τ ω = p.2}) (Icc 0 t) :=
      fun _ hτ ↦ ((hP.hasDerivWithinAt_prob p.1 p.2 hτ.1).continuousWithinAt).mono
        Icc_subset_Ici_self
    exact (hp.mul (hU_cont.pow p.1)).mul (hV_cont.pow p.2)
  have hF_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt F 0 (Ici s) s := by
    intro s hs
    have hpoly : ∀ x y, bdmPGF P N₁ N₂ s x y =
        ∑ p ∈ S2, P.real {ω | N₁ s ω = p.1 ∧ N₂ s ω = p.2} * x ^ p.1 * y ^ p.2 := fun x y ↦
      bdmPGF_eq_sum_of_ae_add_le (fun _ hτ ↦ hP.measurable_eval hτ) hM hs.1 x y
    have hdu : deriv (fun x ↦ bdmPGF P N₁ N₂ s x (V s)) (U s) = ∑ p ∈ S2,
        P.real {ω | N₁ s ω = p.1 ∧ N₂ s ω = p.2} * ((p.1 : ℝ) * U s ^ (p.1 - 1)) * V s ^ p.2 := by
      rw [show (fun x ↦ bdmPGF P N₁ N₂ s x (V s)) = _ from funext fun x ↦ hpoly x (V s)]
      exact (HasDerivAt.fun_sum fun p _ ↦ (((hasDerivAt_pow p.1 (U s)).const_mul _).mul_const
        (V s ^ p.2)).congr_deriv (by ring)).deriv
    have hdv : deriv (fun y ↦ bdmPGF P N₁ N₂ s (U s) y) (V s) = ∑ p ∈ S2,
        P.real {ω | N₁ s ω = p.1 ∧ N₂ s ω = p.2} * U s ^ p.1 * ((p.2 : ℝ) * V s ^ (p.2 - 1)) := by
      rw [show (fun y ↦ bdmPGF P N₁ N₂ s (U s) y) = _ from funext fun y ↦ hpoly (U s) y]
      exact (HasDerivAt.fun_sum fun p _ ↦ ((hasDerivAt_pow p.2 (V s)).const_mul _).congr_deriv
        (by ring)).deriv
    let rhs : ℕ → ℕ → ℝ := fun h k ↦
      bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) mu₁ mu₂ eta₁ eta₂
        (fun τ' h' k' ↦ P.real {ω | N₁ τ' ω = h' ∧ N₂ τ' ω = k'}) s h k
    let p : ℕ → ℕ → ℝ := fun h k ↦ P.real {ω | N₁ s ω = h ∧ N₂ s ω = k}
    have hdt1 : HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ (U s) (V s))
        (∑ q ∈ S2, rhs q.1 q.2 * U s ^ q.1 * V s ^ q.2) (Ici 0) s := by
      refine (HasDerivWithinAt.fun_sum fun q _ ↦ ((hP.hasDerivWithinAt_prob q.1 q.2 hs.1).mul_const
        (U s ^ q.1)).mul_const (V s ^ q.2)).congr_of_eventuallyEq_of_mem ?_ hs.1
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ)
      exact bdmPGF_eq_sum_of_ae_add_le (fun _ hr ↦ hP.measurable_eval hr) hM hτ (U s) (V s)
    have hdt_eq := (uniqueDiffOn_Ici 0 s hs.1).eq_deriv (Ici 0) hdt1
      (hP.hasDerivWithinAt_bdmPGF_of_zero_birth hmu₁ hmu₂ hs.1 (U s) (V s))
    let dterm : ℕ × ℕ → ℝ := fun q ↦
      rhs q.1 q.2 * U s ^ q.1 * V s ^ q.2 +
      (-(mu₁ s * (1 - U s) + eta₁ s * (V s - U s))) *
        (p q.1 q.2 * ((q.1 : ℝ) * U s ^ (q.1 - 1)) * V s ^ q.2) +
      (-(mu₂ s * (1 - V s) + eta₂ s * (U s - V s))) *
        (p q.1 q.2 * U s ^ q.1 * ((q.2 : ℝ) * V s ^ (q.2 - 1)))
    have hpiece : ∀ q ∈ S2, HasDerivWithinAt
        (fun τ ↦ P.real {ω | N₁ τ ω = q.1 ∧ N₂ τ ω = q.2} * U τ ^ q.1 * V τ ^ q.2)
        (dterm q) (Ici s) s := fun q _ ↦
      ((((hP.hasDerivWithinAt_prob q.1 q.2 hs.1).mono (Ici_subset_Ici.mpr hs.1)).fun_mul
        ((hdU s hs).fun_pow q.1)).fun_mul ((hdV s hs).fun_pow q.2)).congr_deriv (by ring)
    have hzero : (0 : ℝ) = ∑ q ∈ S2, dterm q := by
      dsimp only [dterm]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [← hdu, ← hdv, hdt_eq]; ring
    refine ((HasDerivWithinAt.fun_sum hpiece).congr_deriv hzero.symm).congr_of_eventuallyEq_of_mem
      ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : s ≤ τ)
    exact bdmPGF_eq_sum_of_ae_add_le (fun _ hr ↦ hP.measurable_eval hr) hM
      (hs.1.trans hτ) (U τ) (V τ)
  have hconst := eq_const_of_hasDerivWithinAt_Ici_zero ht hF_cont hF_deriv
  dsimp [F] at hconst; rwa [hUt, hVt, hP.bdmPGF_zero] at hconst

/-- **Joint PGF solution `(3.21)` and `(3.25)`** for the homogeneous death-migration process:
$G(t, u, v) = (1 - A_1(t)(1 - u) - B_1(t)(1 - v))^{n_1}(1 - A_2(t)(1 - u) - B_2(t)(1 - v))^{n_2}$
for all $t \ge 0$ and all $u, v \in \mathbb{R}$. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_deathMigration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    bdmPGF P N₁ N₂ t u v =
      (1 - dmA₁ mu₁ mu₂ eta₁ eta₂ t * (1 - u) - dmB₁ mu₁ mu₂ eta₁ eta₂ t * (1 - v)) ^ n₁ *
        (1 - dmA₂ mu₁ mu₂ eta₁ eta₂ t * (1 - u) - dmB₂ mu₁ mu₂ eta₁ eta₂ t * (1 - v)) ^ n₂ := by
  let U : ℝ → ℝ := fun s ↦ 1 - dmA₁ mu₁ mu₂ eta₁ eta₂ (t - s) * (1 - u) -
    dmB₁ mu₁ mu₂ eta₁ eta₂ (t - s) * (1 - v)
  let V : ℝ → ℝ := fun s ↦ 1 - dmA₂ mu₁ mu₂ eta₁ eta₂ (t - s) * (1 - u) -
    dmB₂ mu₁ mu₂ eta₁ eta₂ (t - s) * (1 - v)
  have hback : ∀ s, HasDerivAt (fun τ ↦ t - τ) (-1) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_sub t
  have hUd : ∀ s, HasDerivAt U (-(mu₁ * (1 - U s) + eta₁ * (V s - U s))) s := fun s ↦ by
    have ha := (hasDerivAt_dmA₁ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ (t - s)).comp s (hback s)
    have hb := (hasDerivAt_dmB₁ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ (t - s)).comp s (hback s)
    refine (((hasDerivAt_const s 1).sub (ha.mul_const (1 - u))).sub
      (hb.mul_const (1 - v))).congr_deriv ?_
    have hsw1 := eta₁_mul_dmA₂ mu₁ mu₂ eta₁ eta₂ (t - s)
    have hsw2 := dmB₂_sub_dmA₁ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ (t - s)
    dsimp [U, V]; rw [dmM_def] at hsw2; linear_combination -(1 - u) * hsw1 - (1 - v) * hsw2
  have hVd : ∀ s, HasDerivAt V (-(mu₂ * (1 - V s) + eta₂ * (U s - V s))) s := fun s ↦ by
    have ha := (hasDerivAt_dmA₂ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ (t - s)).comp s (hback s)
    have hb := (hasDerivAt_dmB₂ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ (t - s)).comp s (hback s)
    refine (((hasDerivAt_const s 1).sub (ha.mul_const (1 - u))).sub
      (hb.mul_const (1 - v))).congr_deriv ?_
    have hsw1 := eta₁_mul_dmA₂ mu₁ mu₂ eta₁ eta₂ (t - s)
    have hsw3 := dmB₂_sub_dmA₁ (mu₁ := mu₂) (mu₂ := mu₁) he₂ he₁ (t - s)
    change eta₂ * (dmA₁ mu₁ mu₂ eta₁ eta₂ (t - s) - dmB₂ mu₁ mu₂ eta₁ eta₂ (t - s)) =
      dmM mu₂ mu₁ eta₂ eta₁ * dmA₂ mu₁ mu₂ eta₁ eta₂ (t - s) at hsw3
    rw [dmM_swap, dmM_def] at hsw3; dsimp [U, V]
    linear_combination -(1 - u) * hsw3 + (1 - v) * hsw1
  simpa [U, V] using bdmPGF_eq_of_characteristic hP (fun _ _ ↦ hm₁) (fun _ _ ↦ hm₂) ht
    (fun s _ ↦ (hUd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hVd s).continuousAt.continuousWithinAt) (by dsimp [U]; simp) (by dsimp [V]; simp)
    (fun s _ ↦ (hUd s).hasDerivWithinAt) (fun s _ ↦ (hVd s).hasDerivWithinAt)

/-- Hyperbolic-function form `(3.22)` of the joint PGF when $R = \sqrt{M^2 + 4\eta_1\eta_2} > 0$.
-/
theorem IsBirthDeathMigrationProcess.bdmPGF_deathMigration_cosh_sinh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    bdmPGF P N₁ N₂ t u v =
      (1 - Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
          ((1 - u) * (Real.cosh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) -
            dmM mu₁ mu₂ eta₁ eta₂ / dmR mu₁ mu₂ eta₁ eta₂ *
              Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) +
          (1 - v) * (2 * eta₁ / dmR mu₁ mu₂ eta₁ eta₂ *
            Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)))) ^ n₁ *
        (1 - Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
          ((1 - u) * (2 * eta₂ / dmR mu₁ mu₂ eta₁ eta₂ *
            Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)) +
          (1 - v) * (Real.cosh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) +
            dmM mu₁ mu₂ eta₁ eta₂ / dmR mu₁ mu₂ eta₁ eta₂ *
              Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2)))) ^ n₂ := by
  rw [hP.bdmPGF_deathMigration hm₁ hm₂ he₁ he₂ ht u v,
    dmA₁_cosh_sinh hR t, dmB₁_sinh hR t, dmA₂_sinh hR t, dmB₂_cosh_sinh hR t]
  congr 2 <;> ring

/-- Coherence of `dmA₁, dmA₂` with Proposition 3.1's `bdmMean₁` at $\lambda_1 = \lambda_2 = 0$. -/
theorem dmMean₁_eq_bdmMean₁ (n₁ n₂ : ℕ) {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    (t : ℝ) :
    (n₁ : ℝ) * dmA₁ mu₁ mu₂ eta₁ eta₂ t + (n₂ : ℝ) * dmA₂ mu₁ mu₂ eta₁ eta₂ t =
      bdmMean₁ n₁ n₂ 0 0 mu₁ mu₂ eta₁ eta₂ t := by
  rw [bdmMean₁_def, dmA₁_def, dmA₂_def, dmB₁_def]; dsimp only
  rw [← dmL_eq_bdmL, ← dmM_eq_bdmM, ← dmR_eq_bdmR, dmL_swap, dmR_swap]
  split_ifs with hR
  · rw [dmR_swap] at hR
    have hM0 : dmM mu₁ mu₂ eta₁ eta₂ = 0 := by
      have hsq : dmR mu₁ mu₂ eta₁ eta₂ ^ 2 = dmM mu₁ mu₂ eta₁ eta₂ ^ 2 + 4 * eta₁ * eta₂ :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (dmM mu₁ mu₂ eta₁ eta₂), mul_nonneg he₁ he₂]
    rw [hM0]; ring
  · field_simp [hR]; ring

/-- Coherence of `dmB₁, dmB₂` with Proposition 3.1's `bdmMean₂` at $\lambda_1 = \lambda_2 = 0$. -/
private lemma dmMean₂_eq_bdmMean₂ (n₁ n₂ : ℕ) {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁)
    (he₂ : 0 ≤ eta₂) (t : ℝ) :
    (n₁ : ℝ) * dmB₁ mu₁ mu₂ eta₁ eta₂ t + (n₂ : ℝ) * dmB₂ mu₁ mu₂ eta₁ eta₂ t =
      bdmMean₂ n₁ n₂ 0 0 mu₁ mu₂ eta₁ eta₂ t := by
  rw [bdmMean₂_def, ← dmMean₁_eq_bdmMean₁ n₂ n₁ he₂ he₁ t, dmB₂_def, dmA₂_def, add_comm]

end PGFParameters

/-! ### 3. Theorem 3.1: Multinomial Decomposition, Covariance, and Binomial Total -/

section Theorem3_1

private lemma poly_bivariate_coeff_eq {M : ℕ} {a b : ℕ → ℕ → ℝ}
    (heq : ∀ u v : ℝ,
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), a p.1 p.2 * u ^ p.1 * v ^ p.2 =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), b p.1 p.2 * u ^ p.1 * v ^ p.2)
    {h k : ℕ} (hh : h ≤ M) (hk : k ≤ M) : a h k = b h k := by
  have hrw : ∀ (c : ℕ → ℕ → ℝ) (u v : ℝ),
      ∑ k' ∈ Finset.range (M + 1), (∑ h' ∈ Finset.range (M + 1), c h' k' * u ^ h') * v ^ k' =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), c p.1 p.2 * u ^ p.1 * v ^ p.2 :=
    fun c u v ↦ by
      rw [Finset.sum_product_right]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
  have hv : ∀ u : ℝ,
      ∑ k' ∈ Finset.range (M + 1),
        Polynomial.C (∑ h' ∈ Finset.range (M + 1), a h' k' * u ^ h') * Polynomial.X ^ k' =
      ∑ k' ∈ Finset.range (M + 1),
        Polynomial.C (∑ h' ∈ Finset.range (M + 1), b h' k' * u ^ h') * Polynomial.X ^ k' :=
    fun u ↦ Polynomial.funext fun v ↦ by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hrw a u v, hrw b u v, heq u v]
  have hp : ∑ h' ∈ Finset.range (M + 1), Polynomial.C (a h' k) * Polynomial.X ^ h' =
      ∑ h' ∈ Finset.range (M + 1), Polynomial.C (b h' k) * Polynomial.X ^ h' :=
    Polynomial.funext fun u ↦ by
      have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff k) (hv u)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow] at hc ⊢
      simpa [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)] using hc
  have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff h) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  simpa [Finset.mem_range.mpr (Nat.lt_succ_of_le hh)] using hc

private lemma prob_pair_eq_zero_of_ae_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℕ × ℕ} {M : ℕ} (hM : ∀ᵐ ω ∂P, (Z ω).1 + (Z ω).2 ≤ M) {h k : ℕ} (hlt : M < h + k) :
    P.real {ω | (Z ω).1 = h ∧ (Z ω).2 = k} = 0 := by
  have hae : ({ω | (Z ω).1 = h ∧ (Z ω).2 = k} : Set Ω) =ᵐ[P] ∅ := by
    filter_upwards [hM] with ω hω
    simp only [mem_empty_iff_false, iff_false]; rintro ⟨rfl, rfl⟩; omega
  rw [measureReal_congr hae, measureReal_empty]

/-- Uniqueness of bounded-total-population bivariate integer laws from their joint PGF. -/
lemma identDistrib_nat_pair_of_pgf_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℕ × ℕ} {Y : Ω' → ℕ × ℕ} {M : ℕ} (hmX : Measurable X) (hmY : Measurable Y)
    (hMX : ∀ᵐ ω ∂P, (X ω).1 + (X ω).2 ≤ M) (hMY : ∀ᵐ ω' ∂Q, (Y ω').1 + (Y ω').2 ≤ M)
    (hpgf : ∀ u v : ℝ,
      (∫ ω, u ^ (X ω).1 * v ^ (X ω).2 ∂P) = ∫ ω', u ^ (Y ω').1 * v ^ (Y ω').2 ∂Q) :
    IdentDistrib X Y P Q := by
  have hprob : ∀ h k : ℕ, P.real {ω | (X ω).1 = h ∧ (X ω).2 = k} =
      Q.real {ω' | (Y ω').1 = h ∧ (Y ω').2 = k} := fun h k ↦ by
    by_cases hsum : h + k ≤ M
    · let a : ℕ → ℕ → ℝ := fun i j ↦
        if i + j ≤ M then P.real {ω | (X ω).1 = i ∧ (X ω).2 = j} else 0
      let b : ℕ → ℕ → ℝ := fun i j ↦
        if i + j ≤ M then Q.real {ω' | (Y ω').1 = i ∧ (Y ω').2 = j} else 0
      have hS2 : ∀ (c : ℕ → ℕ → ℝ) (u v : ℝ),
          ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 + p.2 ≤ M),
            c p.1 p.2 * u ^ p.1 * v ^ p.2 =
          ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
            (if p.1 + p.2 ≤ M then c p.1 p.2 else 0) * u ^ p.1 * v ^ p.2 := fun c u v ↦ by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      simpa [a, b, hsum] using poly_bivariate_coeff_eq (M := M) (a := a) (b := b)
        (h := h) (k := k) (fun u v ↦ by
          dsimp only [a, b]
          rw [← hS2 (fun i j ↦ P.real {ω | (X ω).1 = i ∧ (X ω).2 = j}) u v,
            ← hS2 (fun i j ↦ Q.real {ω' | (Y ω').1 = i ∧ (Y ω').2 = j}) u v,
            ← bdmPGF_eq_sum_of_ae_add_le (N₁ := fun _ ω ↦ (X ω).1) (N₂ := fun _ ω ↦ (X ω).2)
              (fun _ _ ↦ ⟨hmX.fst, hmX.snd⟩) (fun _ _ ↦ hMX) le_rfl u v,
            ← bdmPGF_eq_sum_of_ae_add_le (N₁ := fun _ ω' ↦ (Y ω').1) (N₂ := fun _ ω' ↦ (Y ω').2)
              (fun _ _ ↦ ⟨hmY.fst, hmY.snd⟩) (fun _ _ ↦ hMY) le_rfl u v,
            bdmPGF_def, bdmPGF_def]; exact hpgf u v) (by omega) (by omega)
    · rw [prob_pair_eq_zero_of_ae_add_le hMX (by omega),
        prob_pair_eq_zero_of_ae_add_le hMY (by omega)]
  refine ⟨hmX.aemeasurable, hmY.aemeasurable, Measure.ext_of_measureReal_singleton fun p ↦ ?_⟩
  rw [map_measureReal_apply hmX (measurableSet_singleton p),
    map_measureReal_apply hmY (measurableSet_singleton p)]
  convert hprob p.1 p.2 using 2 <;> ext ω <;> exact Prod.ext_iff

/-- Joint bivariate PGF of the first two coordinates of `multinomialMeasure n p` on `Fin 3`. -/
lemma integral_multinomialMeasure_fin3_pow (n : ℕ) (p : Convexity.StdSimplex NNReal (Fin 3))
    (u v : ℝ) :
    (∫ k : Fin 3 → ℕ, u ^ k 0 * v ^ k 1 ∂TauCeti.Probability.multinomialMeasure n p) =
      (1 - (p.weights 0 : ℝ) * (1 - u) - (p.weights 1 : ℝ) * (1 - v)) ^ n := by
  rw [TauCeti.Probability.integral_multinomialMeasure]
  let w : Fin 3 → ℝ := fun i ↦ (p.weights i : ℝ) * ![u, v, 1] i
  trans ∑ k ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin 3, w i ^ k i
  · refine Finset.sum_congr (by congr! 1) fun k _ ↦ ?_
    rw [smul_eq_mul, TauCeti.Probability.multinomialWeightReal_def, Fin.prod_univ_three,
      Fin.prod_univ_three]; dsimp [w]; ring
  · rw [(Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 3)) w n).symm,
      Fin.sum_univ_three]; dsimp [w]
    have ht : (∑ i : Fin 3, (p.weights i : ℝ)) = 1 := by exact_mod_cast p.total_of_fintype
    rw [Fin.sum_univ_three] at ht; congr 1; linear_combination ht

private lemma measurable_fin3_pair_sum :
    Measurable (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 0 + p.2 0, p.1 1 + p.2 1)) :=
  (((measurable_pi_apply 0).comp measurable_fst).add
    ((measurable_pi_apply 0).comp measurable_snd)).prodMk
    (((measurable_pi_apply 1).comp measurable_fst).add
      ((measurable_pi_apply 1).comp measurable_snd))

/-- Almost-sure total count of `multinomialMeasure n s` on `Fin 3`. -/
lemma ae_sum_multinomialMeasure_fin3 (n : ℕ) (s : Convexity.StdSimplex NNReal (Fin 3)) :
    ∀ᵐ k : Fin 3 → ℕ ∂TauCeti.Probability.multinomialMeasure n s, ∑ i : Fin 3, k i = n := by
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n s
  rw [ae_iff, show {a : Fin 3 → ℕ | ¬∑ i : Fin 3, a i = n} = {k | ∑ i, k i = n}ᶜ from rfl,
    measure_compl (s := {k : Fin 3 → ℕ | ∑ i : Fin 3, k i = n})
      ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton n))
      (measure_ne_top _ _), TauCeti.Probability.multinomialMeasure_sum_eq, measure_univ, tsub_self]

private lemma ae_sum_pair_multinomial_prod (n₁ n₂ : ℕ)
    (s₁ s₂ : Convexity.StdSimplex NNReal (Fin 3)) :
    ∀ᵐ p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ∂
        (TauCeti.Probability.multinomialMeasure n₁ s₁).prod
          (TauCeti.Probability.multinomialMeasure n₂ s₂),
      (p.1 0 + p.2 0) + (p.1 1 + p.2 1) ≤ n₁ + n₂ := by
  let μ₁ := TauCeti.Probability.multinomialMeasure n₁ s₁
  let μ₂ := TauCeti.Probability.multinomialMeasure n₂ s₂
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ s₁
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ s₂
  filter_upwards [(measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      (ae_sum_multinomialMeasure_fin3 n₁ s₁),
    (measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      (ae_sum_multinomialMeasure_fin3 n₂ s₂)] with p hp1 hp2
  rw [Fin.sum_univ_three] at hp1 hp2; omega

/-- **Theorem 3.1 `(3.23)`–`(3.24)`**: at any $t \ge 0$, the death-migration count vector
$(N_1(t), N_2(t))$ has the same distribution as $(X_1 + Y_1, X_2 + Y_2)$, where
$X \sim \mathrm{Multinomial}(n_1, (A_1(t), B_1(t), 1 - A_1(t) - B_1(t)))$ and
$Y \sim \mathrm{Multinomial}(n_2, (A_2(t), B_2(t), 1 - A_2(t) - B_2(t)))$ are independent. -/
theorem IsBirthDeathMigrationProcess.identDistrib_deathMigration_multinomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ (N₁ t ω, N₂ t ω))
      (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 0 + p.2 0, p.1 1 + p.2 1)) P
      ((TauCeti.Probability.multinomialMeasure n₁ (dmSimplex₁ hm₁ hm₂ he₁ he₂ ht)).prod
        (TauCeti.Probability.multinomialMeasure n₂ (dmSimplex₂ hm₁ hm₂ he₁ he₂ ht))) := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  let s₁ := dmSimplex₁ hm₁ hm₂ he₁ he₂ ht; let s₂ := dmSimplex₂ hm₁ hm₂ he₁ he₂ ht
  let μ₁ := TauCeti.Probability.multinomialMeasure n₁ s₁
  let μ₂ := TauCeti.Probability.multinomialMeasure n₂ s₂
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ s₁
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ s₂
  refine identDistrib_nat_pair_of_pgf_eq (hm.1.prodMk hm.2) measurable_fin3_pair_sum
    (hP.ae_add_le_of_zero_birth (fun _ _ ↦ hm₁) (fun _ _ ↦ hm₂) ht)
    (ae_sum_pair_multinomial_prod n₁ n₂ s₁ s₂) fun u v ↦ ?_
  have hR : (∫ p : (Fin 3 → ℕ) × (Fin 3 → ℕ),
        u ^ (p.1 0 + p.2 0) * v ^ (p.1 1 + p.2 1) ∂μ₁.prod μ₂) =
      (∫ k : Fin 3 → ℕ, u ^ k 0 * v ^ k 1 ∂μ₁) * (∫ k : Fin 3 → ℕ, u ^ k 0 * v ^ k 1 ∂μ₂) := by
    rw [← integral_prod_mul (μ := μ₁) (ν := μ₂)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [pow_add]; ring)
  rw [(bdmPGF_def P N₁ N₂ t u v).symm, hR, hP.bdmPGF_deathMigration hm₁ hm₂ he₁ he₂ ht u v,
    integral_multinomialMeasure_fin3_pow, integral_multinomialMeasure_fin3_pow]; simp [s₁, s₂]

/-- **Covariance formula** of Section 3.1: for all $t \ge 0$,
$\mathrm{Cov}(N_1(t), N_2(t)) = -n_1 A_1(t) B_1(t) - n_2 A_2(t) B_2(t)$. -/
theorem IsBirthDeathMigrationProcess.covariance_deathMigration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    cov[fun ω ↦ (N₁ t ω : ℝ), fun ω ↦ (N₂ t ω : ℝ); P] =
      -((n₁ : ℝ) * dmA₁ mu₁ mu₂ eta₁ eta₂ t * dmB₁ mu₁ mu₂ eta₁ eta₂ t +
        (n₂ : ℝ) * dmA₂ mu₁ mu₂ eta₁ eta₂ t * dmB₂ mu₁ mu₂ eta₁ eta₂ t) := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  let s₁ := dmSimplex₁ hm₁ hm₂ he₁ he₂ ht; let s₂ := dmSimplex₂ hm₁ hm₂ he₁ he₂ ht
  let μ₁ := TauCeti.Probability.multinomialMeasure n₁ s₁
  let μ₂ := TauCeti.Probability.multinomialMeasure n₂ s₂
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ s₁
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ s₂
  have hm1 : Measurable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) := measurable_from_nat.comp measurable_fst
  have hm2 : Measurable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) := measurable_from_nat.comp measurable_snd
  rw [← covariance_map_fun (μ := P) hm1.aestronglyMeasurable hm2.aestronglyMeasurable
      (hm.1.prodMk hm.2).aemeasurable,
    (hP.identDistrib_deathMigration_multinomial hm₁ hm₂ he₁ he₂ ht).map_eq,
    covariance_map_fun hm1.aestronglyMeasurable hm2.aestronglyMeasurable
      measurable_fin3_pair_sum.aemeasurable]
  have hmem : ∀ (n : ℕ) (s : Convexity.StdSimplex NNReal (Fin 3)) (i : Fin 3),
      MemLp (fun k : Fin 3 → ℕ ↦ (k i : ℝ)) 2 (TauCeti.Probability.multinomialMeasure n s) :=
    fun n s i ↦ (memLp_two_iff_integrable_sq
      (measurable_from_nat.comp (measurable_pi_apply i)).aestronglyMeasurable).2
      (TauCeti.Probability.integrable_multinomialMeasure _ _ _)
  have hmp1 := (measurePreserving_fst (μ := μ₁) (ν := μ₂)).hasLaw
  have hmp2 := (measurePreserving_snd (μ := μ₁) (ν := μ₂)).hasLaw
  dsimp only; simp only [Nat.cast_add]
  change cov[(fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 0 : ℝ)) + (fun p ↦ (p.2 0 : ℝ)),
    (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 1 : ℝ)) + (fun p ↦ (p.2 1 : ℝ)); μ₁.prod μ₂] = _
  rw [covariance_add_left ((hmem n₁ s₁ 0).comp_fst μ₂) ((hmem n₂ s₂ 0).comp_snd μ₁)
      (((hmem n₁ s₁ 1).comp_fst μ₂).add ((hmem n₂ s₂ 1).comp_snd μ₁)),
    covariance_add_right ((hmem n₁ s₁ 0).comp_fst μ₂) ((hmem n₁ s₁ 1).comp_fst μ₂)
      ((hmem n₂ s₂ 1).comp_snd μ₁),
    covariance_add_right ((hmem n₂ s₂ 0).comp_snd μ₁) ((hmem n₁ s₁ 1).comp_fst μ₂)
      ((hmem n₂ s₂ 1).comp_snd μ₁),
    hmp1.covariance_fun_comp (hmem n₁ s₁ 0).aestronglyMeasurable.aemeasurable
      (hmem n₁ s₁ 1).aestronglyMeasurable.aemeasurable,
    hmp2.covariance_fun_comp (hmem n₂ s₂ 0).aestronglyMeasurable.aemeasurable
      (hmem n₂ s₂ 1).aestronglyMeasurable.aemeasurable,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure,
    covariance_fst_snd_prod (hmem n₁ s₁ 0) (hmem n₂ s₂ 1),
    covariance_comm, covariance_fst_snd_prod (hmem n₁ s₁ 1) (hmem n₂ s₂ 0)]
  simp [s₁, s₂]; ring

/-- Nonpositivity of $\mathrm{Cov}(N_1(t), N_2(t))$ in the death-migration process. -/
theorem IsBirthDeathMigrationProcess.covariance_deathMigration_nonpos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    cov[fun ω ↦ (N₁ t ω : ℝ), fun ω ↦ (N₂ t ω : ℝ); P] ≤ 0 := by
  rw [hP.covariance_deathMigration hm₁ hm₂ he₁ he₂ ht, neg_nonpos]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (dmA₁_nonneg he₁ he₂)) (dmB₁_nonneg he₁ ht))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (dmA₂_nonneg he₂ ht)) (dmB₂_nonneg he₁ he₂))

/-- Binomial parameter $A_1(t) + B_1(t) \in [0, 1]$ for the first surviving subpopulation. -/
def dmSumProb₁ {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) : unitInterval :=
  ⟨dmA₁ mu₁ mu₂ eta₁ eta₂ t + dmB₁ mu₁ mu₂ eta₁ eta₂ t,
    add_nonneg (dmA₁_nonneg he₁ he₂) (dmB₁_nonneg he₁ ht),
    dmA₁_add_dmB₁_le_one hm₁ hm₂ he₁ he₂ ht⟩

/-- Binomial parameter $A_2(t) + B_2(t) \in [0, 1]$ for the second surviving subpopulation. -/
def dmSumProb₂ {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) : unitInterval :=
  ⟨dmA₂ mu₁ mu₂ eta₁ eta₂ t + dmB₂ mu₁ mu₂ eta₁ eta₂ t,
    add_nonneg (dmA₂_nonneg he₂ ht) (dmB₂_nonneg he₁ he₂),
    dmA₂_add_dmB₂_le_one hm₁ hm₂ he₁ he₂ ht⟩

@[simp] lemma coe_dmSumProb₁ {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    (dmSumProb₁ hm₁ hm₂ he₁ he₂ ht : ℝ) =
      dmA₁ mu₁ mu₂ eta₁ eta₂ t + dmB₁ mu₁ mu₂ eta₁ eta₂ t := by rfl
@[simp] lemma coe_dmSumProb₂ {mu₁ mu₂ eta₁ eta₂ t : ℝ} (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    (dmSumProb₂ hm₁ hm₂ he₁ he₂ ht : ℝ) =
      dmA₂ mu₁ mu₂ eta₁ eta₂ t + dmB₂ mu₁ mu₂ eta₁ eta₂ t := by rfl

private lemma hasLaw_fin3_add_multinomialMeasure (n : ℕ)
    (s : Convexity.StdSimplex NNReal (Fin 3)) :
    HasLaw (fun k : Fin 3 → ℕ ↦ k 0 + k 1)
      Bin(n, (s.map (fun i : Fin 3 ↦
        if i = 2 then (1 : Fin 2) else 0)).multinomialCellProbability 0)
      (TauCeti.Probability.multinomialMeasure n s) := by
  let f : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  refine ⟨((measurable_pi_apply 0).add (measurable_pi_apply 1)).aemeasurable, ?_⟩
  have hev : (fun k : Fin 3 → ℕ ↦ k 0 + k 1) = (fun g : Fin 2 → ℕ ↦ g 0) ∘
      FunOnFinite.map (M := ℕ) f := funext fun _ ↦ by
    dsimp; rw [FunOnFinite.map_apply_apply]; simp [Finset.sum_filter, Fin.sum_univ_three, f]
  rw [hev, ← Measure.map_map (measurable_pi_apply 0) (FunOnFinite.continuous_map ℕ f).measurable,
    TauCeti.Probability.map_funOnFinite_map_multinomialMeasure,
    TauCeti.Probability.map_eval_multinomialMeasure]

/-- **Independent binomial sum law** for total population:
$N_1(t) + N_2(t) \sim \mathrm{Bin}(n_1, A_1(t) + B_1(t)) * \mathrm{Bin}(n_2, A_2(t) + B_2(t))$. -/
theorem IsBirthDeathMigrationProcess.hasLaw_add_deathMigration_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ N₁ t ω + N₂ t ω)
      (Bin(n₁, dmSumProb₁ hm₁ hm₂ he₁ he₂ ht) ∗ Bin(n₂, dmSumProb₂ hm₁ hm₂ he₁ he₂ ht)) P := by
  let f : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  let μ₁ := TauCeti.Probability.multinomialMeasure n₁ (dmSimplex₁ hm₁ hm₂ he₁ he₂ ht)
  let μ₂ := TauCeti.Probability.multinomialMeasure n₂ (dmSimplex₂ hm₁ hm₂ he₁ he₂ ht)
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁
    (dmSimplex₁ hm₁ hm₂ he₁ he₂ ht)
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂
    (dmSimplex₂ hm₁ hm₂ he₁ he₂ ht)
  have hp1 : ((dmSimplex₁ hm₁ hm₂ he₁ he₂ ht).map f).multinomialCellProbability 0 =
      dmSumProb₁ hm₁ hm₂ he₁ he₂ ht := by
    ext; simp [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fin.sum_univ_three, f]
  have hp2 : ((dmSimplex₂ hm₁ hm₂ he₁ he₂ ht).map f).multinomialCellProbability 0 =
      dmSumProb₂ hm₁ hm₂ he₁ he₂ ht := by
    ext; simp [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fin.sum_univ_three, f]
  have hm01 : Measurable (fun k : Fin 3 → ℕ ↦ k 0 + k 1) :=
    (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hL1 := (hp1 ▸ hasLaw_fin3_add_multinomialMeasure n₁ _).fun_comp
    (measurePreserving_fst (μ := μ₁) (ν := μ₂)).hasLaw
  have hL2 := (hp2 ▸ hasLaw_fin3_add_multinomialMeasure n₂ _).fun_comp
    (measurePreserving_snd (μ := μ₁) (ν := μ₂)).hasLaw
  have hsum : HasLaw (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 0 + p.2 0) + (p.1 1 + p.2 1))
      (Bin(n₁, dmSumProb₁ hm₁ hm₂ he₁ he₂ ht) ∗ Bin(n₂, dmSumProb₂ hm₁ hm₂ he₁ he₂ ht))
      (μ₁.prod μ₂) := ((indepFun_prod₀ hm01.aemeasurable hm01.aemeasurable).hasLaw_add
    hL1 hL2).congr (Eventually.of_forall fun _ ↦ by dsimp; omega)
  exact ((hP.identDistrib_deathMigration_multinomial hm₁ hm₂ he₁ he₂ ht).symm.comp
    measurable_add).hasLaw hsum

end Theorem3_1

end Papers.arxiv_2510_12531
