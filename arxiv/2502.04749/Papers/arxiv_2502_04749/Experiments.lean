module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04749.WorstCaseError
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Experimental Setup, Synthetic Distributions, and Vanilla Laplace Benchmark (Section IV)

This module formalizes the experimental setup, synthetic data distributions, and vanilla Laplace
benchmark of Section IV (`experiments.tex:1-91`) and Subsection II-A (`prelim.tex:11`) of
V. Arvind Rameshwar and Anshoo Tandon, *Bounding User Contributions for User-Level Differentially
Private Mean Estimation* (`arXiv:2502.04749v5`):

1. **Experimental setup and user-contribution collections** (Subsection IV-A,
`experiments.tex:32-43`):
   - speed upper bound $U = 65$ (`expSpeedBound`);
   - geometric collection (`geomNumUsers`, `geometricContribs`) assigning $2^i$ users each
     contributing $2^{M-i}$ samples for $i \in \{0, \dots, M\}$, yielding
     $2^{M+1} - 1$ users, total samples $(M + 1) 2^M$ (`totalSamples_geometricContribs`), and
     $m^\star = 2^M$ (`maxContrib_geometricContribs`), specialized to $M = 6$ ($127$ users, $448$
     samples, $m^\star = 64$);
   - extreme-valued collection (`extremeContribs`) with $L - 1$ users contributing $1$ sample and
     one user contributing $m^\star$ samples, yielding total samples $L - 1 + m^\star$
     (`totalSamples_extremeContribs`) and maximum $m^\star$ (`maxContrib_extremeContribs`),
     specialized to $L = 101, m^\star = 10$.
2. **Synthetic sample distributions** (`experiments.tex:44-48`, `prelim.tex:11`):
   - uniform distribution $\mathrm{Unif}((0, U])$ (`uniformIocMeasure`);
   - projected / rejection-sampled Gaussian distribution from $\mathcal{N}(U/2, U/4)$ conditioned on
     $(0, U]$ (`projectedGaussianMeasure`);
   - i.i.d. product dataset measures (`iidDatasetMeasure`, `scalarSampleMeasure`,
     `iidScalarDatasetMeasure`) and average-case $\ell_1$-error (`averageCaseError`).
3. **Comparison mechanism 1: Vanilla Laplace mechanism** (`experiments.tex:30, 75-88`):
   - user-level sensitivity of the sample mean (`userLevelSensitivity_sampleMean_dim_one` giving
     $U m^\star / \sum m_\ell$ for $d = 1$ and `userLevelSensitivity_sampleMean_of_two_le` giving
     $2 U m^\star / \sum m_\ell$ for $d \ge 2$), the vanilla Laplace mechanism
     (`vanillaLaplaceMechanism`, `isUserLevelDP_vanillaLaplaceMechanism`), and its noise and
     average-case error for $d = 1$.

## Main declarations

- `Papers.arxiv_2502_04749.expSpeedBound`, `Papers.arxiv_2502_04749.geomNumUsers`,
  `Papers.arxiv_2502_04749.geometricContribs`,
  `Papers.arxiv_2502_04749.totalSamples_geometricContribs`,
  `Papers.arxiv_2502_04749.maxContrib_geometricContribs`,
  `Papers.arxiv_2502_04749.extremeContribs`,
  `Papers.arxiv_2502_04749.totalSamples_extremeContribs`,
  `Papers.arxiv_2502_04749.maxContrib_extremeContribs`
- `Papers.arxiv_2502_04749.uniformIocMeasure`,
  `Papers.arxiv_2502_04749.projectedGaussianMeasure`,
  `Papers.arxiv_2502_04749.iidDatasetMeasure`,
  `Papers.arxiv_2502_04749.iidScalarDatasetMeasure`,
  `Papers.arxiv_2502_04749.averageCaseError`
- `Papers.arxiv_2502_04749.userLevelSensitivity_sampleMean_dim_one`,
  `Papers.arxiv_2502_04749.userLevelSensitivity_sampleMean_of_two_le`,
  `Papers.arxiv_2502_04749.vanillaLaplaceMechanism`,
  `Papers.arxiv_2502_04749.isUserLevelDP_vanillaLaplaceMechanism`,
  `Papers.arxiv_2502_04749.averageCaseError_vanillaLaplaceMechanism_dim_one`

## Source correspondence

- `prelim.tex:11` ($\mathrm{Unif}((0, a])$, $\mathcal{N}(\mu, v)$): `uniformIocMeasure`,
  `projectedGaussianMeasure`.
- `experiments.tex:32-43`: `expSpeedBound`, `geomNumUsers`,
  `geometricContribs`, `extremeContribs`.
- `experiments.tex:44-48`: `uniformIocMeasure`, `projectedGaussianMeasure`, `iidDatasetMeasure`,
  `iidScalarDatasetMeasure`.
- `experiments.tex:30, 75-88`: `vanillaLaplaceMechanism`, `averageCaseError`.

## Formalization Notes

None in Section IV.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_04749

/-! ### Subsection IV-A: Experimental setup and user-contribution collections -/

/-- Experimental speed upper bound $U = 65$ km/hr (`experiments.tex:34`). -/
def expSpeedBound : ℝ := 65

/-- Unfolding formula for `expSpeedBound`. -/
lemma expSpeedBound_def : expSpeedBound = 65 := by
  unfold expSpeedBound; rfl

/-- Positivity of the experimental speed bound $U = 65$. -/
lemma expSpeedBound_pos : 0 < expSpeedBound := by
  rw [expSpeedBound_def]
  norm_num

/-- Number of users $L = 2^{M+1} - 1$ in the geometric contribution collection. -/
def geomNumUsers (M : ℕ) : ℕ := 2 ^ (M + 1) - 1

/-- Unfolding formula for `geomNumUsers`. -/
lemma geomNumUsers_def (M : ℕ) : geomNumUsers M = 2 ^ (M + 1) - 1 := by
  unfold geomNumUsers; rfl

/-- The geometric collection has at least one user for every $M \ge 0$. -/
lemma geomNumUsers_pos (M : ℕ) : 0 < geomNumUsers M := by
  rw [geomNumUsers_def]
  have hpow : 2 ≤ 2 ^ (M + 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (M + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le M))
    simpa using h1
  omega

/-- `NeZero` witness for `geomNumUsers M`. -/
instance instNeZeroGeomNumUsers (M : ℕ) : NeZero (geomNumUsers M) :=
  ⟨(geomNumUsers_pos M).ne'⟩

/-- Geometric collection of user contribution counts: for each $i \in \{0, \dots, M\}$, the $2^i$
users with $2^i - 1 \le \ell < 2^{i+1} - 1$ each contribute $2^{M-i}$ samples. -/
def geometricContribs (M : ℕ) : Fin (geomNumUsers M) → ℕ :=
  fun l ↦ 2 ^ (M - Nat.log 2 (l.1 + 1))

/-- Unfolding formula for `geometricContribs`. -/
lemma geometricContribs_def (M : ℕ) :
    geometricContribs M = fun l ↦ 2 ^ (M - Nat.log 2 (l.1 + 1)) := by
  unfold geometricContribs; rfl

/-- Pointwise evaluation of `geometricContribs`. -/
@[simp]
lemma geometricContribs_apply (M : ℕ) (l : Fin (geomNumUsers M)) :
    geometricContribs M l = 2 ^ (M - Nat.log 2 (l.1 + 1)) := by
  rw [geometricContribs_def]

/-- Every user in the geometric collection contributes at least one sample. -/
lemma geometricContribs_pos (M : ℕ) (l : Fin (geomNumUsers M)) :
    0 < geometricContribs M l := by
  rw [geometricContribs_apply]
  exact pow_pos (by norm_num) _

/-- Every user index $l < 2^{M+1} - 1$ satisfies $\lfloor \log_2(l + 1) \rfloor \le M$. -/
lemma log_succ_le_of_lt_geomNumUsers {M : ℕ} (l : Fin (geomNumUsers M)) :
    Nat.log 2 (l.1 + 1) ≤ M := by
  have hl : l.1 < 2 ^ (M + 1) - 1 := by
    simpa [geomNumUsers_def] using l.2
  have hpow_pos : 0 < 2 ^ (M + 1) := pow_pos (by norm_num) _
  have hlt : l.1 + 1 < 2 ^ (M + 1) := by omega
  have hlog : Nat.log 2 (l.1 + 1) < M + 1 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero l.1) hlt
  exact Nat.lt_succ_iff.mp hlog

/-- For each $i \in \mathrm{Fin}(M + 1)$, exactly $2^i$ users in the geometric collection
contribute $2^{M - i}$ samples. -/
theorem card_geometricContribs_eq (M : ℕ) (i : Fin (M + 1)) :
    (Finset.univ.filter fun l : Fin (geomNumUsers M) ↦
      geometricContribs M l = 2 ^ (M - i.1)).card = 2 ^ i.1 := by
  have hi : i.1 ≤ M := Nat.lt_succ_iff.mp i.2
  have hiff : ∀ l : Fin (geomNumUsers M),
      geometricContribs M l = 2 ^ (M - i.1) ↔
        2 ^ i.1 - 1 ≤ l.1 ∧ l.1 < 2 ^ (i.1 + 1) - 1 := by
    intro l
    have hlog_le : Nat.log 2 (l.1 + 1) ≤ M := log_succ_le_of_lt_geomNumUsers l
    rw [geometricContribs_apply]
    constructor
    · intro hpow
      have hexp : M - Nat.log 2 (l.1 + 1) = M - i.1 :=
        Nat.pow_right_injective (by norm_num) hpow
      have hlog : Nat.log 2 (l.1 + 1) = i.1 := by omega
      have hbounds : 2 ^ i.1 ≤ l.1 + 1 ∧ l.1 + 1 < 2 ^ (i.1 + 1) :=
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, Nat.succ_ne_zero l.1⟩)).mp hlog
      have hpow1 : 1 ≤ 2 ^ i.1 := Nat.one_le_pow i.1 2 (by norm_num)
      omega
    · rintro ⟨hle, hlt⟩
      have hpow2 : 1 ≤ 2 ^ (i.1 + 1) := Nat.one_le_pow (i.1 + 1) 2 (by norm_num)
      have hbounds : 2 ^ i.1 ≤ l.1 + 1 ∧ l.1 + 1 < 2 ^ (i.1 + 1) := by omega
      have hlog : Nat.log 2 (l.1 + 1) = i.1 :=
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, Nat.succ_ne_zero l.1⟩)).mpr hbounds
      rw [hlog]
  let S := Finset.univ.filter fun l : Fin (geomNumUsers M) ↦
    geometricContribs M l = 2 ^ (M - i.1)
  have himg : S.image Fin.val = Finset.Ico (2 ^ i.1 - 1) (2 ^ (i.1 + 1) - 1) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico, S]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact (hiff l).mp hl
    · rintro ⟨hle, hlt⟩
      have hpow_le : 2 ^ (i.1 + 1) ≤ 2 ^ (M + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hi)
      have hu : u < geomNumUsers M := by
        rw [geomNumUsers_def]
        omega
      exact ⟨⟨u, hu⟩, (hiff ⟨u, hu⟩).mpr ⟨hle, hlt⟩, rfl⟩
  have hcard_img : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm
  rw [hcard_img, himg, Nat.card_Ico]
  have hpow1 : 1 ≤ 2 ^ i.1 := Nat.one_le_pow i.1 2 (by norm_num)
  have hpow2 : 2 ^ (i.1 + 1) = 2 ^ i.1 + 2 ^ i.1 := by ring
  omega

/-- Total number of samples in the geometric collection equals $(M + 1) \cdot 2^M$. -/
theorem totalSamples_geometricContribs (M : ℕ) :
    totalSamples (geometricContribs M) = (M + 1) * 2 ^ M := by
  rw [totalSamples_def]
  have hmap : ∀ l : Fin (geomNumUsers M), l ∈ Finset.univ →
      (⟨Nat.log 2 (l.1 + 1), Nat.lt_succ_of_le (log_succ_le_of_lt_geomNumUsers l)⟩ :
        Fin (M + 1)) ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (geomNumUsers M))))
    (t := (Finset.univ : Finset (Fin (M + 1))))
    (g := fun l : Fin (geomNumUsers M) ↦
      (⟨Nat.log 2 (l.1 + 1), Nat.lt_succ_of_le (log_succ_le_of_lt_geomNumUsers l)⟩ :
        Fin (M + 1)))
    hmap (geometricContribs M)
  rw [← hfib]
  have hterm : ∀ i : Fin (M + 1),
      (∑ l ∈ Finset.univ.filter (fun l : Fin (geomNumUsers M) ↦
        (⟨Nat.log 2 (l.1 + 1), Nat.lt_succ_of_le (log_succ_le_of_lt_geomNumUsers l)⟩ :
          Fin (M + 1)) = i), geometricContribs M l) = 2 ^ M := by
    intro i
    have hi : i.1 ≤ M := Nat.lt_succ_iff.mp i.2
    have hfilt :
        Finset.univ.filter (fun l : Fin (geomNumUsers M) ↦
          (⟨Nat.log 2 (l.1 + 1), Nat.lt_succ_of_le (log_succ_le_of_lt_geomNumUsers l)⟩ :
            Fin (M + 1)) = i) =
        Finset.univ.filter (fun l : Fin (geomNumUsers M) ↦
          geometricContribs M l = 2 ^ (M - i.1)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        geometricContribs_apply]
      have hlog_le : Nat.log 2 (l.1 + 1) ≤ M := log_succ_le_of_lt_geomNumUsers l
      constructor
      · intro h
        rw [h]
      · intro h
        have hexp : M - Nat.log 2 (l.1 + 1) = M - i.1 :=
          Nat.pow_right_injective (by norm_num) h
        omega
    rw [hfilt]
    have hconst :
        (∑ l ∈ Finset.univ.filter (fun l : Fin (geomNumUsers M) ↦
          geometricContribs M l = 2 ^ (M - i.1)), geometricContribs M l) =
        ∑ _ ∈ Finset.univ.filter (fun l : Fin (geomNumUsers M) ↦
          geometricContribs M l = 2 ^ (M - i.1)), 2 ^ (M - i.1) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      exact (Finset.mem_filter.mp hl).2
    rw [hconst, Finset.sum_const, smul_eq_mul, card_geometricContribs_eq M i,
      ← pow_add, Nat.add_sub_of_le hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Maximum user contribution count in the geometric collection is $m^\star = 2^M$. -/
theorem maxContrib_geometricContribs (M : ℕ) :
    maxContrib (geometricContribs M) = 2 ^ M := by
  rw [maxContrib_def]
  apply le_antisymm
  · refine Finset.sup_le fun l _ ↦ ?_
    rw [geometricContribs_apply]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le M _)
  · have h0 : geometricContribs M 0 = 2 ^ M := by
      rw [geometricContribs_apply]
      simp
    rw [← h0]
    exact Finset.le_sup (Finset.mem_univ (0 : Fin (geomNumUsers M)))

/-- For $M = 6$, the geometric collection has $127$ users. -/
theorem geomNumUsers_six : geomNumUsers 6 = 127 := by
  rw [geomNumUsers_def]
  norm_num

/-- For $M = 6$, the geometric collection has $448$ total samples. -/
theorem totalSamples_geometricContribs_six : totalSamples (geometricContribs 6) = 448 := by
  rw [totalSamples_geometricContribs]
  norm_num

/-- For $M = 6$, the maximum user contribution in the geometric collection is $64$. -/
theorem maxContrib_geometricContribs_six : maxContrib (geometricContribs 6) = 64 := by
  rw [maxContrib_geometricContribs]
  norm_num

/-- Extreme-valued collection of user contributions: user $0$ contributes $m^\star$ samples and
the remaining $L - 1$ users contribute $1$ sample each (`experiments.tex:40-41`). -/
def extremeContribs (L mStar : ℕ) [NeZero L] : Fin L → ℕ :=
  fun l ↦ if l = 0 then mStar else 1

/-- Unfolding formula for `extremeContribs`. -/
lemma extremeContribs_def (L mStar : ℕ) [NeZero L] :
    extremeContribs L mStar = fun l ↦ if l = 0 then mStar else 1 := by
  unfold extremeContribs; rfl

/-- Pointwise evaluation of `extremeContribs`. -/
@[simp]
lemma extremeContribs_apply (L mStar : ℕ) [NeZero L] (l : Fin L) :
    extremeContribs L mStar l = if l = 0 then mStar else 1 := by
  rw [extremeContribs_def]

/-- User $0$ contributes $m^\star$ samples in `extremeContribs`. -/
lemma extremeContribs_zero (L mStar : ℕ) [NeZero L] :
    extremeContribs L mStar 0 = mStar := by
  simp

/-- Every user $l \ne 0$ contributes $1$ sample in `extremeContribs`. -/
lemma extremeContribs_of_ne_zero (L mStar : ℕ) [NeZero L] {l : Fin L} (hl : l ≠ 0) :
    extremeContribs L mStar l = 1 := by
  simp [hl]

/-- When $m^\star > 0$, every user in `extremeContribs` contributes at least one sample. -/
lemma extremeContribs_pos {L mStar : ℕ} [NeZero L] (hm : 0 < mStar) (l : Fin L) :
    0 < extremeContribs L mStar l := by
  by_cases hl : l = 0
  · subst hl; simp [hm]
  · simp [hl]

/-- Total number of samples in the extreme-valued collection is $L - 1 + m^\star$. -/
theorem totalSamples_extremeContribs (L mStar : ℕ) [NeZero L] :
    totalSamples (extremeContribs L mStar) = L - 1 + mStar := by
  rw [totalSamples_def, ← Finset.add_sum_erase Finset.univ (extremeContribs L mStar)
    (Finset.mem_univ 0), extremeContribs_zero]
  have hrest : (∑ l ∈ Finset.univ.erase (0 : Fin L), extremeContribs L mStar l) = L - 1 := by
    have hcongr : (∑ l ∈ Finset.univ.erase (0 : Fin L), extremeContribs L mStar l) =
        ∑ _ ∈ Finset.univ.erase (0 : Fin L), 1 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      exact extremeContribs_of_ne_zero L mStar (Finset.ne_of_mem_erase hl)
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin L)), Finset.card_fin]
  rw [hrest, add_comm]

/-- Maximum user contribution count in `extremeContribs` is $m^\star$ when $m^\star \ge 1$. -/
theorem maxContrib_extremeContribs {L mStar : ℕ} [NeZero L] (hm : 1 ≤ mStar) :
    maxContrib (extremeContribs L mStar) = mStar := by
  rw [maxContrib_def]
  apply le_antisymm
  · refine Finset.sup_le fun l _ ↦ ?_
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl, hm]
  · rw [← extremeContribs_zero L mStar]
    exact Finset.le_sup (Finset.mem_univ (0 : Fin L))

/-- For $L = 101$ and $m^\star = 10$, the extreme-valued collection has $110$ total samples. -/
theorem extremeContribs_101_10_total : totalSamples (extremeContribs 101 10) = 110 := by
  rw [totalSamples_extremeContribs]

/-- For $L = 101$ and $m^\star = 10$, the maximum user contribution is $10$. -/
theorem extremeContribs_101_10_max : maxContrib (extremeContribs 101 10) = 10 := by
  exact maxContrib_extremeContribs (by norm_num)

/-! ### Synthetic sample distributions and average-case error -/

/-- The uniform distribution $\mathrm{Unif}((0, U])$ on $\mathbb{R}$ (`experiments.tex:46`,
`prelim.tex:11`), modeled as Lebesgue measure conditioned on $(0, U]$. -/
noncomputable def uniformIocMeasure (U : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioc 0 U)

/-- Unfolding formula for `uniformIocMeasure`. -/
lemma uniformIocMeasure_def (U : ℝ) :
    uniformIocMeasure U = ProbabilityTheory.cond volume (Set.Ioc 0 U) := by
  unfold uniformIocMeasure; rfl

/-- For $U > 0$, `uniformIocMeasure U` is a probability measure. -/
theorem isProbabilityMeasure_uniformIocMeasure {U : ℝ} (hU : 0 < U) :
    IsProbabilityMeasure (uniformIocMeasure U) := by
  rw [uniformIocMeasure_def]
  have hvol : volume (Set.Ioc 0 U) = ENNReal.ofReal U := by
    rw [Real.volume_Ioc, sub_zero]
  have hne0 : volume (Set.Ioc 0 U) ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.mpr hU).ne'
  have hnetop : volume (Set.Ioc 0 U) ≠ ∞ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite hne0 hnetop

/-- For $U > 0$, `uniformIocMeasure U` assigns mass $1$ to $(0, U]$. -/
theorem uniformIocMeasure_Ioc_eq_one {U : ℝ} (hU : 0 < U) :
    uniformIocMeasure U (Set.Ioc 0 U) = 1 := by
  rw [uniformIocMeasure_def]
  have hvol : volume (Set.Ioc 0 U) = ENNReal.ofReal U := by
    rw [Real.volume_Ioc, sub_zero]
  have hne0 : volume (Set.Ioc 0 U) ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.mpr hU).ne'
  have hnetop : volume (Set.Ioc 0 U) ≠ ∞ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  exact ProbabilityTheory.cond_apply_self hne0 hnetop

/-- `uniformIocMeasure U` assigns mass $0$ to $(0, U]^c$. -/
theorem uniformIocMeasure_compl_Ioc_eq_zero (U : ℝ) :
    uniformIocMeasure U (Set.Ioc 0 U)ᶜ = 0 := by
  rw [uniformIocMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc, Set.inter_compl_self,
    measure_empty, mul_zero]

/-- The projected / rejection-sampled Gaussian distribution (`experiments.tex:47`, `prelim.tex:11`),
modeled as $\mathcal{N}(U/2, U/4)$ conditioned to lie in $(0, U]$. -/
noncomputable def projectedGaussianMeasure (U : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (ProbabilityTheory.gaussianReal (U / 2) (Real.toNNReal (U / 4)))
    (Set.Ioc 0 U)

/-- Unfolding formula for `projectedGaussianMeasure`. -/
lemma projectedGaussianMeasure_def (U : ℝ) :
    projectedGaussianMeasure U =
      ProbabilityTheory.cond (ProbabilityTheory.gaussianReal (U / 2) (Real.toNNReal (U / 4)))
        (Set.Ioc 0 U) := by
  unfold projectedGaussianMeasure; rfl

/-- For $U > 0$, `projectedGaussianMeasure U` is a probability measure. -/
theorem isProbabilityMeasure_projectedGaussianMeasure {U : ℝ} (hU : 0 < U) :
    IsProbabilityMeasure (projectedGaussianMeasure U) := by
  rw [projectedGaussianMeasure_def]
  have hv : Real.toNNReal (U / 4) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by linarith)).ne'
  have hvol0 : volume (Set.Ioc 0 U) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hU).ne'
  have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous' (U / 2) hv
  have hne0 : ProbabilityTheory.gaussianReal (U / 2) (Real.toNNReal (U / 4)) (Set.Ioc 0 U) ≠ 0 :=
    fun h0 ↦ hvol0 (hac h0)
  exact ProbabilityTheory.cond_isProbabilityMeasure hne0

/-- For $U > 0$, `projectedGaussianMeasure U` assigns mass $1$ to $(0, U]$. -/
theorem projectedGaussianMeasure_Ioc_eq_one {U : ℝ} (hU : 0 < U) :
    projectedGaussianMeasure U (Set.Ioc 0 U) = 1 := by
  rw [projectedGaussianMeasure_def]
  have hv : Real.toNNReal (U / 4) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by linarith)).ne'
  have hvol0 : volume (Set.Ioc 0 U) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hU).ne'
  have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous' (U / 2) hv
  have hne0 : ProbabilityTheory.gaussianReal (U / 2) (Real.toNNReal (U / 4)) (Set.Ioc 0 U) ≠ 0 :=
    fun h0 ↦ hvol0 (hac h0)
  exact ProbabilityTheory.cond_apply_self hne0 (measure_ne_top _ _)

/-- `projectedGaussianMeasure U` assigns mass $0$ to $(0, U]^c$. -/
theorem projectedGaussianMeasure_compl_Ioc_eq_zero (U : ℝ) :
    projectedGaussianMeasure U (Set.Ioc 0 U)ᶜ = 0 := by
  rw [projectedGaussianMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
    Set.inter_compl_self, measure_empty, mul_zero]

/-- Product i.i.d. measure on `Dataset L d m` with sample distribution `ν`. -/
noncomputable def iidDatasetMeasure {L d : ℕ} (m : Fin L → ℕ) (ν : Measure (Fin d → ℝ)) :
    Measure (Dataset L d m) :=
  Measure.pi fun l ↦ Measure.pi fun _ : Fin (m l) ↦ ν

/-- Unfolding formula for `iidDatasetMeasure`. -/
lemma iidDatasetMeasure_def {L d : ℕ} (m : Fin L → ℕ) (ν : Measure (Fin d → ℝ)) :
    iidDatasetMeasure m ν = Measure.pi fun l ↦ Measure.pi fun _ : Fin (m l) ↦ ν := by
  unfold iidDatasetMeasure; rfl

/-- If `ν` is a probability measure on $\mathbb{R}^d$, then `iidDatasetMeasure m ν` is a
probability measure on `Dataset L d m`. -/
theorem isProbabilityMeasure_iidDatasetMeasure {L d : ℕ} (m : Fin L → ℕ)
    (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (iidDatasetMeasure m ν) := by
  rw [iidDatasetMeasure_def]
  infer_instance

/-- Lifting a scalar probability measure on $\mathbb{R}$ to a measure on `Fin 1 → ℝ`. -/
noncomputable def scalarSampleMeasure (μ : Measure ℝ) : Measure (Fin 1 → ℝ) :=
  Measure.pi fun _ : Fin 1 ↦ μ

/-- Unfolding formula for `scalarSampleMeasure`. -/
lemma scalarSampleMeasure_def (μ : Measure ℝ) :
    scalarSampleMeasure μ = Measure.pi fun _ : Fin 1 ↦ μ := by
  unfold scalarSampleMeasure; rfl

/-- If `μ` is a probability measure on $\mathbb{R}$, then `scalarSampleMeasure μ` is a probability
measure on `Fin 1 → ℝ`. -/
theorem isProbabilityMeasure_scalarSampleMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (scalarSampleMeasure μ) := by
  rw [scalarSampleMeasure_def]
  infer_instance

/-- I.i.d. dataset measure on `Dataset L 1 m` induced by a scalar distribution `μ`. -/
noncomputable def iidScalarDatasetMeasure {L : ℕ} (m : Fin L → ℕ) (μ : Measure ℝ) :
    Measure (Dataset L 1 m) :=
  iidDatasetMeasure m (scalarSampleMeasure μ)

/-- Unfolding formula for `iidScalarDatasetMeasure`. -/
lemma iidScalarDatasetMeasure_def {L : ℕ} (m : Fin L → ℕ) (μ : Measure ℝ) :
    iidScalarDatasetMeasure m μ = iidDatasetMeasure m (scalarSampleMeasure μ) := by
  unfold iidScalarDatasetMeasure; rfl

/-- If `μ` is a probability measure on $\mathbb{R}$, then `iidScalarDatasetMeasure m μ` is a
probability measure on `Dataset L 1 m`. -/
theorem isProbabilityMeasure_iidScalarDatasetMeasure {L : ℕ} (m : Fin L → ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidScalarDatasetMeasure m μ) := by
  rw [iidScalarDatasetMeasure_def]
  have _ : IsProbabilityMeasure (scalarSampleMeasure μ) :=
    isProbabilityMeasure_scalarSampleMeasure μ
  exact isProbabilityMeasure_iidDatasetMeasure m (scalarSampleMeasure μ)

/-- Any scalar probability measure assigning mass $1$ to $(0, U]$ induces an i.i.d. dataset
measure assigning mass $1$ to `ValidDataset L 1 m U`. -/
theorem iidScalarDatasetMeasure_validDataset_eq_one {L : ℕ} (m : Fin L → ℕ) {U : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Ioc 0 U) = 1) :
    iidScalarDatasetMeasure m μ (ValidDataset L 1 m U) = 1 := by
  have _ : IsProbabilityMeasure (scalarSampleMeasure μ) :=
    isProbabilityMeasure_scalarSampleMeasure μ
  have _ : IsProbabilityMeasure (iidScalarDatasetMeasure m μ) :=
    isProbabilityMeasure_iidScalarDatasetMeasure m μ
  have hsub_rect :
      (Set.univ.pi fun _ : Fin L ↦ Set.univ.pi fun _ : Fin (m _) ↦
        Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc 0 U) ⊆ ValidDataset L 1 m U := by
    intro D hD
    rw [mem_validDataset_iff]
    intro l j
    rw [mem_simplex_iff]
    have hmem : D l j ∈ Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc 0 U := hD l (Set.mem_univ l) j
      (Set.mem_univ j)
    have h0 := hmem 0 (Set.mem_univ 0)
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i; exact h0.1.le
    · simp [h0.2]
  have hrect_one :
      iidScalarDatasetMeasure m μ
        (Set.univ.pi fun l : Fin L ↦ Set.univ.pi fun _ : Fin (m l) ↦
          Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc 0 U) = 1 := by
    rw [iidScalarDatasetMeasure_def, iidDatasetMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun l _ ↦ ?_
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [scalarSampleMeasure_def, Measure.pi_pi]
    simp [hμ]
  exact le_antisymm prob_le_one (hrect_one ▸ measure_mono hsub_rect)

/-- For $U > 0$, `iidScalarDatasetMeasure m (uniformIocMeasure U)` assigns mass $1$ to
`ValidDataset L 1 m U`. -/
theorem iidScalarDatasetMeasure_uniform_validDataset_eq_one {L : ℕ} (m : Fin L → ℕ) {U : ℝ}
    (hU : 0 < U) :
    iidScalarDatasetMeasure m (uniformIocMeasure U) (ValidDataset L 1 m U) = 1 := by
  have _ : IsProbabilityMeasure (uniformIocMeasure U) :=
    isProbabilityMeasure_uniformIocMeasure hU
  exact iidScalarDatasetMeasure_validDataset_eq_one m (uniformIocMeasure_Ioc_eq_one hU)

/-- For $U > 0$, `iidScalarDatasetMeasure m (projectedGaussianMeasure U)` assigns mass $1$ to
`ValidDataset L 1 m U`. -/
theorem iidScalarDatasetMeasure_projectedGaussian_validDataset_eq_one {L : ℕ} (m : Fin L → ℕ)
    {U : ℝ} (hU : 0 < U) :
    iidScalarDatasetMeasure m (projectedGaussianMeasure U) (ValidDataset L 1 m U) = 1 := by
  have _ : IsProbabilityMeasure (projectedGaussianMeasure U) :=
    isProbabilityMeasure_projectedGaussianMeasure hU
  exact iidScalarDatasetMeasure_validDataset_eq_one m (projectedGaussianMeasure_Ioc_eq_one hU)

/-- Average-case $\ell_1$-estimation error
$\mathbb{E}_{\mathcal{D} \sim \rho, Y \sim M(\mathcal{D})}[\lVert f(\mathcal{D}) - Y\rVert_1]$
of a randomized mechanism `M` on a dataset distribution `ρ` (`experiments.tex:87-91`). -/
noncomputable def averageCaseError {L d : ℕ} {m : Fin L → ℕ} (ρ : Measure (Dataset L d m))
    (M : Dataset L d m → Measure (Fin d → ℝ)) : ℝ :=
  ∫ D, ∫ y, l1Norm (sampleMean m D - y) ∂(M D) ∂ρ

/-- Unfolding formula for `averageCaseError`. -/
lemma averageCaseError_def {L d : ℕ} {m : Fin L → ℕ} (ρ : Measure (Dataset L d m))
    (M : Dataset L d m → Measure (Fin d → ℝ)) :
    averageCaseError ρ M = ∫ D, ∫ y, l1Norm (sampleMean m D - y) ∂(M D) ∂ρ := by
  unfold averageCaseError; rfl

/-! ### Comparison mechanism 1: Vanilla Laplace mechanism -/

private lemma userLevelSensitivity_congr_on {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {g₁ g₂ : Dataset L d m → (Fin d → ℝ)}
    (h : ∀ D ∈ ValidDataset L d m U, g₁ D = g₂ D) :
    userLevelSensitivity U g₁ = userLevelSensitivity U g₂ := by
  rw [userLevelSensitivity_def, userLevelSensitivity_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    exact ⟨D₁, hD₁, D₂, hD₂, hNbr, by rw [h D₁ hD₁, h D₂ hD₂]⟩
  · rintro ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    exact ⟨D₁, hD₁, D₂, hD₂, hNbr, by rw [h D₁ hD₁, h D₂ hD₂]⟩

private lemma bddAbove_sensitivity_congr_on {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {g₁ g₂ : Dataset L d m → (Fin d → ℝ)}
    (h : ∀ D ∈ ValidDataset L d m U, g₁ D = g₂ D)
    (hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g₁ D₁ - g₁ D₂)}) :
    BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g₂ D₁ - g₂ D₂)} := by
  have hset :
      {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g₁ D₁ - g₁ D₂)} =
      {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g₂ D₁ - g₂ D₂)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      exact ⟨D₁, hD₁, D₂, hD₂, hNbr, by rw [h D₁ hD₁, h D₂ hD₂]⟩
    · rintro ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      exact ⟨D₁, hD₁, D₂, hD₂, hNbr, by rw [h D₁ hD₁, h D₂ hD₂]⟩
  rwa [← hset]

private lemma biasError_congr_on {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {g₁ g₂ : Dataset L d m → (Fin d → ℝ)}
    (h : ∀ D ∈ ValidDataset L d m U, g₁ D = g₂ D) :
    biasError U g₁ = biasError U g₂ := by
  rw [biasError_def, biasError_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D, hD, by rw [h D hD]⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D, hD, by rw [h D hD]⟩

/-- Full-simplex clipping parameters $a_j^{(\ell)} = 0$, $b_j^{(\ell)} = U$. -/
def fullClippingParams {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) :
    ClippingParams L m U where
  a := fun _ _ ↦ 0
  b := fun _ _ ↦ U
  a_nonneg := fun _ _ ↦ le_rfl
  a_le_b := fun _ _ ↦ hU
  b_le_U := fun _ _ ↦ le_rfl

/-- On any valid dataset in `ValidDataset L d m U`, clipping with $a = 0, b = U$ leaves the
sample mean unchanged. -/
lemma clippedMeanEstimator_fullClippingParams_eq_sampleMean {L d : ℕ} [NeZero d]
    {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U) {D : Dataset L d m}
    (hD : D ∈ ValidDataset L d m U) :
    clippedMeanEstimator (d := d) (fullClippingParams m hU) D = sampleMean m D := by
  rw [mem_validDataset_iff] at hD
  rw [clippedMeanEstimator_def, sampleMean_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change canonicalAnnulusProj 0 U (D l j) = D l j
  have hx : D l j ∈ simplex d U := hD l j
  have hnonneg : ¬ l1Norm (D l j) < 0 := not_lt.mpr (l1Norm_nonneg (D l j))
  have hle : l1Norm (D l j) ≤ U := l1Norm_le_of_mem_simplex hx
  rw [canonicalAnnulusProj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnonneg h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]

private lemma sup_mul_const_eq {L : ℕ} [NeZero L] (m : Fin L → ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦ (m l : ℝ) * c) =
      (maxContrib m : ℝ) * c := by
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
  have hmax : maxContrib m = m l₀ := by
    rw [maxContrib_def]
    apply le_antisymm
    · exact Finset.sup_le fun l _ ↦ hl₀ ▸ Finset.le_sup' m (Finset.mem_univ l)
    · exact Finset.le_sup (Finset.mem_univ l₀)
  rw [hmax]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun l _ ↦ ?_
    have hle : (m l : ℝ) ≤ (m l₀ : ℝ) := by
      exact_mod_cast (hl₀ ▸ Finset.le_sup' m (Finset.mem_univ l) : m l ≤ m l₀)
    exact mul_le_mul_of_nonneg_right hle hc
  · exact Finset.le_sup' (fun l : Fin L ↦ (m l : ℝ) * c) (Finset.mem_univ l₀)

/-- Exact user-level sensitivity of `sampleMean` in dimension $d = 1$:
$\Delta_f = \frac{U m^\star}{\sum_{\ell'} m_{\ell'}}$. -/
theorem userLevelSensitivity_sampleMean_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U) :
    userLevelSensitivity U (sampleMean (d := 1) m) =
      U * (maxContrib m : ℝ) / (totalSamples m : ℝ) := by
  have heq : ∀ D ∈ ValidDataset L 1 m U,
      clippedMeanEstimator (d := 1) (fullClippingParams m hU.le) D = sampleMean m D :=
    fun _ hD ↦ clippedMeanEstimator_fullClippingParams_eq_sampleMean hU.le hD
  rw [← userLevelSensitivity_congr_on heq,
    userLevelSensitivity_clippedMeanEstimator_dim_one hm hU (fullClippingParams m hU.le)]
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), ((fullClippingParams m hU.le).b l j -
          (fullClippingParams m hU.le).a l j)) = U * (maxContrib m : ℝ) := by
    have hsum : ∀ l : Fin L,
        (∑ j : Fin (m l), ((fullClippingParams m hU.le).b l j -
          (fullClippingParams m hU.le).a l j)) = (m l : ℝ) * U := by
      intro l
      change ∑ _ : Fin (m l), (U - 0) = (m l : ℝ) * U
      simp
    simp_rw [hsum, sup_mul_const_eq m hU.le, mul_comm]
  rw [hsup]

/-- Exact user-level sensitivity of `sampleMean` in dimension $d \ge 2$:
$\Delta_f = \frac{2 U m^\star}{\sum_{\ell'} m_{\ell'}}$, attained when adjacent user tuples lie at
distinct vertices $U \mathbf{e}_1$ and $U \mathbf{e}_d$ of $\Delta_U$. -/
theorem userLevelSensitivity_sampleMean_of_two_le {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U) :
    userLevelSensitivity U (sampleMean (d := d) m) =
      (2 * U * (maxContrib m : ℝ)) / (totalSamples m : ℝ) := by
  have heq : ∀ D ∈ ValidDataset L d m U,
      clippedMeanEstimator (d := d) (fullClippingParams m hU.le) D = sampleMean m D :=
    fun _ hD ↦ clippedMeanEstimator_fullClippingParams_eq_sampleMean hU.le hD
  rw [← userLevelSensitivity_congr_on heq,
    userLevelSensitivity_clippedMeanEstimator_of_two_le hd hm hU (fullClippingParams m hU.le)]
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (fullClippingParams m hU.le).b l j) = U * (maxContrib m : ℝ) := by
    have hsum : ∀ l : Fin L,
        (∑ j : Fin (m l), (fullClippingParams m hU.le).b l j) = (m l : ℝ) * U := by
      intro l
      change ∑ _ : Fin (m l), U = (m l : ℝ) * U
      simp
    simp_rw [hsum, sup_mul_const_eq m hU.le, mul_comm]
  rw [hsup, mul_assoc]

/-- The vanilla Laplace mechanism $M_{\mathrm{Lap}}(\mathcal{D}) = f(\mathcal{D}) + \mathbf{Z}_1$
with $\mathbf{Z}_1 \sim \mathrm{Lap}(\Delta_f / \varepsilon)^{\otimes d}$ (`experiments.tex:77`). -/
noncomputable def vanillaLaplaceMechanism {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (D : Dataset L d m) : Measure (Fin d → ℝ) :=
  laplaceDPMechanism U ε (sampleMean m) D

/-- Unfolding formula for `vanillaLaplaceMechanism`. -/
lemma vanillaLaplaceMechanism_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ) (D : Dataset L d m) :
    vanillaLaplaceMechanism U ε D = laplaceDPMechanism U ε (sampleMean m) D := by
  unfold vanillaLaplaceMechanism; rfl

private lemma userLevelSensitivity_sampleMean_pos {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U) :
    0 < userLevelSensitivity U (sampleMean (d := d) m) := by
  have hm0 : 0 < maxContrib m := lt_of_lt_of_le (hm 0) (le_maxContrib m 0)
  have htot : (0 : ℝ) < (totalSamples m : ℝ) := Nat.cast_pos.mpr (totalSamples_pos hm)
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos d)) with hd1 | hd2
  · have hd1' : d = 1 := hd1.symm
    subst hd1'
    rw [userLevelSensitivity_sampleMean_dim_one hm hU]
    exact div_pos (mul_pos hU (Nat.cast_pos.mpr hm0)) htot
  · rw [userLevelSensitivity_sampleMean_of_two_le (Nat.succ_le_of_lt hd2) hm hU]
    exact div_pos (mul_pos (mul_pos (by norm_num) hU) (Nat.cast_pos.mpr hm0)) htot

/-- `vanillaLaplaceMechanism U ε D` is always a probability measure on $\mathbb{R}^d$. -/
theorem isProbabilityMeasure_vanillaLaplaceMechanism {L d : ℕ} {m : Fin L → ℕ}
    (U ε : ℝ) (D : Dataset L d m) :
    IsProbabilityMeasure (vanillaLaplaceMechanism U ε D) :=
  isProbabilityMeasure_laplaceDPMechanism U ε (sampleMean m) D

/-- For any $d \ge 1$, $U \ge 0$, and $\varepsilon > 0$, `vanillaLaplaceMechanism` is
user-level $\varepsilon$-differentially private. -/
theorem isUserLevelDP_vanillaLaplaceMechanism {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) :
    IsUserLevelDP U (vanillaLaplaceMechanism (L := L) (d := d) (m := m) U ε) ε := by
  have heq : ∀ D ∈ ValidDataset L d m U,
      clippedMeanEstimator (d := d) (fullClippingParams m hU) D = sampleMean m D :=
    fun _ hD ↦ clippedMeanEstimator_fullClippingParams_eq_sampleMean hU hD
  have hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (sampleMean m D₁ - sampleMean m D₂)} := by
    refine bddAbove_sensitivity_congr_on heq ?_
    rw [clippedMeanEstimator_eq_with]
    exact bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le (fullClippingParams m hU)
      (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj
        ((fullClippingParams m hU).a_nonneg l j) ((fullClippingParams m hU).a_le_b l j) hx)
  rw [show (vanillaLaplaceMechanism (d := d) U ε) = laplaceDPMechanism U ε (sampleMean m) from
    funext fun D ↦ vanillaLaplaceMechanism_def U ε D]
  exact isUserLevelDP_laplaceDPMechanism hBdd hε

/-- Exact Laplace noise error of `sampleMean` in dimension $d = 1$:
$\eta^{(1)}(f) = \frac{U m^\star}{\varepsilon \sum_{\ell'} m_{\ell'}}$. -/
theorem noiseError_sampleMean_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    noiseError U ε (sampleMean (d := 1) m) =
      U * (maxContrib m : ℝ) / (ε * (totalSamples m : ℝ)) := by
  have hsens := userLevelSensitivity_sampleMean_dim_one hm hU
  have hpos := userLevelSensitivity_sampleMean_pos (d := 1) hm hU
  rw [noiseError_eq hpos.le hε, hsens, Nat.cast_one, one_mul, div_div,
    mul_comm (totalSamples m : ℝ) ε]

/-- The unclipped sample mean has zero worst-case bias error. -/
theorem biasError_sampleMean {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U) :
    biasError U (sampleMean (d := d) m) = 0 := by
  rw [biasError_def]
  have himg : ((fun D : Dataset L d m ↦ l1Norm (sampleMean m D - sampleMean m D)) ''
      ValidDataset L d m U) = {0} := by
    ext r
    simp only [sub_self, l1Norm_zero, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, zero_mem_validDataset hU, rfl⟩
  rw [himg, csSup_singleton]

/-- Exact worst-case error of `sampleMean` in dimension $d = 1$:
$E_f^{(1)} = \frac{U m^\star}{\varepsilon \sum_{\ell'} m_{\ell'}}$. -/
theorem worstCaseError_sampleMean_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    worstCaseError U ε (sampleMean (d := 1) m) =
      U * (maxContrib m : ℝ) / (ε * (totalSamples m : ℝ)) := by
  rw [worstCaseError_def, biasError_sampleMean hU.le, zero_add,
    noiseError_sampleMean_dim_one hm hU hε]

/-- In dimension $d = 1$, for ANY probability distribution `ρ` over `Dataset L 1 m`, the
average-case error of `vanillaLaplaceMechanism` equals $\mathbb{E}[|Z_1|] =
\frac{U m^\star}{\varepsilon \sum_{\ell'} m_{\ell'}}$ (`experiments.tex:88`). -/
theorem averageCaseError_vanillaLaplaceMechanism_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (ρ : Measure (Dataset L 1 m)) [IsProbabilityMeasure ρ] :
    averageCaseError ρ (vanillaLaplaceMechanism U ε) =
      U * (maxContrib m : ℝ) / (ε * (totalSamples m : ℝ)) := by
  let b : ℝ := userLevelSensitivity U (sampleMean (d := 1) m) / ε
  have hinner : ∀ D : Dataset L 1 m,
      (∫ y : Fin 1 → ℝ, l1Norm (sampleMean m D - y) ∂vanillaLaplaceMechanism U ε D) =
        U * (maxContrib m : ℝ) / (ε * (totalSamples m : ℝ)) := by
    intro D
    rw [vanillaLaplaceMechanism_def, laplaceDPMechanism_def,
      show userLevelSensitivity U (sampleMean (d := 1) m) / ε = b from rfl,
      ← zero_add (sampleMean m D),
      ← laplaceVecMeasure_map_add_const 0 (sampleMean m D) b, zero_add]
    have hcont : Continuous fun y : Fin 1 → ℝ ↦ l1Norm (sampleMean m D - y) := by
      simp_rw [l1Norm_def]
      fun_prop
    rw [integral_map_of_stronglyMeasurable (by fun_prop) hcont.stronglyMeasurable]
    have hnorm : (fun z : Fin 1 → ℝ ↦ l1Norm (sampleMean m D - (z + sampleMean m D))) =
        l1Norm := by
      ext z
      have hsub : sampleMean m D - (z + sampleMean m D) = -z := by
        ext i; simp [sub_eq_add_neg, add_comm, add_left_comm]
      rw [hsub, l1Norm_neg]
    rw [hnorm, ← noiseError_def U ε (sampleMean (d := 1) m),
      noiseError_sampleMean_dim_one hm hU hε]
  rw [averageCaseError_def]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

end Papers.arxiv_2502_04749
