/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita Geleta, Daniel Mas Montserrat,
   Alexander G. Ioannidis, "A Tsallis-Entropy Lens on Genetic Variation", arXiv:2511.03063 (v2),
   https://arxiv.org/abs/2511.03063, DOI: https://doi.org/10.1109/ICASSP55912.2026.11461540.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis

/-!
# Biallelic Heterozygosity, Shannon Entropy, and Tsallis $q$-Entropy

Canonical biallelic diversity functions for a Bernoulli allele distribution $\mathrm{Bern}(p)$
(`ProbabilityTheory.binaryPrior p`) with allele frequency $p \in [0, 1]$: expected heterozygosity
$H_e(p) = 2p(1 - p)$, Shannon entropy $H(\mathrm{Bern}(p))$, and Tsallis entropy
$S_q(\mathrm{Bern}(p))$ of order $q > 0$, together with the l'Hôpital limit
$\lim_{q \to 1} S_q(\mathrm{Bern}(p)) = H(\mathrm{Bern}(p))$, the quadratic identity
$S_2(\mathrm{Bern}(p)) = H_e(p)$, non-negativity, boundary vanishing, symmetry, and
(strict) concavity on $[0, 1]$ for all $q > 0$.

## Main declarations

- `binaryHeterozygosity`, `binaryHeterozygosity_eq_one_sub_sq`,
  `binaryHeterozygosity_nonneg`, `binaryHeterozygosity_pos_iff`.
- `binaryShannonEntropy`, `binaryShannonEntropy_eq_neg_log`,
  `binaryShannonEntropy_nonneg`, `binaryShannonEntropy_eq_zero_iff`.
- `binaryTsallisEntropy`, `binaryTsallisEntropy_one`, `binaryTsallisEntropy_of_ne_one`,
  `binaryTsallisEntropy_two`, `binaryTsallisEntropy_nonneg`,
  `binaryTsallisEntropy_eq_zero_iff`, `tendsto_binaryTsallisEntropy_one`,
  `strictConcaveOn_binaryTsallisEntropy`, `concaveOn_binaryTsallisEntropy`.

## Source correspondence

In `IEEE-conference-template-062824.tex` (`arXiv:2511.03063v2`):
- Eq. (1): `binaryHeterozygosity`,
  `binaryHeterozygosity_eq_one_sub_sq`, `binaryHeterozygosity_symm`,
  `binaryHeterozygosity_nonneg`, `binaryHeterozygosity_pos_iff`,
  `binaryHeterozygosity_le_half`.
- Eq. (3): `binaryShannonEntropy`, `binaryShannonEntropy_def`,
  `binaryShannonEntropy_eq_neg_log`, `binaryShannonEntropy_symm`,
  `binaryShannonEntropy_nonneg`, `binaryShannonEntropy_eq_zero_iff`.
- Section 3.1 (Tsallis $q$-entropy for $\mathrm{Bern}(p)$ and limit $q \to 1$):
  `binaryTsallisEntropy`, `binaryTsallisEntropy_def`, `binaryTsallisEntropy_one`,
  `binaryTsallisEntropy_of_ne_one`, `binaryTsallisEntropy_symm`,
  `binaryTsallisEntropy_zero_right`, `binaryTsallisEntropy_one_right`,
  `tendsto_binaryTsallisEntropy_one`, `continuousAt_binaryTsallisEntropy_one`.
- Section 3.3 (concavity of $S_q$ for $q > 0$ and reduction $S_2(\mathrm{Bern}(p)) = H_e(p)$):
  `binaryTsallisEntropy_two`, `strictConcaveOn_binaryTsallisEntropy`,
  `concaveOn_binaryTsallisEntropy`, `binaryTsallisEntropy_nonneg`,
  `binaryTsallisEntropy_eq_zero_iff`, `binaryTsallisEntropy_pos_iff`.
-/

public section

noncomputable section

open scoped Topology
open Filter InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_03063

/-! ### 1. Expected heterozygosity -/

/-- Expected biallelic heterozygosity $H_e(p) = 2p(1 - p)$ for allele frequency $p$. -/
@[nolint defsWithUnderscore]
def binaryHeterozygosity (p : ℝ) : ℝ := 2 * p * (1 - p)

/-- Definitional unfolding of `binaryHeterozygosity`. -/
lemma binaryHeterozygosity_def (p : ℝ) : binaryHeterozygosity p = 2 * p * (1 - p) := by rfl

/-- Polynomial identity $H_e(p) = 1 - p^2 - (1 - p)^2$ from Eq. (1). -/
theorem binaryHeterozygosity_eq_one_sub_sq (p : ℝ) :
    binaryHeterozygosity p = 1 - p ^ 2 - (1 - p) ^ 2 := by
  rw [binaryHeterozygosity_def]; ring

/-- Allele-relabeling symmetry $H_e(1 - p) = H_e(p)$. -/
@[simp, grind =] theorem binaryHeterozygosity_symm (p : ℝ) :
    binaryHeterozygosity (1 - p) = binaryHeterozygosity p := by
  rw [binaryHeterozygosity_def, binaryHeterozygosity_def]; ring

@[simp, grind =] theorem binaryHeterozygosity_zero : binaryHeterozygosity 0 = 0 := by
  rw [binaryHeterozygosity_def]; ring

@[simp, grind =] theorem binaryHeterozygosity_one : binaryHeterozygosity 1 = 0 := by
  rw [binaryHeterozygosity_def]; ring

/-- Expected heterozygosity is non-negative for every $p \in [0, 1]$. -/
theorem binaryHeterozygosity_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryHeterozygosity p := by
  rw [binaryHeterozygosity_def]
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For $p \in [0, 1]$, $H_e(p) > 0$ if and only if $0 < p$ and $p < 1$. -/
theorem binaryHeterozygosity_pos_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < binaryHeterozygosity p ↔ 0 < p ∧ p < 1 := by
  rw [binaryHeterozygosity_def]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hpz : p = 0 := le_antisymm (not_lt.mp hle) hp0
      simp [hpz] at h
    · by_contra hge
      have hpo : p = 1 := le_antisymm hp1 (not_lt.mp hge)
      simp [hpo] at h
  · rintro ⟨hp, hp'⟩
    have h1 : 0 < 1 - p := sub_pos.mpr hp'
    positivity

/-- Expected heterozygosity is bounded above by $1/2$ for all $p \in \mathbb{R}$. -/
theorem binaryHeterozygosity_le_half (p : ℝ) : binaryHeterozygosity p ≤ 1 / 2 := by
  rw [binaryHeterozygosity_def]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-! ### 2. Biallelic Shannon entropy -/

/-- Natural-base Shannon entropy $H(\mathrm{Bern}(p))$ of a biallelic locus with allele frequency
$p$, defined via `InformationTheory.finiteShannonEntropy` on `ProbabilityTheory.binaryPrior p`. -/
@[nolint defsWithUnderscore]
def binaryShannonEntropy (p : ℝ) : ℝ := finiteShannonEntropy (binaryPrior p)

/-- Definitional unfolding of `binaryShannonEntropy`. -/
lemma binaryShannonEntropy_def (p : ℝ) :
    binaryShannonEntropy p = finiteShannonEntropy (binaryPrior p) := by rfl

/-- Explicit logarithmic formula $H(\mathrm{Bern}(p)) = -p \log p - (1 - p) \log(1 - p)$. -/
theorem binaryShannonEntropy_eq_neg_log (p : ℝ) :
    binaryShannonEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [binaryShannonEntropy_def, finiteShannonEntropy_def, Fin.sum_univ_two,
    binaryPrior_zero, binaryPrior_one]
  ring

private lemma binaryPrior_one_sub_eq_comp (p : ℝ) :
    binaryPrior (1 - p) = binaryPrior p ∘ Equiv.swap (0 : Fin 2) 1 := by
  ext i
  fin_cases i
  · simp [binaryPrior_zero, binaryPrior_one]
  · change binaryPrior (1 - p) 1 = binaryPrior p 0
    simp [binaryPrior_zero, binaryPrior_one]

/-- Allele-relabeling symmetry $H(\mathrm{Bern}(1 - p)) = H(\mathrm{Bern}(p))$. -/
@[simp, grind =] theorem binaryShannonEntropy_symm (p : ℝ) :
    binaryShannonEntropy (1 - p) = binaryShannonEntropy p := by
  rw [binaryShannonEntropy_def, binaryPrior_one_sub_eq_comp,
    finiteShannonEntropy_comp_equiv, ← binaryShannonEntropy_def]

@[simp, grind =] theorem binaryShannonEntropy_zero : binaryShannonEntropy 0 = 0 := by
  rw [binaryShannonEntropy_eq_neg_log]; simp

@[simp, grind =] theorem binaryShannonEntropy_one : binaryShannonEntropy 1 = 0 := by
  rw [binaryShannonEntropy_eq_neg_log]; simp

/-- Biallelic Shannon entropy is non-negative for every $p \in [0, 1]$. -/
theorem binaryShannonEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryShannonEntropy p :=
  finiteShannonEntropy_nonneg (isProbDist_binaryPrior hp0 hp1)

/-- For $p \in [0, 1]$, $H(\mathrm{Bern}(p)) = 0$ if and only if $p = 0$ or $p = 1$. -/
theorem binaryShannonEntropy_eq_zero_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryShannonEntropy p = 0 ↔ p = 0 ∨ p = 1 := by
  constructor
  · intro h
    rw [binaryShannonEntropy_def,
      (isProbDist_binaryPrior hp0 hp1).finiteShannonEntropy_eq_pmfShannonEntropyReal,
      pmfShannonEntropyReal_eq_zero_iff] at h
    rcases h with ⟨a, ha⟩
    have h0 := congrArg (fun f : PMF (Fin 2) ↦ (f 0).toReal) ha
    rw [(isProbDist_binaryPrior hp0 hp1).toReal_toPMF_apply, binaryPrior_zero] at h0
    fin_cases a
    · right; simpa using h0
    · left; simpa using h0
  · rintro (rfl | rfl)
    · exact binaryShannonEntropy_zero
    · exact binaryShannonEntropy_one

/-! ### 3. Biallelic Tsallis $q$-entropy -/

/-- Biallelic Tsallis entropy $S_q(\mathrm{Bern}(p))$ of order $q \in \mathbb{R}$ for allele
frequency $p$, defined via `InformationTheory.tsallisEntropy` on
`ProbabilityTheory.binaryPrior p`. -/
@[nolint defsWithUnderscore]
def binaryTsallisEntropy (q p : ℝ) : ℝ := tsallisEntropy q (binaryPrior p)

/-- Definitional unfolding of `binaryTsallisEntropy`. -/
lemma binaryTsallisEntropy_def (q p : ℝ) :
    binaryTsallisEntropy q p = tsallisEntropy q (binaryPrior p) := by rfl

/-- At $q = 1$, $S_1(\mathrm{Bern}(p)) = H(\mathrm{Bern}(p))$. -/
@[simp, grind =] theorem binaryTsallisEntropy_one (p : ℝ) :
    binaryTsallisEntropy 1 p = binaryShannonEntropy p := by
  rw [binaryTsallisEntropy_def, tsallisEntropy_one, binaryShannonEntropy_def]

/-- For $q \ne 1$, $S_q(\mathrm{Bern}(p)) = \frac{1 - (p^q + (1 - p)^q)}{q - 1}$. -/
@[simp, grind =] theorem binaryTsallisEntropy_of_ne_one {q : ℝ} (hq : q ≠ 1) (p : ℝ) :
    binaryTsallisEntropy q p = (1 - (p ^ q + (1 - p) ^ q)) / (q - 1) := by
  rw [binaryTsallisEntropy_def, tsallisEntropy_of_ne_one hq, Fin.sum_univ_two,
    binaryPrior_zero, binaryPrior_one]

/-- Allele-relabeling symmetry $S_q(\mathrm{Bern}(1 - p)) = S_q(\mathrm{Bern}(p))$. -/
@[simp, grind =] theorem binaryTsallisEntropy_symm (q p : ℝ) :
    binaryTsallisEntropy q (1 - p) = binaryTsallisEntropy q p := by
  rw [binaryTsallisEntropy_def, binaryPrior_one_sub_eq_comp,
    tsallisEntropy_comp_equiv, ← binaryTsallisEntropy_def]

/-- Boundary vanishing $S_q(\mathrm{Bern}(0)) = 0$ for every $q > 0$. -/
@[simp, grind =] theorem binaryTsallisEntropy_zero_right {q : ℝ} (hq : 0 < q) :
    binaryTsallisEntropy q 0 = 0 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [binaryTsallisEntropy_of_ne_one hq1, Real.zero_rpow hq.ne', sub_zero, Real.one_rpow]
    ring

/-- Boundary vanishing $S_q(\mathrm{Bern}(1)) = 0$ for every $q > 0$. -/
@[simp, grind =] theorem binaryTsallisEntropy_one_right {q : ℝ} (hq : 0 < q) :
    binaryTsallisEntropy q 1 = 0 := by
  rw [← binaryTsallisEntropy_symm, sub_self, binaryTsallisEntropy_zero_right hq]

/-- Reduction at $q = 2$: $S_2(\mathrm{Bern}(p)) = 2p(1 - p) = H_e(p)$. -/
@[grind =] theorem binaryTsallisEntropy_two (p : ℝ) :
    binaryTsallisEntropy 2 p = binaryHeterozygosity p := by
  rw [binaryTsallisEntropy_of_ne_one (by norm_num : (2 : ℝ) ≠ 1), binaryHeterozygosity_def]
  norm_num
  ring

/-- L'Hôpital limit as $q \to 1$: $\lim_{q \to 1} S_q(\mathrm{Bern}(p)) = H(\mathrm{Bern}(p))$
for every $p \in [0, 1]$. -/
theorem tendsto_binaryTsallisEntropy_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun q : ℝ ↦ binaryTsallisEntropy q p) (𝓝 1) (𝓝 (binaryShannonEntropy p)) :=
  tendsto_tsallisEntropy_one (isProbDist_binaryPrior hp0 hp1)

/-- Continuity of $q \mapsto S_q(\mathrm{Bern}(p))$ at $q = 1$ for every $p \in [0, 1]$. -/
theorem continuousAt_binaryTsallisEntropy_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ContinuousAt (fun q : ℝ ↦ binaryTsallisEntropy q p) 1 :=
  continuousAt_tsallisEntropy_one (isProbDist_binaryPrior hp0 hp1)

private lemma binaryPrior_affine_comb (a b p₁ p₂ : ℝ) (hab : a + b = 1) :
    binaryPrior (a * p₁ + b * p₂) = a • binaryPrior p₁ + b • binaryPrior p₂ := by
  ext i
  fin_cases i
  · simp [binaryPrior_zero]
  · change binaryPrior (a * p₁ + b * p₂) 1 = a * binaryPrior p₁ 1 + b * binaryPrior p₂ 1
    simp only [binaryPrior_one]
    linear_combination -hab

private lemma strictConcaveOn_comp_binaryPrior {f : (Fin 2 → ℝ) → ℝ}
    (hf : StrictConcaveOn ℝ {ν : Fin 2 → ℝ | ∀ i, 0 ≤ ν i} f) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p ↦ f (binaryPrior p)) := by
  refine ⟨convex_Icc 0 1, fun p₁ hp₁ p₂ hp₂ hpne a b ha hb hab ↦ ?_⟩
  have hmem₁ : binaryPrior p₁ ∈ {ν : Fin 2 → ℝ | ∀ i, 0 ≤ ν i} :=
    fun i ↦ (isProbDist_binaryPrior hp₁.1 hp₁.2).nonneg i
  have hmem₂ : binaryPrior p₂ ∈ {ν : Fin 2 → ℝ | ∀ i, 0 ≤ ν i} :=
    fun i ↦ (isProbDist_binaryPrior hp₂.1 hp₂.2).nonneg i
  have hne : binaryPrior p₁ ≠ binaryPrior p₂ := fun heq ↦
    hpne (by simpa [binaryPrior_zero] using congrFun heq 0)
  have hlt := hf.2 hmem₁ hmem₂ hne ha hb hab
  simpa only [smul_eq_mul, binaryPrior_affine_comb a b p₁ p₂ hab] using hlt

/-- **Strict concavity of $S_q(\mathrm{Bern}(p))$ on $[0, 1]$ for every $q > 0$**. -/
theorem strictConcaveOn_binaryTsallisEntropy {q : ℝ} (hq : 0 < q) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (binaryTsallisEntropy q) := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · exact strictConcaveOn_comp_binaryPrior (strictConcaveOn_tsallisEntropy_of_pos_lt_one hq hlt)
  · rw [show binaryTsallisEntropy 1 = binaryShannonEntropy from
      funext binaryTsallisEntropy_one]
    exact strictConcaveOn_comp_binaryPrior strictConcaveOn_finiteShannonEntropy
  · exact strictConcaveOn_comp_binaryPrior (strictConcaveOn_tsallisEntropy_of_one_lt hgt)

/-- **Concavity of $S_q(\mathrm{Bern}(p))$ on $[0, 1]$ for every $q > 0$**. -/
theorem concaveOn_binaryTsallisEntropy {q : ℝ} (hq : 0 < q) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (binaryTsallisEntropy q) :=
  (strictConcaveOn_binaryTsallisEntropy hq).concaveOn

/-- Non-negativity $0 \le S_q(\mathrm{Bern}(p))$ for all $q > 0$ and $p \in [0, 1]$. -/
theorem binaryTsallisEntropy_nonneg {q : ℝ} (hq : 0 < q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryTsallisEntropy q p :=
  tsallisEntropy_nonneg hq (isProbDist_binaryPrior hp0 hp1)

/-- For $q > 0$ and $p \in [0, 1]$, $S_q(\mathrm{Bern}(p)) = 0$ if and only if
$p = 0$ or $p = 1$. -/
theorem binaryTsallisEntropy_eq_zero_iff {q : ℝ} (hq : 0 < q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryTsallisEntropy q p = 0 ↔ p = 0 ∨ p = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne.1)
    have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hne.2)
    have hlt := (strictConcaveOn_binaryTsallisEntropy hq).2
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_ne_one h1p_pos hp_pos (by ring : (1 - p) + p = 1)
    rw [binaryTsallisEntropy_zero_right hq, binaryTsallisEntropy_one_right hq] at hlt
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hlt
    linarith
  · rintro (rfl | rfl)
    · exact binaryTsallisEntropy_zero_right hq
    · exact binaryTsallisEntropy_one_right hq

/-- For $q > 0$ and $p \in [0, 1]$, $S_q(\mathrm{Bern}(p)) > 0$ if and only if
$0 < p$ and $p < 1$. -/
theorem binaryTsallisEntropy_pos_iff {q : ℝ} (hq : 0 < q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < binaryTsallisEntropy q p ↔ 0 < p ∧ p < 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hpz : p = 0 := le_antisymm (not_lt.mp hle) hp0
      rw [hpz, binaryTsallisEntropy_zero_right hq] at h
      exact lt_irrefl 0 h
    · by_contra hge
      have hpo : p = 1 := le_antisymm hp1 (not_lt.mp hge)
      rw [hpo, binaryTsallisEntropy_one_right hq] at h
      exact lt_irrefl 0 h
  · rintro ⟨hp, hp'⟩
    have hnn := binaryTsallisEntropy_nonneg hq hp0 hp1
    have hne : binaryTsallisEntropy q p ≠ 0 := by
      intro heq
      rw [binaryTsallisEntropy_eq_zero_iff hq hp0 hp1] at heq
      rcases heq with rfl | rfl <;> linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)

end Papers.arxiv_2511_03063
