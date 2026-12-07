module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08213.CaterpillarIndices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Spine-Degree Permutations for Caterpillar Albertson Irregularity

Formalization and sharp resolution of Hypothesize 1 in Section 3 of Hamoud and
Kornosov (`arXiv:2506.08213v3`):
1. Decomposition of $\mathrm{irr}(\mathrm{Cat}(d))$ for any spine degree sequence
   $d : \mathrm{Fin}\,n \to \mathbb{N}$ ($n \ge 2$, $d_i \ge 2$) into a permutation-invariant
   quadratic vertex sum plus the cyclic tour perimeter
   $F(d) = d_0 + d_{n-1} + \sum_{k=0}^{n-2} \lvert d_k - d_{k+1} \rvert$.
2. Exact verification that the ordering $d_{n-1} \ge d_0 \ge \dots \ge d_1 \ge d_{n-2}$ maximizes
   $\mathrm{irr}$ among all spine permutations for $n = 3$ and $n = 4$.
3. Sharp general permutation upper bound and explicit folded-alternating maximizer attaining
   $\max_{\sigma \in S_n} \mathrm{irr}(\mathrm{Cat}(v \circ \sigma))$ for every $n \ge 2$
   and every nonincreasing sequence $v_0 \ge v_1 \ge \dots \ge v_{n-1} \ge 2$.

## Main declarations

- **Cyclic spine tour & decomposition**:
  `Papers.arxiv_2506_08213.cyclicSpineTour`,
  `Papers.arxiv_2506_08213.cyclicSpineTour_def`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_add_two`.
- **Exact optimality for $n = 3$ and $n = 4$ (Hypothesize 1)**:
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_perm_le_three`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_perm_le_three`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_perm_le_four`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_perm_le_four`.
- **General sharp permutation bound and attainment for all $n \ge 2$**:
  `Papers.arxiv_2506_08213.maxCyclicSpineTour`,
  `Papers.arxiv_2506_08213.cyclicSpineTour_perm_le`,
  `Papers.arxiv_2506_08213.foldedSpinePerm`,
  `Papers.arxiv_2506_08213.cyclicSpineTour_foldedSpinePerm`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_perm_le`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_foldedSpinePerm`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_perm_le`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_foldedSpinePerm`.
- **Section 4 four-vertex min/max formulas and Examples 1 & 2 extremality**:
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_four_min`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_four_min`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_four_max`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_four_max`,
  `Papers.arxiv_2506_08213.example1_albertsonIndex_extremum`,
  `Papers.arxiv_2506_08213.example1_albertsonIrregularity_extremum`,
  `Papers.arxiv_2506_08213.example1_sigmaIndex_extremum`,
  `Papers.arxiv_2506_08213.example1_sigmaIrregularity_extremum`,
  `Papers.arxiv_2506_08213.example2_albertsonIndex_extremum`,
  `Papers.arxiv_2506_08213.example2_albertsonIrregularity_extremum`.

## Source correspondence

Corresponds to Hypothesize 1 (`\begin{hypothesize}{\label{hy.1}}`) in Section 3 and the
4-vertex extremum formulas (`irr_sigma_min`, `irr_sigma_max`) and Examples 1 & 2 (for both
$\mathrm{irr}$ and $\sigma$) in Section 4 of `main.tex`
(`arXiv:2506.08213v3`).

## Formalization notes

Hypothesize 1 holds for $n \in \{3, 4\}$ (`albertsonIndex_spineDegreeCaterpillar_perm_le_three`,
`albertsonIndex_spineDegreeCaterpillar_perm_le_four`) but fails for $n \ge 5$, where the global
maximum over all $n!$ spine permutations is achieved by the folded alternating ordering
`foldedSpinePerm n` (`albertsonIndex_spineDegreeCaterpillar_perm_le`,
`albertsonIndex_spineDegreeCaterpillar_foldedSpinePerm`). See `Papers/arxiv_2506_08213/Errata.lean`
and `Papers/arxiv_2506_08213/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_08213

/-! ### 1. Cyclic Spine Tour and Permutation Decomposition -/

section CyclicTour

/-- The cyclic tour perimeter
$F(d) = d_0 + d_{n-1} + \sum_{k=0}^{n-2} \lvert d_k - d_{k+1} \rvert$ of a spine sequence
`d : Fin n → ℕ` (`n ≥ 2`). -/
@[expose] def cyclicSpineTour {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) : ℕ :=
  d ⟨0, by omega⟩ + d ⟨n - 1, by omega⟩ +
    ∑ k : Fin (n - 1),
      ((d ⟨k.val, by omega⟩ - d ⟨k.val + 1, by omega⟩) +
        (d ⟨k.val + 1, by omega⟩ - d ⟨k.val, by omega⟩))

lemma cyclicSpineTour_def {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) :
    cyclicSpineTour hn d =
      d ⟨0, by omega⟩ + d ⟨n - 1, by omega⟩ +
        ∑ k : Fin (n - 1),
          ((d ⟨k.val, by omega⟩ - d ⟨k.val + 1, by omega⟩) +
            (d ⟨k.val + 1, by omega⟩ - d ⟨k.val, by omega⟩)) := rfl

private lemma isSpineDegreeSeq_of_forall_two_le {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 2 ≤ d i) : IsSpineDegreeSeq d := by
  refine ⟨hn, fun i ↦ ?_⟩
  split_ifs <;> have := hd i <;> omega

/-- When every spine vertex has degree at least `2` (`n ≥ 2`),
$\mathrm{irr}(\mathrm{Cat}(d)) + 2 = \sum_{i : \mathrm{Fin}\,n} (d_i - 1)(d_i - 2) + F(d)$,
separating the permutation-invariant vertex sum from the cyclic spine tour `cyclicSpineTour`. -/
theorem albertsonIndex_spineDegreeCaterpillar_add_two {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 2 ≤ d i) :
    albertsonIndex (spineDegreeCaterpillar d) + 2 =
      (∑ i : Fin n, (d i - 1) * (d i - 2)) + cyclicSpineTour hn d := by
  rw [albertsonIndex_spineDegreeCaterpillar (isSpineDegreeSeq_of_forall_two_le hn hd),
    cyclicSpineTour_def]
  have hsum : ∑ i : Fin n, (d i - 1) * (d i - 2) =
      (d ⟨0, by omega⟩ - 1) * (d ⟨0, by omega⟩ - 2) +
        (d ⟨n - 1, by omega⟩ - 1) * (d ⟨n - 1, by omega⟩ - 2) +
        ∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 1) * (d ⟨k.val + 1, by omega⟩ - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hlast : (Fin.last m).succ = ⟨m + 2 - 1, by omega⟩ := Fin.ext rfl
    rw [hlast, ← add_assoc, add_right_comm ((d 0 - 1) * (d 0 - 2))]
    congr 1
  have hd0 := hd ⟨0, by omega⟩
  have hdn := hd ⟨n - 1, by omega⟩
  zify [hsum, (by omega : 1 ≤ d ⟨0, by omega⟩), (by omega : 2 ≤ d ⟨0, by omega⟩),
    (by omega : 1 ≤ d ⟨n - 1, by omega⟩), (by omega : 2 ≤ d ⟨n - 1, by omega⟩)]
  ring

/-- Difference of `albertsonIndex` between two permutations of the same spine degree sequence
reduces directly to the difference of `cyclicSpineTour`. -/
theorem albertsonIndex_spineDegreeCaterpillar_perm_le_iff {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 2 ≤ d i) (σ : Equiv.Perm (Fin n)) :
    albertsonIndex (spineDegreeCaterpillar (d ∘ σ)) ≤
      albertsonIndex (spineDegreeCaterpillar d) ↔
      cyclicSpineTour hn (d ∘ σ) ≤ cyclicSpineTour hn d := by
  have h1 := albertsonIndex_spineDegreeCaterpillar_add_two hn (fun i ↦ hd (σ i))
  have h2 := albertsonIndex_spineDegreeCaterpillar_add_two hn hd
  have hsum : ∑ i : Fin n, (d (σ i) - 1) * (d (σ i) - 2) =
      ∑ i : Fin n, (d i - 1) * (d i - 2) :=
    Equiv.sum_comp σ (fun i ↦ (d i - 1) * (d i - 2))
  rw [hsum] at h1
  change albertsonIndex (spineDegreeCaterpillar (d ∘ σ)) + 2 =
    (∑ i : Fin n, (d i - 1) * (d i - 2)) + cyclicSpineTour hn (d ∘ σ) at h1
  omega

end CyclicTour

/-! ### 2. Exact Verification of Hypothesize 1 for $n = 3$ and $n = 4$ -/

section SmallCases

/-- **Hypothesize 1 (`\label{hy.1}`, exact for $n = 3$)**: For any $3$-vertex spine degree
sequence $(d_0, d_1, d_2)$ satisfying $d_2 \ge d_0 \ge d_1 \ge 2$ (the paper's
$d_3 > d_1 > d_2$), $(d_0, d_1, d_2)$ achieves the maximum Albertson index among all $3!$
permutations of the spine degrees. -/
theorem albertsonIndex_spineDegreeCaterpillar_perm_le_three {d : Fin 3 → ℕ}
    (hd1 : 2 ≤ d 1) (h10 : d 1 ≤ d 0) (h02 : d 0 ≤ d 2) (σ : Equiv.Perm (Fin 3)) :
    albertsonIndex (spineDegreeCaterpillar (d ∘ σ)) ≤
      albertsonIndex (spineDegreeCaterpillar d) := by
  have hd : ∀ i : Fin 3, 2 ≤ d i := fun i ↦ by fin_cases i <;> dsimp <;> omega
  rw [albertsonIndex_spineDegreeCaterpillar_perm_le_iff (by decide) hd σ]
  have htour_d : cyclicSpineTour (by decide : 2 ≤ 3) d =
      2 * (d 2 + d 0) - 2 * d 1 := by
    rw [cyclicSpineTour_def]
    change d 0 + d 2 + ∑ k : Fin 2,
      ((d ⟨k.val, by omega⟩ - d ⟨k.val + 1, by omega⟩) +
        (d ⟨k.val + 1, by omega⟩ - d ⟨k.val, by omega⟩)) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    change d 0 + d 2 + ((d 0 - d 1) + (d 1 - d 0) + ((d 1 - d 2) + (d 2 - d 1))) = _
    omega
  rw [htour_d]
  have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
    match σ 0 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  have h1' : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by
    match σ 1 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by
    match σ 2 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rw [cyclicSpineTour_def]
  change d (σ 0) + d (σ 2) + ∑ k : Fin 2,
    ((d (σ ⟨k.val, by omega⟩) - d (σ ⟨k.val + 1, by omega⟩)) +
      (d (σ ⟨k.val + 1, by omega⟩) - d (σ ⟨k.val, by omega⟩))) ≤ _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  change d (σ 0) + d (σ 2) +
    ((d (σ 0) - d (σ 1)) + (d (σ 1) - d (σ 0)) + ((d (σ 1) - d (σ 2)) + (d (σ 2) - d (σ 1)))) ≤ _
  rcases h0 with h0 | h0 | h0 <;> rcases h1' with h1' | h1' | h1' <;>
    rcases h2 with h2 | h2 | h2 <;> simp_all <;> omega

/-- **Hypothesize 1 (`\label{hy.1}`, exact for $n = 4$)**: For any $4$-vertex spine degree
sequence $(d_0, d_1, d_2, d_3)$ satisfying $d_3 \ge d_0 \ge d_1 \ge d_2 \ge 2$ (the paper's
$d_4 > d_1 > d_2 > d_3$), $(d_0, d_1, d_2, d_3)$ achieves the maximum Albertson index among all
$4!$ permutations of the spine degrees. -/
theorem albertsonIndex_spineDegreeCaterpillar_perm_le_four {d : Fin 4 → ℕ}
    (hd2 : 2 ≤ d 2) (h21 : d 2 ≤ d 1) (h10 : d 1 ≤ d 0) (h03 : d 0 ≤ d 3)
    (σ : Equiv.Perm (Fin 4)) :
    albertsonIndex (spineDegreeCaterpillar (d ∘ σ)) ≤
      albertsonIndex (spineDegreeCaterpillar d) := by
  have hd : ∀ i : Fin 4, 2 ≤ d i := fun i ↦ by fin_cases i <;> dsimp <;> omega
  rw [albertsonIndex_spineDegreeCaterpillar_perm_le_iff (by decide) hd σ]
  have htour_d : cyclicSpineTour (by decide : 2 ≤ 4) d =
      2 * (d 3 + d 0) - 2 * d 2 := by
    rw [cyclicSpineTour_def]
    change d 0 + d 3 + ∑ k : Fin 3,
      ((d ⟨k.val, by omega⟩ - d ⟨k.val + 1, by omega⟩) +
        (d ⟨k.val + 1, by omega⟩ - d ⟨k.val, by omega⟩)) = _
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    change d 0 + d 3 + ((d 0 - d 1) + (d 1 - d 0) + ((d 1 - d 2) + (d 2 - d 1)) +
      ((d 2 - d 3) + (d 3 - d 2))) = _
    omega
  rw [htour_d, cyclicSpineTour_def]
  change d (σ 0) + d (σ 3) + ∑ k : Fin 3,
    ((d (σ ⟨k.val, by omega⟩) - d (σ ⟨k.val + 1, by omega⟩)) +
      (d (σ ⟨k.val + 1, by omega⟩) - d (σ ⟨k.val, by omega⟩))) ≤ _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change d (σ 0) + d (σ 3) + ((d (σ 0) - d (σ 1)) + (d (σ 1) - d (σ 0)) +
    ((d (σ 1) - d (σ 2)) + (d (σ 2) - d (σ 1))) +
    ((d (σ 2) - d (σ 3)) + (d (σ 3) - d (σ 2)))) ≤ _
  have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3 := by
    match σ 0 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 ∨ σ 1 = 3 := by
    match σ 1 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 ∨ σ 2 = 3 := by
    match σ 2 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  have h3 : σ 3 = 0 ∨ σ 3 = 1 ∨ σ 3 = 2 ∨ σ 3 = 3 := by
    match σ 3 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hne13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have hne23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 | h3 <;>
    simp_all <;> omega

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_spineDegreeCaterpillar_perm_le_three`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_perm_le_three {d : Fin 3 → ℕ}
    (hd1 : 2 ≤ d 1) (h10 : d 1 ≤ d 0) (h02 : d 0 ≤ d 2) (σ : Equiv.Perm (Fin 3)) :
    (spineDegreeCaterpillar (d ∘ σ)).albertsonIrregularity ≤
      (spineDegreeCaterpillar d).albertsonIrregularity := by
  rw [← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq]
  exact_mod_cast albertsonIndex_spineDegreeCaterpillar_perm_le_three hd1 h10 h02 σ

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_spineDegreeCaterpillar_perm_le_four`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_perm_le_four {d : Fin 4 → ℕ}
    (hd2 : 2 ≤ d 2) (h21 : d 2 ≤ d 1) (h10 : d 1 ≤ d 0) (h03 : d 0 ≤ d 3)
    (σ : Equiv.Perm (Fin 4)) :
    (spineDegreeCaterpillar (d ∘ σ)).albertsonIrregularity ≤
      (spineDegreeCaterpillar d).albertsonIrregularity := by
  rw [← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq]
  exact_mod_cast albertsonIndex_spineDegreeCaterpillar_perm_le_four hd2 h21 h10 h03 σ

end SmallCases

/-! ### 3. Sharp General Permutation Upper Bound and Folded Maximizer for All $n \ge 2$ -/

section GeneralExtremal

/-- Sharp maximum cyclic spine tour value
$$2 \sum_{i < \lfloor(n+1)/2\rfloor} v_i - 2 \sum_{i \ge \lfloor n/2\rfloor + 1} v_i$$
for a nonincreasing sequence $v_0 \ge v_1 \ge \dots \ge v_{n-1}$. -/
@[expose] def maxCyclicSpineTour {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), v i) -
    2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val), v i)

lemma maxCyclicSpineTour_def {n : ℕ} (v : Fin n → ℕ) :
    maxCyclicSpineTour v =
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), v i) -
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val), v i) := rfl

private lemma layer_cake_nat (a M : ℕ) (ha : a ≤ M) :
    a = ∑ t ∈ Finset.Icc 1 M, (if t ≤ a then 1 else 0) := by
  have hfilt : (Finset.Icc 1 M).filter (fun t ↦ t ≤ a) = Finset.Icc 1 a := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  omega

private lemma layer_cake_natAbs (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    ((a - b) + (b - a)) =
      ∑ t ∈ Finset.Icc 1 M,
        (((if t ≤ a then 1 else 0) - (if t ≤ b then 1 else 0)) +
          ((if t ≤ b then 1 else 0) - (if t ≤ a then 1 else 0))) := by
  have hsym : ∀ x y : ℕ, x ≤ y → y ≤ M →
      y - x = ∑ t ∈ Finset.Icc 1 M,
        (((if t ≤ x then 1 else 0) - (if t ≤ y then 1 else 0)) +
          ((if t ≤ y then 1 else 0) - (if t ≤ x then 1 else 0))) := by
    intro x y hxy hyM
    have hfilt : (Finset.Icc 1 M).filter (fun t ↦ x < t ∧ t ≤ y) = Finset.Icc (x + 1) y := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hterm : ∀ t ∈ Finset.Icc 1 M,
        (((if t ≤ x then 1 else 0) - (if t ≤ y then 1 else 0)) +
          ((if t ≤ y then 1 else 0) - (if t ≤ x then 1 else 0))) =
        if x < t ∧ t ≤ y then 1 else 0 := by
      intro t _
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc,
      smul_eq_mul]
    omega
  rcases le_total a b with hab | hba
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le hab
    rw [h1, zero_add]
    exact hsym a b hab hb
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le hba
    rw [h1, add_zero]
    have h2 := hsym b a hba ha
    rw [h2]
    refine Finset.sum_congr rfl fun t _ ↦ by omega

private lemma cyclic_bool_crossings_le {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Bool) :
    (if p ⟨0, by omega⟩ then 1 else 0) + (if p ⟨n - 1, by omega⟩ then 1 else 0) +
      (∑ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0)))) ≤
      2 * min (Finset.univ.filter (fun i : Fin n ↦ p i = true)).card
        (n + 1 - (Finset.univ.filter (fun i : Fin n ↦ p i = true)).card) := by
  let S := Finset.univ.filter (fun i : Fin n ↦ p i = true)
  have hb1 : (if p ⟨0, by omega⟩ then 1 else 0) + (if p ⟨n - 1, by omega⟩ then 1 else 0) +
      (∑ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0)))) ≤ 2 * S.card := by
    have hstep : ∀ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0))) ≤
        (if p ⟨k.val, by omega⟩ then 1 else 0) + (if p ⟨k.val + 1, by omega⟩ then 1 else 0) := by
      intro k
      cases p ⟨k.val, by omega⟩ <;> cases p ⟨k.val + 1, by omega⟩ <;> decide
    have hsum_le : ∑ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0))) ≤
        (∑ k : Fin (n - 1), (if p ⟨k.val, by omega⟩ then 1 else 0)) +
          ∑ k : Fin (n - 1), (if p ⟨k.val + 1, by omega⟩ then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstep k
    have h0_add : (if p ⟨0, by omega⟩ then 1 else 0) +
        (∑ k : Fin (n - 1), (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) =
        ∑ i : Fin n, (if p i then 1 else 0) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_succ]
      congr 1
    have hlast_add : (∑ k : Fin (n - 1), (if p ⟨k.val, by omega⟩ then 1 else 0)) +
        (if p ⟨n - 1, by omega⟩ then 1 else 0) =
        ∑ i : Fin n, (if p i then 1 else 0) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_castSucc]
      congr 1
    have hcard : ∑ i : Fin n, (if p i then 1 else 0) = S.card := by
      dsimp only [S]
      rw [Finset.card_filter]
    omega
  have hb2 : (if p ⟨0, by omega⟩ then 1 else 0) + (if p ⟨n - 1, by omega⟩ then 1 else 0) +
      (∑ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0)))) ≤ 2 * (n + 1 - S.card) := by
    have hstep : ∀ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0))) ≤
        (if !p ⟨k.val, by omega⟩ then 1 else 0) + (if !p ⟨k.val + 1, by omega⟩ then 1 else 0) := by
      intro k
      cases p ⟨k.val, by omega⟩ <;> cases p ⟨k.val + 1, by omega⟩ <;> decide
    have hsum_le : ∑ k : Fin (n - 1),
        (((if p ⟨k.val, by omega⟩ then 1 else 0) -
            (if p ⟨k.val + 1, by omega⟩ then 1 else 0)) +
          ((if p ⟨k.val + 1, by omega⟩ then 1 else 0) -
            (if p ⟨k.val, by omega⟩ then 1 else 0))) ≤
        (∑ k : Fin (n - 1), (if !p ⟨k.val, by omega⟩ then 1 else 0)) +
          ∑ k : Fin (n - 1), (if !p ⟨k.val + 1, by omega⟩ then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstep k
    have h0_add : (if !p ⟨0, by omega⟩ then 1 else 0) +
        (∑ k : Fin (n - 1), (if !p ⟨k.val + 1, by omega⟩ then 1 else 0)) =
        ∑ i : Fin n, (if !p i then 1 else 0) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_succ]
      congr 1
    have hlast_add : (∑ k : Fin (n - 1), (if !p ⟨k.val, by omega⟩ then 1 else 0)) +
        (if !p ⟨n - 1, by omega⟩ then 1 else 0) =
        ∑ i : Fin n, (if !p i then 1 else 0) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_castSucc]
      congr 1
    have hneg_card : (∑ i : Fin n, (if !p i then 1 else 0)) + S.card = n := by
      dsimp only [S]
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, (if !p i then 1 else 0) + (if p i then 1 else 0) = 1 := fun i ↦ by
        cases p i <;> decide
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hb0 : (if p ⟨0, by omega⟩ then 1 else 0) + (if !p ⟨0, by omega⟩ then 1 else 0) = 1 := by
      cases p ⟨0, by omega⟩ <;> decide
    have hbn : (if p ⟨n - 1, by omega⟩ then 1 else 0) +
        (if !p ⟨n - 1, by omega⟩ then 1 else 0) = 1 := by
      cases p ⟨n - 1, by omega⟩ <;> decide
    omega
  dsimp only [S] at hb1 hb2
  omega

private lemma min_card_eq_sorted_diff {n : ℕ} {v : Fin n → ℕ} (hv : Antitone v) (t : ℕ) :
    min (Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v i))).card
        (n + 1 - (Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v i))).card) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
        if t ≤ v i then 1 else 0) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
        if t ≤ v i then 1 else 0) := by
  let S := Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v i))
  have hk_le : S.card ≤ n := by
    simpa [S] using Finset.card_filter_le Finset.univ (fun i : Fin n ↦ decide (t ≤ v i))
  have hS_eq : S = Finset.univ.filter (fun i : Fin n ↦ i.val < S.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
      by_contra hge
      have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val) ⊆ S := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
        exact le_trans hi (hv (Fin.le_def.mpr hj))
      have hcard := Finset.card_le_card hsub
      have hlen : (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val)).card = i.val + 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val)).card =
            (Finset.range (i.val + 1)).card := by
          refine Finset.card_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_range.mpr (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun a ha ↦ ⟨⟨a, by have := i.2; have := Finset.mem_range.mp ha; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp ha; dsimp; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hcard' : (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val)).card ≤ S.card := hcard
      have hge' : ¬ i.val < S.card := hge
      omega
    · have hlen : (Finset.univ.filter (fun i : Fin n ↦ i.val < S.card)).card = S.card := by
        have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < S.card)).card =
            (Finset.range S.card).card := by
          refine Finset.card_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_range.mpr
              (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun a ha ↦ ⟨⟨a, Nat.lt_of_lt_of_le (Finset.mem_range.mp ha) hk_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      omega
  have hmem_iff : ∀ i : Fin n, t ≤ v i ↔ i.val < S.card := fun i ↦ by
    constructor
    · intro ht
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht⟩
      rw [hS_eq] at hi
      exact (Finset.mem_filter.mp hi).2
    · intro hlt
      have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < S.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← hS_eq] at hi
      exact decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2
  have htop : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
      if t ≤ v i then 1 else 0) = min S.card ((n + 1) / 2) := by
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
        if t ≤ v i then 1 else 0) =
        (Finset.univ.filter (fun i : Fin n ↦ i.val < min S.card ((n + 1) / 2))).card := by
      rw [← Finset.sum_filter]
      have hfeq : (Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2)).filter
          (fun i : Fin n ↦ t ≤ v i) =
          Finset.univ.filter (fun i : Fin n ↦ i.val < min S.card ((n + 1) / 2)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
        omega
      rw [hfeq, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcongr]
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < min S.card ((n + 1) / 2))).card =
        (Finset.range (min S.card ((n + 1) / 2))).card := by
      refine Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hbot : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
      if t ≤ v i then 1 else 0) = S.card - min S.card (n / 2 + 1) := by
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
        if t ≤ v i then 1 else 0) =
        (Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val ∧ i.val < S.card)).card := by
      rw [← Finset.sum_filter]
      have hfeq : (Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val)).filter
          (fun i : Fin n ↦ t ≤ v i) =
          Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val ∧ i.val < S.card) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
      rw [hfeq, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcongr]
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val ∧ i.val < S.card)).card =
        (Finset.Ico (n / 2 + 1) S.card).card := by
      refine Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, by have := Finset.mem_Ico.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ha⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
    simp only [Nat.min_def]
    split_ifs <;> omega
  rw [htop, hbot]
  have hScard : S.card ≤ n := hk_le
  dsimp only [S] at hScard ⊢
  simp only [Nat.min_def]
  split_ifs <;> omega

private lemma sum_bot_le_sum_top {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val), f i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), f i := by
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n / 2 + 1 ≤ j.val), f j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n / 2 + 1 ≤ j.val),
        f ⟨j.val - (n / 2 + 1), by have := j.2; omega⟩ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hf (Fin.le_def.mpr (by dsimp; omega))
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n / 2 + 1 ≤ j.val),
        f ⟨j.val - (n / 2 + 1), by have := j.2; omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - (n / 2 + 1)), f i := by
    refine Finset.sum_bij
      (fun j _ ↦ (⟨j.val - (n / 2 + 1), by have := j.2; omega⟩ : Fin n))
      (fun j hj ↦ by
        have hj2 := j.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hval := congrArg Fin.val h
        dsimp at hval
        exact Fin.ext (by omega))
      (fun i hi ↦ by
        have hi2 := i.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val + (n / 2 + 1), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - (n / 2 + 1)), f i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), f i := by
    refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  exact le_trans h1 (h2 ▸ h3)

/-- **General sharp cyclic spine tour upper bound**: for any $n \ge 2$, any nonincreasing
sequence $v : \mathrm{Fin}\,n \to \mathbb{N}$, and any permutation $\sigma \in S_n$,
$$F(v \circ \sigma) \le 2 \sum_{i < \lfloor(n+1)/2\rfloor} v_i -
  2 \sum_{i \ge \lfloor n/2\rfloor + 1} v_i.$$ -/
theorem cyclicSpineTour_perm_le {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ} (hv : Antitone v)
    (σ : Equiv.Perm (Fin n)) :
    cyclicSpineTour hn (v ∘ σ) ≤ maxCyclicSpineTour v := by
  let M := v ⟨0, by omega⟩
  have hleM : ∀ i : Fin n, v i ≤ M := fun i ↦ hv (Fin.le_def.mpr (Nat.zero_le i.val))
  have htour : cyclicSpineTour hn (v ∘ σ) =
      ∑ t ∈ Finset.Icc 1 M,
        ((if decide (t ≤ v (σ ⟨0, by omega⟩)) then 1 else 0) +
          (if decide (t ≤ v (σ ⟨n - 1, by omega⟩)) then 1 else 0) +
          ∑ k : Fin (n - 1),
            (((if decide (t ≤ v (σ ⟨k.val, by omega⟩)) then 1 else 0) -
                (if decide (t ≤ v (σ ⟨k.val + 1, by omega⟩)) then 1 else 0)) +
              ((if decide (t ≤ v (σ ⟨k.val + 1, by omega⟩)) then 1 else 0) -
                (if decide (t ≤ v (σ ⟨k.val, by omega⟩)) then 1 else 0)))) := by
    rw [cyclicSpineTour_def]
    simp only [Function.comp_apply, decide_eq_true_eq]
    have hsum_k : ∑ k : Fin (n - 1),
        ((v (σ ⟨k.val, by omega⟩) - v (σ ⟨k.val + 1, by omega⟩)) +
          (v (σ ⟨k.val + 1, by omega⟩) - v (σ ⟨k.val, by omega⟩))) =
        ∑ t ∈ Finset.Icc 1 M, ∑ k : Fin (n - 1),
          (((if t ≤ v (σ ⟨k.val, by omega⟩) then 1 else 0) -
              (if t ≤ v (σ ⟨k.val + 1, by omega⟩) then 1 else 0)) +
            ((if t ≤ v (σ ⟨k.val + 1, by omega⟩) then 1 else 0) -
              (if t ≤ v (σ ⟨k.val, by omega⟩) then 1 else 0))) := by
      rw [Finset.sum_congr rfl fun k _ ↦
        layer_cake_natAbs (v (σ ⟨k.val, by omega⟩)) (v (σ ⟨k.val + 1, by omega⟩)) M
          (hleM _) (hleM _)]
      exact Finset.sum_comm
    conv_lhs =>
      rw [layer_cake_nat (v (σ ⟨0, by omega⟩)) M (hleM _),
        layer_cake_nat (v (σ ⟨n - 1, by omega⟩)) M (hleM _), hsum_k,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hmax_eq : maxCyclicSpineTour v =
      ∑ t ∈ Finset.Icc 1 M,
        2 * min (Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v (σ i)))).card
          (n + 1 - (Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v (σ i)))).card) := by
    have hcard_perm : ∀ t : ℕ,
        (Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v (σ i)))).card =
        (Finset.univ.filter (fun i : Fin n ↦ decide (t ≤ v i))).card := fun t ↦ by
      refine Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hj).2⟩,
          σ.apply_symm_apply j⟩)
    simp_rw [hcard_perm, min_card_eq_sorted_diff hv]
    rw [maxCyclicSpineTour_def]
    have htop_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), v i =
        ∑ t ∈ Finset.Icc 1 M,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
            if t ≤ v i then 1 else 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ layer_cake_nat (v i) M (hleM i)]
      exact Finset.sum_comm
    have hbot_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val), v i =
        ∑ t ∈ Finset.Icc 1 M,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
            if t ≤ v i then 1 else 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ layer_cake_nat (v i) M (hleM i)]
      exact Finset.sum_comm
    have hle_term : ∀ t ∈ Finset.Icc 1 M,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
          if t ≤ v i then 1 else 0) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
          if t ≤ v i then 1 else 0 := fun t _ ↦
      sum_bot_le_sum_top (fun i ↦ if t ≤ v i then 1 else 0) fun i j hij ↦ by
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (le_trans h1 (hv hij)) h2
        · exact Nat.zero_le _
        · exact le_rfl
    rw [htop_sum, hbot_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum_add : (∑ t ∈ Finset.Icc 1 M,
          2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
            if t ≤ v i then 1 else 0) =
        (∑ t ∈ Finset.Icc 1 M,
          2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
            if t ≤ v i then 1 else 0) +
        ∑ t ∈ Finset.Icc 1 M,
          2 * ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2),
              if t ≤ v i then 1 else 0) -
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val),
              if t ≤ v i then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have := hle_term t ht
      omega
    omega
  rw [htour, hmax_eq]
  exact Finset.sum_le_sum fun t _ ↦ cyclic_bool_crossings_le hn (fun i ↦ decide (t ≤ v (σ i)))

/-- Index map sending position `j` in the folded alternating ordering on `Fin n` to its sorted
rank. -/
@[expose] def foldedSpineIndex (n j : ℕ) : ℕ :=
  if j % 2 = 0 then (n - 1) / 2 - j / 2 else n - 1 - j / 2

/-- Inverse index map sending sorted rank `i` to its position in the folded alternating ordering
on `Fin n`. -/
@[expose] def foldedSpineUnindex (n i : ℕ) : ℕ :=
  if i ≤ (n - 1) / 2 then 2 * ((n - 1) / 2 - i) else 2 * (n - 1 - i) + 1

/-- The canonical folded alternating permutation on `Fin n` that places the upper half of a
sorted sequence on even spine positions (descending from the middle to `0`) and the lower half on
odd spine positions (descending from `n - 1`). -/
@[expose] def foldedSpinePerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun j := ⟨foldedSpineIndex n j.val, by
    have hj := j.2
    dsimp only [foldedSpineIndex]
    split_ifs <;> omega⟩
  invFun i := ⟨foldedSpineUnindex n i.val, by
    have hi := i.2
    dsimp only [foldedSpineUnindex]
    split_ifs <;> omega⟩
  left_inv j := by
    have hj := j.2
    apply Fin.ext
    dsimp only [foldedSpineIndex, foldedSpineUnindex]
    split_ifs <;> omega
  right_inv i := by
    have hi := i.2
    apply Fin.ext
    dsimp only [foldedSpineIndex, foldedSpineUnindex]
    split_ifs <;> omega

private lemma foldedSpinePerm_apply_val (n : ℕ) (a : Fin n) :
    (foldedSpinePerm n a).val = foldedSpineIndex n a.val := rfl

private lemma foldedSpinePerm_symm_apply_val (n : ℕ) (i : Fin n) :
    ((foldedSpinePerm n).symm i).val = foldedSpineUnindex n i.val := rfl

/-- **Attainment of the sharp cyclic tour bound**: for any $n \ge 2$ and any nonincreasing
sequence $v : \mathrm{Fin}\,n \to \mathbb{N}$, `foldedSpinePerm n` attains
`maxCyclicSpineTour v`. -/
theorem cyclicSpineTour_foldedSpinePerm {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ} (hv : Antitone v) :
    cyclicSpineTour hn (v ∘ foldedSpinePerm n) = maxCyclicSpineTour v := by
  have heven_lt_odd : ∀ (a b : Fin n), a.val % 2 = 0 → b.val % 2 = 1 →
      foldedSpinePerm n a ≤ foldedSpinePerm n b := fun a b ha hb ↦ by
    rw [Fin.le_def, foldedSpinePerm_apply_val, foldedSpinePerm_apply_val]
    have ha2 := a.2
    have hb2 := b.2
    dsimp only [foldedSpineIndex]
    simp only [ha, hb, reduceIte, Nat.one_ne_zero]
    omega
  rw [cyclicSpineTour_def]
  simp only [Function.comp_apply]
  have hterm : ∀ k : Fin (n - 1),
      ((v (foldedSpinePerm n ⟨k.val, by omega⟩) - v (foldedSpinePerm n ⟨k.val + 1, by omega⟩)) +
        (v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) - v (foldedSpinePerm n ⟨k.val, by omega⟩))) =
      if k.val % 2 = 0 then
        v (foldedSpinePerm n ⟨k.val, by omega⟩) - v (foldedSpinePerm n ⟨k.val + 1, by omega⟩)
      else
        v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) - v (foldedSpinePerm n ⟨k.val, by omega⟩) := by
    intro k
    by_cases hk : k.val % 2 = 0
    · have hk1 : (k.val + 1) % 2 = 1 := by omega
      have hvle := hv (heven_lt_odd ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ hk hk1)
      have h0 : v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) -
          v (foldedSpinePerm n ⟨k.val, by omega⟩) = 0 := Nat.sub_eq_zero_of_le hvle
      simp only [hk, reduceIte, h0, add_zero]
    · have hk' : k.val % 2 = 1 := by omega
      have hk1 : (k.val + 1) % 2 = 0 := by omega
      have hvle := hv (heven_lt_odd ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩ hk1 hk')
      have h0 : v (foldedSpinePerm n ⟨k.val, by omega⟩) -
          v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) = 0 := Nat.sub_eq_zero_of_le hvle
      simp only [hk, reduceIte, h0, zero_add]
  simp_rw [hterm]
  -- Cast the alternating sum to `ℤ` to telescope cleanly into even and odd contributions
  have hcast : ((v (foldedSpinePerm n ⟨0, by omega⟩) + v (foldedSpinePerm n ⟨n - 1, by omega⟩) +
      ∑ k : Fin (n - 1),
        if k.val % 2 = 0 then
          v (foldedSpinePerm n ⟨k.val, by omega⟩) - v (foldedSpinePerm n ⟨k.val + 1, by omega⟩)
        else
          v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) -
            v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℕ) : ℤ) =
      (maxCyclicSpineTour v : ℤ) := by
    have hstep_z : ∀ k : Fin (n - 1),
        ((if k.val % 2 = 0 then
            v (foldedSpinePerm n ⟨k.val, by omega⟩) - v (foldedSpinePerm n ⟨k.val + 1, by omega⟩)
          else
            v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) -
              v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℕ) : ℤ) =
        (if k.val % 2 = 0 then (v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)
          else -(v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)) +
        (if (k.val + 1) % 2 = 0 then (v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)
          else -(v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)) := by
      intro k
      by_cases hk : k.val % 2 = 0
      · have hk1 : (k.val + 1) % 2 = 1 := by omega
        have hvle := hv (heven_lt_odd ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ hk hk1)
        simp only [hk, hk1, reduceIte, Nat.one_ne_zero]
        zify [hvle]
        ring
      · have hk' : k.val % 2 = 1 := by omega
        have hk1 : (k.val + 1) % 2 = 0 := by omega
        have hvle := hv (heven_lt_odd ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩ hk1 hk')
        simp only [hk, hk1, reduceIte]
        zify [hvle]
        ring
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl fun k _ ↦ hstep_z k,
      Finset.sum_add_distrib]
    let s : Fin n → ℤ := fun j ↦
      if j.val % 2 = 0 then (v (foldedSpinePerm n j) : ℤ) else -(v (foldedSpinePerm n j) : ℤ)
    have h0_add : (v (foldedSpinePerm n ⟨0, by omega⟩) : ℤ) +
        (∑ k : Fin (n - 1),
          if (k.val + 1) % 2 = 0 then (v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)
          else -(v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)) = ∑ j : Fin n, s j := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_succ]
      dsimp only [s, Fin.val_zero, Nat.zero_mod, reduceIte, Fin.val_succ]
      congr 1
    have hlast_add : (∑ k : Fin (n - 1),
        if k.val % 2 = 0 then (v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)
        else -(v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)) +
        (v (foldedSpinePerm n ⟨n - 1, by omega⟩) : ℤ) =
        (∑ j : Fin n, s j) +
          (if (n - 1) % 2 = 0 then 0 else 2 * (v (foldedSpinePerm n ⟨n - 1, by omega⟩) : ℤ)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hsum_s : (∑ k : Fin (m + 2 - 1),
          if k.val % 2 = 0 then (v (foldedSpinePerm (m + 2) ⟨k.val, by omega⟩) : ℤ)
          else -(v (foldedSpinePerm (m + 2) ⟨k.val, by omega⟩) : ℤ)) =
          ∑ x : Fin (m + 1), s x.castSucc := rfl
      have hlast_fin : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by simp)
      rw [hsum_s, hlast_fin]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      dsimp only [s]
      have hvl : (Fin.last (m + 1)).val = m + 1 := rfl
      have hvl2 : m + 2 - 1 = m + 1 := by omega
      rw [hvl, hvl2]
      split_ifs <;> ring
    have h2s : (∑ j : Fin n, s j) + (∑ j : Fin n, s j) +
        (if (n - 1) % 2 = 0 then 0 else 2 * (v (foldedSpinePerm n ⟨n - 1, by omega⟩) : ℤ)) =
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 0),
          (v (foldedSpinePerm n j) : ℤ)) -
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1 ∧ j.val < n - 1),
          (v (foldedSpinePerm n j) : ℤ)) := by
      have hsplit : ∑ j : Fin n, s j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 0),
            (v (foldedSpinePerm n j) : ℤ)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1),
            (v (foldedSpinePerm n j) : ℤ)) := by
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j : Fin n ↦ j.val % 2 = 0) s
        have hev : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 0), s j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 0),
              (v (foldedSpinePerm n j) : ℤ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [s, hj]
        have hodd : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val % 2 = 0), s j =
            - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1),
              (v (foldedSpinePerm n j) : ℤ) := by
          have hfilt : Finset.univ.filter (fun j : Fin n ↦ ¬ j.val % 2 = 0) =
              Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [s, hj]
        rw [← hpart, hev, hodd]
        ring
      rw [hsplit]
      by_cases hlast_odd : (n - 1) % 2 = 0
      · have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1 ∧ j.val < n - 1) =
            Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1) := by
          ext j
          have := j.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        simp only [hlast_odd, reduceIte, hfilt_eq]
        ring
      · have hfilt_split : Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1) =
            insert ⟨n - 1, by omega⟩
              (Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1 ∧ j.val < n - 1)) := by
          ext j
          have := j.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨n - 1, by omega⟩ : Fin n) ∉
            Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1 ∧ j.val < n - 1) := by
          simp
        simp only [hlast_odd, reduceIte, hfilt_split, Finset.sum_insert hnotmem]
        ring
    have heven_bij : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 0),
        (v (foldedSpinePerm n j) : ℤ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), (v i : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ foldedSpinePerm n j)
        (fun j hj ↦ by
          have hj2 := j.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [foldedSpinePerm_apply_val]
          dsimp only [foldedSpineIndex]
          simp only [hj, reduceIte]
          omega)
        (fun _ _ _ _ h ↦ (foldedSpinePerm n).injective h)
        (fun i hi ↦ by
          have hi2 := i.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨(foldedSpinePerm n).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (foldedSpinePerm n).apply_symm_apply i⟩
          rw [foldedSpinePerm_symm_apply_val]
          dsimp only [foldedSpineUnindex]
          split_ifs <;> omega)
        (fun _ _ ↦ rfl)
    have hodd_bij : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val % 2 = 1 ∧ j.val < n - 1),
        (v (foldedSpinePerm n j) : ℤ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val), (v i : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ foldedSpinePerm n j)
        (fun j hj ↦ by
          have hj2 := j.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [foldedSpinePerm_apply_val]
          dsimp only [foldedSpineIndex]
          simp only [hj.1, Nat.one_ne_zero, reduceIte]
          omega)
        (fun _ _ _ _ h ↦ (foldedSpinePerm n).injective h)
        (fun i hi ↦ by
          have hi2 := i.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨(foldedSpinePerm n).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (foldedSpinePerm n).apply_symm_apply i⟩
          rw [foldedSpinePerm_symm_apply_val]
          dsimp only [foldedSpineUnindex]
          split_ifs <;> omega)
        (fun _ _ ↦ rfl)
    have hmax_le : 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 + 1 ≤ i.val), v i) ≤
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (n + 1) / 2), v i) := by
      have hsum_le := sum_bot_le_sum_top v hv
      omega
    have hlin : (v (foldedSpinePerm n ⟨0, by omega⟩) : ℤ) +
        (v (foldedSpinePerm n ⟨n - 1, by omega⟩) : ℤ) +
        ((∑ k : Fin (n - 1),
          if k.val % 2 = 0 then (v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)
          else -(v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)) +
         ∑ k : Fin (n - 1),
          if (k.val + 1) % 2 = 0 then (v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)
          else -(v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)) =
        ((v (foldedSpinePerm n ⟨0, by omega⟩) : ℤ) +
          ∑ k : Fin (n - 1),
            if (k.val + 1) % 2 = 0 then (v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)
            else -(v (foldedSpinePerm n ⟨k.val + 1, by omega⟩) : ℤ)) +
        ((∑ k : Fin (n - 1),
            if k.val % 2 = 0 then (v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)
            else -(v (foldedSpinePerm n ⟨k.val, by omega⟩) : ℤ)) +
          (v (foldedSpinePerm n ⟨n - 1, by omega⟩) : ℤ)) := by ring
    rw [hlin, h0_add, hlast_add, ← add_assoc, h2s, maxCyclicSpineTour_def,
      Nat.cast_sub hmax_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum,
      heven_bij, hodd_bij]
    norm_num
  exact Int.ofNat.inj hcast

/-- **General sharp permutation upper bound for caterpillar Albertson irregularity**:
For every $n \ge 2$, every nonincreasing spine degree sequence $v : \mathrm{Fin}\,n \to \mathbb{N}$
with $v_i \ge 2$, and every permutation $\sigma \in S_n$,
$$\mathrm{irr}(\mathrm{Cat}(v \circ \sigma)) + 2 \le
  \sum_{i=0}^{n-1} (v_i - 1)(v_i - 2) + \mathrm{maxCyclicSpineTour}(v).$$ -/
theorem albertsonIndex_spineDegreeCaterpillar_perm_le {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ℕ} (hv : Antitone v) (hv2 : ∀ i, 2 ≤ v i) (σ : Equiv.Perm (Fin n)) :
    albertsonIndex (spineDegreeCaterpillar (v ∘ σ)) + 2 ≤
      (∑ i : Fin n, (v i - 1) * (v i - 2)) + maxCyclicSpineTour v := by
  change albertsonIndex (spineDegreeCaterpillar (fun i ↦ v (σ i))) + 2 ≤ _
  rw [albertsonIndex_spineDegreeCaterpillar_add_two hn (fun i ↦ hv2 (σ i))]
  rw [Equiv.sum_comp σ (fun i ↦ (v i - 1) * (v i - 2))]
  exact Nat.add_le_add_left (cyclicSpineTour_perm_le hn hv σ) _

/-- **General sharp maximizer for caterpillar Albertson irregularity**:
For every $n \ge 2$ and every nonincreasing spine degree sequence
$v : \mathrm{Fin}\,n \to \mathbb{N}$ with $v_i \ge 2$, the folded alternating ordering
`foldedSpinePerm n` attains the global maximum of $\mathrm{irr}(\mathrm{Cat}(v \circ \sigma))$
over all $\sigma \in S_n$. -/
theorem albertsonIndex_spineDegreeCaterpillar_foldedSpinePerm {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ℕ} (hv : Antitone v) (hv2 : ∀ i, 2 ≤ v i) :
    albertsonIndex (spineDegreeCaterpillar (v ∘ foldedSpinePerm n)) + 2 =
      (∑ i : Fin n, (v i - 1) * (v i - 2)) + maxCyclicSpineTour v := by
  change albertsonIndex
    (spineDegreeCaterpillar (fun i ↦ v (foldedSpinePerm n i))) + 2 = _
  rw [albertsonIndex_spineDegreeCaterpillar_add_two hn
      (fun i ↦ hv2 (foldedSpinePerm n i)),
    Equiv.sum_comp (foldedSpinePerm n) (fun i ↦ (v i - 1) * (v i - 2))]
  exact congrArg ((∑ i : Fin n, (v i - 1) * (v i - 2)) + ·)
    (cyclicSpineTour_foldedSpinePerm hn hv)

/-- Real-valued canonical `albertsonIrregularity` upper bound over all spine permutations
$\sigma \in S_n$. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_perm_le {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ℕ} (hv : Antitone v) (hv2 : ∀ i, 2 ≤ v i) (σ : Equiv.Perm (Fin n)) :
    (spineDegreeCaterpillar (v ∘ σ)).albertsonIrregularity + 2 ≤
      ((∑ i : Fin n, (v i - 1) * (v i - 2) : ℕ) : ℝ) + (maxCyclicSpineTour v : ℝ) := by
  rw [← coe_albertsonIndex_eq]
  exact_mod_cast albertsonIndex_spineDegreeCaterpillar_perm_le hn hv hv2 σ

/-- Real-valued canonical `albertsonIrregularity` attainment by `foldedSpinePerm n`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_foldedSpinePerm {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ℕ} (hv : Antitone v) (hv2 : ∀ i, 2 ≤ v i) :
    (spineDegreeCaterpillar (v ∘ foldedSpinePerm n)).albertsonIrregularity + 2 =
      ((∑ i : Fin n, (v i - 1) * (v i - 2) : ℕ) : ℝ) + (maxCyclicSpineTour v : ℝ) := by
  rw [← coe_albertsonIndex_eq]
  exact_mod_cast albertsonIndex_spineDegreeCaterpillar_foldedSpinePerm hn hv hv2

end GeneralExtremal

/-! ### 4. Four-Vertex Exact Minimum/Maximum Formulas and Example 2 Extremality -/

section FourVertexSectionFour

/-- **Exact 4-vertex minimum formula (Section 4 Python `irr_sigma_min`)**: For any
nonincreasing 4-tuple $a \ge b \ge c \ge d \ge 2$ and every spine permutation $\sigma \in S_4$,
$$(a - 1)^2 + (b - 1)^2 + (c - 1)^2 + (d - 1)^2 + (a - b - c - d + 2)
  \le \mathrm{irr}(\mathrm{Cat}((a, b, c, d) \circ \sigma)),$$
with equality attained by the descending spine ordering `(a, b, c, d)`. -/
theorem albertsonIndex_spineDegreeCaterpillar_four_min {a b c d : ℕ}
    (hd : 2 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin 4)) :
    (((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + ((d : ℤ) - 1) ^ 2 +
        ((a : ℤ) - (b : ℤ) - (c : ℤ) - (d : ℤ) + 2) ≤
      (albertsonIndex (spineDegreeCaterpillar (![a, b, c, d] ∘ σ)) : ℤ)) ∧
    (((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + ((d : ℤ) - 1) ^ 2 +
        ((a : ℤ) - (b : ℤ) - (c : ℤ) - (d : ℤ) + 2) =
      (albertsonIndex (spineDegreeCaterpillar ![a, b, c, d]) : ℤ)) := by
  let v : Fin 4 → ℕ := ![a, b, c, d]
  have hv2 : ∀ i : Fin 4, 2 ≤ v i := fun i ↦ by fin_cases i <;> dsimp [v] <;> omega
  have hv_le_a : ∀ i : Fin 4, v i ≤ a := fun i ↦ by fin_cases i <;> dsimp [v] <;> omega
  have hsum : ∑ i : Fin 4, (v i - 1) * (v i - 2) =
      (a - 1) * (a - 2) + (b - 1) * (b - 2) + (c - 1) * (c - 2) + (d - 1) * (d - 2) := by
    rw [Fin.sum_univ_four]
    dsimp [v]
  have hmin_tour : 2 * a ≤ cyclicSpineTour (by decide : 2 ≤ 4) (v ∘ σ) := by
    rw [cyclicSpineTour_def]
    change 2 * a ≤ v (σ 0) + v (σ 3) + ∑ k : Fin 3,
      ((v (σ ⟨k.val, by omega⟩) - v (σ ⟨k.val + 1, by omega⟩)) +
        (v (σ ⟨k.val + 1, by omega⟩) - v (σ ⟨k.val, by omega⟩)))
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    change 2 * a ≤ v (σ 0) + v (σ 3) +
      ((v (σ 0) - v (σ 1)) + (v (σ 1) - v (σ 0)) +
        ((v (σ 1) - v (σ 2)) + (v (σ 2) - v (σ 1))) +
        ((v (σ 2) - v (σ 3)) + (v (σ 3) - v (σ 2))))
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ k = 0 := ⟨σ.symm 0, σ.apply_symm_apply 0⟩
    have hle0 := hv_le_a (σ 0)
    have hle1 := hv_le_a (σ 1)
    have hle2 := hv_le_a (σ 2)
    have hle3 := hv_le_a (σ 3)
    fin_cases k
    · have hv0 : v (σ 0) = a := congrArg v hk
      omega
    · have hv1 : v (σ 1) = a := congrArg v hk
      omega
    · have hv2' : v (σ 2) = a := congrArg v hk
      omega
    · have hv3 : v (σ 3) = a := congrArg v hk
      omega
  have hadd_perm := albertsonIndex_spineDegreeCaterpillar_add_two (by decide : 2 ≤ 4)
    (fun i ↦ hv2 (σ i))
  change albertsonIndex (spineDegreeCaterpillar (v ∘ σ)) + 2 =
    (∑ i : Fin 4, (v (σ i) - 1) * (v (σ i) - 2)) + cyclicSpineTour (by decide : 2 ≤ 4) (v ∘ σ)
    at hadd_perm
  rw [Equiv.sum_comp σ (fun i ↦ (v i - 1) * (v i - 2)), hsum] at hadd_perm
  have hid_eq : albertsonIndex (spineDegreeCaterpillar ![a, b, c, d]) =
      (a - 1) ^ 2 + (b - 1) * (b - 2) + (c - 1) * (c - 2) + (d - 1) ^ 2 +
        ((a - b) + (b - a)) + ((b - c) + (c - b)) + ((c - d) + (d - c)) :=
    albertsonIndex_spineDegreeCaterpillar_four (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · have h2a : (2 : ℤ) * (a : ℤ) ≤ (cyclicSpineTour (by decide : 2 ≤ 4) (v ∘ σ) : ℤ) := by
      exact_mod_cast hmin_tour
    have hadd_z : (albertsonIndex (spineDegreeCaterpillar (v ∘ σ)) : ℤ) + 2 =
        (((a - 1) * (a - 2) + (b - 1) * (b - 2) + (c - 1) * (c - 2) +
          (d - 1) * (d - 2) : ℕ) : ℤ) + (cyclicSpineTour (by decide : 2 ≤ 4) (v ∘ σ) : ℤ) := by
      exact_mod_cast hadd_perm
    zify [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 2 ≤ a),
      Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 2 ≤ b),
      Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_sub (by omega : 2 ≤ c),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd] at hadd_z
    linarith
  · rw [hid_eq, Nat.sub_eq_zero_of_le hba, Nat.sub_eq_zero_of_le hcb, Nat.sub_eq_zero_of_le hdc]
    simp only [add_zero]
    zify [Nat.cast_sub hd, Nat.cast_sub hdc, Nat.cast_sub hcb, Nat.cast_sub hba,
      Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b),
      Nat.cast_sub (by omega : 2 ≤ b), Nat.cast_sub (by omega : 1 ≤ c),
      Nat.cast_sub (by omega : 2 ≤ c), Nat.cast_sub (by omega : 1 ≤ d)]
    ring

/-- **Exact 4-vertex maximum formula (Section 4 Python `irr_sigma_max`)**: For any
nonincreasing 4-tuple $a \ge b \ge c \ge d \ge 2$ and every spine permutation $\sigma \in S_4$,
$$\mathrm{irr}(\mathrm{Cat}((a, b, c, d) \circ \sigma))
  \le (a - 1)^2 + (b - 1)^2 + (c - 1)^2 + (d - 1)^2 + (a + b - c - 3d + 2),$$
with equality attained by `(a, c, d, b)` (as well as `(b, c, d, a)`). -/
theorem albertsonIndex_spineDegreeCaterpillar_four_max {a b c d : ℕ}
    (hd : 2 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin 4)) :
    ((albertsonIndex (spineDegreeCaterpillar (![a, b, c, d] ∘ σ)) : ℤ) ≤
      ((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + ((d : ℤ) - 1) ^ 2 +
        ((a : ℤ) + (b : ℤ) - (c : ℤ) - 3 * (d : ℤ) + 2)) ∧
    (((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + ((d : ℤ) - 1) ^ 2 +
        ((a : ℤ) + (b : ℤ) - (c : ℤ) - 3 * (d : ℤ) + 2) =
      (albertsonIndex (spineDegreeCaterpillar ![a, c, d, b]) : ℤ)) := by
  let τ : Equiv.Perm (Fin 4) :=
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2],
      fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : ![a, b, c, d] ∘ σ = ![b, c, d, a] ∘ (σ.trans τ.symm) := by
    ext i
    simp only [Function.comp_apply, Equiv.trans_apply]
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, σ i = j := ⟨σ i, rfl⟩
    rw [hj]
    fin_cases j <;> rfl
  have hle : albertsonIndex (spineDegreeCaterpillar (![a, b, c, d] ∘ σ)) ≤
      albertsonIndex (spineDegreeCaterpillar ![b, c, d, a]) := by
    rw [hcomp]
    exact albertsonIndex_spineDegreeCaterpillar_perm_le_four hd hdc hcb hba (σ.trans τ.symm)
  have hbcda : albertsonIndex (spineDegreeCaterpillar ![b, c, d, a]) =
      (b - 1) ^ 2 + (c - 1) * (c - 2) + (d - 1) * (d - 2) + (a - 1) ^ 2 +
        ((b - c) + (c - b)) + ((c - d) + (d - c)) + ((d - a) + (a - d)) :=
    albertsonIndex_spineDegreeCaterpillar_four (by omega) (by omega) hd (by omega)
  have hacdb : albertsonIndex (spineDegreeCaterpillar ![a, c, d, b]) =
      (a - 1) ^ 2 + (c - 1) * (c - 2) + (d - 1) * (d - 2) + (b - 1) ^ 2 +
        ((a - c) + (c - a)) + ((c - d) + (d - c)) + ((d - b) + (b - d)) :=
    albertsonIndex_spineDegreeCaterpillar_four (by omega) (by omega) hd (by omega)
  have hda : d ≤ a := by omega
  have hdb : d ≤ b := by omega
  have hca : c ≤ a := by omega
  have heval_bcda : (albertsonIndex (spineDegreeCaterpillar ![b, c, d, a]) : ℤ) =
      ((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + ((d : ℤ) - 1) ^ 2 +
        ((a : ℤ) + (b : ℤ) - (c : ℤ) - 3 * (d : ℤ) + 2) := by
    rw [hbcda, Nat.sub_eq_zero_of_le hcb, Nat.sub_eq_zero_of_le hdc, Nat.sub_eq_zero_of_le hda]
    simp only [add_zero, zero_add]
    zify [Nat.cast_sub hcb, Nat.cast_sub hdc, Nat.cast_sub hda,
      Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 1 ≤ c),
      Nat.cast_sub (by omega : 2 ≤ c), Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ a)]
    ring
  have heval_acdb : (albertsonIndex (spineDegreeCaterpillar ![a, c, d, b]) : ℤ) =
      ((a : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 1) ^ 2 + ((d : ℤ) - 1) ^ 2 +
        ((a : ℤ) + (b : ℤ) - (c : ℤ) - 3 * (d : ℤ) + 2) := by
    rw [hacdb, Nat.sub_eq_zero_of_le hca, Nat.sub_eq_zero_of_le hdc, Nat.sub_eq_zero_of_le hdb]
    simp only [add_zero, zero_add]
    zify [Nat.cast_sub hca, Nat.cast_sub hdc, Nat.cast_sub hdb,
      Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ c),
      Nat.cast_sub (by omega : 2 ≤ c), Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ b)]
    ring
  exact ⟨(Int.ofNat_le.mpr hle).trans_eq heval_bcda, heval_acdb.symm⟩

/-- **Example 1 (global min/max bounds over $S_4$)**: Over all $4!$ permutations of the
spine degree sequence `(10, 8, 3, 2)`, the Albertson irregularity satisfies
`134 ≤ irr ≤ 146`, with minimum `134` attained by `(10, 8, 3, 2)` and maximum `146` attained
by `(10, 3, 2, 8)`. -/
theorem example1_albertsonIndex_extremum (σ : Equiv.Perm (Fin 4)) :
    (134 ≤ albertsonIndex (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)) ∧
      albertsonIndex (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)) ≤ 146) ∧
    albertsonIndex (spineDegreeCaterpillar ![10, 8, 3, 2]) = 134 ∧
    albertsonIndex (spineDegreeCaterpillar ![10, 3, 2, 8]) = 146 := by
  have hmin := albertsonIndex_spineDegreeCaterpillar_four_min
    (by decide : (2 : ℕ) ≤ 2) (by decide : (2 : ℕ) ≤ 3) (by decide : (3 : ℕ) ≤ 8)
    (by decide : (8 : ℕ) ≤ 10) σ
  have hmax := albertsonIndex_spineDegreeCaterpillar_four_max
    (by decide : (2 : ℕ) ≤ 2) (by decide : (2 : ℕ) ≤ 3) (by decide : (3 : ℕ) ≤ 8)
    (by decide : (8 : ℕ) ≤ 10) σ
  norm_num at hmin hmax
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- **Example 2 (global min/max bounds over $S_4$)**: Over all $4!$ permutations of the
spine degree sequence `(8, 5, 3, 2)`, the Albertson irregularity satisfies
`70 ≤ irr ≤ 76`, with minimum `70` attained by `(8, 5, 3, 2)` and maximum `76` attained
by `(8, 3, 2, 5)`. -/
theorem example2_albertsonIndex_extremum (σ : Equiv.Perm (Fin 4)) :
    (70 ≤ albertsonIndex (spineDegreeCaterpillar (![8, 5, 3, 2] ∘ σ)) ∧
      albertsonIndex (spineDegreeCaterpillar (![8, 5, 3, 2] ∘ σ)) ≤ 76) ∧
    albertsonIndex (spineDegreeCaterpillar ![8, 5, 3, 2]) = 70 ∧
    albertsonIndex (spineDegreeCaterpillar ![8, 3, 2, 5]) = 76 := by
  have hmin := albertsonIndex_spineDegreeCaterpillar_four_min
    (by decide : (2 : ℕ) ≤ 2) (by decide : (2 : ℕ) ≤ 3) (by decide : (3 : ℕ) ≤ 5)
    (by decide : (5 : ℕ) ≤ 8) σ
  have hmax := albertsonIndex_spineDegreeCaterpillar_four_max
    (by decide : (2 : ℕ) ≤ 2) (by decide : (2 : ℕ) ≤ 3) (by decide : (3 : ℕ) ≤ 5)
    (by decide : (5 : ℕ) ≤ 8) σ
  norm_num at hmin hmax
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_spineDegreeCaterpillar_four_min`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_four_min {a b c d : ℕ}
    (hd : 2 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin 4)) :
    (((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) ^ 2 + ((c : ℝ) - 1) ^ 2 + ((d : ℝ) - 1) ^ 2 +
        ((a : ℝ) - (b : ℝ) - (c : ℝ) - (d : ℝ) + 2) ≤
      (spineDegreeCaterpillar (![a, b, c, d] ∘ σ)).albertsonIrregularity) ∧
    (((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) ^ 2 + ((c : ℝ) - 1) ^ 2 + ((d : ℝ) - 1) ^ 2 +
        ((a : ℝ) - (b : ℝ) - (c : ℝ) - (d : ℝ) + 2) =
      (spineDegreeCaterpillar ![a, b, c, d]).albertsonIrregularity) := by
  have h := albertsonIndex_spineDegreeCaterpillar_four_min hd hdc hcb hba σ
  rw [← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_spineDegreeCaterpillar_four_max`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_four_max {a b c d : ℕ}
    (hd : 2 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin 4)) :
    ((spineDegreeCaterpillar (![a, b, c, d] ∘ σ)).albertsonIrregularity ≤
      ((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) ^ 2 + ((c : ℝ) - 1) ^ 2 + ((d : ℝ) - 1) ^ 2 +
        ((a : ℝ) + (b : ℝ) - (c : ℝ) - 3 * (d : ℝ) + 2)) ∧
    (((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) ^ 2 + ((c : ℝ) - 1) ^ 2 + ((d : ℝ) - 1) ^ 2 +
        ((a : ℝ) + (b : ℝ) - (c : ℝ) - 3 * (d : ℝ) + 2) =
      (spineDegreeCaterpillar ![a, c, d, b]).albertsonIrregularity) := by
  have h := albertsonIndex_spineDegreeCaterpillar_four_max hd hdc hcb hba σ
  rw [← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`example1_albertsonIndex_extremum`. -/
theorem example1_albertsonIrregularity_extremum (σ : Equiv.Perm (Fin 4)) :
    (134 ≤ (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)).albertsonIrregularity ∧
      (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)).albertsonIrregularity ≤ 146) ∧
    (spineDegreeCaterpillar ![10, 8, 3, 2]).albertsonIrregularity = 134 ∧
    (spineDegreeCaterpillar ![10, 3, 2, 8]).albertsonIrregularity = 146 := by
  have h := example1_albertsonIndex_extremum σ
  rw [← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq]
  exact ⟨⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2⟩,
    by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

/-- **Example 1 ($\sigma$-index global min/max bounds over $S_4$)**: Over all $4!$ permutations of
the spine degree sequence `(10, 8, 3, 2)`, the $\sigma$-index satisfies `1040 ≤ σ ≤ 1166`, with
minimum `1040` attained by `(3, 10, 8, 2)` and maximum `1166` attained by `(10, 2, 3, 8)`. -/
theorem example1_sigmaIndex_extremum (σ : Equiv.Perm (Fin 4)) :
    (1040 ≤ sigmaIndex (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)) ∧
      sigmaIndex (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)) ≤ 1166) ∧
    sigmaIndex (spineDegreeCaterpillar ![3, 10, 8, 2]) = 1040 ∧
    sigmaIndex (spineDegreeCaterpillar ![10, 2, 3, 8]) = 1166 := by
  have hbound : 1040 ≤ sigmaIndex (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)) ∧
      sigmaIndex (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)) ≤ 1166 := by
    let v : Fin 4 → ℕ := ![10, 8, 3, 2]
    have hv2 : ∀ i : Fin 4, 2 ≤ v i := fun i ↦ by fin_cases i <;> decide
    have hcomp : v ∘ σ = ![v (σ 0), v (σ 1), v (σ 2), v (σ 3)] := by
      ext i; fin_cases i <;> rfl
    change 1040 ≤ sigmaIndex (spineDegreeCaterpillar (v ∘ σ)) ∧
      sigmaIndex (spineDegreeCaterpillar (v ∘ σ)) ≤ 1166
    rw [hcomp, sigmaIndex_spineDegreeCaterpillar_four (by have := hv2 (σ 0); omega)
      (hv2 (σ 1)) (hv2 (σ 2)) (by have := hv2 (σ 3); omega)]
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    have h0 := hfin4 (σ 0)
    have h1 := hfin4 (σ 1)
    have h2 := hfin4 (σ 2)
    have h3 := hfin4 (σ 3)
    have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have hne03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
    have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have hne13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
    have hne23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 | h3 <;>
      first | exact absurd (h0.trans h1.symm) hne01 | exact absurd (h0.trans h2.symm) hne02 |
        exact absurd (h0.trans h3.symm) hne03 | exact absurd (h1.trans h2.symm) hne12 |
        exact absurd (h1.trans h3.symm) hne13 | exact absurd (h2.trans h3.symm) hne23 |
        (rw [h0, h1, h2, h3]; decide)
  refine ⟨hbound, ?_, ?_⟩ <;>
    rw [sigmaIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide) (by decide)] <;>
    decide

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`example1_sigmaIndex_extremum`. -/
theorem example1_sigmaIrregularity_extremum (σ : Equiv.Perm (Fin 4)) :
    (1040 ≤ (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)).sigmaIrregularity ∧
      (spineDegreeCaterpillar (![10, 8, 3, 2] ∘ σ)).sigmaIrregularity ≤ 1166) ∧
    (spineDegreeCaterpillar ![3, 10, 8, 2]).sigmaIrregularity = 1040 ∧
    (spineDegreeCaterpillar ![10, 2, 3, 8]).sigmaIrregularity = 1166 := by
  have h := example1_sigmaIndex_extremum σ
  rw [← coe_sigmaIndex_eq, ← coe_sigmaIndex_eq, ← coe_sigmaIndex_eq]
  exact ⟨⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2⟩,
    by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`example2_albertsonIndex_extremum`. -/
theorem example2_albertsonIrregularity_extremum (σ : Equiv.Perm (Fin 4)) :
    (70 ≤ (spineDegreeCaterpillar (![8, 5, 3, 2] ∘ σ)).albertsonIrregularity ∧
      (spineDegreeCaterpillar (![8, 5, 3, 2] ∘ σ)).albertsonIrregularity ≤ 76) ∧
    (spineDegreeCaterpillar ![8, 5, 3, 2]).albertsonIrregularity = 70 ∧
    (spineDegreeCaterpillar ![8, 3, 2, 5]).albertsonIrregularity = 76 := by
  have h := example2_albertsonIndex_extremum σ
  rw [← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq, ← coe_albertsonIndex_eq]
  exact ⟨⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2⟩,
    by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

end FourVertexSectionFour

end Papers.arxiv_2506_08213
