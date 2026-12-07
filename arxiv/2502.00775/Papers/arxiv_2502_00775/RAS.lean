module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, El Mehdi Saad, Peter
   Richtárik, Francesco Orabona, "ATA: Adaptive Task Allocation for Efficient Resource
   Management in Distributed Machine Learning", arXiv:2502.00775 (v2),
   https://arxiv.org/abs/2502.00775. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Recursive Allocation Selection (RAS) and Proxy-Loss Combinatorics

Formalization of the action space, proxy loss, Recursive Allocation Selection (`RAS`) subroutine,
optimality, minimal argmax cardinality, balanced allocation lemma, over-allocation threshold `k_i`,
and Borel measurability from *ATA: Adaptive Task Allocation for Efficient Resource Management in
Distributed Machine Learning* (`arXiv:2502.00775v2`).

## Main declarations

* `Papers.arxiv_2502_00775.ActionSet`, `ActionFinset`: budget-`B` integer allocations on `Fin n`.
* `Papers.arxiv_2502_00775.proxyLoss`, `argmaxSet`, `argmaxCard`: max-product proxy loss
  `\ell(a, \mu) = \max_i a_i \mu_i` and its maximizing index set.
* `Papers.arxiv_2502_00775.RAS`: Recursive Allocation Selection on arbitrary score vectors via
  `Tuple.sort`.
* `Papers.arxiv_2502_00775.ras_optimality`: optimality of `RAS` for the proxy loss.
* `Papers.arxiv_2502_00775.ras_minimal_cardinality`: minimal `argmaxCard` among optimal
  allocations.
* `Papers.arxiv_2502_00775.ras_balanced`: balancedness `a_j x_j ≤ (a_i + 1) x_i`.
* `Papers.arxiv_2502_00775.overAllocStep`: over-allocation gap `k_i ∈ {1, 2}`.
* `Papers.arxiv_2502_00775.measurable_ras`: Borel measurability of `s ↦ RAS s B`.

## Source correspondence

* `Sections/algorithm.tex`: `\label{eq:def_l}`.
* `Sections/theoretical.tex`: `\label{def:ki}`.
* `Sections/appendix_Arto.tex`: `\label{alg:RAS}`, `\label{thm:minimal_cardinality}`.
* `Sections/appendix_Mehdi.tex`: `\label{lem:1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory

namespace Papers.arxiv_2502_00775

/-! ### Action space, proxy loss, and argmax cardinality -/

section ProxyLoss

/-- The feasible allocation set `\mathcal{A} = \{a \in \mathbb{N}^n : \sum_i a_i = B\}`. -/
def ActionSet (n B : ℕ) : Set (Fin n → ℕ) :=
  {a | ∑ i : Fin n, a i = B}

/-- Definitional expansion of `ActionSet`. -/
lemma actionSet_def (n B : ℕ) : ActionSet n B = {a : Fin n → ℕ | ∑ i : Fin n, a i = B} := by rfl

/-- Membership in `ActionSet`. -/
@[simp, grind =]
lemma mem_actionSet_iff {n B : ℕ} {a : Fin n → ℕ} :
    a ∈ ActionSet n B ↔ ∑ i : Fin n, a i = B := by rfl

/-- Finite enumeration of `ActionSet n B`. -/
def ActionFinset (n B : ℕ) : Finset (Fin n → ℕ) :=
  let _ := Classical.decEq (Fin n → ℕ)
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (B + 1)).filter fun a ↦ ∑ i, a i = B

/-- Membership in `ActionFinset`. -/
@[simp, grind =]
lemma mem_actionFinset_iff {n B : ℕ} {a : Fin n → ℕ} :
    a ∈ ActionFinset n B ↔ a ∈ ActionSet n B := by
  classical
  simp only [ActionFinset, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff,
    mem_actionSet_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  calc a i ≤ ∑ j : Fin n, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    _ = B := h

/-- Whenever `0 < n`, `ActionSet n B` is nonempty. -/
lemma actionSet_nonempty {n B : ℕ} (hn : 0 < n) : (ActionSet n B).Nonempty := by
  refine ⟨fun i ↦ if i.val = 0 then B else 0, ?_⟩
  rw [mem_actionSet_iff]
  let i₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
  simp only [i₀, ↓reduceIte]
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  simp only [mem_erase, ne_eq, Fin.ext_iff] at hj
  simp [hj.1]

/-- Whenever `0 < n`, `ActionFinset n B` is nonempty. -/
lemma actionFinset_nonempty {n B : ℕ} (hn : 0 < n) : (ActionFinset n B).Nonempty := by
  obtain ⟨a, ha⟩ := actionSet_nonempty (B := B) hn
  exact ⟨a, mem_actionFinset_iff.mpr ha⟩

/-- Proxy loss `\ell(a, \mu) = \max_{i \in [n]} a_i \mu_i` (`0` if `n = 0`). -/
def proxyLoss {n : ℕ} (a : Fin n → ℕ) (μ : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i ↦ (a i : ℝ) * μ i)
  else 0

/-- Definitional expansion of `proxyLoss`. -/
lemma proxyLoss_eq_sup' {n : ℕ} (h : (Finset.univ : Finset (Fin n)).Nonempty)
    (a : Fin n → ℕ) (μ : Fin n → ℝ) :
    proxyLoss a μ = Finset.univ.sup' h (fun i ↦ (a i : ℝ) * μ i) := by
  simp [proxyLoss, h]

/-- Each coordinate product is at most `proxyLoss`. -/
lemma mul_le_proxyLoss {n : ℕ} (a : Fin n → ℕ) (μ : Fin n → ℝ) (i : Fin n) :
    (a i : ℝ) * μ i ≤ proxyLoss a μ := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  rw [proxyLoss_eq_sup' h]
  exact Finset.le_sup' (fun j ↦ (a j : ℝ) * μ j) (mem_univ i)

/-- Universal characterization of `proxyLoss a μ ≤ c` when `0 < n`. -/
lemma proxyLoss_le_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℕ} {μ : Fin n → ℝ} {c : ℝ} :
    proxyLoss a μ ≤ c ↔ ∀ i : Fin n, (a i : ℝ) * μ i ≤ c := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  rw [proxyLoss_eq_sup' h, Finset.sup'_le_iff]
  exact ⟨fun H i ↦ H i (mem_univ i), fun H i _ ↦ H i⟩

/-- Whenever `0 < n`, some index attains `proxyLoss a μ`. -/
lemma exists_eq_proxyLoss {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (μ : Fin n → ℝ) :
    ∃ i : Fin n, (a i : ℝ) * μ i = proxyLoss a μ := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  rw [proxyLoss_eq_sup' h]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ (a j : ℝ) * μ j)
  exact ⟨i, hi.symm⟩

/-- Nonnegativity of `proxyLoss` for nonnegative scores. -/
lemma proxyLoss_nonneg {n : ℕ} {a : Fin n → ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ proxyLoss a μ := by
  by_cases hn : 0 < n
  · obtain ⟨i, hi⟩ := exists_eq_proxyLoss hn a μ
    rw [← hi]
    exact mul_nonneg (Nat.cast_nonneg _) (hμ i)
  · have h0 : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨i, _⟩ ↦ hn i.pos
    simp [proxyLoss, h0]

/-- Coordinatewise monotonicity of `proxyLoss` in the allocation for nonnegative scores. -/
lemma proxyLoss_mono_left {n : ℕ} {a b : Fin n → ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hab : ∀ i, a i ≤ b i) :
    proxyLoss a μ ≤ proxyLoss b μ := by
  by_cases hn : 0 < n
  · rw [proxyLoss_le_iff hn]
    intro i
    calc (a i : ℝ) * μ i ≤ (b i : ℝ) * μ i :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hab i)) (hμ i)
      _ ≤ proxyLoss b μ := mul_le_proxyLoss b μ i
  · have h0 : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨i, _⟩ ↦ hn i.pos
    simp [proxyLoss, h0]

/-- Upper bound `proxyLoss a μ ≤ B * μ i` for some `i` when `a ∈ ActionSet n B` and `μ ≥ 0`. -/
lemma proxyLoss_le_mul_max {n B : ℕ} (hn : 0 < n) {a : Fin n → ℕ} (ha : a ∈ ActionSet n B)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    ∃ i : Fin n, proxyLoss a μ ≤ (B : ℝ) * μ i := by
  obtain ⟨i, hi⟩ := exists_eq_proxyLoss hn a μ
  refine ⟨i, ?_⟩
  rw [← hi]
  have hai : a i ≤ B := by
    calc a i ≤ ∑ j : Fin n, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      _ = B := mem_actionSet_iff.mp ha
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hai) (hμ i)

/-- Permuting indices simultaneously leaves `proxyLoss` invariant. -/
lemma proxyLoss_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℕ) (s : Fin n → ℝ) :
    proxyLoss (fun i ↦ h (σ.symm i)) s = proxyLoss h (s ∘ σ) := by
  by_cases hn : 0 < n
  · refine le_antisymm ?_ ?_
    · rw [proxyLoss_le_iff hn]
      intro i
      simpa using mul_le_proxyLoss h (s ∘ σ) (σ.symm i)
    · rw [proxyLoss_le_iff hn]
      intro j
      simpa using mul_le_proxyLoss (fun i ↦ h (σ.symm i)) s (σ j)
  · have h0 : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨i, _⟩ ↦ hn i.pos
    simp [proxyLoss, h0]

/-- The set of indices attaining `proxyLoss a s`. -/
def argmaxSet {n : ℕ} (a : Fin n → ℕ) (s : Fin n → ℝ) : Finset (Fin n) :=
  let _ := Classical.decEq ℝ
  Finset.univ.filter fun i ↦ (a i : ℝ) * s i = proxyLoss a s

/-- Membership in `argmaxSet`. -/
@[simp, grind =]
lemma mem_argmaxSet_iff {n : ℕ} {a : Fin n → ℕ} {s : Fin n → ℝ} {i : Fin n} :
    i ∈ argmaxSet a s ↔ (a i : ℝ) * s i = proxyLoss a s := by
  classical
  simp [argmaxSet]

/-- Whenever `0 < n`, `argmaxSet a s` is nonempty. -/
lemma argmaxSet_nonempty {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (s : Fin n → ℝ) :
    (argmaxSet a s).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_proxyLoss hn a s
  exact ⟨i, mem_argmaxSet_iff.mpr hi⟩

/-- Cardinality of the maximizing index set `\argmax_{i \in [n]} a_i s_i`. -/
def argmaxCard {n : ℕ} (a : Fin n → ℕ) (s : Fin n → ℝ) : ℕ :=
  (argmaxSet a s).card

/-- Definitional expansion of `argmaxCard`. -/
lemma argmaxCard_def {n : ℕ} (a : Fin n → ℕ) (s : Fin n → ℝ) :
    argmaxCard a s = (argmaxSet a s).card := by rfl

/-- Whenever `0 < n`, `1 ≤ argmaxCard a s`. -/
lemma one_le_argmaxCard {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (s : Fin n → ℝ) :
    1 ≤ argmaxCard a s :=
  Finset.card_pos.mpr (argmaxSet_nonempty hn a s)

/-- Permuting indices preserves `argmaxCard`. -/
lemma argmaxCard_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℕ) (s : Fin n → ℝ) :
    argmaxCard (fun i ↦ h (σ.symm i)) s = argmaxCard h (s ∘ σ) := by
  rw [argmaxCard_def, argmaxCard_def]
  refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
  · intro i hi
    rw [mem_argmaxSet_iff] at hi ⊢
    simpa [proxyLoss_perm] using hi
  · intro i₁ _ i₂ _ h12
    exact σ.symm.injective h12
  · intro j hj
    refine ⟨σ j, ?_, by simp⟩
    rw [mem_argmaxSet_iff] at hj ⊢
    simpa [proxyLoss_perm] using hj

end ProxyLoss

/-! ### Recursive Allocation Selection (`RAS`) -/

section RASCore

private def stepAlloc {n : ℕ} (a : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  fun i ↦ a i + if i = j then 1 else 0

private lemma stepAlloc_apply {n : ℕ} (a : Fin n → ℕ) (j i : Fin n) :
    stepAlloc a j i = a i + if i = j then 1 else 0 := rfl

private lemma sum_stepAlloc {n : ℕ} (a : Fin n → ℕ) (j : Fin n) :
    ∑ i : Fin n, stepAlloc a j i = (∑ i : Fin n, a i) + 1 := by
  simp only [stepAlloc, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

private def activePrefix {n : ℕ} (a : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ k : Fin n, k < j → a k ≠ 0

private lemma zero_mem_activePrefix {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) :
    ⟨0, hn⟩ ∈ activePrefix a := by
  simp only [activePrefix, mem_filter, mem_univ, true_and]
  intro k hk
  exact absurd hk (Nat.not_lt_zero k.val)

private def rasStepSorted {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (a : Fin n → ℕ) : Fin n :=
  let P := activePrefix a
  have hP : P.Nonempty := ⟨⟨0, hn⟩, zero_mem_activePrefix hn a⟩
  let lossImg := P.image fun j ↦ proxyLoss (stepAlloc a j) s
  let minLoss := lossImg.min' (Finset.image_nonempty.mpr hP)
  let M := P.filter fun j ↦ proxyLoss (stepAlloc a j) s = minLoss
  have hM : M.Nonempty := by
    obtain ⟨j, hjP, hjEq⟩ := Finset.mem_image.mp (Finset.min'_mem lossImg _)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjP, hjEq⟩⟩
  let cardImg := M.image fun j ↦ argmaxCard (stepAlloc a j) s
  let minCard := cardImg.min' (Finset.image_nonempty.mpr hM)
  let M' := M.filter fun j ↦ argmaxCard (stepAlloc a j) s = minCard
  have hM' : M'.Nonempty := by
    obtain ⟨j, hjM, hjEq⟩ := Finset.mem_image.mp (Finset.min'_mem cardImg _)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjM, hjEq⟩⟩
  M'.min' hM'

private lemma rasStepSorted_eq_iff {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (a : Fin n → ℕ)
    (j : Fin n) :
    rasStepSorted hn s a = j ↔
      j ∈ activePrefix a ∧
        (∀ i ∈ activePrefix a,
          proxyLoss (stepAlloc a j) s ≤ proxyLoss (stepAlloc a i) s) ∧
        (∀ i ∈ activePrefix a,
          proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s →
            argmaxCard (stepAlloc a j) s ≤ argmaxCard (stepAlloc a i) s) ∧
        (∀ i ∈ activePrefix a,
          proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s →
            argmaxCard (stepAlloc a i) s ≤ argmaxCard (stepAlloc a j) s → j ≤ i) := by
  dsimp only [rasStepSorted]
  set P := activePrefix a
  have hP : P.Nonempty := ⟨⟨0, hn⟩, zero_mem_activePrefix hn a⟩
  set lossImg := P.image fun k ↦ proxyLoss (stepAlloc a k) s
  set minLoss := lossImg.min' (Finset.image_nonempty.mpr hP)
  set M := P.filter fun k ↦ proxyLoss (stepAlloc a k) s = minLoss
  have hM : M.Nonempty := by
    obtain ⟨k, hkP, hkEq⟩ := Finset.mem_image.mp (Finset.min'_mem lossImg _)
    exact ⟨k, Finset.mem_filter.mpr ⟨hkP, hkEq⟩⟩
  set cardImg := M.image fun k ↦ argmaxCard (stepAlloc a k) s
  set minCard := cardImg.min' (Finset.image_nonempty.mpr hM)
  set M' := M.filter fun k ↦ argmaxCard (stepAlloc a k) s = minCard
  have hM' : M'.Nonempty := by
    obtain ⟨k, hkM, hkEq⟩ := Finset.mem_image.mp (Finset.min'_mem cardImg _)
    exact ⟨k, Finset.mem_filter.mpr ⟨hkM, hkEq⟩⟩
  set r := M'.min' hM'
  have hrM' : r ∈ M' := Finset.min'_mem M' hM'
  have hrM : r ∈ M := (Finset.mem_filter.mp hrM').1
  have hrP : r ∈ P := (Finset.mem_filter.mp hrM).1
  have hrLoss : proxyLoss (stepAlloc a r) s = minLoss := (Finset.mem_filter.mp hrM).2
  have hrCard : argmaxCard (stepAlloc a r) s = minCard := (Finset.mem_filter.mp hrM').2
  constructor
  · rintro rfl
    refine ⟨hrP, fun i hi ↦ ?_, fun i hi hle ↦ ?_, fun i hi hle hcle ↦ ?_⟩
    · rw [hrLoss]
      exact Finset.min'_le lossImg _ (Finset.mem_image_of_mem _ hi)
    · have hiLoss : proxyLoss (stepAlloc a i) s = minLoss :=
        le_antisymm (hle.trans hrLoss.le)
          (Finset.min'_le lossImg _ (Finset.mem_image_of_mem _ hi))
      have hiM : i ∈ M := Finset.mem_filter.mpr ⟨hi, hiLoss⟩
      rw [hrCard]
      exact Finset.min'_le cardImg _ (Finset.mem_image_of_mem _ hiM)
    · have hiLoss : proxyLoss (stepAlloc a i) s = minLoss :=
        le_antisymm (hle.trans hrLoss.le)
          (Finset.min'_le lossImg _ (Finset.mem_image_of_mem _ hi))
      have hiM : i ∈ M := Finset.mem_filter.mpr ⟨hi, hiLoss⟩
      have hiCard : argmaxCard (stepAlloc a i) s = minCard :=
        le_antisymm (hcle.trans hrCard.le)
          (Finset.min'_le cardImg _ (Finset.mem_image_of_mem _ hiM))
      exact Finset.min'_le M' i (Finset.mem_filter.mpr ⟨hiM, hiCard⟩)
  · rintro ⟨hjP, hjLoss, hjCard, hjOrd⟩
    have hjLossEq : proxyLoss (stepAlloc a j) s = minLoss :=
      le_antisymm (hrLoss ▸ hjLoss r hrP)
        (Finset.min'_le lossImg _ (Finset.mem_image_of_mem _ hjP))
    have hjM : j ∈ M := Finset.mem_filter.mpr ⟨hjP, hjLossEq⟩
    have hjCardEq : argmaxCard (stepAlloc a j) s = minCard :=
      le_antisymm (hrCard ▸ hjCard r hrP (by rw [hrLoss, hjLossEq]))
        (Finset.min'_le cardImg _ (Finset.mem_image_of_mem _ hjM))
    have hjM' : j ∈ M' := Finset.mem_filter.mpr ⟨hjM, hjCardEq⟩
    exact le_antisymm (Finset.min'_le M' j hjM')
      (hjOrd r hrP (by rw [hrLoss, hjLossEq]) (by rw [hrCard, hjCardEq]))

private lemma rasStepSorted_mem_activePrefix {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)
    (a : Fin n → ℕ) : rasStepSorted hn s a ∈ activePrefix a :=
  ((rasStepSorted_eq_iff hn s a (rasStepSorted hn s a)).mp rfl).1

private lemma rasStepSorted_le_proxyLoss {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)
    (a : Fin n → ℕ) {i : Fin n} (hi : i ∈ activePrefix a) :
    proxyLoss (stepAlloc a (rasStepSorted hn s a)) s ≤ proxyLoss (stepAlloc a i) s :=
  ((rasStepSorted_eq_iff hn s a (rasStepSorted hn s a)).mp rfl).2.1 i hi

private def rasSorted {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) : ℕ → Fin n → ℕ
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ if i.val = 0 then 1 else 0
  | B + 2 =>
      let a := rasSorted hn s (B + 1)
      stepAlloc a (rasStepSorted hn s a)

private lemma rasSorted_mem_actionSet {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) :
    ∀ B : ℕ, rasSorted hn s B ∈ ActionSet n B
  | 0 => by simp [rasSorted, ActionSet]
  | 1 => by
      rw [mem_actionSet_iff]
      let i₀ : Fin n := ⟨0, hn⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
      simp only [rasSorted, i₀, ↓reduceIte]
      rw [Finset.sum_eq_zero, add_zero]
      intro j hj
      simp only [mem_erase, ne_eq, Fin.ext_iff] at hj
      simp [hj.1]
  | B + 2 => by
      have ih := mem_actionSet_iff.mp (rasSorted_mem_actionSet hn s (B + 1))
      rw [mem_actionSet_iff, rasSorted, sum_stepAlloc, ih]

private lemma rasSorted_support_initial {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) :
    ∀ (B : ℕ) {j k : Fin n}, j ≤ k → rasSorted hn s B k ≠ 0 → rasSorted hn s B j ≠ 0
  | 0, _, _, _, hk => by simp [rasSorted] at hk
  | 1, j, k, hjk, hk => by
      simp only [rasSorted, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk ⊢
      exact Nat.eq_zero_of_le_zero ((Fin.le_def.mp hjk).trans hk.le)
  | B + 2, j, k, hjk, hk => by
      have hrP :
          rasStepSorted hn s (rasSorted hn s (B + 1)) ∈ activePrefix (rasSorted hn s (B + 1)) :=
        rasStepSorted_mem_activePrefix hn s (rasSorted hn s (B + 1))
      rw [rasSorted, stepAlloc_apply] at hk ⊢
      by_cases hkr : k = rasStepSorted hn s (rasSorted hn s (B + 1))
      · rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact hk
        · have haj := (Finset.mem_filter.mp hrP).2 j (lt_of_lt_of_eq hlt hkr)
          omega
      · simp only [hkr, ↓reduceIte, add_zero] at hk
        have haj := rasSorted_support_initial hn s (B + 1) hjk hk
        omega

private lemma rasSorted_step_global_le {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ}
    (hs_mono : Monotone s) (hs_nonneg : ∀ i, 0 ≤ s i) (B : ℕ) (i : Fin n) :
    let a := rasSorted hn s (B + 1)
    proxyLoss (stepAlloc a (rasStepSorted hn s a)) s ≤ proxyLoss (stepAlloc a i) s := by
  intro a
  by_cases hi : i ∈ activePrefix a
  · exact rasStepSorted_le_proxyLoss hn s a hi
  · set Z := Finset.univ.filter fun k : Fin n ↦ a k = 0
    have hZ : Z.Nonempty := by
      simp only [activePrefix, mem_filter, mem_univ, true_and, not_forall, not_not] at hi
      obtain ⟨k, _, hak⟩ := hi
      exact ⟨k, mem_filter.mpr ⟨mem_univ k, hak⟩⟩
    set r₀ := Z.min' hZ
    have hr₀_mem : r₀ ∈ Z := Finset.min'_mem Z hZ
    have har₀ : a r₀ = 0 := (Finset.mem_filter.mp hr₀_mem).2
    have hr₀P : r₀ ∈ activePrefix a := by
      refine Finset.mem_filter.mpr ⟨mem_univ r₀, fun k hk har ↦ ?_⟩
      have hle := Finset.min'_le Z k (mem_filter.mpr ⟨mem_univ k, har⟩)
      exact (lt_of_lt_of_le hk hle).false
    have hr₀_lt : r₀ < i := by
      by_contra! hir₀
      have hr₀_nz : a r₀ ≠ 0 := by
        simp only [activePrefix, mem_filter, mem_univ, true_and, not_forall, not_not] at hi
        obtain ⟨k, hki, hak⟩ := hi
        have hle := Finset.min'_le Z k (mem_filter.mpr ⟨mem_univ k, hak⟩)
        exact absurd (hle.trans_lt hki) (not_lt.mpr hir₀)
      exact hr₀_nz har₀
    have hai : a i = 0 := by
      by_contra hainz
      exact rasSorted_support_initial hn s (B + 1) hr₀_lt.le hainz har₀
    have hsr₀_le : s r₀ ≤ s i := hs_mono hr₀_lt.le
    refine (rasStepSorted_le_proxyLoss hn s a hr₀P).trans ?_
    rw [proxyLoss_le_iff hn]
    intro u
    by_cases hur : u = r₀
    · subst hur
      simp only [stepAlloc_apply, ↓reduceIte, har₀, zero_add, Nat.cast_one, one_mul]
      calc s r₀ ≤ s i := hsr₀_le
        _ = (stepAlloc a i i : ℝ) * s i := by
            simp only [stepAlloc_apply, ↓reduceIte, hai, zero_add, Nat.cast_one, one_mul]
        _ ≤ proxyLoss (stepAlloc a i) s := mul_le_proxyLoss _ s i
    · have hu_le : stepAlloc a r₀ u ≤ stepAlloc a i u := by
        simp only [stepAlloc_apply, hur, ↓reduceIte, add_zero]
        exact Nat.le_add_right _ _
      calc (stepAlloc a r₀ u : ℝ) * s u ≤ (stepAlloc a i u : ℝ) * s u :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu_le) (hs_nonneg u)
        _ ≤ proxyLoss (stepAlloc a i) s := mul_le_proxyLoss _ s u

private lemma rasSorted_optimality {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ}
    (hs_mono : Monotone s) (hs_nonneg : ∀ i, 0 ≤ s i) :
    ∀ (B : ℕ) {a : Fin n → ℕ}, a ∈ ActionSet n B →
      proxyLoss (rasSorted hn s B) s ≤ proxyLoss a s
  | 0, a, ha => by
      have ha0 : ∀ i, a i = 0 := fun i ↦ by
        have h := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        rw [mem_actionSet_iff.mp ha] at h
        exact Nat.eq_zero_of_le_zero h
      have hras0 : rasSorted hn s 0 = a := by
        ext i; simp [rasSorted, ha0 i]
      rw [hras0]
  | 1, a, ha => by
      have ha1 : ∑ i : Fin n, a i = 1 := mem_actionSet_iff.mp ha
      obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ univ, a i ≠ 0)
      have hq1 : 1 ≤ a q := Nat.pos_of_ne_zero hq
      rw [proxyLoss_le_iff hn]
      intro i
      by_cases hi : i.val = 0
      · have his : rasSorted hn s 1 i = 1 := by simp [rasSorted, hi]
        rw [his, Nat.cast_one, one_mul]
        have hiq : i ≤ q := Fin.le_def.mpr (by rw [hi]; exact Nat.zero_le _)
        calc s i ≤ s q := hs_mono hiq
          _ ≤ (a q : ℝ) * s q :=
              le_mul_of_one_le_left (hs_nonneg q) (Nat.one_le_cast.mpr hq1)
          _ ≤ proxyLoss a s := mul_le_proxyLoss a s q
      · have his : rasSorted hn s 1 i = 0 := by simp [rasSorted, hi]
        rw [his, Nat.cast_zero, zero_mul]
        exact proxyLoss_nonneg hs_nonneg
  | B + 2, a, ha => by
      set hbar := rasSorted hn s (B + 1)
      set r := rasStepSorted hn s hbar
      set h := stepAlloc hbar r
      change proxyLoss h s ≤ proxyLoss a s
      by_contra! hlt
      have hsum_a : ∑ i : Fin n, a i = B + 2 := mem_actionSet_iff.mp ha
      obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ univ, a i ≠ 0)
      set abar : Fin n → ℕ := fun i ↦ if i = q then a q - 1 else a i
      have habar_mem : abar ∈ ActionSet n (B + 1) := by
        rw [mem_actionSet_iff]
        have hstep : ∀ i : Fin n, a i = stepAlloc abar q i := fun i ↦ by
          by_cases hiq : i = q
          · subst hiq; simp only [stepAlloc, abar, ↓reduceIte]; omega
          · simp only [stepAlloc, abar, hiq, ↓reduceIte, add_zero]
        have hsum_eq : ∑ i : Fin n, a i = ∑ i : Fin n, stepAlloc abar q i :=
          Finset.sum_congr rfl fun i _ ↦ hstep i
        rw [sum_stepAlloc] at hsum_eq
        omega
      have habar_le_a : ∀ i, abar i ≤ a i := fun i ↦ by
        by_cases hiq : i = q
        · subst hiq; simp only [abar, ↓reduceIte]; omega
        · simp only [abar, hiq, ↓reduceIte, le_rfl]
      have hl_abar_le_a : proxyLoss abar s ≤ proxyLoss a s :=
        proxyLoss_mono_left hs_nonneg habar_le_a
      have hih : proxyLoss hbar s ≤ proxyLoss abar s :=
        rasSorted_optimality hn hs_mono hs_nonneg (B + 1) habar_mem
      have hne_loss : proxyLoss hbar s < proxyLoss h s := by linarith
      have h_all_eq : ∀ u : Fin n, proxyLoss (stepAlloc hbar u) s = (hbar u + 1 : ℝ) * s u := by
        intro u
        have hlt_u : proxyLoss hbar s < proxyLoss (stepAlloc hbar u) s :=
          hne_loss.trans_le (rasSorted_step_global_le hn hs_mono hs_nonneg B u)
        obtain ⟨w, hw⟩ := exists_eq_proxyLoss hn (stepAlloc hbar u) s
        have hwu : w = u := by
          by_contra hne
          have hweq : (stepAlloc hbar u w : ℝ) * s w = (hbar w : ℝ) * s w := by
            simp only [stepAlloc_apply, hne, ↓reduceIte, add_zero]
          have hle := hw.symm.trans_le (hweq ▸ mul_le_proxyLoss hbar s w)
          linarith
        subst hwu
        simpa [stepAlloc_apply, Nat.cast_add, Nat.cast_one] using hw.symm
      have hbar_sum : ∑ i : Fin n, hbar i = B + 1 :=
        mem_actionSet_iff.mp (rasSorted_mem_actionSet hn s (B + 1))
      have habar_sum : ∑ i : Fin n, abar i = B + 1 := mem_actionSet_iff.mp habar_mem
      have hne_abar : abar ≠ hbar := by
        intro heq
        have hq_le : proxyLoss a s < proxyLoss (stepAlloc hbar q) s :=
          hlt.trans_le (rasSorted_step_global_le hn hs_mono hs_nonneg B q)
        have ha_eq : a = stepAlloc hbar q := by
          ext i
          by_cases hiq : i = q
          · subst hiq; simp only [stepAlloc_apply, ↓reduceIte]; rw [← heq]; simp [abar]; omega
          · simp only [stepAlloc_apply, hiq, ↓reduceIte, add_zero]; rw [← heq]; simp [abar, hiq]
        rw [ha_eq] at hq_le
        exact lt_irrefl _ hq_le
      have hex_gt : ∃ v : Fin n, hbar v + 1 ≤ abar v := by
        by_contra! hall
        have hle : ∀ i, abar i ≤ hbar i := fun i ↦ Nat.lt_succ_iff.mp (hall i)
        have heq : abar = hbar := by
          ext i
          have hdiff := Finset.sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ hle j)
          exact hdiff.mp (habar_sum.trans hbar_sum.symm) i (mem_univ i)
        exact hne_abar heq
      obtain ⟨v, hv⟩ := hex_gt
      have hcontra : proxyLoss h s ≤ proxyLoss a s := by
        calc proxyLoss h s ≤ proxyLoss (stepAlloc hbar v) s :=
              rasSorted_step_global_le hn hs_mono hs_nonneg B v
          _ = (hbar v + 1 : ℝ) * s v := h_all_eq v
          _ ≤ (abar v : ℝ) * s v :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (hs_nonneg v)
          _ ≤ proxyLoss abar s := mul_le_proxyLoss abar s v
          _ ≤ proxyLoss a s := hl_abar_le_a
      linarith

private lemma argmaxSet_stepAlloc_subset {n : ℕ} {hbar : Fin n → ℕ} {s : Fin n → ℝ}
    {r : Fin n} (heq : proxyLoss (stepAlloc hbar r) s = proxyLoss hbar s) :
    argmaxSet (stepAlloc hbar r) s ⊆ insert r (argmaxSet hbar s) := by
  intro i hi
  rw [mem_insert, mem_argmaxSet_iff]
  rw [mem_argmaxSet_iff] at hi
  by_cases hir : i = r
  · exact Or.inl hir
  · right
    simpa [stepAlloc_apply, hir, heq] using hi

private lemma argmaxSet_sub_one_subset {n : ℕ} {a abar : Fin n → ℕ} {s : Fin n → ℝ}
    {q : Fin n} (hs_pos : ∀ i, 0 < s i) (hsub : ∀ i, abar i = if i = q then a q - 1 else a i)
    (hq1 : 1 ≤ a q) (heq : proxyLoss abar s = proxyLoss a s) :
    argmaxSet abar s ⊆ argmaxSet a s ∧ q ∉ argmaxSet abar s := by
  have hnq : q ∉ argmaxSet abar s := by
    intro hmem
    rw [mem_argmaxSet_iff, hsub q, ite_eq_left_of_eq_true _ _ (eq_true rfl), heq] at hmem
    have hlt : ((a q - 1 : ℕ) : ℝ) * s q < (a q : ℝ) * s q := by
      refine mul_lt_mul_of_pos_right ?_ (hs_pos q)
      exact_mod_cast (by omega : a q - 1 < a q)
    have hle : (a q : ℝ) * s q ≤ proxyLoss a s := mul_le_proxyLoss a s q
    linarith
  refine ⟨fun i hi ↦ ?_, hnq⟩
  have hiq : i ≠ q := fun heqi ↦ hnq (heqi ▸ hi)
  rw [mem_argmaxSet_iff] at hi ⊢
  rw [hsub i, ite_eq_right_of_eq_false _ _ (eq_false hiq), heq] at hi
  exact hi

private lemma rasSorted_minimal_cardinality_pos {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ}
    (hs_mono : Monotone s) (hs_pos : ∀ i, 0 < s i) :
    ∀ (B : ℕ) {a : Fin n → ℕ}, a ∈ ActionSet n B →
      proxyLoss a s = proxyLoss (rasSorted hn s B) s →
        argmaxCard (rasSorted hn s B) s ≤ argmaxCard a s
  | 0, a, ha, _ => by
      have ha0 : a = rasSorted hn s 0 := by
        ext i
        have h := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        rw [mem_actionSet_iff.mp ha] at h
        simp [rasSorted, Nat.eq_zero_of_le_zero h]
      rw [ha0]
  | 1, a, _, _ => by
      have hcard : argmaxCard (rasSorted hn s 1) s = 1 := by
        rw [argmaxCard_def]
        have heq : argmaxSet (rasSorted hn s 1) s = {⟨0, hn⟩} := by
          ext i
          rw [mem_argmaxSet_iff, mem_singleton]
          have hl : proxyLoss (rasSorted hn s 1) s = s ⟨0, hn⟩ := by
            refine le_antisymm ?_ ?_
            · rw [proxyLoss_le_iff hn]
              intro j
              by_cases hj : j.val = 0
              · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
                rw [hj0]
                simp [rasSorted]
              · simp [rasSorted, hj, (hs_pos ⟨0, hn⟩).le]
            · simpa [rasSorted] using mul_le_proxyLoss (rasSorted hn s 1) s ⟨0, hn⟩
          rw [hl]
          by_cases hi : i = ⟨0, hn⟩
          · subst hi; simp [rasSorted]
          · have hival : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
            simp only [rasSorted, hival, ↓reduceIte, Nat.cast_zero, zero_mul]
            exact ⟨fun h0 ↦ absurd h0 (hs_pos ⟨0, hn⟩).ne, fun h0 ↦ absurd h0 hi⟩
        rw [heq, card_singleton]
      rw [hcard]
      exact one_le_argmaxCard hn a s
  | B + 2, a, ha, hloss_eq => by
      set hbar := rasSorted hn s (B + 1)
      set r := rasStepSorted hn s hbar
      set h := stepAlloc hbar r
      have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ (hs_pos i).le
      change argmaxCard h s ≤ argmaxCard a s
      have hbar_le_h : proxyLoss hbar s ≤ proxyLoss h s :=
        proxyLoss_mono_left hs_nonneg fun i ↦ by
          simp only [h, stepAlloc_apply]
          exact Nat.le_add_right _ _
      rcases lt_or_eq_of_le hbar_le_h with hlt | heq
      · have hcard : argmaxCard h s = 1 := by
          rw [argmaxCard_def]
          have heq_set : argmaxSet h s = {r} := by
            ext i
            rw [mem_argmaxSet_iff, mem_singleton]
            refine ⟨fun hi ↦ ?_, ?_⟩
            · by_contra hir
              have hi_eq : (h i : ℝ) * s i = (hbar i : ℝ) * s i := by
                simp only [h, stepAlloc_apply, hir, ↓reduceIte, add_zero]
              have hle : proxyLoss h s ≤ proxyLoss hbar s := by
                rw [← hi, hi_eq]; exact mul_le_proxyLoss hbar s i
              linarith
            · rintro rfl
              obtain ⟨k, hk⟩ := exists_eq_proxyLoss hn h s
              by_cases hkr : k = r
              · rwa [← hkr]
              · have hk_eq : (h k : ℝ) * s k = (hbar k : ℝ) * s k := by
                  simp only [h, stepAlloc_apply, hkr, ↓reduceIte, add_zero]
                have hle : proxyLoss h s ≤ proxyLoss hbar s := by
                  rw [← hk, hk_eq]; exact mul_le_proxyLoss hbar s k
                linarith
          rw [heq_set, card_singleton]
        rw [hcard]
        exact one_le_argmaxCard hn a s
      · have hsum_a : ∑ i : Fin n, a i = B + 2 := mem_actionSet_iff.mp ha
        obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ univ, a i ≠ 0)
        set abar : Fin n → ℕ := fun i ↦ if i = q then a q - 1 else a i
        have hq1 : 1 ≤ a q := Nat.pos_of_ne_zero hq
        have habar_mem : abar ∈ ActionSet n (B + 1) := by
          rw [mem_actionSet_iff]
          have hstep : ∀ i : Fin n, a i = stepAlloc abar q i := fun i ↦ by
            by_cases hiq : i = q
            · subst hiq; simp only [stepAlloc, abar, ↓reduceIte]; omega
            · simp only [stepAlloc, abar, hiq, ↓reduceIte, add_zero]
          have hsum_eq : ∑ i : Fin n, a i = ∑ i : Fin n, stepAlloc abar q i :=
            Finset.sum_congr rfl fun i _ ↦ hstep i
          rw [sum_stepAlloc] at hsum_eq
          omega
        have habar_le_a : ∀ i, abar i ≤ a i := fun i ↦ by
          by_cases hiq : i = q
          · subst hiq; simp only [abar, ↓reduceIte]; omega
          · simp only [abar, hiq, ↓reduceIte, le_rfl]
        have habar_opt : proxyLoss abar s = proxyLoss hbar s := by
          refine le_antisymm ?_ (rasSorted_optimality hn hs_mono hs_nonneg (B + 1) habar_mem)
          calc proxyLoss abar s ≤ proxyLoss a s := proxyLoss_mono_left hs_nonneg habar_le_a
            _ = proxyLoss h s := hloss_eq
            _ = proxyLoss hbar s := heq.symm
        have habar_loss_eq_a : proxyLoss abar s = proxyLoss a s :=
          habar_opt.trans (heq.trans hloss_eq.symm)
        obtain ⟨hsub_sets, hnq_abar⟩ :=
          argmaxSet_sub_one_subset hs_pos (fun i ↦ rfl) hq1 habar_loss_eq_a
        have hih_card : argmaxCard hbar s ≤ argmaxCard abar s :=
          rasSorted_minimal_cardinality_pos hn hs_mono hs_pos (B + 1) habar_mem habar_opt
        have hcard_mono : argmaxCard abar s ≤ argmaxCard a s :=
          Finset.card_le_card hsub_sets
        have hcard_h_le : argmaxCard h s ≤ argmaxCard hbar s + 1 := by
          rw [argmaxCard_def, argmaxCard_def]
          calc (argmaxSet h s).card ≤ (insert r (argmaxSet hbar s)).card :=
                Finset.card_le_card (argmaxSet_stepAlloc_subset heq.symm)
            _ ≤ (argmaxSet hbar s).card + 1 := Finset.card_insert_le _ _
        by_contra! hlt_card
        have h_eq_abar : argmaxCard a s = argmaxCard abar s := by omega
        have h_eq_sets : argmaxSet abar s = argmaxSet a s :=
          Finset.eq_of_subset_of_card_le hsub_sets h_eq_abar.le
        have hnq_a : q ∉ argmaxSet a s := by rw [← h_eq_sets]; exact hnq_abar
        have hq_lt_loss : (a q : ℝ) * s q < proxyLoss abar s := by
          rw [habar_loss_eq_a]
          exact lt_of_le_of_ne (mul_le_proxyLoss a s q) (by simpa [mem_argmaxSet_iff] using hnq_a)
        obtain ⟨k, hk⟩ := argmaxSet_nonempty hn abar s
        have hkq : k ≠ q := by
          intro heqk
          rw [heqk] at hk
          exact hnq_abar hk
        have hbar_pos : 0 < proxyLoss abar s := by
          have habar_sum : ∑ i : Fin n, abar i = B + 1 := mem_actionSet_iff.mp habar_mem
          obtain ⟨u, -, hu⟩ :=
            Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ univ, abar i ≠ 0)
          calc 0 < (abar u : ℝ) * s u :=
                mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)) (hs_pos u)
            _ ≤ proxyLoss abar s := mul_le_proxyLoss abar s u
        have hk_eq : (abar k : ℝ) * s k = proxyLoss abar s := mem_argmaxSet_iff.mp hk
        have hk1 : 1 ≤ abar k := by
          by_contra! hk0
          have hkzero : abar k = 0 := by omega
          rw [hkzero, Nat.cast_zero, zero_mul] at hk_eq
          linarith
        set a' : Fin n → ℕ := fun i ↦ if i = q then a q else if i = k then abar k - 1 else abar i
        have ha'_mem : a' ∈ ActionSet n (B + 1) := by
          rw [mem_actionSet_iff]
          have habar_sum : ∑ i : Fin n, abar i = B + 1 := mem_actionSet_iff.mp habar_mem
          have hsum_q : a' q + a' k = abar q + abar k := by
            have ha'q : a' q = a q := by simp [a']
            have ha'k : a' k = abar k - 1 := by simp [a', hkq]
            have habarq : abar q = a q - 1 := by simp [abar]
            omega
          have hsplit : ∑ i : Fin n, a' i = a' q + a' k + ∑ i ∈ (univ.erase q).erase k, a' i := by
            rw [← Finset.add_sum_erase _ _ (mem_univ q),
              ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hkq, mem_univ k⟩)]
            ring
          have hsplit' :
              ∑ i : Fin n, abar i = abar q + abar k + ∑ i ∈ (univ.erase q).erase k, abar i := by
            rw [← Finset.add_sum_erase _ _ (mem_univ q),
              ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hkq, mem_univ k⟩)]
            ring
          have hrest :
              ∑ i ∈ (univ.erase q).erase k, a' i = ∑ i ∈ (univ.erase q).erase k, abar i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [mem_erase, ne_eq] at hi
            simp [a', hi.1, hi.2.1]
          rw [hsplit, hsum_q, hrest, ← hsplit', habar_sum]
        have ha'_le : proxyLoss a' s ≤ proxyLoss abar s := by
          rw [proxyLoss_le_iff hn]
          intro i
          by_cases hiq : i = q
          · rw [hiq]
            simpa [a'] using hq_lt_loss.le
          · by_cases hik : i = k
            · rw [hik]
              simp only [a', hkq, ↓reduceIte]
              calc ((abar k - 1 : ℕ) : ℝ) * s k ≤ (abar k : ℝ) * s k :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (hs_nonneg k)
                _ ≤ proxyLoss abar s := mul_le_proxyLoss abar s k
            · simp only [a', hiq, hik, ↓reduceIte]
              exact mul_le_proxyLoss abar s i
        have ha'_opt : proxyLoss a' s = proxyLoss hbar s :=
          le_antisymm (ha'_le.trans habar_opt.le)
            (rasSorted_optimality hn hs_mono hs_nonneg (B + 1) ha'_mem)
        have ha'_loss_eq : proxyLoss a' s = proxyLoss abar s := ha'_opt.trans habar_opt.symm
        have ha'_sub : argmaxSet a' s ⊆ (argmaxSet abar s).erase k := by
          intro i hi
          rw [mem_erase]
          rw [mem_argmaxSet_iff, ha'_loss_eq] at hi
          have hik : i ≠ k := by
            intro hik_eq
            rw [hik_eq] at hi
            simp only [a', hkq, ↓reduceIte] at hi
            have hlt_k : ((abar k - 1 : ℕ) : ℝ) * s k < (abar k : ℝ) * s k := by
              refine mul_lt_mul_of_pos_right ?_ (hs_pos k)
              exact_mod_cast (by omega : abar k - 1 < abar k)
            linarith
          have hiq : i ≠ q := by
            intro hiq_eq
            rw [hiq_eq] at hi
            simp only [a', ↓reduceIte] at hi
            linarith
          refine ⟨hik, ?_⟩
          rw [mem_argmaxSet_iff]
          simpa [a', hiq, hik] using hi
        have hih' := rasSorted_minimal_cardinality_pos hn hs_mono hs_pos (B + 1) ha'_mem ha'_opt
        change argmaxCard hbar s ≤ argmaxCard a' s at hih'
        have hcard_lt : argmaxCard a' s < argmaxCard abar s := by
          rw [argmaxCard_def, argmaxCard_def]
          calc (argmaxSet a' s).card ≤ ((argmaxSet abar s).erase k).card :=
                Finset.card_le_card ha'_sub
            _ = (argmaxSet abar s).card - 1 := Finset.card_erase_of_mem hk
            _ < (argmaxSet abar s).card :=
                Nat.sub_lt (Finset.card_pos.mpr ⟨k, hk⟩) one_pos
        omega

private lemma rasSorted_minimal_cardinality {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ}
    (hs_mono : Monotone s) (hs_nonneg : ∀ i, 0 ≤ s i) (B : ℕ) {a : Fin n → ℕ}
    (ha : a ∈ ActionSet n B) (hloss : proxyLoss a s = proxyLoss (rasSorted hn s B) s) :
    argmaxCard (rasSorted hn s B) s ≤ argmaxCard a s := by
  by_cases hs0 : ∀ i, 0 < s i
  · exact rasSorted_minimal_cardinality_pos hn hs_mono hs0 B ha hloss
  · push Not at hs0
    obtain ⟨i₀, hi₀⟩ := hs0
    have h0_le : s ⟨0, hn⟩ = 0 :=
      le_antisymm ((hs_mono (Fin.le_def.mpr (Nat.zero_le _))).trans hi₀) (hs_nonneg ⟨0, hn⟩)
    have hras_zero : proxyLoss (rasSorted hn s B) s = 0 := by
      refine le_antisymm ?_ (proxyLoss_nonneg hs_nonneg)
      calc proxyLoss (rasSorted hn s B) s
          ≤ proxyLoss (fun i : Fin n ↦ if i.val = 0 then B else 0) s := by
              refine rasSorted_optimality hn hs_mono hs_nonneg B ?_
              rw [mem_actionSet_iff]
              let z : Fin n := ⟨0, hn⟩
              rw [← Finset.add_sum_erase _ _ (mem_univ z)]
              simp only [z, ↓reduceIte]
              rw [Finset.sum_eq_zero, add_zero]
              intro j hj
              simp only [mem_erase, ne_eq, Fin.ext_iff] at hj
              simp [hj.1]
        _ = 0 := by
            refine le_antisymm ?_ (proxyLoss_nonneg hs_nonneg)
            rw [proxyLoss_le_iff hn]
            intro j
            by_cases hj : j.val = 0
            · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
              rw [hj0]
              simp [h0_le]
            · simp [hj]
    have ha_zero : proxyLoss a s = 0 := hloss.trans hras_zero
    have ha_univ : argmaxSet a s = Finset.univ := by
      ext i
      simp only [mem_argmaxSet_iff, mem_univ, iff_true, ha_zero]
      exact le_antisymm (ha_zero ▸ mul_le_proxyLoss a s i)
        (mul_nonneg (Nat.cast_nonneg _) (hs_nonneg i))
    have hras_univ : argmaxSet (rasSorted hn s B) s = Finset.univ := by
      ext i
      simp only [mem_argmaxSet_iff, mem_univ, iff_true, hras_zero]
      exact le_antisymm (hras_zero ▸ mul_le_proxyLoss (rasSorted hn s B) s i)
        (mul_nonneg (Nat.cast_nonneg _) (hs_nonneg i))
    rw [argmaxCard_def, argmaxCard_def, hras_univ, ha_univ]

end RASCore

/-! ### Public `RAS` interface, optimality, minimal cardinality, balancedness, and measurability -/

section RASPublic

/-- Recursive Allocation Selection (`RAS`) algorithm: sorts `s`, runs the recursive selection
routine, and permutes back to the original index ordering. -/
def RAS {n : ℕ} (s : Fin n → ℝ) (B : ℕ) : Fin n → ℕ :=
  if hn : 0 < n then
    let σ := Tuple.sort s
    fun i ↦ rasSorted hn (s ∘ σ) B (σ.symm i)
  else fun _ ↦ 0

private lemma ras_eq_perm_rasSorted {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (B : ℕ) :
    RAS s B = fun i ↦ rasSorted hn (s ∘ Tuple.sort s) B ((Tuple.sort s).symm i) := by
  simp [RAS, hn]

/-- `RAS` returns a feasible allocation in `ActionSet n B` whenever `0 < n`. -/
lemma ras_mem_actionSet {n B : ℕ} (hn : 0 < n) (s : Fin n → ℝ) :
    RAS s B ∈ ActionSet n B := by
  rw [ras_eq_perm_rasSorted hn, mem_actionSet_iff]
  let σ := Tuple.sort s
  rw [Equiv.sum_comp σ.symm (rasSorted hn (s ∘ σ) B)]
  exact mem_actionSet_iff.mp (rasSorted_mem_actionSet hn (s ∘ σ) B)

/-- **Optimality of `RAS`** (cf. `thm:RAS_optimality`): for any nonnegative score vector `s`, `RAS`
minimizes `proxyLoss · s` over `ActionSet n B`. -/
theorem ras_optimality {n B : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {a : Fin n → ℕ}
    (ha : a ∈ ActionSet n B) :
    proxyLoss (RAS s B) s ≤ proxyLoss a s := by
  by_cases hn : 0 < n
  · rw [ras_eq_perm_rasSorted hn]
    let σ := Tuple.sort s
    rw [proxyLoss_perm σ (rasSorted hn (s ∘ σ) B) s]
    have ha_perm : (fun j ↦ a (σ j)) ∈ ActionSet n B := by
      rw [mem_actionSet_iff, Equiv.sum_comp σ a]
      exact mem_actionSet_iff.mp ha
    have hle := rasSorted_optimality hn (Tuple.monotone_sort s) (fun j ↦ hs (σ j)) B ha_perm
    refine hle.trans_eq ?_
    simpa [Function.comp_def] using (proxyLoss_perm σ (fun j ↦ a (σ j)) s).symm
  · have h0 : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨i, _⟩ ↦ hn i.pos
    simp [proxyLoss, h0]

/-- **Minimal argmax cardinality of `RAS`** (cf. `thm:minimal_cardinality`): among all optimal
allocations for `proxyLoss · s`, `RAS s B` achieves the smallest cardinality of `argmaxSet`. -/
theorem ras_minimal_cardinality {n B : ℕ} (hn : 0 < n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    {a : Fin n → ℕ} (ha : a ∈ ActionSet n B) (hloss : proxyLoss a s = proxyLoss (RAS s B) s) :
    argmaxCard (RAS s B) s ≤ argmaxCard a s := by
  rw [ras_eq_perm_rasSorted hn] at hloss ⊢
  let σ := Tuple.sort s
  rw [argmaxCard_perm σ (rasSorted hn (s ∘ σ) B) s]
  have ha_perm : (fun j ↦ a (σ j)) ∈ ActionSet n B := by
    rw [mem_actionSet_iff, Equiv.sum_comp σ a]
    exact mem_actionSet_iff.mp ha
  have hloss' :
      proxyLoss (fun j ↦ a (σ j)) (s ∘ σ) = proxyLoss (rasSorted hn (s ∘ σ) B) (s ∘ σ) := by
    have h1 := proxyLoss_perm σ (fun j ↦ a (σ j)) s
    have h2 := proxyLoss_perm σ (rasSorted hn (s ∘ σ) B) s
    simp only [Equiv.apply_symm_apply] at h1
    linarith
  have hle := rasSorted_minimal_cardinality hn (Tuple.monotone_sort s) (fun j ↦ hs (σ j))
    B ha_perm hloss'
  refine hle.trans_eq ?_
  have hcard := argmaxCard_perm σ (fun j ↦ a (σ j)) s
  simpa [Equiv.apply_symm_apply] using hcard.symm

/-- **Balancedness of `RAS`** (cf. `lem:1`): for any nonnegative vector `x` and `a = RAS x B`,
every worker satisfies `a_j x_j ≤ (a_i + 1) x_i`. -/
theorem ras_balanced {n B : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i j : Fin n) :
    (RAS x B j : ℝ) * x j ≤ (RAS x B i + 1 : ℝ) * x i := by
  have hn : 0 < n := i.pos
  set a := RAS x B
  by_cases hpos : ∀ u, 0 < x u
  · obtain ⟨k, hk⟩ := argmaxSet_nonempty hn a x
    have hk_eq : (a k : ℝ) * x k = proxyLoss a x := mem_argmaxSet_iff.mp hk
    suffices hki : (a k : ℝ) * x k ≤ (a i + 1 : ℝ) * x i from
      (mul_le_proxyLoss a x j).trans (hk_eq.symm.trans_le hki)
    by_contra! hgt
    have hak1 : 1 ≤ a k := by
      by_contra! hk0
      have hkz : a k = 0 := by omega
      have h0 : 0 < (a i + 1 : ℝ) * x i := by positivity [hpos i]
      rw [hkz, Nat.cast_zero, zero_mul] at hgt
      linarith
    have hki : k ≠ i := by
      rintro rfl
      have h0 : 0 < x k := hpos k
      nlinarith
    set a' : Fin n → ℕ := fun u ↦ if u = k then a k - 1 else if u = i then a i + 1 else a u
    have ha'_mem : a' ∈ ActionSet n B := by
      rw [mem_actionSet_iff]
      have ha_mem : ∑ u : Fin n, a u = B := mem_actionSet_iff.mp (ras_mem_actionSet hn x)
      have hsum_pair : a' k + a' i = a k + a i := by
        simp only [a', hki.symm, ↓reduceIte]
        omega
      have hsplit1 : ∑ u : Fin n, a' u = a' k + a' i + ∑ u ∈ (univ.erase k).erase i, a' u := by
        rw [← Finset.add_sum_erase _ _ (mem_univ k),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hki.symm, mem_univ i⟩)]
        ring
      have hsplit2 : ∑ u : Fin n, a u = a k + a i + ∑ u ∈ (univ.erase k).erase i, a u := by
        rw [← Finset.add_sum_erase _ _ (mem_univ k),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hki.symm, mem_univ i⟩)]
        ring
      have hrest : ∑ u ∈ (univ.erase k).erase i, a' u = ∑ u ∈ (univ.erase k).erase i, a u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [mem_erase, ne_eq] at hu
        simp [a', hu.1, hu.2.1]
      rw [hsplit1, hsum_pair, hrest, ← hsplit2, ha_mem]
    have ha'_le : proxyLoss a' x ≤ proxyLoss a x := by
      rw [proxyLoss_le_iff hn]
      intro u
      by_cases huk : u = k
      · rw [huk]
        simp only [a', ↓reduceIte]
        calc ((a k - 1 : ℕ) : ℝ) * x k ≤ (a k : ℝ) * x k :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (hx k)
          _ = proxyLoss a x := hk_eq
      · by_cases hui : u = i
        · rw [hui]
          simpa [a', hki.symm, Nat.cast_add, Nat.cast_one] using (hgt.le.trans_eq hk_eq)
        · simp only [a', huk, hui, ↓reduceIte]
          exact mul_le_proxyLoss a x u
    have ha'_opt : proxyLoss a' x = proxyLoss a x :=
      le_antisymm ha'_le (ras_optimality hx ha'_mem)
    have ha'_sub : argmaxSet a' x ⊆ (argmaxSet a x).erase k := by
      intro u hu
      rw [mem_erase]
      rw [mem_argmaxSet_iff, ha'_opt] at hu
      have huk : u ≠ k := by
        intro huk_eq
        rw [huk_eq] at hu
        simp only [a', ↓reduceIte] at hu
        have hlt_k : ((a k - 1 : ℕ) : ℝ) * x k < (a k : ℝ) * x k := by
          refine mul_lt_mul_of_pos_right ?_ (hpos k)
          exact_mod_cast (by omega : a k - 1 < a k)
        linarith
      have hui : u ≠ i := by
        intro hui_eq
        rw [hui_eq] at hu
        simp only [a', hki.symm, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hu
        linarith
      refine ⟨huk, ?_⟩
      rw [mem_argmaxSet_iff]
      simpa [a', huk, hui] using hu
    have hcard_lt : argmaxCard a' x < argmaxCard a x := by
      rw [argmaxCard_def, argmaxCard_def]
      calc (argmaxSet a' x).card ≤ ((argmaxSet a x).erase k).card := Finset.card_le_card ha'_sub
        _ = (argmaxSet a x).card - 1 := Finset.card_erase_of_mem hk
        _ < (argmaxSet a x).card := Nat.sub_lt (Finset.card_pos.mpr ⟨k, hk⟩) one_pos
    have hmin_card := ras_minimal_cardinality hn hx ha'_mem ha'_opt
    change argmaxCard a x ≤ argmaxCard a' x at hmin_card
    omega
  · push Not at hpos
    obtain ⟨u₀, hu₀⟩ := hpos
    have hx₀ : x u₀ = 0 := le_antisymm hu₀ (hx u₀)
    have hloss0 : proxyLoss a x = 0 := by
      refine le_antisymm ?_ (proxyLoss_nonneg hx)
      calc proxyLoss a x ≤ proxyLoss (fun u ↦ if u = u₀ then B else 0) x := by
            refine ras_optimality hx ?_
            simp [ActionSet]
        _ = 0 := by
            refine le_antisymm ?_ (proxyLoss_nonneg hx)
            rw [proxyLoss_le_iff hn]
            intro u
            by_cases hu : u = u₀
            · subst hu; simp [hx₀]
            · simp [hu]
    have hj0 : (a j : ℝ) * x j = 0 :=
      le_antisymm (hloss0 ▸ mul_le_proxyLoss a x j) (mul_nonneg (Nat.cast_nonneg _) (hx j))
    rw [hj0]
    exact mul_nonneg (by positivity) (hx i)

private lemma rasSorted_eq_of_zero {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ}
    (hs_nn : ∀ j, 0 ≤ s j) (hs0 : s ⟨0, hn⟩ = 0) :
    ∀ B : ℕ, 0 < B → rasSorted hn s B = fun i ↦ if i.val = 0 then B else 0
  | 0, hB => absurd hB (lt_irrefl 0)
  | 1, _ => rfl
  | B + 2, _ => by
      have ih := rasSorted_eq_of_zero hn hs_nn hs0 (B + 1) (Nat.succ_pos B)
      set a := rasSorted hn s (B + 1)
      have hr : rasStepSorted hn s a = ⟨0, hn⟩ := by
        rw [rasStepSorted_eq_iff]
        have hstep0 : proxyLoss (stepAlloc a ⟨0, hn⟩) s = 0 := by
          refine le_antisymm ?_ (proxyLoss_nonneg hs_nn)
          rw [proxyLoss_le_iff hn]
          intro u
          by_cases hu : u = ⟨0, hn⟩
          · rw [hu, hs0, mul_zero]
          · have huval : u.val ≠ 0 := fun hval ↦ hu (Fin.ext hval)
            have hau : a u = 0 := by rw [ih]; simp [huval]
            simp [stepAlloc_apply, hu, hau]
        refine ⟨zero_mem_activePrefix hn a, fun i _ ↦ ?_, fun i _ hle ↦ ?_,
          fun i _ _ _ ↦ Fin.le_def.mpr (Nat.zero_le _)⟩
        · rw [hstep0]; exact proxyLoss_nonneg hs_nn
        · have hi0 : proxyLoss (stepAlloc a i) s = 0 :=
            le_antisymm (hle.trans_eq hstep0) (proxyLoss_nonneg hs_nn)
          have huniv : argmaxSet (stepAlloc a i) s = Finset.univ := by
            ext u
            simp only [mem_argmaxSet_iff, mem_univ, iff_true, hi0]
            exact le_antisymm (hi0 ▸ mul_le_proxyLoss _ s u)
              (mul_nonneg (Nat.cast_nonneg _) (hs_nn u))
          rw [argmaxCard_def, argmaxCard_def, huniv, Finset.card_univ]
          exact Finset.card_le_univ _
      change stepAlloc a (rasStepSorted hn s a) = fun i ↦ if i.val = 0 then B + 2 else 0
      rw [hr]
      ext i
      rw [stepAlloc_apply, ih]
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, hn⟩ := Fin.ext hi
        simp [hieq]
      · have hine : i ≠ ⟨0, hn⟩ := fun h ↦ hi (by simp [h])
        simp [hi, hine]

/-- Whenever `0 < B`, `0 < n`, `∀ j, 0 ≤ s j`, and some coordinate vanishes, `RAS s B` places the
entire budget `B` on the first zero-score coordinate and `0` elsewhere. -/
lemma ras_mem_zero_or_budget_of_exists_zero {n B : ℕ} (hB : 0 < B) {s : Fin n → ℝ}
    (hs_nn : ∀ j, 0 ≤ s j) (hzero : ∃ j : Fin n, s j = 0) (i : Fin n) :
    RAS s B i = 0 ∨ RAS s B i = B := by
  have hn : 0 < n := i.pos
  obtain ⟨j₀, hj₀⟩ := hzero
  have hmin0 : (s ∘ Tuple.sort s) ⟨0, hn⟩ = 0 := by
    refine le_antisymm ?_ (hs_nn _)
    calc (s ∘ Tuple.sort s) ⟨0, hn⟩ ≤ (s ∘ Tuple.sort s) ((Tuple.sort s).symm j₀) :=
          Tuple.monotone_sort s (Fin.le_def.mpr (Nat.zero_le _))
      _ = s j₀ := by simp
      _ = 0 := hj₀
  have hsorted := rasSorted_eq_of_zero hn (fun j ↦ hs_nn (Tuple.sort s j)) hmin0 B hB
  rw [ras_eq_perm_rasSorted hn]
  dsimp only
  rw [show rasSorted hn (s ∘ Tuple.sort s) B = fun k ↦ if k.val = 0 then B else 0 from hsorted]
  dsimp only
  split_ifs <;> simp

/-- Single-worker upper bound `proxyLoss (RAS μ B) μ ≤ B * μ i` when `μ` is nonnegative. -/
lemma proxyLoss_ras_le_mul {n B : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, 0 ≤ μ j) (i : Fin n) :
    proxyLoss (RAS μ B) μ ≤ (B : ℝ) * μ i := by
  have hn : 0 < n := i.pos
  let e : Fin n → ℕ := fun j ↦ if j = i then B else 0
  have he_mem : e ∈ ActionSet n B := by
    rw [mem_actionSet_iff]
    simp [e]
  calc proxyLoss (RAS μ B) μ ≤ proxyLoss e μ := ras_optimality hμ he_mem
    _ ≤ (B : ℝ) * μ i := by
        rw [proxyLoss_le_iff hn]
        intro j
        by_cases hj : j = i
        · subst hj; simp [e]
        · simp only [e, hj, ↓reduceIte, Nat.cast_zero, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (hμ i)

end RASPublic

/-! ### Over-allocation step `k_i` (`def:ki`) and Borel measurability -/

section OverAllocAndMeasurability

/-- Over-allocation threshold `k_i` (`def:ki`): smallest positive integer `k` such that
`(\bar{a}_i + k) \mu_i > \ell(\bar{a}, \mu)` where `\bar{a} = RAS \mu B` (`0` if `\mu_i ≤ 0`). -/
def overAllocStep {n : ℕ} (μ : Fin n → ℝ) (B : ℕ) (i : Fin n) : ℕ :=
  if 0 < μ i then
    if proxyLoss (RAS μ B) μ < ((RAS μ B i + 1 : ℕ) : ℝ) * μ i then 1 else 2
  else 0

/-- Definitional expansion of `overAllocStep`. -/
lemma overAllocStep_def {n : ℕ} (μ : Fin n → ℝ) (B : ℕ) (i : Fin n) :
    overAllocStep μ B i =
      if 0 < μ i then
        if proxyLoss (RAS μ B) μ < ((RAS μ B i + 1 : ℕ) : ℝ) * μ i then 1 else 2
      else 0 := by rfl

/-- When `0 < μ i`, `1 ≤ overAllocStep μ B i` and `overAllocStep μ B i ≤ 2`. -/
lemma overAllocStep_mem_one_two {n : ℕ} {μ : Fin n → ℝ} {B : ℕ} {i : Fin n} (hμi : 0 < μ i) :
    overAllocStep μ B i = 1 ∨ overAllocStep μ B i = 2 := by
  rw [overAllocStep_def, ite_eq_left_of_eq_true _ _ (eq_true hμi)]
  split_ifs <;> simp

/-- Lower bound `1 ≤ overAllocStep μ B i` when `0 < μ i`. -/
lemma one_le_overAllocStep {n : ℕ} {μ : Fin n → ℝ} {B : ℕ} {i : Fin n} (hμi : 0 < μ i) :
    1 ≤ overAllocStep μ B i := by
  rcases overAllocStep_mem_one_two (B := B) hμi with h | h <;> omega

/-- Upper bound `overAllocStep μ B i ≤ 2`. -/
lemma overAllocStep_le_two {n : ℕ} (μ : Fin n → ℝ) (B : ℕ) (i : Fin n) :
    overAllocStep μ B i ≤ 2 := by
  rw [overAllocStep_def]
  split_ifs <;> omega

/-- Exact strict exceedance property: when `0 < μ j` for all `j`,
`proxyLoss (RAS μ B) μ < (RAS μ B i + overAllocStep μ B i) * μ i`. -/
lemma proxyLoss_lt_add_overAllocStep {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, 0 ≤ μ j) (B : ℕ)
    {i : Fin n} (hμi : 0 < μ i) :
    proxyLoss (RAS μ B) μ < (RAS μ B i + overAllocStep μ B i : ℝ) * μ i := by
  rw [overAllocStep_def, ite_eq_left_of_eq_true _ _ (eq_true hμi)]
  split_ifs with h1
  · simpa [Nat.cast_add, Nat.cast_one] using h1
  · have hbal : proxyLoss (RAS μ B) μ ≤ (RAS μ B i + 1 : ℝ) * μ i := by
      have hn : 0 < n := i.pos
      obtain ⟨j, hj⟩ := exists_eq_proxyLoss hn (RAS μ B) μ
      rw [← hj]
      exact ras_balanced hμ i j
    have hlt : (RAS μ B i + 1 : ℝ) * μ i < (RAS μ B i + 2 : ℝ) * μ i := by linarith
    simpa [Nat.cast_two] using hbal.trans_lt hlt

/-- Minimality of `overAllocStep`: if `k ≥ 1` satisfies
`proxyLoss (RAS μ B) μ < (RAS μ B i + k) * μ i`, then `overAllocStep μ B i ≤ k`. -/
lemma overAllocStep_le_of_lt {n : ℕ} {μ : Fin n → ℝ} {B : ℕ} {i : Fin n} (hμi : 0 < μ i)
    {k : ℕ} (hk1 : 1 ≤ k) (hlt : proxyLoss (RAS μ B) μ < (RAS μ B i + k : ℝ) * μ i) :
    overAllocStep μ B i ≤ k := by
  rw [overAllocStep_def, ite_eq_left_of_eq_true _ _ (eq_true hμi)]
  split_ifs with h1
  · exact hk1
  · by_contra! hklt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    simp only [Nat.cast_one] at hlt
    exact h1 (by simpa [Nat.cast_add, Nat.cast_one] using hlt)

/-- Converse: if `(a : ℝ) * μ i > proxyLoss (RAS μ B) μ` and `0 < μ i`, then
`RAS μ B i + overAllocStep μ B i ≤ a`. -/
lemma add_overAllocStep_le_of_proxyLoss_lt {n : ℕ} {μ : Fin n → ℝ}
    {B : ℕ} {i : Fin n} (hμi : 0 < μ i) {a : ℕ}
    (hlt : proxyLoss (RAS μ B) μ < (a : ℝ) * μ i) :
    RAS μ B i + overAllocStep μ B i ≤ a := by
  have hgt : RAS μ B i < a := by
    by_contra! hale
    have h1 : (a : ℝ) * μ i ≤ (RAS μ B i : ℝ) * μ i :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hale) hμi.le
    have h2 : (RAS μ B i : ℝ) * μ i ≤ proxyLoss (RAS μ B) μ := mul_le_proxyLoss _ _ i
    linarith
  set d := a - RAS μ B i
  have hd1 : 1 ≤ d := by omega
  have hlt' : proxyLoss (RAS μ B) μ < (RAS μ B i + d : ℝ) * μ i := by
    convert hlt using 2
    norm_cast
    omega
  have hle := overAllocStep_le_of_lt (B := B) hμi hd1 hlt'
  omega

private lemma continuous_proxyLoss {n : ℕ} (b : Fin n → ℕ) :
    Continuous (fun s : Fin n → ℝ ↦ proxyLoss b s) := by
  by_cases hn : 0 < n
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    have hfun : (fun s : Fin n → ℝ ↦ proxyLoss b s) =
        fun s ↦ Finset.univ.sup' hne (fun i ↦ (b i : ℝ) * s i) :=
      funext fun s ↦ proxyLoss_eq_sup' hne b s
    rw [hfun]
    exact Continuous.finset_sup'_apply hne fun i _ ↦ continuous_const.mul (continuous_apply i)
  · have h0 : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨i, _⟩ ↦ hn i.pos
    have hfun : (fun s : Fin n → ℝ ↦ proxyLoss b s) = fun _ ↦ 0 := by
      ext s; simp [proxyLoss, h0]
    rw [hfun]
    exact continuous_const

private lemma measurable_argmaxCard {n : ℕ} (b : Fin n → ℕ) :
    Measurable (fun s : Fin n → ℝ ↦ argmaxCard b s) := by
  classical
  have hfun : (fun s : Fin n → ℝ ↦ argmaxCard b s) =
      fun s ↦ ∑ i : Fin n, if (b i : ℝ) * s i = proxyLoss b s then 1 else 0 := by
    ext s
    rw [argmaxCard_def, argmaxSet, Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hset : MeasurableSet {s : Fin n → ℝ | (b i : ℝ) * s i = proxyLoss b s} :=
    measurableSet_eq_fun (measurable_const.mul (measurable_pi_apply i))
      (continuous_proxyLoss b).measurable
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurableSet_rasStepSorted_eq {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (j : Fin n) :
    MeasurableSet {s : Fin n → ℝ | rasStepSorted hn s a = j} := by
  have hpl : ∀ b : Fin n → ℕ, Measurable (fun s : Fin n → ℝ ↦ proxyLoss b s) :=
    fun b ↦ (continuous_proxyLoss b).measurable
  have hac : ∀ b : Fin n → ℕ, Measurable (fun s : Fin n → ℝ ↦ argmaxCard b s) :=
    measurable_argmaxCard
  have hset : {s : Fin n → ℝ | rasStepSorted hn s a = j} =
      {s | j ∈ activePrefix a} ∩
      (⋂ i ∈ activePrefix a, {s | proxyLoss (stepAlloc a j) s ≤ proxyLoss (stepAlloc a i) s}) ∩
      (⋂ i ∈ activePrefix a,
        {s | proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s}ᶜ ∪
        {s | argmaxCard (stepAlloc a j) s ≤ argmaxCard (stepAlloc a i) s}) ∩
      (⋂ i ∈ activePrefix a,
        ({s | proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s}ᶜ ∪
         {s | argmaxCard (stepAlloc a i) s ≤ argmaxCard (stepAlloc a j) s}ᶜ) ∪
        {s | j ≤ i}) := by
    ext s
    simp only [Set.mem_ofPred_eq, rasStepSorted_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨hjP, h1, h2, h3⟩
      refine ⟨⟨⟨hjP, h1⟩, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
      · by_cases hle : proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s
        · exact Or.inr (h2 i hi hle)
        · exact Or.inl hle
      · by_cases hle : proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s
        · by_cases hcle : argmaxCard (stepAlloc a i) s ≤ argmaxCard (stepAlloc a j) s
          · exact Or.inr (h3 i hi hle hcle)
          · exact Or.inl (Or.inr hcle)
        · exact Or.inl (Or.inl hle)
    · rintro ⟨⟨⟨hjP, h1⟩, h2⟩, h3⟩
      refine ⟨hjP, h1, fun i hi hle ↦ ?_, fun i hi hle hcle ↦ ?_⟩
      · exact (h2 i hi).resolve_left (not_not.mpr hle)
      · rcases h3 i hi with (h | h) | h
        · exact absurd hle h
        · exact absurd hcle h
        · exact h
  rw [hset]
  have hm1 : MeasurableSet ({_s : Fin n → ℝ | j ∈ activePrefix a}) := MeasurableSet.const _
  have hm2 : MeasurableSet
      (⋂ i ∈ activePrefix a, {s : Fin n → ℝ | proxyLoss (stepAlloc a j) s ≤
        proxyLoss (stepAlloc a i) s}) :=
    MeasurableSet.biInter (Finset.countable_toSet (activePrefix a)) fun i _ ↦
      measurableSet_le (hpl (stepAlloc a j)) (hpl (stepAlloc a i))
  have hm3 : MeasurableSet (⋂ i ∈ activePrefix a,
      {s : Fin n → ℝ | proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s}ᶜ ∪
      {s | argmaxCard (stepAlloc a j) s ≤ argmaxCard (stepAlloc a i) s}) :=
    MeasurableSet.biInter (Finset.countable_toSet (activePrefix a)) fun i _ ↦
      (measurableSet_le (hpl (stepAlloc a i)) (hpl (stepAlloc a j))).compl.union
        (measurableSet_le (hac (stepAlloc a j)) (hac (stepAlloc a i)))
  have hm4 : MeasurableSet (⋂ i ∈ activePrefix a,
      ({s : Fin n → ℝ | proxyLoss (stepAlloc a i) s ≤ proxyLoss (stepAlloc a j) s}ᶜ ∪
       {s | argmaxCard (stepAlloc a i) s ≤ argmaxCard (stepAlloc a j) s}ᶜ) ∪
      {_s : Fin n → ℝ | j ≤ i}) :=
    MeasurableSet.biInter (Finset.countable_toSet (activePrefix a)) fun i _ ↦
      ((measurableSet_le (hpl (stepAlloc a i)) (hpl (stepAlloc a j))).compl.union
        (measurableSet_le (hac (stepAlloc a i)) (hac (stepAlloc a j))).compl).union
        (MeasurableSet.const _)
  exact ((hm1.inter hm2).inter hm3).inter hm4

private lemma measurableSet_rasSorted_eq {n : ℕ} (hn : 0 < n) :
    ∀ (B : ℕ) (b : Fin n → ℕ), MeasurableSet {s : Fin n → ℝ | rasSorted hn s B = b}
  | 0, b => by
      have h0 : {s : Fin n → ℝ | rasSorted hn s 0 = b} =
          {_s : Fin n → ℝ | (fun _ ↦ 0) = b} := rfl
      rw [h0]
      exact MeasurableSet.const _
  | 1, b => by
      have h1 : {s : Fin n → ℝ | rasSorted hn s 1 = b} =
          {_s : Fin n → ℝ | (fun i : Fin n ↦ if i.val = 0 then 1 else 0) = b} := rfl
      rw [h1]
      exact MeasurableSet.const _
  | B + 2, b => by
      have hset : {s : Fin n → ℝ | rasSorted hn s (B + 2) = b} =
          ⋃ a ∈ ActionFinset n (B + 1), ⋃ j : Fin n,
            if stepAlloc a j = b then
              {s : Fin n → ℝ | rasSorted hn s (B + 1) = a} ∩
              {s : Fin n → ℝ | rasStepSorted hn s a = j}
            else ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro hs
          refine ⟨rasSorted hn s (B + 1),
            mem_actionFinset_iff.mpr (rasSorted_mem_actionSet hn s (B + 1)),
            rasStepSorted hn s (rasSorted hn s (B + 1)), ?_⟩
          have hs' : stepAlloc (rasSorted hn s (B + 1))
              (rasStepSorted hn s (rasSorted hn s (B + 1))) = b := hs
          rw [ite_eq_left_of_eq_true _ _ (eq_true hs')]
          exact ⟨rfl, rfl⟩
        · rintro ⟨a, _, j, h⟩
          by_cases hab : stepAlloc a j = b
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)] at h
            rcases h with ⟨ha_eq, hj_eq⟩
            change stepAlloc (rasSorted hn s (B + 1))
              (rasStepSorted hn s (rasSorted hn s (B + 1))) = b
            rw [ha_eq, hj_eq, hab]
          · simp [hab] at h
      rw [hset]
      refine MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ ↦
        MeasurableSet.iUnion fun j ↦ ?_
      by_cases hab : stepAlloc a j = b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
        exact (measurableSet_rasSorted_eq hn (B + 1) a).inter
          (measurableSet_rasStepSorted_eq hn a j)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
        exact MeasurableSet.empty

private lemma measurableSet_tuple_sort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {s : Fin n → ℝ | Tuple.sort s = σ} := by
  have hset : {s : Fin n → ℝ | Tuple.sort s = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n,
        {s | i ≤ j}ᶜ ∪ {s | s (σ i) ≤ s (σ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        ({s | i ≤ j}ᶜ ∪ {s | s (σ i) = s (σ j)}ᶜ) ∪ {s | σ i ≤ σ j}) := by
    ext s
    rw [Set.mem_ofPred_eq, eq_comm, Tuple.eq_sort_iff]
    simp only [Monotone, _root_.IsStable, Function.comp_apply, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · by_cases hij : i ≤ j
        · exact Or.inr (hm hij)
        · exact Or.inl hij
      · by_cases hij : i ≤ j
        · by_cases heq : s (σ i) = s (σ j)
          · exact Or.inr (hs hij heq)
          · exact Or.inl (Or.inr heq)
        · exact Or.inl (Or.inl hij)
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hij ↦ (h1 i j).resolve_left (not_not.mpr hij), fun i j hij heq ↦ ?_⟩
      rcases h2 i j with (h | h) | h
      · exact absurd hij h
      · exact absurd heq h
      · exact h
  rw [hset]
  have hm1 : MeasurableSet (⋂ i : Fin n, ⋂ j : Fin n,
      ({_s : Fin n → ℝ | i ≤ j}ᶜ ∪ {s | s (σ i) ≤ s (σ j)})) :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (MeasurableSet.const _).compl.union
        (measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j)))
  have hm2 : MeasurableSet (⋂ i : Fin n, ⋂ j : Fin n,
      ({_s : Fin n → ℝ | i ≤ j}ᶜ ∪
        {s : Fin n → ℝ | s (σ i) = s (σ j)}ᶜ) ∪ {_s : Fin n → ℝ | σ i ≤ σ j}) :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      ((MeasurableSet.const _).compl.union
        (measurableSet_eq_fun (measurable_pi_apply (σ i))
          (measurable_pi_apply (σ j))).compl).union
        (MeasurableSet.const _)
  exact hm1.inter hm2

/-- Borel measurability of `s ↦ RAS s B` as a map `(Fin n → ℝ) → (Fin n → ℕ)`. -/
theorem measurable_ras {n : ℕ} (B : ℕ) : Measurable (fun s : Fin n → ℝ ↦ RAS s B) := by
  rw [measurable_pi_iff]
  intro k
  refine measurable_to_countable' fun m ↦ ?_
  by_cases hn : 0 < n
  · have hset : (fun s : Fin n → ℝ ↦ RAS s B k) ⁻¹' {m} =
        ⋃ σ : Equiv.Perm (Fin n), ⋃ b ∈ ActionFinset n B,
          if b (σ.symm k) = m then
            {s : Fin n → ℝ | Tuple.sort s = σ} ∩
            ((fun s : Fin n → ℝ ↦ s ∘ σ) ⁻¹' {s' | rasSorted hn s' B = b})
          else ∅ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hs
        refine ⟨Tuple.sort s, rasSorted hn (s ∘ Tuple.sort s) B,
          mem_actionFinset_iff.mpr (rasSorted_mem_actionSet hn _ B), ?_⟩
        have hras := congrFun (ras_eq_perm_rasSorted hn s B) k
        have hbm : rasSorted hn (s ∘ Tuple.sort s) B ((Tuple.sort s).symm k) = m := by
          simpa [hras] using hs
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbm)]
        exact ⟨rfl, rfl⟩
      · rintro ⟨σ, b, _, h⟩
        by_cases hbm : b (σ.symm k) = m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbm)] at h
          rcases h with ⟨hσ, hb⟩
          have hras := congrFun (ras_eq_perm_rasSorted hn s B) k
          rw [hσ] at hras
          change rasSorted hn (s ∘ σ) B = b at hb
          rw [hras, hb, hbm]
        · simp [hbm] at h
    rw [hset]
    refine MeasurableSet.iUnion fun σ ↦
      MeasurableSet.biUnion (Finset.countable_toSet _) fun b _ ↦ ?_
    by_cases hbm : b (σ.symm k) = m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbm)]
      have hperm_meas : Measurable (fun (s : Fin n → ℝ) (i : Fin n) ↦ s (σ i)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
      exact (measurableSet_tuple_sort_eq σ).inter
        ((measurableSet_rasSorted_eq hn B b).preimage hperm_meas)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbm)]
      exact MeasurableSet.empty
  · exact absurd k.pos hn

end OverAllocAndMeasurability

end Papers.arxiv_2502_00775

end
