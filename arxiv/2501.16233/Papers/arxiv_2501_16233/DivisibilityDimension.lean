module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2501_16233.ComparabilityBoxicity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2501_16233.MainResults
import Papers.arxiv_2501_16233.UpperBound

/-!
# Poset Dimension of Divisibility Posets and Classical Boxicity Bounds for $D(n)$

Formalization of Section 1.6 of L. Sunil Chandran and Jinia Ghosh,
*"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)):

1. Explicit prime-valuation bucket linear extensions $L_i$ on `DivisorPoset n` ordering buckets
   $S_{i,0} < S_{i,1} < \dots < S_{i,a_i}$ and breaking ties within each bucket $S_{i,j}$ by
   increasing natural-number divisor value (`divisorBucketLinearExtension`), proving that
   $\{L_1, \dots, L_s\}$ is a realizer of $P_{D(n)}$ (`isPosetRealizer_divisorBucket`);
2. Crown atom/coatom lower bound $s \le \mathrm{dim}(\prod_{i=1}^s \{0, \dots, a_i\})$ for
   $a_i \ge 1$, yielding $\mathrm{dim}(P_{D(n)}) = s$ for $n = \prod_{i=1}^s p_i^{a_i}$ with
   $s \ge 1$ and $a_i \ge 1$ (`posetDimension_divisorPoset_prod_prime_pow`);
3. Exact evaluation of the longest chain / clique number / chromatic number of $\mathrm{TCC}(a)$
   and $D(\prod_{i=1}^s p_i^{a_i})$ as $(\sum_{i=1}^s a_i) + 1$ (`cliqueNum_tccGraph`,
   `chromaticNumber_divisorGraph_prod_prime_pow`);
4. Classical poset-dimension consequences for $D(\prod_{i=1}^s p_i^{a_i})$:
   $\mathrm{box}(D(n)) \le s \sum_{i=1}^s a_i$,
   $\mathrm{cub}(D(n)) \le s (\sum_{i=1}^s a_i) \lceil \log_2 |V(D(n))| \rceil$, and
   $s / 2 \le \mathrm{box}(D(n))$ for $s \ge 2$ and $a_i \ge 1$ (with the $s = 1$ prime-power
   counterexample `not_half_le_boxicity_divisorGraph_two`).

## Main declarations

- **Explicit bucket realizer and divisibility poset dimension**:
  `Papers.arxiv_2501_16233.divisorBucketLinearExtension`,
  `Papers.arxiv_2501_16233.divisorBucketLinearExtension_le_iff`,
  `Papers.arxiv_2501_16233.isPosetRealizer_divisorBucket`,
  `Papers.arxiv_2501_16233.posetDimension_grid_le`,
  `Papers.arxiv_2501_16233.le_posetDimension_grid`,
  `Papers.arxiv_2501_16233.posetDimension_grid`,
  `Papers.arxiv_2501_16233.posetDimension_divisorPoset_prod_prime_pow`.
- **Clique and chromatic numbers of $\mathrm{TCC}(a)$ and $D(n)$**:
  `Papers.arxiv_2501_16233.cliqueNum_tccGraph`,
  `Papers.arxiv_2501_16233.chromaticNumber_tccGraph`,
  `Papers.arxiv_2501_16233.cliqueNum_divisorGraph_prod_prime_pow`,
  `Papers.arxiv_2501_16233.chromaticNumber_divisorGraph_prod_prime_pow`.
- **Classical poset-dimension boxicity and cubicity bounds**:
  `Papers.arxiv_2501_16233.eq_well_known_upper_bound_boxicity_divisorGraph`,
  `Papers.arxiv_2501_16233.eq_well_known_upper_bound_cubicity_divisorGraph`,
  `Papers.arxiv_2501_16233.eq_well_known_lower_bound_boxicity_divisorGraph`,
  `Papers.arxiv_2501_16233.not_half_le_boxicity_divisorGraph_two`.
- **Benchmark witnesses**:
  `Papers.arxiv_2501_16233.posetDimension_divisorPoset_360`,
  `Papers.arxiv_2501_16233.chromaticNumber_divisorGraph_360`.

## Source correspondence

Anchored to `main.tex` (`\label{intro: box of divisor graph}`,
lines 376–414):
- `\label{dim of divisibility}` and explicit $S_{i,j}$ bucket realizer (lines 381–386):
  `divisorBucketLinearExtension`, `divisorBucketLinearExtension_le_iff`,
  `isPosetRealizer_divisorBucket`, `posetDimension_grid`,
  `posetDimension_divisorPoset_prod_prime_pow`.
- Longest chain, clique number, and chromatic number of $D(n)$ (line 388):
  `cliqueNum_tccGraph`, `chromaticNumber_tccGraph`, `cliqueNum_divisorGraph_prod_prime_pow`,
  `chromaticNumber_divisorGraph_prod_prime_pow`.
- `\label{eq: upper bound from well-known}` (lines 390–392):
  `eq_well_known_upper_bound_boxicity_divisorGraph`.
- `\label{eq : upper bound for cubicity from well-known}` (lines 397–399):
  `eq_well_known_upper_bound_cubicity_divisorGraph`.
- `\label{eq: low bound from well-known}` (lines 407–409):
  `eq_well_known_lower_bound_boxicity_divisorGraph`, `not_half_le_boxicity_divisorGraph_two`.

## Formalization Notes

- **Prime-power case $s = 1$ in `\label{eq: low bound from well-known}` (`main.tex:408`)**:
  For $s = 1$ ($n = p_1^{a_1}$ with $a_1 \ge 1$), $D(p_1^{a_1})$ is complete and has boxicity $0$
  (`corollary_two_exact_one_divisorGraph`), so $\mathrm{box}(D(2)) = 0 < 1/2$
  (`not_half_le_boxicity_divisorGraph_two`). Requiring $s \ge 2$ (with $a_i \ge 1$) ensures $D(n)$
  is non-complete so `posetDimension_le_two_mul_boxicity` applies, yielding
  $s / 2 \le \mathrm{box}(D(n))$ (`eq_well_known_lower_bound_boxicity_divisorGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2501_16233

/-! ### Prime-exponent bucket linear extensions and poset dimension of $P_{D(n)}$ -/

/-- Linear extension $L_q$ of `DivisorPoset n` ordering elements first by the exponent of `q` in
their prime factorization (buckets $S_{i,0} < S_{i,1} < \dots$) and within each bucket by
increasing natural-number value. -/
def divisorBucketLinearExtension {n : ℕ} (q : ℕ) : PosetLinearExtension (DivisorPoset n) :=
  PosetLinearExtension.ofInjective (fun d : DivisorPoset n ↦ toLex (d.1.factorization q, d.1))
    (fun _ _ h ↦ divisibilityPoset_ext (congrArg (fun p : ℕ ×ₗ ℕ ↦ (ofLex p).2) h))
    (fun d₁ d₂ hdvd ↦ by
      have hd₁_pos := divisorPoset_pos d₁
      have hd₂_pos := divisorPoset_pos d₂
      have hfac : d₁.1.factorization q ≤ d₂.1.factorization q :=
        (Nat.factorization_le_iff_dvd hd₁_pos.ne' hd₂_pos.ne').mpr hdvd q
      have hval : d₁.1 ≤ d₂.1 := Nat.le_of_dvd hd₂_pos hdvd
      rw [Prod.Lex.toLex_le_toLex]
      rcases lt_or_eq_of_le hfac with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hval⟩)

/-- Explicit characterization of `(divisorBucketLinearExtension q).le`. -/
@[simp, grind =]
theorem divisorBucketLinearExtension_le_iff {n : ℕ} {q : ℕ} {d₁ d₂ : DivisorPoset n} :
    (divisorBucketLinearExtension q).le d₁ d₂ ↔
      d₁.1.factorization q < d₂.1.factorization q ∨
        (d₁.1.factorization q = d₂.1.factorization q ∧ d₁.1 ≤ d₂.1) :=
  Prod.Lex.toLex_le_toLex

/-- For pairwise distinct primes `p : Fin s → ℕ` and any `a : Fin s → ℕ`, the set
`{divisorBucketLinearExtension (p i) | i : Fin s}` is a realizer of
`DivisorPoset (∏ i, p i ^ a i)`. -/
theorem isPosetRealizer_divisorBucket {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    IsPosetRealizer
      (Set.range fun i : Fin s ↦
        divisorBucketLinearExtension (n := ∏ j, p j ^ a j) (p i)) := by
  intro d₁ d₂ hne
  refine ⟨fun hlt L ⟨i, hi⟩ ↦ hi ▸ (divisorBucketLinearExtension (p i)).lt_of_lt hlt, fun hall ↦ ?_⟩
  refine lt_of_le_of_ne ?_ hne
  rw [← (divisorPosetProdPrimePowOrderIsoGrid hp hinj).le_iff_le]
  intro i
  have hi := (hall _ ⟨i, rfl⟩).1
  rw [divisorBucketLinearExtension_le_iff] at hi
  rw [Fin.le_def, divisorPosetProdPrimePowOrderIsoGrid_apply,
    divisorPosetProdPrimePowOrderIsoGrid_apply]
  rcases hi with hlt | ⟨heq, _⟩ <;> omega

/-- Upper bound `posetDimension (∀ i : Fin s, Fin (a i + 1)) ≤ s` for `1 ≤ s`. -/
theorem posetDimension_grid_le {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ℕ) :
    posetDimension (∀ i : Fin s, Fin (a i + 1)) ≤ s := by
  let p : Fin s → ℕ := fun i ↦ Nat.nth Nat.Prime i.1
  have hp : ∀ i : Fin s, (p i).Prime := fun i ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
  have hinj : Function.Injective p :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective
  rw [← posetDimension_congr (divisorPosetProdPrimePowOrderIsoGrid (a := a) hp hinj)]
  refine posetDimension_le_of_hasIndexedRealizer
    ⟨hs, fun i ↦ divisorBucketLinearExtension (p i), fun d₁ d₂ hne ↦ ?_⟩
  rw [isPosetRealizer_divisorBucket (a := a) hp hinj hne]
  exact ⟨fun h i ↦ h (divisorBucketLinearExtension (p i)) ⟨i, rfl⟩,
    fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- Crown atom/coatom lower bound: for `1 ≤ s` and positive upper bounds `ha : ∀ i, 1 ≤ a i`,
`s ≤ posetDimension (∀ i : Fin s, Fin (a i + 1))`. -/
theorem le_posetDimension_grid {s : ℕ} (hs : 1 ≤ s) {a : Fin s → ℕ} (ha : ∀ i, 1 ≤ a i) :
    s ≤ posetDimension (∀ i : Fin s, Fin (a i + 1)) := by
  by_cases hs1 : s = 1
  · subst hs1; exact posetDimension_pos _
  · let P := ∀ j : Fin s, Fin (a j + 1)
    let atom : Fin s → P := fun i j ↦
      if j = i then ⟨1, by have := ha j; omega⟩ else 0
    let coatom : Fin s → P := fun i j ↦
      if j = i then 0 else ⟨1, by have := ha j; omega⟩
    have hatom_ne : ∀ i : Fin s, atom i ≠ coatom i := fun i heq ↦ by
      have hval := congrArg Fin.val (congrFun heq i)
      simp [atom, coatom] at hval
    have hatom_not_le : ∀ i : Fin s, ¬ atom i ≤ coatom i := fun i hle ↦ by
      have hi := hle i
      simp [atom, coatom] at hi
    have hatom_le_of_ne : ∀ {i j : Fin s}, i ≠ j → atom i ≤ coatom j := fun {i j} hij k ↦ by
      dsimp only [atom, coatom]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    obtain ⟨_, L, hL⟩ := hasIndexedRealizer_posetDimension P
    have hex : ∀ i : Fin s, ∃ r : Fin (posetDimension P), (L r).lt (coatom i) (atom i) := by
      intro i
      have hnot_lt : ¬ atom i < coatom i := fun hlt ↦ hatom_not_le i hlt.le
      have hnot_all : ¬ ∀ r, (L r).lt (atom i) (coatom i) := mt (hL (hatom_ne i)).mpr hnot_lt
      push Not at hnot_all
      obtain ⟨r, hr⟩ := hnot_all
      exact ⟨r, (L r).lt_of_not_lt (hatom_ne i) hr⟩
    choose f hf using hex
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne
      let r := f i₁
      have hr₁ : (L r).lt (coatom i₁) (atom i₁) := hf i₁
      have hr₂ : (L r).lt (coatom i₂) (atom i₂) := by
        dsimp [r]; rw [heq]; exact hf i₂
      have hle₁₂ : (L r).le (atom i₁) (coatom i₂) := (L r).le_of_le (hatom_le_of_ne hne)
      have hle₂₁ : (L r).le (atom i₂) (coatom i₁) :=
        (L r).le_of_le (hatom_le_of_ne (Ne.symm hne))
      have hlt₁ : (L r).lt (coatom i₁) (coatom i₂) := (L r).lt_of_lt_of_le hr₁ hle₁₂
      have hlt₂ : (L r).lt (coatom i₁) (atom i₂) :=
        (L r).lt_of_le_of_lt hlt₁.1 hr₂
      exact (L r).lt_irrefl (coatom i₁) ((L r).lt_of_lt_of_le hlt₂ hle₂₁)
    simpa using Fintype.card_le_of_injective f hf_inj

/-- Exact poset dimension of the finite grid poset `∀ i : Fin s, Fin (a i + 1)` when `1 ≤ s` and
every coordinate bound is positive (`∀ i, 1 ≤ a i`). -/
theorem posetDimension_grid {s : ℕ} (hs : 1 ≤ s) {a : Fin s → ℕ} (ha : ∀ i, 1 ≤ a i) :
    posetDimension (∀ i : Fin s, Fin (a i + 1)) = s :=
  le_antisymm (posetDimension_grid_le hs a) (le_posetDimension_grid hs ha)

/-- Exact poset dimension of the divisibility poset $P_{D(n)}$ for $n = \prod_{i=1}^s p_i^{a_i}$
with `1 ≤ s`, pairwise distinct primes `p`, and positive exponents `ha : ∀ i, 1 ≤ a i`:
$$\mathrm{dim}(P_{D(\prod_{i=1}^s p_i^{a_i})}) = s.$$ -/
theorem posetDimension_divisorPoset_prod_prime_pow {s : ℕ} (hs : 1 ≤ s) {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, 1 ≤ a i) :
    posetDimension (DivisorPoset (∏ i, p i ^ a i)) = s := by
  rw [posetDimension_congr (divisorPosetProdPrimePowOrderIsoGrid hp hinj)]
  exact posetDimension_grid hs ha

/-! ### Longest chain, clique number, and chromatic number of $\mathrm{TCC}(a)$ and $D(n)$ -/

private lemma sum_min_sub_prefix :
    ∀ (r : ℕ) (f : ℕ → ℕ) (t : ℕ), t ≤ (∑ i ∈ Finset.range r, f i) →
      (∑ i ∈ Finset.range r, min (f i) (t - ∑ j ∈ Finset.range i, f j)) = t
  | 0, _, t, ht => by simp at ht; simp [ht]
  | r + 1, f, t, ht => by
    rw [Finset.sum_range_succ] at ht ⊢
    let P := ∑ j ∈ Finset.range r, f j
    change (∑ i ∈ Finset.range r, min (f i) (t - ∑ j ∈ Finset.range i, f j)) +
        min (f r) (t - P) = t
    by_cases hle : t ≤ P
    · rw [sum_min_sub_prefix r f t hle]
      have hzero : t - P = 0 := by omega
      simp [hzero]
    · have hsum_P : (∑ i ∈ Finset.range r, min (f i) (t - ∑ j ∈ Finset.range i, f j)) = P := by
        have hcongr : ∀ i ∈ Finset.range r,
            min (f i) (t - ∑ j ∈ Finset.range i, f j) = f i := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hsub : (∑ j ∈ Finset.range (i + 1), f j) ≤ P :=
            Finset.sum_le_sum_of_subset (fun j hj ↦ Finset.mem_range.mpr (by
              rw [Finset.mem_range] at hj; omega))
          rw [Finset.sum_range_succ] at hsub
          exact min_eq_left (by omega)
        exact Finset.sum_congr rfl hcongr
      rw [hsum_P, min_eq_right (by omega)]
      omega

/-- Exact clique number of `tccGraph a`: `(tccGraph a).cliqueNum = (∑ i, a i) + 1`. -/
theorem cliqueNum_tccGraph {s : ℕ} (a : Fin s → ℕ) :
    (tccGraph a).cliqueNum = (∑ i, a i) + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC⟩ := (tccGraph a).exists_isNClique_cliqueNum
    have hchain : IsChain (· ≤ ·) (C : Set (∀ i : Fin s, Fin (a i + 1))) := by
      rw [← isClique_comparabilityGraph_iff_isChain, ← tccGraph_eq_comparabilityGraph]
      exact hC.1
    let φ : C → Fin ((∑ i, a i) + 1) := fun x ↦
      ⟨tupleSum x.1, Nat.lt_succ_of_le (tupleSum_le_coordBoundSum x.1)⟩
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      by_contra hne
      have hne_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      have heq_sum : tupleSum x.1 = tupleSum y.1 := congrArg Fin.val hxy
      rcases hchain x.2 y.2 hne_val with hle | hle
      · exact (ne_of_lt (tupleSum_strictMono (lt_of_le_of_ne hle hne_val)) heq_sum).elim
      · exact (ne_of_gt (tupleSum_strictMono (lt_of_le_of_ne hle hne_val.symm)) heq_sum).elim
    calc (tccGraph a).cliqueNum
        = C.card := hC.2.symm
      _ = Fintype.card C := (Fintype.card_coe C).symm
      _ ≤ Fintype.card (Fin ((∑ i, a i) + 1)) := Fintype.card_le_of_injective φ hφ_inj
      _ = (∑ i, a i) + 1 := Fintype.card_fin _
  · let fNat : ℕ → ℕ := fun i ↦ if h : i < s then a ⟨i, h⟩ else 0
    have hf_eq : ∀ i : Fin s, a i = fNat i.1 := fun i ↦ by simp [fNat, i.2]
    have hf_sum : (∑ i ∈ Finset.range s, fNat i) = ∑ i : Fin s, a i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ (hf_eq i).symm
    let step : Fin ((∑ i, a i) + 1) → ∀ i : Fin s, Fin (a i + 1) := fun t i ↦
      ⟨min (a i) (t.1 - ∑ j ∈ Finset.range i.1, fNat j),
        Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hstep_mono : Monotone step := fun t₁ t₂ ht i ↦ by
      rw [Fin.le_def]
      exact min_le_min_left (a i) (Nat.sub_le_sub_right ht _)
    have hstep_sum : ∀ t : Fin ((∑ i, a i) + 1), tupleSum (step t) = t.1 := fun t ↦ by
      rw [tupleSum_def]
      dsimp only [step]
      have hcongr : (∑ i : Fin s, min (a i) (t.1 - ∑ j ∈ Finset.range i.1, fNat j)) =
          ∑ i : Fin s, min (fNat i.1) (t.1 - ∑ j ∈ Finset.range i.1, fNat j) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hf_eq i]
      rw [hcongr, Fin.sum_univ_eq_sum_range
        (fun k ↦ min (fNat k) (t.1 - ∑ j ∈ Finset.range k, fNat j)) s]
      exact sum_min_sub_prefix s fNat t.1 (by rw [hf_sum]; exact Nat.lt_succ_iff.mp t.2)
    have hstep_inj : Function.Injective step := fun t₁ t₂ h ↦
      Fin.ext (by rw [← hstep_sum t₁, ← hstep_sum t₂, h])
    let C : Finset (∀ i : Fin s, Fin (a i + 1)) := Finset.univ.image step
    have hcliq : (tccGraph a).IsClique C := by
      rw [tccGraph_eq_comparabilityGraph, isClique_comparabilityGraph_iff_isChain]
      intro x hx y hy _
      obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp hy
      rcases le_total t₁ t₂ with h | h
      · exact Or.inl (hstep_mono h)
      · exact Or.inr (hstep_mono h)
    have hcard : C.card = (∑ i, a i) + 1 := by
      rw [Finset.card_image_of_injective _ hstep_inj, Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ hcliq.card_le_cliqueNum

/-- Exact chromatic number of `tccGraph a`:
`(tccGraph a).chromaticNumber = (((∑ i, a i) + 1 : ℕ) : ℕ∞)`. -/
theorem chromaticNumber_tccGraph {s : ℕ} (a : Fin s → ℕ) :
    (tccGraph a).chromaticNumber = (((∑ i, a i) + 1 : ℕ) : ℕ∞) := by
  rw [tccGraph_eq_comparabilityGraph, chromaticNumber_comparabilityGraph_eq_cliqueNum,
    ← tccGraph_eq_comparabilityGraph, cliqueNum_tccGraph]

/-- Exact clique number of `divisorGraph (∏ i, p i ^ a i)` for pairwise distinct primes `p`:
`(divisorGraph (∏ i, p i ^ a i)).cliqueNum = (∑ i, a i) + 1`. -/
theorem cliqueNum_divisorGraph_prod_prime_pow {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (divisorGraph (∏ i, p i ^ a i)).cliqueNum = (∑ i, a i) + 1 := by
  rw [SimpleGraph.cliqueNum_congr (divisorGraphProdPrimePowIsoTcc hp hinj), cliqueNum_tccGraph]

/-- Exact chromatic number of `divisorGraph (∏ i, p i ^ a i)` for pairwise distinct primes `p`:
`(divisorGraph (∏ i, p i ^ a i)).chromaticNumber = (((∑ i, a i) + 1 : ℕ) : ℕ∞)`. -/
theorem chromaticNumber_divisorGraph_prod_prime_pow {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (divisorGraph (∏ i, p i ^ a i)).chromaticNumber = (((∑ i, a i) + 1 : ℕ) : ℕ∞) := by
  rw [SimpleGraph.chromaticNumber_congr (divisorGraphProdPrimePowIsoTcc hp hinj),
    chromaticNumber_tccGraph]

/-! ### Classical poset-dimension boxicity and cubicity bounds for $D(n)$ (Equations 1–3) -/

/-- Classical poset-dimension upper bound on `boxicity (divisorGraph (∏ i, p i ^ a i))`, derived
directly from `boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension`,
`cliqueNum_tccGraph`, and `posetDimension_grid_le`:
$$\mathrm{box}(D(\textstyle\prod_{i=1}^s p_i^{a_i})) \le s \cdot \sum_{i=1}^s a_i.$$ -/
theorem eq_well_known_upper_bound_boxicity_divisorGraph {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    boxicity (divisorGraph (∏ i, p i ^ a i)) ≤ s * ∑ i, a i := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [boxicity_tccGraph_eq_zero_of_le_one (by decide : 0 ≤ 1) a]; simp
  · by_cases hsum : (∑ i, a i) = 0
    · have ha0 : ∀ i, a i = 0 := fun i ↦ (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have htop : tccGraph a = ⊤ := by
        rw [tccGraph_eq_comparabilityGraph, comparabilityGraph_eq_top_iff_isChain]
        intro x _ y _ _
        refine Or.inl fun i ↦ ?_
        have hx := (x i).2; have hy := (y i).2; have hi := ha0 i
        rw [Fin.le_def]; omega
      rw [htop, boxicity_top]; exact Nat.zero_le _
    · have hm : 2 ≤ (comparabilityGraph (∀ i : Fin s, Fin (a i + 1))).cliqueNum := by
        rw [← tccGraph_eq_comparabilityGraph, cliqueNum_tccGraph]; omega
      calc boxicity (tccGraph a)
          = boxicity (comparabilityGraph (∀ i : Fin s, Fin (a i + 1))) := by
            rw [tccGraph_eq_comparabilityGraph]
        _ ≤ ((comparabilityGraph (∀ i : Fin s, Fin (a i + 1))).cliqueNum - 1) *
              posetDimension (∀ i : Fin s, Fin (a i + 1)) :=
            boxicity_comparabilityGraph_le_cliqueNum_sub_one_mul_posetDimension hm
        _ = (∑ i, a i) * posetDimension (∀ i : Fin s, Fin (a i + 1)) := by
            rw [← tccGraph_eq_comparabilityGraph, cliqueNum_tccGraph]; simp
        _ ≤ (∑ i, a i) * s := Nat.mul_le_mul_left _ (posetDimension_grid_le hs a)
        _ = s * ∑ i, a i := Nat.mul_comm _ _

/-- Classical upper bound on `cubicity (divisorGraph (∏ i, p i ^ a i))`:
$$\mathrm{cub}(D(n)) \le s \cdot \Big(\sum_{i=1}^s a_i\Big) \cdot
  \lceil \log_2 |V(D(n))| \rceil.$$ -/
theorem eq_well_known_upper_bound_cubicity_divisorGraph {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    cubicity (divisorGraph (∏ i, p i ^ a i)) ≤
      s * (∑ i, a i) *
        Nat.clog 2 (Fintype.card {d : ℕ // d ∈ (∏ i, p i ^ a i).divisors}) := by
  rw [cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  by_cases hs1 : s ≤ 1
  · rw [cubicity_tccGraph_eq_zero_of_le_one hs1 a]; exact Nat.zero_le _
  · by_cases hsum : (∑ i, a i) = 0
    · have ha0 : ∀ i, a i = 0 := fun i ↦ (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have hsub : Subsingleton (∀ i : Fin s, Fin (a i + 1)) :=
        ⟨fun x y ↦ funext fun i ↦ Fin.ext (by
          have hx := (x i).2; have hy := (y i).2; have hi := ha0 i; omega)⟩
      have htop : tccGraph a = ⊤ := by
        ext x y; simp [Subsingleton.elim x y]
      rw [htop, cubicity_top]; exact Nat.zero_le _
    · have hs2 : 2 ≤ s := by omega
      have hex_pos : ∃ i₀ : Fin s, 1 ≤ a i₀ := by
        by_contra hall
        push Not at hall
        exact hsum (Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega)
      obtain ⟨i₀, hi₀⟩ := hex_pos
      have hcard_ge : 2 ≤ Fintype.card {d : ℕ // d ∈ (∏ i, p i ^ a i).divisors} := by
        rw [Fintype.card_congr (divisorGraphProdPrimePowIsoTcc hp hinj).toEquiv, Fintype.card_pi]
        calc 2 ≤ Fintype.card (Fin (a i₀ + 1)) := by rw [Fintype.card_fin]; omega
          _ ≤ ∏ i : Fin s, Fintype.card (Fin (a i + 1)) :=
            Finset.single_le_prod (f := fun i : Fin s ↦ Fintype.card (Fin (a i + 1)))
              (fun i _ ↦ by rw [Fintype.card_fin]; omega) (Finset.mem_univ i₀)
      have hclog_pos : 1 ≤ Nat.clog 2 (Fintype.card {d : ℕ // d ∈ (∏ i, p i ^ a i).divisors}) :=
        Nat.clog_pos (by decide : 1 < 2) hcard_ge
      have hcub_le : cubicity (tccGraph a) ≤ ∑ i, a i := by
        refine (theorem_one_upper_bound hs2 a).2.trans ?_
        rw [← Fin.sum_congr' a (by omega : (s - 1) + 1 = s), Fin.sum_univ_castSucc]
        exact Nat.le_add_right _ _
      calc cubicity (tccGraph a)
          ≤ 1 * (∑ i, a i) * 1 := by simp [hcub_le]
        _ ≤ s * (∑ i, a i) *
            Nat.clog 2 (Fintype.card {d : ℕ // d ∈ (∏ i, p i ^ a i).divisors}) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 1 ≤ s)) hclog_pos

/-- Classical poset-dimension lower bound on `boxicity (divisorGraph (∏ i, p i ^ a i))` for
`2 ≤ s`, pairwise distinct primes `p : Fin s → ℕ`, and positive exponents `ha : ∀ i, 1 ≤ a i`,
derived directly from `posetDimension_le_two_mul_boxicity` and
`posetDimension_divisorPoset_prod_prime_pow`:
$$\frac{s}{2} \le \mathrm{box}(D(\textstyle\prod_{i=1}^s p_i^{a_i})).$$ -/
theorem eq_well_known_lower_bound_boxicity_divisorGraph {s : ℕ} (hs : 2 ≤ s) {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, 1 ≤ a i) :
    (s : ℝ) / 2 ≤ (boxicity (divisorGraph (∏ i, p i ^ a i)) : ℝ) := by
  have hdim : posetDimension (DivisorPoset (∏ i, p i ^ a i)) = s :=
    posetDimension_divisorPoset_prod_prime_pow (by omega) hp hinj ha
  have hnot_top : comparabilityGraph (DivisorPoset (∏ i, p i ^ a i)) ≠ ⊤ := fun htop ↦ by
    have h1 : posetDimension (DivisorPoset (∏ i, p i ^ a i)) = 1 :=
      posetDimension_eq_one_iff_isChain.mpr (comparabilityGraph_eq_top_iff_isChain.mp htop)
    omega
  have hdim_le := posetDimension_le_two_mul_boxicity hnot_top
  rw [hdim, ← boxicity_congr (divisorGraphIsoComparabilityDivisorPoset _)] at hdim_le
  have hreal : (s : ℝ) ≤ ((2 * boxicity (divisorGraph (∏ i, p i ^ a i)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hdim_le
  push_cast at hreal
  linarith

/-- Prime-power (`s = 1`) counterexample to the lower bound $s / 2 \le \mathrm{box}(D(n))$: for
`n = 2 = 2 ^ 1`, `boxicity (divisorGraph 2) = 0`, refuting `1 / 2 ≤ boxicity (divisorGraph 2)`. -/
theorem not_half_le_boxicity_divisorGraph_two :
    posetDimension (DivisorPoset 2) = 1 ∧
      boxicity (divisorGraph 2) = 0 ∧
      ¬ ((1 : ℝ) / 2 ≤ (boxicity (divisorGraph 2) : ℝ)) := by
  have hp : ∀ i : Fin 1, ((![2] : Fin 1 → ℕ) i).Prime := fun i ↦ by
    rw [Fin.eq_zero i]; exact Nat.prime_two
  have hinj : Function.Injective (![2] : Fin 1 → ℕ) := fun i j _ ↦ Subsingleton.elim i j
  have ha : ∀ i : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) i := fun i ↦ by rw [Fin.eq_zero i]; decide
  have hprod : (∏ i : Fin 1, (![2] : Fin 1 → ℕ) i ^ (![1] : Fin 1 → ℕ) i) = 2 := by simp
  have hdim : posetDimension (DivisorPoset 2) = 1 := by
    rw [← hprod]
    exact posetDimension_divisorPoset_prod_prime_pow le_rfl hp hinj ha
  have hbox : boxicity (divisorGraph 2) = 0 := by
    simpa using (corollary_two_exact_one_divisorGraph Nat.prime_two 1).1
  refine ⟨hdim, hbox, ?_⟩
  rw [hbox]
  norm_num

/-! ### Benchmark witnesses -/

/-- Benchmark witness on `360 = 2 ^ 3 * 3 ^ 2 * 5 ^ 1`: `posetDimension (DivisorPoset 360) = 3`. -/
theorem posetDimension_divisorPoset_360 : posetDimension (DivisorPoset 360) = 3 := by
  have hp : ∀ i : Fin 3, ((![2, 3, 5] : Fin 3 → ℕ) i).Prime := fun i ↦ by
    fin_cases i <;> norm_num
  have hinj : Function.Injective (![2, 3, 5] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have ha : ∀ i : Fin 3, 1 ≤ (![3, 2, 1] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i <;> decide
  have hprod : (∏ i : Fin 3, (![2, 3, 5] : Fin 3 → ℕ) i ^ (![3, 2, 1] : Fin 3 → ℕ) i) = 360 := by
    rw [Fin.prod_univ_three]; norm_num
  rw [← hprod]
  exact posetDimension_divisorPoset_prod_prime_pow (by decide) hp hinj ha

/-- Benchmark witness on `360 = 2 ^ 3 * 3 ^ 2 * 5 ^ 1`:
`(divisorGraph 360).chromaticNumber = 7` (`3 + 2 + 1 + 1`). -/
theorem chromaticNumber_divisorGraph_360 : (divisorGraph 360).chromaticNumber = 7 := by
  have hp : ∀ i : Fin 3, ((![2, 3, 5] : Fin 3 → ℕ) i).Prime := fun i ↦ by
    fin_cases i <;> norm_num
  have hinj : Function.Injective (![2, 3, 5] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hprod : (∏ i : Fin 3, (![2, 3, 5] : Fin 3 → ℕ) i ^ (![3, 2, 1] : Fin 3 → ℕ) i) = 360 := by
    rw [Fin.prod_univ_three]; norm_num
  rw [← hprod, chromaticNumber_divisorGraph_prod_prime_pow hp hinj]
  have hsum : (∑ i : Fin 3, (![3, 2, 1] : Fin 3 → ℕ) i) + 1 = 7 := by decide
  rw [hsum]
  rfl

end Papers.arxiv_2501_16233

end
