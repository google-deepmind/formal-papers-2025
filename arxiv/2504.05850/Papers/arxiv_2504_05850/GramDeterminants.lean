module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.BilinearNondegeneracy
public import Papers.arxiv_2504_05850.PairPartitionCounts

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spin-Partition Gram Determinants, Dual Partitions, and Graph-Algebra Lifts

Formalizes the polynomial determinant structure of the spin-partition Gram matrices, the dual
partitions $\hat\pi$ over $\mathbb{Q}(D)$ and $\mathbb{Q}(D, z, \bar z)$, and formal graph-algebra
coordinate extraction in Sections 4, 5, and 6 of `arXiv:2504.05850v2` (`gft2.tex`).

## Main declarations

* `pairBilinPolyMatrix0`, `pairBilinPolyMatrix1`: polynomial Gram matrices over `Polynomial ℚ`.
* `pairBilinPoly0_natDegree_diag`, `pairBilinPoly0_natDegree_lt_of_ne`,
  `pairBilinPolyMatrix0_det_monic`, `pairBilinPolyMatrix0_det_natDegree`: polynomial degree bounds
  and monic determinant proof for $\langle \cdot, \cdot \rangle_0$ (Lemma `\label{lemnondeg1}`).
* `pairBilinPoly1_eq_one_of_pairCount_eq_zero`, `pairBilinPoly1_natDegree_lt_max_of_ne`,
  `two_mul_pairBilinPoly1_natDegree_lt_add_of_ne`, `pairBilinPolyMatrix1_det_monic`,
  `pairBilinPolyMatrix1_det_natDegree`: polynomial degree bounds and monic determinant proof for
  $\langle \cdot, \cdot \rangle_1$ (Lemma `\label{lemnondeg2}`).
* `dualPartition0`, `dualPartition1`, `dualPartition2`: dual elements $\hat\pi$ over `RatFunc ℚ`
  and `FractionRing (MvPolynomial (Fin 3) ℚ)`.
* `pairBilinForm0_single_dualPartition0`, `pairBilinForm1_single_dualPartition1`,
  `pairBilinForm2_single_dualPartition2`, `dualLiftEval0`, `dualLiftEval1`, `dualLiftEval2`:
  biorthogonality $\langle \pi_i, \hat\pi_j \rangle_k = \delta_{i, j}$ and coordinate extraction
  (`\label{PGpi}`, `\label{PGpihat0}`, `\label{PGP1}`, `\label{PGpi1}`, `\label{PGpihat}`,
  `\label{AGPhat}`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(lines 491--547), Section 5 (lines 619--666), and Section 6 (lines 734--758).

## Formalization notes

In the proof of Lemma `\label{lemnondeg2}` (`gft2.tex:632`), the intermediate bound for
$\pi_1 \neq \pi_2$ with $\pi_1^0 \neq \emptyset \neq \pi_2^0$ is written as
$\deg_D \langle \pi_1, \pi_2 \rangle_1 < \min(|\pi_1^0|, |\pi_2^0|)$; when
$|\pi_1^0| \neq |\pi_2^0|$, equality with $\min(|\pi_1^0|, |\pi_2^0|)$ can occur (see
`pairBilinPoly1_natDegree_eq_min_fin4` on `Fin 4` with $\pi_1 = (\{01\}, \{2, 3\})$ and
$\pi_2 = (\{01, 23\}, \emptyset)$, where $L(\pi_1, \pi_2) = 1 = \min(1, 2)$). The sharp off-diagonal
bounds $\deg_D \langle \pi_1, \pi_2 \rangle_1 < \max(|\pi_1^0|, |\pi_2^0|)$ and
$2 \deg_D \langle \pi_1, \pi_2 \rangle_1 < |\pi_1^0| + |\pi_2^0|$ hold for all $\pi_1 \neq \pi_2$
(`pairBilinPoly1_natDegree_lt_max_of_ne`, `two_mul_pairBilinPoly1_natDegree_lt_add_of_ne`) and
yield the monic determinant conclusion `(pairBilinPolyMatrix1 I).det.Monic` unconditionally.
-/

public section

namespace Papers.arxiv_2504_05850

open scoped Matrix

section MonicGramDeterminants

/-- Polynomial Gram matrix of $\langle \cdot, \cdot \rangle_0$ over `Polynomial ℚ`. -/
noncomputable def pairBilinPolyMatrix0 (I : Type*) [Fintype I] :
    Matrix (PairPartition0 I) (PairPartition0 I) (Polynomial ℚ) :=
  fun π₁ π₂ => pairBilinPoly0 π₁ π₂

/-- Unfolding `pairBilinPolyMatrix0`. -/
theorem pairBilinPolyMatrix0_def (I : Type*) [Fintype I] :
    pairBilinPolyMatrix0 I = fun π₁ π₂ => pairBilinPoly0 π₁ π₂ := by rfl

/-- Matrix entries of `pairBilinPolyMatrix0`. -/
@[simp]
theorem pairBilinPolyMatrix0_apply (I : Type*) [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilinPolyMatrix0 I π₁ π₂ = pairBilinPoly0 π₁ π₂ := by rfl

/-- Polynomial Gram matrix of $\langle \cdot, \cdot \rangle_1$ over `Polynomial ℚ`. -/
noncomputable def pairBilinPolyMatrix1 (I : Type*) [Fintype I] :
    Matrix (PairPartition1 I) (PairPartition1 I) (Polynomial ℚ) :=
  fun π₁ π₂ => pairBilinPoly1 π₁ π₂

/-- Unfolding `pairBilinPolyMatrix1`. -/
theorem pairBilinPolyMatrix1_def (I : Type*) [Fintype I] :
    pairBilinPolyMatrix1 I = fun π₁ π₂ => pairBilinPoly1 π₁ π₂ := by rfl

/-- Matrix entries of `pairBilinPolyMatrix1`. -/
@[simp]
theorem pairBilinPolyMatrix1_apply (I : Type*) [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilinPolyMatrix1 I π₁ π₂ = pairBilinPoly1 π₁ π₂ := by rfl

/-- Mapping `pairBilinPolyMatrix0` to `RatFunc ℚ` recovers `pairBilinMatrix0`. -/
theorem pairBilinPolyMatrix0_map_ratFunc (I : Type*) [Fintype I] :
    (pairBilinPolyMatrix0 I).map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      pairBilinMatrix0 I := by
  ext π₁ π₂
  simp [pairBilin0_def]

/-- Mapping `pairBilinPolyMatrix1` to `RatFunc ℚ` recovers `pairBilinMatrix1`. -/
theorem pairBilinPolyMatrix1_map_ratFunc (I : Type*) [Fintype I] :
    (pairBilinPolyMatrix1 I).map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      pairBilinMatrix1 I := by
  ext π₁ π₂
  simp [pairBilin1_def]

/-- Diagonal entries of `pairBilinPoly0` equal `X ^ (Fintype.card I / 2)`. -/
theorem pairBilinPoly0_diag {I : Type*} [Fintype I] (π : PairPartition0 I) :
    pairBilinPoly0 π π = Polynomial.X ^ (Fintype.card I / 2) := by
  classical
  rw [pairBilinPoly0_def, loopCount_self π.involutive, ← PairPartition0.pairCount_def]
  have h2 : 2 * π.pairCount = Fintype.card I := π.two_mul_pairCount
  congr 1
  omega

/-- Every diagonal entry `pairBilinPoly0 π π` has degree `Fintype.card I / 2`. -/
theorem pairBilinPoly0_natDegree_diag {I : Type*} [Fintype I] (π : PairPartition0 I) :
    (pairBilinPoly0 π π).natDegree = Fintype.card I / 2 := by
  rw [pairBilinPoly0_diag, Polynomial.natDegree_X_pow]

/-- Off-diagonal entries `pairBilinPoly0 π₁ π₂` (`π₁ ≠ π₂`) have degree strictly smaller than
`Fintype.card I / 2` (`gft2.tex:497--498`). -/
theorem pairBilinPoly0_natDegree_lt_of_ne {I : Type*} [Fintype I]
    {π₁ π₂ : PairPartition0 I} (hne : π₁ ≠ π₂) :
    (pairBilinPoly0 π₁ π₂).natDegree < Fintype.card I / 2 := by
  classical
  rw [pairBilinPoly0_def, Polynomial.natDegree_X_pow]
  have hle1 : loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val ≤ π₁.pairCount := by
    rw [PairPartition0.pairCount_def]
    exact loopCount_le_pairCount π₁.involutive
  have h1 : 2 * π₁.pairCount = Fintype.card I := π₁.two_mul_pairCount
  have h2 : 2 * π₂.pairCount = Fintype.card I := π₂.two_mul_pairCount
  by_contra hge
  have heq1 : loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val = π₁.pairCount := by
    omega
  have heq2 : loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val = π₂.pairCount := by
    omega
  rw [PairPartition0.pairCount_def] at heq1 heq2
  exact hne
    (PairPartition0.ext_perm ((loopCount_eq_iff π₁.involutive π₂.involutive).mp ⟨heq1, heq2⟩))

/-- Diagonal entries of `pairBilinPoly1` equal `X ^ π.pairCount`. -/
theorem pairBilinPoly1_diag {I : Type*} [Fintype I] [DecidableEq I] (π : PairPartition1 I) :
    pairBilinPoly1 π π = Polynomial.X ^ π.pairCount := by
  rw [pairBilinPoly1_def, loopCount_self π.involutive, PairPartition1.pairCount_def]

/-- Diagonal degree of `pairBilinPoly1`: `(pairBilinPoly1 π π).natDegree = π.pairCount`. -/
theorem pairBilinPoly1_natDegree_diag {I : Type*} [Fintype I] [DecidableEq I]
    (π : PairPartition1 I) :
    (pairBilinPoly1 π π).natDegree = π.pairCount := by
  rw [pairBilinPoly1_diag, Polynomial.natDegree_X_pow]

/-- When either `π₁` or `π₂` has no pairs (`πᵢ⁰ = ∅`), `pairBilinPoly1 π₁ π₂ = 1`
(`gft2.tex:633`). -/
theorem pairBilinPoly1_eq_one_of_pairCount_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {π₁ π₂ : PairPartition1 I} (h : π₁.pairCount = 0 ∨ π₂.pairCount = 0) :
    pairBilinPoly1 π₁ π₂ = 1 := by
  rw [pairBilinPoly1_def]
  rcases h with h1 | h2
  · have hle := loopCount_le_pairCount (σ₂ := π₂.pair) π₁.involutive
    rw [← PairPartition1.pairCount_def, h1] at hle
    rw [Nat.eq_zero_of_le_zero hle, pow_zero]
  · have hle := loopCount_le_pairCount (σ₂ := π₁.pair) π₂.involutive
    rw [loopCount_comm, ← PairPartition1.pairCount_def, h2] at hle
    rw [Nat.eq_zero_of_le_zero hle, pow_zero]

/-- Degree bound `(pairBilinPoly1 π₁ π₂).natDegree ≤ min π₁.pairCount π₂.pairCount`. -/
theorem pairBilinPoly1_natDegree_le_min {I : Type*} [Fintype I] [DecidableEq I]
    (π₁ π₂ : PairPartition1 I) :
    (pairBilinPoly1 π₁ π₂).natDegree ≤ min π₁.pairCount π₂.pairCount := by
  rw [pairBilinPoly1_def, Polynomial.natDegree_X_pow, le_min_iff,
    PairPartition1.pairCount_def, PairPartition1.pairCount_def]
  refine ⟨loopCount_le_pairCount π₁.involutive, ?_⟩
  rw [loopCount_comm]
  exact loopCount_le_pairCount π₂.involutive

/-- Strict symmetric degree bound for distinct partitions `π₁ ≠ π₂` in `PairPartition1 I`:
`2 * (pairBilinPoly1 π₁ π₂).natDegree < π₁.pairCount + π₂.pairCount`. -/
theorem two_mul_pairBilinPoly1_natDegree_lt_add_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    {π₁ π₂ : PairPartition1 I} (hne : π₁ ≠ π₂) :
    2 * (pairBilinPoly1 π₁ π₂).natDegree < π₁.pairCount + π₂.pairCount := by
  rw [pairBilinPoly1_def, Polynomial.natDegree_X_pow,
    PairPartition1.pairCount_def, PairPartition1.pairCount_def]
  have hle1 := loopCount_le_pairCount (σ₂ := π₂.pair) π₁.involutive
  have hle2 := loopCount_le_pairCount (σ₂ := π₁.pair) π₂.involutive
  rw [loopCount_comm] at hle2
  by_contra hge
  have heq1 : loopCount π₁.pair π₂.pair = pairCount π₁.pair := by omega
  have heq2 : loopCount π₁.pair π₂.pair = pairCount π₂.pair := by omega
  exact hne (PairPartition1.ext ((loopCount_eq_iff π₁.involutive π₂.involutive).mp ⟨heq1, heq2⟩))

/-- For `π₁ ≠ π₂` in `PairPartition1 I`, `(pairBilinPoly1 π₁ π₂).natDegree` is strictly smaller
than `max π₁.pairCount π₂.pairCount`. -/
theorem pairBilinPoly1_natDegree_lt_max_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    {π₁ π₂ : PairPartition1 I} (hne : π₁ ≠ π₂) :
    (pairBilinPoly1 π₁ π₂).natDegree < max π₁.pairCount π₂.pairCount := by
  have hlt := two_mul_pairBilinPoly1_natDegree_lt_add_of_ne hne
  have hmax : π₁.pairCount + π₂.pairCount ≤ 2 * max π₁.pairCount π₂.pairCount := by
    rcases le_total π₁.pairCount π₂.pairCount with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  omega

/-- When `π₁ ≠ π₂` have equal pair counts, `(pairBilinPoly1 π₁ π₂).natDegree` is strictly smaller
than `min π₁.pairCount π₂.pairCount`. -/
theorem pairBilinPoly1_natDegree_lt_min_of_ne_of_pairCount_eq {I : Type*} [Fintype I]
    [DecidableEq I] {π₁ π₂ : PairPartition1 I} (hne : π₁ ≠ π₂)
    (heq : π₁.pairCount = π₂.pairCount) :
    (pairBilinPoly1 π₁ π₂).natDegree < min π₁.pairCount π₂.pairCount := by
  have hlt := two_mul_pairBilinPoly1_natDegree_lt_add_of_ne hne
  rw [heq, min_self]
  omega

/-- Genuine-carrier counterexample to strict `< min` when `π₁.pairCount ≠ π₂.pairCount`: on
`Fin 4`, `π₁ = ({01}, {2, 3})` and `π₂ = ({01, 23}, ∅)` satisfy `π₁ ≠ π₂`, `0 < π₁.pairCount`,
`0 < π₂.pairCount`, and `(pairBilinPoly1 π₁ π₂).natDegree = min π₁.pairCount π₂.pairCount = 1`. -/
theorem pairBilinPoly1_natDegree_eq_min_fin4 :
    ∃ π₁ π₂ : PairPartition1 (Fin 4),
      π₁ ≠ π₂ ∧ 0 < π₁.pairCount ∧ 0 < π₂.pairCount ∧
        (pairBilinPoly1 π₁ π₂).natDegree = min π₁.pairCount π₂.pairCount := by
  let π₁ : PairPartition1 (Fin 4) :=
    ⟨Equiv.swap 0 1, fun x => Equiv.swap_apply_self 0 1 x⟩
  let π₂ : PairPartition1 (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩
  have hp1 : π₁.pairCount = 1 := by decide
  have hp2 : π₂.pairCount = 2 := by decide
  refine ⟨π₁, π₂, ?_, by omega, by omega, ?_⟩
  · intro h
    have h2 := congrArg (fun p : PairPartition1 (Fin 4) => p.pair 2) h
    revert h2
    decide
  · rw [pairBilinPoly1_def, Polynomial.natDegree_X_pow, hp1, hp2]
    have hle : loopCount π₁.pair π₂.pair ≤ 1 := by
      have h := loopCount_le_pairCount (σ₂ := π₂.pair) π₁.involutive
      rwa [← PairPartition1.pairCount_def, hp1] at h
    have hge : 1 ≤ loopCount π₁.pair π₂.pair := by
      classical
      rw [loopCount_eq_card]
      refine Finset.card_pos.mpr ⟨Quotient.mk'' (0 : Fin 4), ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
      have hx01 : x = 0 ∨ x = 1 := by
        obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hx
        change g 0 = x at hgx
        have hclosed : ∀ y : Fin 4, (g y = 0 ∨ g y = 1) ↔ (y = 0 ∨ y = 1) := by
          refine Subgroup.closure_induction
            (p := fun k _ => ∀ y : Fin 4, (k y = 0 ∨ k y = 1) ↔ (y = 0 ∨ y = 1))
            ?_ ?_ ?_ ?_ hg
          · rintro k (rfl | rfl) y
            · fin_cases y <;> decide
            · fin_cases y <;> decide
          · intro y; rfl
          · intro a b _ _ ha hb y
            exact (ha (b y)).trans (hb y)
          · intro a _ ha y
            have h := ha (a⁻¹ y)
            simpa using h.symm
        exact hgx ▸ (hclosed 0).mpr (Or.inl rfl)
      rcases hx01 with rfl | rfl <;> decide
    omega

private theorem det_monic_and_natDegree_of_x_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ι → ℕ) (hdiag_le : ∀ i j, 2 * e i j ≤ e i i + e j j)
    (hdiag_lt : ∀ {i j}, i ≠ j → 2 * e i j < e i i + e j j) :
    ((Matrix.of fun i j => (Polynomial.X : Polynomial ℚ) ^ e i j).det).Monic ∧
      ((Matrix.of fun i j => (Polynomial.X : Polynomial ℚ) ^ e i j).det).natDegree =
        ∑ i : ι, e i i := by
  let M : Matrix ι ι (Polynomial ℚ) := Matrix.of fun i j => (Polynomial.X : Polynomial ℚ) ^ e i j
  change M.det.Monic ∧ M.det.natDegree = ∑ i : ι, e i i
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
  have h1 : (Equiv.Perm.sign (1 : Equiv.Perm ι) • ∏ i : ι, M ((1 : Equiv.Perm ι) i) i) =
      (Polynomial.X : Polynomial ℚ) ^ (∑ i : ι, e i i) := by
    simp [M, Finset.prod_pow_eq_pow_sum]
  rw [h1]
  set P : Polynomial ℚ := Polynomial.X ^ (∑ i : ι, e i i)
  set Q : Polynomial ℚ :=
    ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι), Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i
  have hP_monic : P.Monic := Polynomial.monic_X_pow (∑ i : ι, e i i)
  have hP_deg : P.natDegree = ∑ i : ι, e i i := Polynomial.natDegree_X_pow (∑ i : ι, e i i)
  rcases eq_or_ne Q 0 with hQ0 | hQ_ne
  · rw [hQ0, add_zero]
    exact ⟨hP_monic, hP_deg⟩
  · have hterm_lt : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
        (Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i).degree < P.degree := by
      intro σ hσ
      have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hex_ne : ∃ i₀ : ι, σ i₀ ≠ i₀ := by
        by_contra hall
        push Not at hall
        exact hσ_ne (Equiv.ext hall)
      rcases hex_ne with ⟨i₀, hi₀⟩
      have hsum_lt : 2 * (∑ i : ι, e (σ i) i) < 2 * (∑ i : ι, e i i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hlt_terms : (∑ i : ι, 2 * e (σ i) i) < ∑ i : ι, (e (σ i) (σ i) + e i i) :=
          Finset.sum_lt_sum (fun i _ => hdiag_le (σ i) i)
            ⟨i₀, Finset.mem_univ i₀, hdiag_lt hi₀⟩
        have hrhs : (∑ i : ι, (e (σ i) (σ i) + e i i)) = ∑ i : ι, 2 * e i i := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun j => e j j)]
          simp_rw [two_mul]
          rw [Finset.sum_add_distrib]
        omega
      have hsum_lt' : (∑ i : ι, e (σ i) i) < ∑ i : ι, e i i := by omega
      have hprod_eq : (∏ i : ι, M (σ i) i) =
          (Polynomial.X : Polynomial ℚ) ^ (∑ i : ι, e (σ i) i) := by
        simp [M, Finset.prod_pow_eq_pow_sum]
      rw [hprod_eq]
      have hdeg_smul :
          (Equiv.Perm.sign σ • (Polynomial.X : Polynomial ℚ) ^ (∑ i : ι, e (σ i) i)).degree =
            ((Polynomial.X : Polynomial ℚ) ^ (∑ i : ι, e (σ i) i)).degree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hdeg_smul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
        hP_deg]
      exact Nat.cast_lt.mpr hsum_lt'
    have hQ_lt : Q.degree < P.degree := by
      have hbot_lt : (⊥ : WithBot ℕ) < P.degree := by
        rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero]
        exact WithBot.bot_lt_coe _
      refine (Polynomial.degree_sum_le (Finset.univ.erase (1 : Equiv.Perm ι))
        (fun σ => Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i)).trans_lt ?_
      rw [Finset.sup_lt_iff hbot_lt]
      exact hterm_lt
    refine ⟨hP_monic.add_of_left hQ_lt, ?_⟩
    have hdeg_eq : (P + Q).degree = P.degree := Polynomial.degree_add_eq_left_of_degree_lt hQ_lt
    rw [Polynomial.natDegree_eq_of_degree_eq hdeg_eq, hP_deg]

private theorem pairBilinPolyMatrix0_det_monic_and_natDegree (I : Type*) [Fintype I]
    [DecidableEq I] :
    (pairBilinPolyMatrix0 I).det.Monic ∧
      (pairBilinPolyMatrix0 I).det.natDegree =
        Fintype.card (PairPartition0 I) * (Fintype.card I / 2) := by
  have h := det_monic_and_natDegree_of_x_pow
    (fun π₁ π₂ : PairPartition0 I =>
      loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val)
    (fun π₁ π₂ => by
      rw [loopCount_self π₁.involutive, loopCount_self π₂.involutive]
      exact two_mul_loopCount_le_add_pairCount π₁.involutive π₂.involutive)
    (fun {π₁ π₂} hne => by
      rw [loopCount_self π₁.involutive, loopCount_self π₂.involutive]
      have hlt := pairBilinPoly0_natDegree_lt_of_ne hne
      rw [pairBilinPoly0_def, Polynomial.natDegree_X_pow] at hlt
      have h1 := π₁.two_mul_pairCount
      have h2 := π₂.two_mul_pairCount
      rw [PairPartition0.pairCount_def] at h1 h2
      omega)
  have hmat : pairBilinPolyMatrix0 I =
      Matrix.of (fun π₁ π₂ : PairPartition0 I =>
        (Polynomial.X : Polynomial ℚ) ^
          loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val) := by
    ext π₁ π₂
    simp [pairBilinPoly0_def]
  rw [hmat]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hconst : ∀ π : PairPartition0 I,
      loopCount π.toPerfectMatching.val π.toPerfectMatching.val = Fintype.card I / 2 := by
    intro π
    rw [loopCount_self π.involutive, ← PairPartition0.pairCount_def]
    have h2 := π.two_mul_pairCount
    omega
  simp [hconst]

/-- Schnetz's monic determinant theorem for $\langle \cdot, \cdot \rangle_0$ (`gft2.tex:498--499`):
`(pairBilinPolyMatrix0 I).det` is a monic polynomial in $D$. -/
theorem pairBilinPolyMatrix0_det_monic (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinPolyMatrix0 I).det.Monic :=
  (pairBilinPolyMatrix0_det_monic_and_natDegree I).1

/-- Exact polynomial degree of `(pairBilinPolyMatrix0 I).det`:
`Fintype.card (PairPartition0 I) * (Fintype.card I / 2)`. -/
theorem pairBilinPolyMatrix0_det_natDegree (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinPolyMatrix0 I).det.natDegree =
      Fintype.card (PairPartition0 I) * (Fintype.card I / 2) :=
  (pairBilinPolyMatrix0_det_monic_and_natDegree I).2

private theorem pairBilinPolyMatrix1_det_monic_and_natDegree (I : Type*) [Fintype I]
    [DecidableEq I] :
    (pairBilinPolyMatrix1 I).det.Monic ∧
      (pairBilinPolyMatrix1 I).det.natDegree = ∑ π : PairPartition1 I, π.pairCount := by
  have h := det_monic_and_natDegree_of_x_pow
    (fun π₁ π₂ : PairPartition1 I => loopCount π₁.pair π₂.pair)
    (fun π₁ π₂ => by
      rw [loopCount_self π₁.involutive, loopCount_self π₂.involutive]
      exact two_mul_loopCount_le_add_pairCount π₁.involutive π₂.involutive)
    (fun {π₁ π₂} hne => by
      rw [loopCount_self π₁.involutive, loopCount_self π₂.involutive,
        ← PairPartition1.pairCount_def, ← PairPartition1.pairCount_def]
      have hlt := two_mul_pairBilinPoly1_natDegree_lt_add_of_ne hne
      rwa [pairBilinPoly1_def, Polynomial.natDegree_X_pow] at hlt)
  have hmat : pairBilinPolyMatrix1 I =
      Matrix.of (fun π₁ π₂ : PairPartition1 I =>
        (Polynomial.X : Polynomial ℚ) ^ loopCount π₁.pair π₂.pair) := by
    ext π₁ π₂
    simp [pairBilinPoly1_def]
  rw [hmat]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [loopCount_self π.involutive, PairPartition1.pairCount_def]

/-- Schnetz's monic determinant theorem for $\langle \cdot, \cdot \rangle_1$
(Lemma `\label{lemnondeg2}`, `gft2.tex:634--636`): `(pairBilinPolyMatrix1 I).det` is a monic
polynomial in $D$. -/
theorem pairBilinPolyMatrix1_det_monic (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinPolyMatrix1 I).det.Monic :=
  (pairBilinPolyMatrix1_det_monic_and_natDegree I).1

/-- Exact polynomial degree of `(pairBilinPolyMatrix1 I).det`:
`∑ π : PairPartition1 I, π.pairCount`. -/
theorem pairBilinPolyMatrix1_det_natDegree (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinPolyMatrix1 I).det.natDegree = ∑ π : PairPartition1 I, π.pairCount :=
  (pairBilinPolyMatrix1_det_monic_and_natDegree I).2

end MonicGramDeterminants

section DualPartitionsAndLifts

/-- Dual partition $\hat\pi \in \langle \Pi_0^I \rangle_{\mathbb{Q}(D)}$ of `π : PairPartition0 I`,
defined by the column of `(pairBilinMatrix0 I)⁻¹` (`gft2.tex:505--508`). -/
noncomputable def dualPartition0 (I : Type*) [Fintype I] [DecidableEq I]
    (π : PairPartition0 I) : PairPartition0 I → RatFunc ℚ :=
  fun σ => (pairBilinMatrix0 I)⁻¹ σ π

/-- Unfolding `dualPartition0`. -/
theorem dualPartition0_def (I : Type*) [Fintype I] [DecidableEq I] (π : PairPartition0 I) :
    dualPartition0 I π = fun σ => (pairBilinMatrix0 I)⁻¹ σ π := by rfl

/-- Pointwise evaluation of `dualPartition0`. -/
@[simp]
theorem dualPartition0_apply (I : Type*) [Fintype I] [DecidableEq I]
    (π σ : PairPartition0 I) :
    dualPartition0 I π σ = (pairBilinMatrix0 I)⁻¹ σ π := by rfl

/-- Dual partition $\hat\pi \in \langle \Pi_1^I \rangle_{\mathbb{Q}(D)}$ of `π : PairPartition1 I`
(`gft2.tex:642--645`). -/
noncomputable def dualPartition1 (I : Type*) [Fintype I] [DecidableEq I]
    (π : PairPartition1 I) : PairPartition1 I → RatFunc ℚ :=
  fun σ => (pairBilinMatrix1 I)⁻¹ σ π

/-- Unfolding `dualPartition1`. -/
theorem dualPartition1_def (I : Type*) [Fintype I] [DecidableEq I] (π : PairPartition1 I) :
    dualPartition1 I π = fun σ => (pairBilinMatrix1 I)⁻¹ σ π := by rfl

/-- Pointwise evaluation of `dualPartition1`. -/
@[simp]
theorem dualPartition1_apply (I : Type*) [Fintype I] [DecidableEq I]
    (π σ : PairPartition1 I) :
    dualPartition1 I π σ = (pairBilinMatrix1 I)⁻¹ σ π := by rfl

/-- Dual partition $\hat\pi \in \langle \Pi_2^I \rangle_{\mathbb{Q}(D, z, \bar z)}$ of
`π : PairPartition2 I` (`gft2.tex:746--758`). -/
noncomputable def dualPartition2 (I : Type*) [Fintype I] [DecidableEq I]
    (π : PairPartition2 I) : PairPartition2 I → FractionRing (MvPolynomial (Fin 3) ℚ) :=
  fun σ => (pairBilinMatrix2 I)⁻¹ σ π

/-- Unfolding `dualPartition2`. -/
theorem dualPartition2_def (I : Type*) [Fintype I] [DecidableEq I] (π : PairPartition2 I) :
    dualPartition2 I π = fun σ => (pairBilinMatrix2 I)⁻¹ σ π := by rfl

/-- Pointwise evaluation of `dualPartition2`. -/
@[simp]
theorem dualPartition2_apply (I : Type*) [Fintype I] [DecidableEq I]
    (π σ : PairPartition2 I) :
    dualPartition2 I π σ = (pairBilinMatrix2 I)⁻¹ σ π := by rfl

/-- Invertibility of `pairBilinMatrix0 I` over `RatFunc ℚ`. -/
theorem pairBilinMatrix0_isUnit (I : Type*) [Fintype I] [DecidableEq I] :
    IsUnit (pairBilinMatrix0 I) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (pairBilinMatrix0_det_ne_zero I))

/-- Invertibility of `pairBilinMatrix1 I` over `RatFunc ℚ`. -/
theorem pairBilinMatrix1_isUnit (I : Type*) [Fintype I] [DecidableEq I] :
    IsUnit (pairBilinMatrix1 I) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (pairBilinMatrix1_det_ne_zero I))

/-- Invertibility of `pairBilinMatrix2 I` over `FractionRing (MvPolynomial (Fin 3) ℚ)`. -/
theorem pairBilinMatrix2_isUnit (I : Type*) [Fintype I] [DecidableEq I] :
    IsUnit (pairBilinMatrix2 I) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (pairBilinMatrix2_det_ne_zero I))

private theorem toBilin'_single_inv_col {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι K} (hdet : M.det ≠ 0) (i j : ι) :
    Matrix.toBilin' M (Pi.single i 1) (fun σ => M⁻¹ σ j) = if i = j then 1 else 0 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.toBilin'_apply', single_dotProduct, one_mul]
  change (M * M⁻¹) i j = if i = j then 1 else 0
  rw [Matrix.mul_nonsing_inv M hu, Matrix.one_apply]

private theorem eq_inv_col_of_mul_sum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι K} (hdet : M.det ≠ 0) (j : ι) (v : ι → K)
    (hv : ∀ i : ι, (∑ σ : ι, M i σ * v σ) = if i = j then 1 else 0) :
    v = fun σ => M⁻¹ σ j := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmv : M *ᵥ v = fun i => (1 : Matrix ι ι K) i j := by
    ext i
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using hv i
  have hleft := congrArg (fun w => M⁻¹ *ᵥ w) hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec] at hleft
  ext σ
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using congr_fun hleft σ

/-- Biorthogonality $\langle \pi_i, \hat\pi_j \rangle_0 = \delta_{i, j}$ (`gft2.tex:507`). -/
theorem pairBilinForm0_single_dualPartition0 (I : Type*) [Fintype I] [DecidableEq I]
    (πᵢ πⱼ : PairPartition0 I) :
    pairBilinForm0 I (Pi.single πᵢ 1) (dualPartition0 I πⱼ) = if πᵢ = πⱼ then 1 else 0 := by
  rw [pairBilinForm0_def, dualPartition0_def]
  exact toBilin'_single_inv_col (pairBilinMatrix0_det_ne_zero I) πᵢ πⱼ

/-- Sum form of biorthogonality for `dualPartition0`. -/
theorem sum_pairBilin0_mul_dualPartition0 (I : Type*) [Fintype I] [DecidableEq I]
    (πᵢ πⱼ : PairPartition0 I) :
    (∑ σ : PairPartition0 I, pairBilin0 πᵢ σ * dualPartition0 I πⱼ σ) =
      if πᵢ = πⱼ then 1 else 0 := by
  have h := pairBilinForm0_single_dualPartition0 I πᵢ πⱼ
  rw [pairBilinForm0_def, Matrix.toBilin'_apply', single_dotProduct, one_mul] at h
  simpa [Matrix.mulVec, dotProduct] using h

/-- Biorthogonality $\langle \pi_i, \hat\pi_j \rangle_1 = \delta_{i, j}$ (`gft2.tex:644`). -/
theorem pairBilinForm1_single_dualPartition1 (I : Type*) [Fintype I] [DecidableEq I]
    (πᵢ πⱼ : PairPartition1 I) :
    pairBilinForm1 I (Pi.single πᵢ 1) (dualPartition1 I πⱼ) = if πᵢ = πⱼ then 1 else 0 := by
  rw [pairBilinForm1_def, dualPartition1_def]
  exact toBilin'_single_inv_col (pairBilinMatrix1_det_ne_zero I) πᵢ πⱼ

/-- Sum form of biorthogonality for `dualPartition1`. -/
theorem sum_pairBilin1_mul_dualPartition1 (I : Type*) [Fintype I] [DecidableEq I]
    (πᵢ πⱼ : PairPartition1 I) :
    (∑ σ : PairPartition1 I, pairBilin1 πᵢ σ * dualPartition1 I πⱼ σ) =
      if πᵢ = πⱼ then 1 else 0 := by
  have h := pairBilinForm1_single_dualPartition1 I πᵢ πⱼ
  rw [pairBilinForm1_def, Matrix.toBilin'_apply', single_dotProduct, one_mul] at h
  simpa [Matrix.mulVec, dotProduct] using h

/-- Biorthogonality $\langle \pi_i, \hat\pi_j \rangle_2 = \delta_{i, j}$ (`gft2.tex:746--758`). -/
theorem pairBilinForm2_single_dualPartition2 (I : Type*) [Fintype I] [DecidableEq I]
    (πᵢ πⱼ : PairPartition2 I) :
    pairBilinForm2 I (Pi.single πᵢ 1) (dualPartition2 I πⱼ) = if πᵢ = πⱼ then 1 else 0 := by
  rw [pairBilinForm2_def, dualPartition2_def]
  exact toBilin'_single_inv_col (pairBilinMatrix2_det_ne_zero I) πᵢ πⱼ

/-- Sum form of biorthogonality for `dualPartition2`. -/
theorem sum_pairBilin2_mul_dualPartition2 (I : Type*) [Fintype I] [DecidableEq I]
    (πᵢ πⱼ : PairPartition2 I) :
    (∑ σ : PairPartition2 I, pairBilin2 πᵢ σ * dualPartition2 I πⱼ σ) =
      if πᵢ = πⱼ then 1 else 0 := by
  have h := pairBilinForm2_single_dualPartition2 I πᵢ πⱼ
  rw [pairBilinForm2_def, Matrix.toBilin'_apply', single_dotProduct, one_mul] at h
  simpa [Matrix.mulVec, dotProduct] using h

/-- Uniqueness characterization of `dualPartition0` via biorthogonality. -/
theorem eq_dualPartition0_of_biorthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (π : PairPartition0 I) (v : PairPartition0 I → RatFunc ℚ)
    (hv : ∀ σ : PairPartition0 I,
      (∑ τ : PairPartition0 I, pairBilin0 σ τ * v τ) = if σ = π then 1 else 0) :
    v = dualPartition0 I π := by
  rw [dualPartition0_def]
  exact eq_inv_col_of_mul_sum (pairBilinMatrix0_det_ne_zero I) π v hv

/-- Uniqueness characterization of `dualPartition1` via biorthogonality. -/
theorem eq_dualPartition1_of_biorthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (π : PairPartition1 I) (v : PairPartition1 I → RatFunc ℚ)
    (hv : ∀ σ : PairPartition1 I,
      (∑ τ : PairPartition1 I, pairBilin1 σ τ * v τ) = if σ = π then 1 else 0) :
    v = dualPartition1 I π := by
  rw [dualPartition1_def]
  exact eq_inv_col_of_mul_sum (pairBilinMatrix1_det_ne_zero I) π v hv

/-- Uniqueness characterization of `dualPartition2` via biorthogonality. -/
theorem eq_dualPartition2_of_biorthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (π : PairPartition2 I) (v : PairPartition2 I → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hv : ∀ σ : PairPartition2 I,
      (∑ τ : PairPartition2 I, pairBilin2 σ τ * v τ) = if σ = π then 1 else 0) :
    v = dualPartition2 I π := by
  rw [dualPartition2_def]
  exact eq_inv_col_of_mul_sum (pairBilinMatrix2_det_ne_zero I) π v hv

/-- Coordinate extraction via `pairBilinForm0`: $\langle P, \hat\pi \rangle_0 = P_\pi$
(`\label{PGpi}`). -/
theorem pairBilinForm0_extract (I : Type*) [Fintype I] [DecidableEq I]
    (P : PairPartition0 I → RatFunc ℚ) (π : PairPartition0 I) :
    pairBilinForm0 I P (dualPartition0 I π) = P π := by
  have hdecomp : P = ∑ σ : PairPartition0 I, P σ • Pi.single σ 1 := by
    ext τ; simp [Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp [map_sum, pairBilinForm0_single_dualPartition0]

/-- Coordinate extraction via `pairBilinForm1`: $\langle P, \hat\pi \rangle_1 = P_\pi$
(`\label{PGpi1}`). -/
theorem pairBilinForm1_extract (I : Type*) [Fintype I] [DecidableEq I]
    (P : PairPartition1 I → RatFunc ℚ) (π : PairPartition1 I) :
    pairBilinForm1 I P (dualPartition1 I π) = P π := by
  have hdecomp : P = ∑ σ : PairPartition1 I, P σ • Pi.single σ 1 := by
    ext τ; simp [Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp [map_sum, pairBilinForm1_single_dualPartition1]

/-- Coordinate extraction via `pairBilinForm2`: $\langle f, \hat\pi \rangle_2 = f_\pi$
(`\label{fGcomps}`). -/
theorem pairBilinForm2_extract (I : Type*) [Fintype I] [DecidableEq I]
    (f : PairPartition2 I → FractionRing (MvPolynomial (Fin 3) ℚ)) (π : PairPartition2 I) :
    pairBilinForm2 I f (dualPartition2 I π) = f π := by
  have hdecomp : f = ∑ σ : PairPartition2 I, f σ • Pi.single σ 1 := by
    ext τ; simp [Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp [map_sum, pairBilinForm2_single_dualPartition2]

/-- Formal graph-algebra lift $P_{G_{\hat\pi}} = \sum_\sigma c_\sigma P_{G g^\sigma}$ for
`PairPartition0` (`\label{PGpihat0}`, `gft2.tex:539--541`). -/
noncomputable def dualLiftEval0 (I : Type*) [Fintype I] [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module (RatFunc ℚ) V] (F : PairPartition0 I → V)
    (π : PairPartition0 I) : V :=
  ∑ σ : PairPartition0 I, dualPartition0 I π σ • F σ

/-- Unfolding `dualLiftEval0`. -/
theorem dualLiftEval0_def (I : Type*) [Fintype I] [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module (RatFunc ℚ) V] (F : PairPartition0 I → V)
    (π : PairPartition0 I) :
    dualLiftEval0 I F π = ∑ σ : PairPartition0 I, dualPartition0 I π σ • F σ := by rfl

/-- Formal graph-algebra lift $P_{G_{\hat\pi}}$ for `PairPartition1` (`\label{PGpihat}`,
`gft2.tex:658--665`). -/
noncomputable def dualLiftEval1 (I : Type*) [Fintype I] [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module (RatFunc ℚ) V] (F : PairPartition1 I → V)
    (π : PairPartition1 I) : V :=
  ∑ σ : PairPartition1 I, dualPartition1 I π σ • F σ

/-- Unfolding `dualLiftEval1`. -/
theorem dualLiftEval1_def (I : Type*) [Fintype I] [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module (RatFunc ℚ) V] (F : PairPartition1 I → V)
    (π : PairPartition1 I) :
    dualLiftEval1 I F π = ∑ σ : PairPartition1 I, dualPartition1 I π σ • F σ := by rfl

/-- Formal graph-algebra lift $f_{G_{\hat\pi}}$ for `PairPartition2` (`gft2.tex:746--748`). -/
noncomputable def dualLiftEval2 (I : Type*) [Fintype I] [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module (FractionRing (MvPolynomial (Fin 3) ℚ)) V]
    (F : PairPartition2 I → V) (π : PairPartition2 I) : V :=
  ∑ σ : PairPartition2 I, dualPartition2 I π σ • F σ

/-- Unfolding `dualLiftEval2`. -/
theorem dualLiftEval2_def (I : Type*) [Fintype I] [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module (FractionRing (MvPolynomial (Fin 3) ℚ)) V]
    (F : PairPartition2 I → V) (π : PairPartition2 I) :
    dualLiftEval2 I F π = ∑ σ : PairPartition2 I, dualPartition2 I π σ • F σ := by rfl

/-- One-point graph-algebra coefficient extraction $P_{G_{\hat\pi}} = P_{G,\pi}$
(`\label{PGpihat0}`, `gft2.tex:540`). -/
theorem dualLiftEval0_eq_coeff (I : Type*) [Fintype I] [DecidableEq I]
    (P : PairPartition0 I → RatFunc ℚ) (π : PairPartition0 I) :
    dualLiftEval0 I (fun σ => ∑ τ : PairPartition0 I, P τ * pairBilin0 τ σ) π = P π := by
  rw [dualLiftEval0_def]
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ τ : PairPartition0 I,
      (∑ σ : PairPartition0 I, dualPartition0 I π σ * (P τ * pairBilin0 τ σ)) =
        P τ * if τ = π then 1 else 0 := by
    intro τ
    calc
      (∑ σ : PairPartition0 I, dualPartition0 I π σ * (P τ * pairBilin0 τ σ))
        = P τ * ∑ σ : PairPartition0 I, pairBilin0 τ σ * dualPartition0 I π σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      _ = P τ * if τ = π then 1 else 0 := by rw [sum_pairBilin0_mul_dualPartition0]
  simp_rw [hterm]
  simp

/-- Spin-zero reconstruction $P_G^\alpha = \sum_{\pi \in \Pi_0^I} P_{G_{\hat\pi}} g^\pi$
(`\label{PGP1}`, `gft2.tex:544`). -/
theorem sum_dualLiftEval0_smul_eq {I : Type*} [Fintype I] [DecidableEq I] {W : Type*}
    [AddCommGroup W] [Module (RatFunc ℚ) W] (P : PairPartition0 I → RatFunc ℚ)
    (g : PairPartition0 I → W) :
    (∑ π : PairPartition0 I,
      dualLiftEval0 I (fun σ => ∑ τ : PairPartition0 I, P τ * pairBilin0 τ σ) π • g π) =
      ∑ π : PairPartition0 I, P π • g π :=
  Finset.sum_congr rfl fun π _ => by rw [dualLiftEval0_eq_coeff]

/-- Two-point graph-algebra coefficient extraction $P_{G_{\hat\pi}} = P_{G,\pi}$
(`\label{PGpi1}`, `\label{PGpihat}`, `gft2.tex:652--661`). -/
theorem dualLiftEval1_eq_coeff (I : Type*) [Fintype I] [DecidableEq I]
    (P : PairPartition1 I → RatFunc ℚ) (π : PairPartition1 I) :
    dualLiftEval1 I (fun σ => ∑ τ : PairPartition1 I, P τ * pairBilin1 τ σ) π = P π := by
  rw [dualLiftEval1_def]
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ τ : PairPartition1 I,
      (∑ σ : PairPartition1 I, dualPartition1 I π σ * (P τ * pairBilin1 τ σ)) =
        P τ * if τ = π then 1 else 0 := by
    intro τ
    calc
      (∑ σ : PairPartition1 I, dualPartition1 I π σ * (P τ * pairBilin1 τ σ))
        = P τ * ∑ σ : PairPartition1 I, pairBilin1 τ σ * dualPartition1 I π σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      _ = P τ * if τ = π then 1 else 0 := by rw [sum_pairBilin1_mul_dualPartition1]
  simp_rw [hterm]
  simp

/-- Two-point spin-zero reconstruction
$A_G^\alpha(0, \hat z_1) = \sum_{\pi \in \Pi_1^I} P_{G_{\hat\pi}} g^{\pi^0} \hat z_1^{\pi^1}$
(`\label{AGPhat}`, `gft2.tex:664`). -/
theorem sum_dualLiftEval1_smul_eq {I : Type*} [Fintype I] [DecidableEq I] {W : Type*}
    [AddCommGroup W] [Module (RatFunc ℚ) W] (P : PairPartition1 I → RatFunc ℚ)
    (T : PairPartition1 I → W) :
    (∑ π : PairPartition1 I,
      dualLiftEval1 I (fun σ => ∑ τ : PairPartition1 I, P τ * pairBilin1 τ σ) π • T π) =
      ∑ π : PairPartition1 I, P π • T π :=
  Finset.sum_congr rfl fun π _ => by rw [dualLiftEval1_eq_coeff]

/-- Three-point graph-algebra coefficient extraction $f_{G_{\hat\pi}} = f_{G,\pi}$
(`gft2.tex:734--748`). -/
theorem dualLiftEval2_eq_coeff (I : Type*) [Fintype I] [DecidableEq I]
    (f : PairPartition2 I → FractionRing (MvPolynomial (Fin 3) ℚ)) (π : PairPartition2 I) :
    dualLiftEval2 I (fun σ => ∑ τ : PairPartition2 I, f τ * pairBilin2 τ σ) π = f π := by
  rw [dualLiftEval2_def]
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ τ : PairPartition2 I,
      (∑ σ : PairPartition2 I, dualPartition2 I π σ * (f τ * pairBilin2 τ σ)) =
        f τ * if τ = π then 1 else 0 := by
    intro τ
    calc
      (∑ σ : PairPartition2 I, dualPartition2 I π σ * (f τ * pairBilin2 τ σ))
        = f τ * ∑ σ : PairPartition2 I, pairBilin2 τ σ * dualPartition2 I π σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      _ = f τ * if τ = π then 1 else 0 := by rw [sum_pairBilin2_mul_dualPartition2]
  simp_rw [hterm]
  simp

end DualPartitionsAndLifts

end Papers.arxiv_2504_05850
