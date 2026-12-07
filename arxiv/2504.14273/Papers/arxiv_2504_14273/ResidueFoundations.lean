module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Jinzenji, Ken Kuwata, "Elliptic
   Virtual Structure Constants and Gromov-Witten Invariants for Complete Intersections in
   Weighted Projective Space", arXiv:2504.14273v5, https://arxiv.org/abs/2504.14273, DOI:
   https://doi.org/10.3842/SIGMA.2026.023. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
public import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.Analysis.Contour.Residue.Theorem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Residue Foundations: Integrand Polynomials, Partitions, and Sequential Residues

Foundational polynomial, combinatorial, and contour-residue infrastructure for the genus zero
multi-point virtual structure constants and genus one elliptic virtual structure constants of
non-singular complete intersections $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$ in weighted
projective space, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_14273.polyE`, `Papers.arxiv_2504_14273.polyW`,
  `Papers.arxiv_2504_14273.polyQ`: homogeneous bivariate polynomials $e_k(x, y)$,
  $w_p(x, y) = \sum_{j=0}^{p-1} x^j y^{p-1-j}$, and $q_a(x, y)$, with diagonal evaluations,
  scaling laws, punctured difference-quotient limits, diagonal derivatives, logarithmic
  derivatives, and analyticity lemmas.
- `Papers.arxiv_2504_14273.partitionLen`, `Papers.arxiv_2504_14273.partitionMul`,
  `Papers.arxiv_2504_14273.partitionParts`, `Papers.arxiv_2504_14273.partitionSym`,
  `Papers.arxiv_2504_14273.partitionSymPrinted`, `Papers.arxiv_2504_14273.partition33`:
  partition length, multiplicity, sorted part list, and automorphism symmetry factor
  $\mathrm{Sym}(\sigma)$ on `Nat.Partition d`.
- `Papers.arxiv_2504_14273.residue_eq_circleIntegral_of_analyticOn_punctured_closedBall`,
  `Papers.arxiv_2504_14273.eventually_residue_eq_circleIntegral`,
  `Papers.arxiv_2504_14273.residue_double_pole_at_diag`: Cauchy circle-integral bridge and
  diagonal double-pole derivative formula for `TauCeti.Contour.residue`.
- `Papers.arxiv_2504_14273.seqChainResidue`, `Papers.arxiv_2504_14273.ArmVars`,
  `Papers.arxiv_2504_14273.seqArmsResidue`, `Papers.arxiv_2504_14273.seqLoopStep`,
  `Papers.arxiv_2504_14273.seqLoopResidue`: sequential contour-residue operators along chains,
  star-graph arms, and cyclic loops, with propagator pole-elimination identities and concrete
  sign-discrepancy witnesses (`loopTwoTestIntegrand`, `chainStepTwoPropagator`).
- `Papers.arxiv_2504_14273.IsComplexHomogeneous`,
  `Papers.arxiv_2504_14273.IsParamComplexHomogeneous`,
  `Papers.arxiv_2504_14273.IsComplexHomogeneous.residue_linearPole`,
  `Papers.arxiv_2504_14273.IsComplexHomogeneous.seqChainResidue_eq_zero`,
  `Papers.arxiv_2504_14273.IsComplexHomogeneous.seqLoopResidue_eq_zero`,
  `Papers.arxiv_2504_14273.residue_zero_of_homog_neg_one`: complex scaling homogeneity calculus
  and degree-vanishing theorems for sequential residues.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):

- Section 2, lines 180–194: `polyE`, `polyW`, `polyQ`, `polyQ_eq_one_of_forall_eq_one`, and
  sequential chain residue structure.
- Section 3.1, lines 299–312: `partitionLen`, `partitionMul`, `partitionParts`, `partitionSym`.
- Section 3.2, lines 384–395: `seqChainResidue`, `seqArmsResidue`, `seqLoopStep`,
  `seqLoopResidue`, `residue_double_pole_at_diag`, `residue_zero_of_homog_neg_one`.
- Appendix A, lines 1016–1025: `polyE_diag`, `hasDerivAt_polyE_diag`, `deriv_polyE_diag`,
  `polyQ_diag`, `hasDerivAt_polyQ_diag`, `deriv_polyQ_diag_div`, `hasDerivAt_polyE_div_diag`.

## Formalization Notes

1. **Symmetry factor upper product bound (Section 3.1, line 309)**: The displayed formula writes
   $\prod_{i=1}^{l(\sigma)} \mathrm{mul}(\sigma, i)!$ whereas line 311 defines
   $\mathrm{mul}(\sigma, i)$ for $1 \le i \le d$. Both coincide for all $d \le 5$
   (`partitionSym_eq_partitionSymPrinted_of_le_five`), and first differ at $d = 6$ on
   $\sigma = (3, 3)$ (`partitionSym_ne_partitionSymPrinted_partition33`).
2. **Propagator pole sign (Section 3.2, lines 387 and 389)**: Lines 387 and 389 print
   $(z_{i,j+1} - z_{i,j-1}) / 2$ and $(z_{i+1} - z_{i-1}) / 2$ for the denominator
   $2 z_i - z_{i-1} - z_{i+1}$ (cf. $(z_{i-1} + z_{i+1}) / 2$ in line 193); the sign-discrepancy
   witnesses `residue_loopTwoTestIntegrand_truePole_ne_zero` and
   `chainStepTwoPropagator_printed_ne_zero` verify the plus-sign pole.
-/

@[expose] public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

/-! ### 1. Integer Partitions and Symmetry Factor -/

section Partitions

/-- Length $l(\sigma)$ of an integer partition $\sigma \in P_d$. -/
def partitionLen {d : ℕ} (σ : Nat.Partition d) : ℕ := σ.parts.card

theorem partitionLen_def {d : ℕ} (σ : Nat.Partition d) : partitionLen σ = σ.parts.card := rfl

/-- Multiplicity $\mathrm{mul}(\sigma, i)$ of the part $i$ in $\sigma \in P_d$. -/
def partitionMul {d : ℕ} (σ : Nat.Partition d) (i : ℕ) : ℕ := σ.parts.count i

theorem partitionMul_def {d : ℕ} (σ : Nat.Partition d) (i : ℕ) :
    partitionMul σ i = σ.parts.count i := rfl

/-- Weakly increasing list $(d_1, \dots, d_{l(\sigma)})$ of parts of $\sigma \in P_d$. -/
def partitionParts {d : ℕ} (σ : Nat.Partition d) : List ℕ := σ.parts.sort (· ≤ ·)

theorem partitionParts_def {d : ℕ} (σ : Nat.Partition d) :
    partitionParts σ = σ.parts.sort (· ≤ ·) := rfl

@[simp, grind =]
theorem coe_partitionParts {d : ℕ} (σ : Nat.Partition d) :
    (↑(partitionParts σ) : Multiset ℕ) = σ.parts :=
  Multiset.sort_eq σ.parts (· ≤ ·)

theorem partitionParts_pairwise_le {d : ℕ} (σ : Nat.Partition d) :
    (partitionParts σ).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort σ.parts (· ≤ ·)

theorem partitionParts_sortedLE {d : ℕ} (σ : Nat.Partition d) : (partitionParts σ).SortedLE :=
  (partitionParts_pairwise_le σ).sortedLE

@[simp, grind =]
theorem length_partitionParts {d : ℕ} (σ : Nat.Partition d) :
    (partitionParts σ).length = partitionLen σ :=
  Multiset.length_sort (· ≤ ·)

@[simp, grind =]
theorem sum_partitionParts {d : ℕ} (σ : Nat.Partition d) : (partitionParts σ).sum = d := by
  rw [← Multiset.sum_coe, coe_partitionParts, σ.parts_sum]

theorem pos_of_mem_partitionParts {d : ℕ} (σ : Nat.Partition d) {x : ℕ}
    (hx : x ∈ partitionParts σ) : 0 < x :=
  σ.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)

@[simp, grind =]
theorem count_partitionParts {d : ℕ} (σ : Nat.Partition d) (i : ℕ) :
    (partitionParts σ).count i = partitionMul σ i := by
  rw [← Multiset.coe_count, coe_partitionParts]; rfl

private lemma multiset_card_le_sum_of_pos {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : t.card ≤ t.sum := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons]; omega

/-- The length $l(\sigma)$ of any partition $\sigma \in P_d$ satisfies $l(\sigma) \le d$. -/
theorem partitionLen_le {d : ℕ} (σ : Nat.Partition d) : partitionLen σ ≤ d :=
  (multiset_card_le_sum_of_pos fun _ hx ↦ σ.parts_pos hx).trans_eq σ.parts_sum

/-- For $d \ge 1$, every partition $\sigma \in P_d$ has positive length $l(\sigma) > 0$. -/
theorem partitionLen_pos {d : ℕ} (hd : 1 ≤ d) (σ : Nat.Partition d) : 0 < partitionLen σ := by
  rw [partitionLen, Multiset.card_pos]
  intro hemp
  have hsum := σ.parts_sum
  rw [hemp, Multiset.sum_zero] at hsum; omega

@[simp, grind =]
theorem partitionMul_zero {d : ℕ} (σ : Nat.Partition d) : partitionMul σ 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h0 ↦ (σ.parts_pos h0).ne' rfl

theorem partitionMul_le_partitionLen {d : ℕ} (σ : Nat.Partition d) (i : ℕ) :
    partitionMul σ i ≤ partitionLen σ :=
  Multiset.count_le_card i σ.parts

private lemma multiset_count_mul_le_sum (s : Multiset ℕ) (i : ℕ) :
    s.count i * i ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.count_cons, Multiset.sum_cons]
    split_ifs with h
    · subst h; rw [Nat.add_mul, one_mul]; omega
    · rw [add_zero]; omega

theorem partitionMul_mul_le {d : ℕ} (σ : Nat.Partition d) (i : ℕ) :
    partitionMul σ i * i ≤ d :=
  (multiset_count_mul_le_sum σ.parts i).trans_eq σ.parts_sum

/-- Symmetry factor
$\mathrm{Sym}(\sigma) = (l(\sigma) - 1)! / \prod_{i=1}^d \mathrm{mul}(\sigma, i)!$
associated with $\sigma \in P_d$. -/
def partitionSym {d : ℕ} (σ : Nat.Partition d) : ℚ :=
  ((partitionLen σ - 1).factorial : ℚ) /
    (∏ i ∈ Finset.Icc 1 d, ((partitionMul σ i).factorial : ℚ))

theorem partitionSym_def {d : ℕ} (σ : Nat.Partition d) :
    partitionSym σ = ((partitionLen σ - 1).factorial : ℚ) /
      (∏ i ∈ Finset.Icc 1 d, ((partitionMul σ i).factorial : ℚ)) := rfl

/-- Printed symmetry factor
$(l(\sigma) - 1)! / \prod_{i=1}^{l(\sigma)} \mathrm{mul}(\sigma, i)!$
with product upper limit $l(\sigma)$. -/
def partitionSymPrinted {d : ℕ} (σ : Nat.Partition d) : ℚ :=
  ((partitionLen σ - 1).factorial : ℚ) /
    (∏ i ∈ Finset.Icc 1 (partitionLen σ), ((partitionMul σ i).factorial : ℚ))

theorem partitionSymPrinted_def {d : ℕ} (σ : Nat.Partition d) :
    partitionSymPrinted σ = ((partitionLen σ - 1).factorial : ℚ) /
      (∏ i ∈ Finset.Icc 1 (partitionLen σ), ((partitionMul σ i).factorial : ℚ)) := rfl

/-- The symmetry factor $\mathrm{Sym}(\sigma)$ is strictly positive for every $\sigma \in P_d$. -/
theorem partitionSym_pos {d : ℕ} (σ : Nat.Partition d) : 0 < partitionSym σ :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The indiscrete one-part partition $(d) \in P_d$ ($d \ge 1$) has symmetry factor $1$. -/
@[simp, grind =]
theorem partitionSym_indiscrete {d : ℕ} (hd : 1 ≤ d) :
    partitionSym (Nat.Partition.indiscrete d) = 1 := by
  have hd0 : d ≠ 0 := by omega
  have hlen : partitionLen (Nat.Partition.indiscrete d) = 1 := by
    simp [partitionLen, Nat.Partition.indiscrete_parts hd0]
  have hprod : (∏ i ∈ Finset.Icc 1 d,
      ((partitionMul (Nat.Partition.indiscrete d) i).factorial : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [partitionMul, Nat.Partition.indiscrete_parts hd0, Multiset.count_singleton]
    split_ifs <;> simp
  rw [partitionSym, hlen, hprod]; simp

/-- Whenever every part $i > l(\sigma)$ has multiplicity at most $1$, `partitionSym σ` agrees
with `partitionSymPrinted σ`. -/
theorem partitionSym_eq_partitionSymPrinted_of_mul_le_one {d : ℕ} {σ : Nat.Partition d}
    (h : ∀ i ∈ Finset.Icc (partitionLen σ + 1) d, partitionMul σ i ≤ 1) :
    partitionSym σ = partitionSymPrinted σ := by
  have hsub : Finset.Icc 1 (partitionLen σ) ⊆ Finset.Icc 1 d :=
    Finset.Icc_subset_Icc_right (partitionLen_le σ)
  have hprod : (∏ i ∈ Finset.Icc 1 d, ((partitionMul σ i).factorial : ℚ)) =
      ∏ i ∈ Finset.Icc 1 (partitionLen σ), ((partitionMul σ i).factorial : ℚ) := by
    symm
    refine Finset.prod_subset hsub fun i hi hnot ↦ ?_
    rw [Finset.mem_Icc] at hi hnot
    have hle : partitionMul σ i ≤ 1 := h i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
    interval_cases partitionMul σ i <;> simp
  rw [partitionSym, partitionSymPrinted, hprod]

/-- For all $d \le 5$ and $\sigma \in P_d$, `partitionSym σ = partitionSymPrinted σ`. -/
theorem partitionSym_eq_partitionSymPrinted_of_le_five {d : ℕ} (hd : d ≤ 5)
    (σ : Nat.Partition d) : partitionSym σ = partitionSymPrinted σ := by
  refine partitionSym_eq_partitionSymPrinted_of_mul_le_one fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  by_contra hlt
  have hmul2 : 2 ≤ partitionMul σ i := by omega
  have hlen2 : 2 ≤ partitionLen σ := le_trans hmul2 (partitionMul_le_partitionLen σ i)
  have hi3 : 3 ≤ i := by omega
  have hsum : 6 ≤ partitionMul σ i * i := Nat.mul_le_mul hmul2 hi3
  have hle : partitionMul σ i * i ≤ d := partitionMul_mul_le σ i
  omega

/-- Minimal-degree partition $\sigma = (3, 3) \in P_6$ separating `partitionSym` from
`partitionSymPrinted`. -/
def partition33 : Nat.Partition 6 := Nat.Partition.ofSums 6 {3, 3} rfl

private lemma parts_partition33 : partition33.parts = {3, 3} := by
  simp [partition33]

@[simp, grind =]
theorem partitionLen_partition33 : partitionLen partition33 = 2 := by
  simp [partitionLen, parts_partition33]

@[simp, grind =]
theorem partitionSym_partition33 : partitionSym partition33 = 1 / 2 := by
  have hIcc : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  rw [partitionSym, partitionLen_partition33, hIcc]
  simp [partitionMul, parts_partition33]

@[simp, grind =]
theorem partitionSymPrinted_partition33 : partitionSymPrinted partition33 = 1 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [partitionSymPrinted, partitionLen_partition33, hIcc]
  simp [partitionMul, parts_partition33]

/-- On $\sigma = (3, 3) \in P_6$, `partitionSym` evaluates to $1 / 2$ whereas `partitionSymPrinted`
evaluates to $1$. -/
theorem partitionSym_ne_partitionSymPrinted_partition33 :
    partitionSym partition33 ≠ partitionSymPrinted partition33 := by
  rw [partitionSym_partition33, partitionSymPrinted_partition33]; norm_num

end Partitions

/-! ### 2. Residue Integrand Polynomials and Diagonal Derivatives -/

noncomputable section

section IntegrandPolynomials

/-- Homogeneous degree-$(k + 1)$ bivariate polynomial
$e_k(x, y) = \prod_{i=0}^k (i x + (k - i) y)$. -/
def polyE (k : ℕ) (x y : ℂ) : ℂ :=
  ∏ i ∈ Finset.range (k + 1), ((i : ℂ) * x + ((k - i : ℕ) : ℂ) * y)

theorem polyE_def (k : ℕ) (x y : ℂ) :
    polyE k x y = ∏ i ∈ Finset.range (k + 1), ((i : ℂ) * x + ((k - i : ℕ) : ℂ) * y) := rfl

/-- Homogeneous degree-$(p - 1)$ polynomial $w_p(x, y) = \sum_{j=0}^{p-1} x^j y^{p - 1 - j}$,
extending $(x^p - y^p) / (x - y)$ smoothly across the diagonal $x = y$. -/
def polyW (p : ℕ) (x y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range p, x ^ j * y ^ (p - 1 - j)

theorem polyW_def (p : ℕ) (x y : ℂ) :
    polyW p x y = ∑ j ∈ Finset.range p, x ^ j * y ^ (p - 1 - j) := rfl

/-- Weighted projective denominator polynomial
$q_a(x, y) = \prod_{i=1}^N \prod_{j=1}^{a_i - 1} (j x + (a_i - j) y)$. -/
def polyQ {N : ℕ} (a : Fin N → ℕ) (x y : ℂ) : ℂ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ico 1 (a i), ((j : ℂ) * x + ((a i - j : ℕ) : ℂ) * y)

theorem polyQ_def {N : ℕ} (a : Fin N → ℕ) (x y : ℂ) :
    polyQ a x y =
      ∏ i : Fin N, ∏ j ∈ Finset.Ico 1 (a i), ((j : ℂ) * x + ((a i - j : ℕ) : ℂ) * y) := rfl

@[simp, grind =] theorem polyE_zero (x y : ℂ) : polyE 0 x y = 0 := by simp [polyE]

@[simp, grind =] theorem polyW_zero (x y : ℂ) : polyW 0 x y = 0 := by simp [polyW]

@[simp, grind =] theorem polyW_one (x y : ℂ) : polyW 1 x y = 1 := by simp [polyW]

@[simp, grind =]
theorem polyW_two (x y : ℂ) : polyW 2 x y = x + y := by
  simp [polyW, Finset.sum_range_succ]; ring

@[simp, grind =]
theorem polyW_three (x y : ℂ) : polyW 3 x y = x ^ 2 + x * y + y ^ 2 := by
  simp [polyW, Finset.sum_range_succ]; ring

theorem polyW_succ (p : ℕ) (x y : ℂ) : polyW (p + 1) x y = polyW p x y * y + x ^ p := by
  rcases p with _ | p
  · simp [polyW]
  · simp only [polyW, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (n := p + 1)]
    simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < p + 1 := Finset.mem_range.mp hj
    have hexp : p + 1 - j = (p - j) + 1 := by omega
    rw [hexp, pow_succ]; ring

theorem polyW_symm (p : ℕ) (x y : ℂ) : polyW p x y = polyW p y x := by
  rcases p with _ | p
  · simp
  · unfold polyW
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.sub_sub_self hle]; ring

@[simp, grind =]
theorem polyW_mul_sub (p : ℕ) (x y : ℂ) : polyW p x y * (x - y) = x ^ p - y ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      polyW (p + 1) x y * (x - y) = (polyW p x y * (x - y)) * y + x ^ p * (x - y) := by
        rw [polyW_succ]; ring
      _ = (x ^ p - y ^ p) * y + x ^ p * (x - y) := by rw [ih]
      _ = x ^ (p + 1) - y ^ (p + 1) := by ring

/-- Off the diagonal ($x \ne y$), $w_p(x, y) = (x^p - y^p) / (x - y)$. -/
theorem polyW_eq_div_of_ne (p : ℕ) {x y : ℂ} (hxy : x ≠ y) :
    polyW p x y = (x ^ p - y ^ p) / (x - y) :=
  (eq_div_iff (sub_ne_zero.mpr hxy)).mpr (polyW_mul_sub p x y)

/-- On the diagonal $x = y = z$, $w_p(z, z) = p z^{p - 1}$. -/
@[simp, grind =]
theorem polyW_diag (p : ℕ) (z : ℂ) : polyW p z z = (p : ℂ) * z ^ (p - 1) := by
  rcases p with _ | p
  · simp
  · simp only [polyW, Nat.add_sub_cancel]
    have hconst : ∀ j ∈ Finset.range (p + 1), z ^ j * z ^ (p - j) = z ^ p := fun j hj ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Homogeneity of $e_k$: $e_k(c x, c y) = c^{k + 1} e_k(x, y)$. -/
theorem polyE_smul (k : ℕ) (c x y : ℂ) : polyE k (c * x) (c * y) = c ^ (k + 1) * polyE k x y := by
  simp only [polyE]
  have hfac : ∀ i ∈ Finset.range (k + 1),
      (i : ℂ) * (c * x) + ((k - i : ℕ) : ℂ) * (c * y) =
        c * ((i : ℂ) * x + ((k - i : ℕ) : ℂ) * y) := fun _ _ ↦ by ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Natural-exponent homogeneity of $w_p$: $w_p(c x, c y) = c^{p - 1} w_p(x, y)$. -/
theorem polyW_smul (p : ℕ) (c x y : ℂ) : polyW p (c * x) (c * y) = c ^ (p - 1) * polyW p x y := by
  rcases p with _ | p
  · simp
  · simp only [polyW, Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (c * x) ^ j * (c * y) ^ (p - j) = (c ^ j * c ^ (p - j)) * (x ^ j * y ^ (p - j)) := by
        rw [mul_pow, mul_pow]; ring
      _ = c ^ p * (x ^ j * y ^ (p - j)) := by rw [← pow_add, Nat.add_sub_of_le hle]

/-- Integer-exponent homogeneity of $w_p$: $w_p(c x, c y) = c^{(p : \mathbb{Z}) - 1} w_p(x, y)$. -/
theorem polyW_smul_zpow (p : ℕ) (c x y : ℂ) :
    polyW p (c * x) (c * y) = c ^ ((p : ℤ) - 1) * polyW p x y := by
  rcases p with _ | p <;> simp [polyW_smul]

/-- Homogeneity of $q_a$: $q_a(c x, c y) = c^{\sum_i (a_i - 1)} q_a(x, y)$. -/
theorem polyQ_smul {N : ℕ} (a : Fin N → ℕ) (c x y : ℂ) :
    polyQ a (c * x) (c * y) = c ^ (∑ i : Fin N, (a i - 1)) * polyQ a x y := by
  simp only [polyQ]
  have hinner : ∀ i : Fin N,
      (∏ j ∈ Finset.Ico 1 (a i), ((j : ℂ) * (c * x) + ((a i - j : ℕ) : ℂ) * (c * y))) =
        c ^ (a i - 1) *
          ∏ j ∈ Finset.Ico 1 (a i), ((j : ℂ) * x + ((a i - j : ℕ) : ℂ) * y) := fun i ↦ by
    have hfac : ∀ j ∈ Finset.Ico 1 (a i),
        (j : ℂ) * (c * x) + ((a i - j : ℕ) : ℂ) * (c * y) =
          c * ((j : ℂ) * x + ((a i - j : ℕ) : ℂ) * y) := fun _ _ ↦ by ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- In unweighted projective space ($a_i = 1$ for every $i$), $q_a(x, y) = 1$. -/
theorem polyQ_eq_one_of_forall_eq_one {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i = 1) (x y : ℂ) :
    polyQ a x y = 1 := by simp [polyQ, ha]

/-- Diagonal evaluation $e_k(z_0, z_0) = (k z_0)^{k + 1}$. -/
@[simp, grind =]
theorem polyE_diag (k : ℕ) (z₀ : ℂ) : polyE k z₀ z₀ = ((k : ℂ) * z₀) ^ (k + 1) := by
  rw [polyE]
  have hfac : ∀ i ∈ Finset.range (k + 1),
      (i : ℂ) * z₀ + ((k - i : ℕ) : ℂ) * z₀ = (k : ℂ) * z₀ := fun i hi ↦ by
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      (i : ℂ) * z₀ + ((k - i : ℕ) : ℂ) * z₀ = (((i + (k - i) : ℕ) : ℂ)) * z₀ := by
        push_cast; ring
      _ = (k : ℂ) * z₀ := by rw [Nat.add_sub_of_le hle]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

private lemma sum_range_cast_complex (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℂ)) = (n : ℂ) * ((n - 1 : ℕ) : ℂ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Diagonal $w$-derivative of $e_k(w, z_0)$ at $w = z_0$. -/
theorem hasDerivAt_polyE_diag (k : ℕ) (z₀ : ℂ) :
    HasDerivAt (fun w ↦ polyE k w z₀)
      (((k : ℂ) * ((k : ℂ) + 1) / 2) * ((k : ℂ) * z₀) ^ k) z₀ := by
  unfold polyE
  have hterm : ∀ i ∈ Finset.range (k + 1),
      HasDerivAt (fun w ↦ (i : ℂ) * w + ((k - i : ℕ) : ℂ) * z₀) (i : ℂ) z₀ := fun i _ ↦ by
    simpa using ((hasDerivAt_id z₀).const_mul (i : ℂ)).add_const (((k - i : ℕ) : ℂ) * z₀)
  convert HasDerivAt.fun_finsetProd hterm using 1
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (∏ j ∈ (Finset.range (k + 1)).erase i,
        ((j : ℂ) * z₀ + ((k - j : ℕ) : ℂ) * z₀)) • (i : ℂ)) =
      (∑ i ∈ Finset.range (k + 1), (i : ℂ)) * ((k : ℂ) * z₀) ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hprod : (∏ j ∈ (Finset.range (k + 1)).erase i,
        ((j : ℂ) * z₀ + ((k - j : ℕ) : ℂ) * z₀)) = ((k : ℂ) * z₀) ^ k := by
      have hfac : ∀ j ∈ (Finset.range (k + 1)).erase i,
          (j : ℂ) * z₀ + ((k - j : ℕ) : ℂ) * z₀ = (k : ℂ) * z₀ := fun j hj ↦ by
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
        calc
          (j : ℂ) * z₀ + ((k - j : ℕ) : ℂ) * z₀ = (((j + (k - j) : ℕ) : ℂ)) * z₀ := by
            push_cast; ring
          _ = (k : ℂ) * z₀ := by rw [Nat.add_sub_of_le hle]
      rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_erase_of_mem hi,
        Finset.card_range, Nat.add_sub_cancel]
    rw [hprod, smul_eq_mul, mul_comm]
  rw [hsum, sum_range_cast_complex (k + 1), Nat.add_sub_cancel]; push_cast; ring

@[simp]
theorem deriv_polyE_diag (k : ℕ) (z₀ : ℂ) :
    deriv (fun w ↦ polyE k w z₀) z₀ = ((k : ℂ) * ((k : ℂ) + 1) / 2) * ((k : ℂ) * z₀) ^ k :=
  (hasDerivAt_polyE_diag k z₀).deriv

/-- Diagonal $w$-derivative of $e_k(w, z_0) / (k w)$ at $w = z_0 \ne 0$ for $k \ge 1$. -/
theorem hasDerivAt_polyE_div_diag {k : ℕ} (hk : 1 ≤ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    HasDerivAt (fun w ↦ polyE k w z₀ / ((k : ℂ) * w))
      (((k : ℂ) * z₀) ^ k * (((k : ℂ) - 1) / (2 * z₀))) z₀ := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : HasDerivAt (fun w ↦ (k : ℂ) * w) (k : ℂ) z₀ := by
    simpa using (hasDerivAt_id z₀).const_mul (k : ℂ)
  convert (hasDerivAt_polyE_diag k z₀).div hden (mul_ne_zero hk0 hz₀) using 1
  rw [polyE_diag, pow_succ]; field_simp [hk0, hz₀]; ring

private lemma polyQFactor_diag (m : ℕ) (z₀ : ℂ) :
    (∏ j ∈ Finset.Ico 1 m, ((j : ℂ) * z₀ + ((m - j : ℕ) : ℂ) * z₀)) =
      ((m : ℂ) * z₀) ^ (m - 1) := by
  have hfac : ∀ j ∈ Finset.Ico 1 m,
      (j : ℂ) * z₀ + ((m - j : ℕ) : ℂ) * z₀ = (m : ℂ) * z₀ := fun j hj ↦ by
    calc
      (j : ℂ) * z₀ + ((m - j : ℕ) : ℂ) * z₀ = (((j + (m - j) : ℕ) : ℂ)) * z₀ := by
        push_cast; ring
      _ = (m : ℂ) * z₀ := by rw [Nat.add_sub_of_le (Finset.mem_Ico.mp hj).2.le]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Ico]

/-- Diagonal evaluation $q_a(z_0, z_0) = \prod_{i=1}^N (a_i z_0)^{a_i - 1}$. -/
@[simp, grind =]
theorem polyQ_diag {N : ℕ} (a : Fin N → ℕ) (z₀ : ℂ) :
    polyQ a z₀ z₀ = ∏ i : Fin N, ((a i : ℂ) * z₀) ^ (a i - 1) := by
  simp only [polyQ, polyQFactor_diag]

/-- For positive weights $a_i > 0$ and $z_0 \ne 0$, $q_a(z_0, z_0) \ne 0$. -/
theorem polyQ_diag_ne_zero {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, 0 < a i)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) : polyQ a z₀ z₀ ≠ 0 := by
  rw [polyQ_diag, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (ha i).ne') hz₀)

private lemma hasDerivAt_polyQFactor_diag (m : ℕ) (z₀ : ℂ) :
    HasDerivAt (fun w ↦ ∏ j ∈ Finset.Ico 1 m, ((j : ℂ) * w + ((m - j : ℕ) : ℂ) * z₀))
      (((m : ℂ) * z₀) ^ (m - 2) * ((m : ℂ) * ((m - 1 : ℕ) : ℂ) / 2)) z₀ := by
  rcases le_or_gt m 1 with hm | hm
  · have hemp : Finset.Ico 1 m = ∅ := Finset.Ico_eq_empty (by omega)
    have hm1 : m - 1 = 0 := by omega
    simp only [hemp, Finset.prod_empty, hm1, Nat.cast_zero, mul_zero, zero_div]
    exact hasDerivAt_const z₀ 1
  · have hterm : ∀ j ∈ Finset.Ico 1 m,
        HasDerivAt (fun w ↦ (j : ℂ) * w + ((m - j : ℕ) : ℂ) * z₀) (j : ℂ) z₀ := fun j _ ↦ by
      simpa using ((hasDerivAt_id z₀).const_mul (j : ℂ)).add_const (((m - j : ℕ) : ℂ) * z₀)
    convert HasDerivAt.fun_finsetProd hterm using 1
    have hsum : (∑ j ∈ Finset.Ico 1 m,
        (∏ l ∈ (Finset.Ico 1 m).erase j,
          ((l : ℂ) * z₀ + ((m - l : ℕ) : ℂ) * z₀)) • (j : ℂ)) =
        ((m : ℂ) * z₀) ^ (m - 2) * ∑ j ∈ Finset.Ico 1 m, (j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hprod : (∏ l ∈ (Finset.Ico 1 m).erase j,
          ((l : ℂ) * z₀ + ((m - l : ℕ) : ℂ) * z₀)) = ((m : ℂ) * z₀) ^ (m - 2) := by
        have hfac : ∀ l ∈ (Finset.Ico 1 m).erase j,
            (l : ℂ) * z₀ + ((m - l : ℕ) : ℂ) * z₀ = (m : ℂ) * z₀ := fun l hl ↦ by
          have hle := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hl)).2.le
          calc
            (l : ℂ) * z₀ + ((m - l : ℕ) : ℂ) * z₀ = (((l + (m - l) : ℕ) : ℂ)) * z₀ := by
              push_cast; ring
            _ = (m : ℂ) * z₀ := by rw [Nat.add_sub_of_le hle]
        have hcard : ((Finset.Ico 1 m).erase j).card = m - 2 := by
          rw [Finset.card_erase_of_mem hj, Nat.card_Ico]; omega
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, hcard]
      rw [hprod, smul_eq_mul]
    have hIco : (∑ j ∈ Finset.Ico 1 m, (j : ℂ)) = ∑ j ∈ Finset.range m, (j : ℂ) := by
      refine Finset.sum_subset (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
      intro j hj hnot
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
      have hj0 : j = 0 := by omega
      simp [hj0]
    rw [hsum, hIco, sum_range_cast_complex]

/-- Diagonal $w$-derivative of $q_a(w, z_0)$ at $w = z_0$. -/
theorem hasDerivAt_polyQ_diag {N : ℕ} (a : Fin N → ℕ) (z₀ : ℂ) :
    HasDerivAt (fun w ↦ polyQ a w z₀)
      (∑ i : Fin N, (∏ l ∈ Finset.univ.erase i, ((a l : ℂ) * z₀) ^ (a l - 1)) *
        ((a i : ℂ) * z₀) ^ (a i - 2) * ((a i : ℂ) * ((a i - 1 : ℕ) : ℂ) / 2)) z₀ := by
  unfold polyQ
  convert HasDerivAt.fun_finsetProd
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦ hasDerivAt_polyQFactor_diag (a i) z₀) using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [polyQFactor_diag, smul_eq_mul, mul_assoc]

@[simp]
theorem deriv_polyQ_diag {N : ℕ} (a : Fin N → ℕ) (z₀ : ℂ) :
    deriv (fun w ↦ polyQ a w z₀) z₀ =
      ∑ i : Fin N, (∏ l ∈ Finset.univ.erase i, ((a l : ℂ) * z₀) ^ (a l - 1)) *
        ((a i : ℂ) * z₀) ^ (a i - 2) * ((a i : ℂ) * ((a i - 1 : ℕ) : ℂ) / 2) :=
  (hasDerivAt_polyQ_diag a z₀).deriv

/-- Logarithmic $w$-derivative of $q_a(w, z_0)$ at $w = z_0 \ne 0$ for positive weights
$a_i > 0$. -/
theorem deriv_polyQ_diag_div {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    deriv (fun w ↦ polyQ a w z₀) z₀ / polyQ a z₀ z₀ =
      ∑ i : Fin N, ((a i - 1 : ℕ) : ℂ) / (2 * z₀) := by
  rw [deriv_polyQ_diag, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set P : ℂ := ∏ l ∈ Finset.univ.erase i, ((a l : ℂ) * z₀) ^ (a l - 1)
  have hsplit : polyQ a z₀ z₀ = ((a i : ℂ) * z₀) ^ (a i - 1) * P := by
    rw [polyQ_diag, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦
      pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (ha l).ne') hz₀)
  rw [hsplit]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (ha i)) with hai1 | hai2
  · simp [hai1.symm]
  · have hexp : a i - 1 = (a i - 2) + 1 := by omega
    have hai0 : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
    have hpow_ne : ((a i : ℂ) * z₀) ^ (a i - 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero hai0 hz₀)
    rw [hexp, pow_succ]; field_simp [herase_ne, hpow_ne, hai0, hz₀]

/-- Joint analyticity of $e_k(f(z), g(z))$ for analytic functions $f, g$. -/
theorem analyticAt_polyE (k : ℕ) {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z ↦ polyE k (f z) (g z)) z₀ := by
  unfold polyE; fun_prop

/-- Joint analyticity of $w_p(f(z), g(z))$ for analytic functions $f, g$. -/
theorem analyticAt_polyW (p : ℕ) {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z ↦ polyW p (f z) (g z)) z₀ := by
  unfold polyW; fun_prop

/-- Joint analyticity of $q_a(f(z), g(z))$ for analytic functions $f, g$. -/
theorem analyticAt_polyQ {N : ℕ} (a : Fin N → ℕ) {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z ↦ polyQ a (f z) (g z)) z₀ := by
  unfold polyQ; fun_prop

@[fun_prop]
theorem analyticAt_polyE_left (k : ℕ) (z₀ w₀ : ℂ) : AnalyticAt ℂ (fun w ↦ polyE k w z₀) w₀ :=
  analyticAt_polyE k analyticAt_id analyticAt_const

@[fun_prop]
theorem analyticAt_polyW_left (p : ℕ) (z₀ w₀ : ℂ) : AnalyticAt ℂ (fun w ↦ polyW p w z₀) w₀ :=
  analyticAt_polyW p analyticAt_id analyticAt_const

@[fun_prop]
theorem analyticAt_polyQ_left {N : ℕ} (a : Fin N → ℕ) (z₀ w₀ : ℂ) :
    AnalyticAt ℂ (fun w ↦ polyQ a w z₀) w₀ :=
  analyticAt_polyQ a analyticAt_id analyticAt_const

/-- The punctured difference quotient $(w^p - z^p) / (w - z)$ converges as $w \to z$ ($w \ne z$)
to $w_p(z, z) = p z^{p - 1}$. -/
theorem tendsto_div_sub_polyW_diag (p : ℕ) (z : ℂ) :
    Tendsto (fun w ↦ (w ^ p - z ^ p) / (w - z)) (𝓝[≠] z) (𝓝 (polyW p z z)) := by
  refine ((analyticAt_polyW_left p z z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact polyW_eq_div_of_ne p hw

end IntegrandPolynomials

/-! ### 3. Contour-Integral Bridge, Sequential Residue Operators, and Propagator Poles -/

section SequentialResidues

/-- **Cauchy circle-integral bridge on an isolated punctured disk.** -/
theorem residue_eq_circleIntegral_of_analyticOn_punctured_closedBall {f : ℂ → ℂ} {a : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf_mero : MeromorphicAt f a)
    (hf_an : ∀ z ∈ Metric.closedBall a ρ, z ≠ a → AnalyticAt ℂ f z) :
    TauCeti.Contour.residue f a =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(a, ρ), f z := by
  have hmero_on : MeromorphicOn f (Metric.closedBall a ρ) := fun z hz ↦ by
    rcases eq_or_ne z a with rfl | hza
    · exact hf_mero
    · exact (hf_an z hz hza).meromorphicAt
  have hS : (({a} : Finset ℂ) : Set ℂ) ⊆ Metric.ball a ρ := by
    simpa using Metric.mem_ball_self (x := a) hρ
  have hsupp :
      ∀ z ∈ Metric.closedBall a ρ, meromorphicOrderAt f z < 0 → z ∈ ({a} : Finset ℂ) := by
    intro z hz hneg
    by_contra hza
    exact (hf_an z hz (by simpa using hza)).meromorphicOrderAt_nonneg.not_gt hneg
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      hρ {a} hmero_on hS hsupp, Finset.sum_singleton, inv_mul_cancel_left₀ h2piI]

/-- **Small-radius Cauchy circle-integral bridge.** -/
theorem eventually_residue_eq_circleIntegral {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      TauCeti.Contour.residue f a =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(a, ρ), f z := by
  obtain ⟨ε, hε, hεf⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ ⟨hρ, hρε⟩
  exact residue_eq_circleIntegral_of_analyticOn_punctured_closedBall hρ hf fun z hz hza ↦
    hεf ((Metric.mem_closedBall.1 hz).trans_lt hρε) hza

/-- **Diagonal double-pole derivative formula.** For $g$ analytic at $z_0$,
$\mathrm{Res}_{w = z_0}\!\left(g(w) / (w - z_0)^2\right) = g'(z_0)$. -/
theorem residue_double_pole_at_diag {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    TauCeti.Contour.residue (fun w ↦ g w / (w - z₀) ^ 2) z₀ = deriv g z₀ := by
  simpa using TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 1

/-- Sequential residue operator along a chain of $L$ complex variables after $r$ consecutive
propagator-pole eliminations. -/
def seqChainResidue : ∀ (L : ℕ), ℕ → ((Fin L → ℂ) → ℂ) → ℂ
  | 0, _, F => F Fin.elim0
  | 1, _, F => TauCeti.Contour.residue (fun z ↦ F (fun _ ↦ z)) 0
  | m + 2, r, F =>
      seqChainResidue (m + 1) 0
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) +
      seqChainResidue (m + 1) (r + 1)
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
          ((((r : ℂ) + 1) / ((r : ℂ) + 2)) * zs 0))

@[simp, grind =]
theorem seqChainResidue_zero (r : ℕ) (F : (Fin 0 → ℂ) → ℂ) :
    seqChainResidue 0 r F = F Fin.elim0 := rfl

@[simp, grind =]
theorem seqChainResidue_one (r : ℕ) (F : (Fin 1 → ℂ) → ℂ) :
    seqChainResidue 1 r F = TauCeti.Contour.residue (fun z ↦ F (fun _ ↦ z)) 0 := rfl

@[simp, grind =]
theorem seqChainResidue_add_two (m r : ℕ) (F : (Fin (m + 2) → ℂ) → ℂ) :
    seqChainResidue (m + 2) r F =
      seqChainResidue (m + 1) 0
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) +
      seqChainResidue (m + 1) (r + 1)
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
          ((((r : ℂ) + 1) / ((r : ℂ) + 2)) * zs 0)) := rfl

@[simp]
theorem seqChainResidue_const_mul : ∀ (L r : ℕ) (c : ℂ) (F : (Fin L → ℂ) → ℂ),
    seqChainResidue L r (fun z ↦ c * F z) = c * seqChainResidue L r F
  | 0, _, _, _ => rfl
  | 1, _, c, _ => TauCeti.Contour.residue_const_mul c
  | m + 2, r, c, F => by
      simp only [seqChainResidue_add_two, TauCeti.Contour.residue_const_mul,
        seqChainResidue_const_mul (m + 1), mul_add]

/-- Tuple of normal-vertex complex variables $z_{i, j}$ along arm lengths `dims`. -/
def ArmVars (dims : List ℕ) : Type := ∀ i : Fin dims.length, Fin (dims.get i) → ℂ

/-- Empty arm-variable assignment for `dims = []`. -/
def armVarsNil : ArmVars [] := fun i ↦ i.elim0

/-- Prepend a head arm vector `z₀ : Fin d → ℂ` to `zs : ArmVars ds`. -/
def armVarsCons {d : ℕ} {ds : List ℕ} (z₀ : Fin d → ℂ) (zs : ArmVars ds) : ArmVars (d :: ds) :=
  Fin.cases (motive := fun i : Fin (ds.length + 1) ↦ Fin ((d :: ds).get i) → ℂ) z₀ zs

theorem armVarsCons_def {d : ℕ} {ds : List ℕ} (z₀ : Fin d → ℂ) (zs : ArmVars ds) :
    armVarsCons z₀ zs =
      Fin.cases (motive := fun i : Fin (ds.length + 1) ↦ Fin ((d :: ds).get i) → ℂ) z₀ zs := rfl

@[simp, grind =]
theorem armVarsCons_zero {d : ℕ} {ds : List ℕ} (z₀ : Fin d → ℂ) (zs : ArmVars ds) :
    armVarsCons z₀ zs 0 = z₀ := rfl

@[simp, grind =]
theorem armVarsCons_succ {d : ℕ} {ds : List ℕ} (z₀ : Fin d → ℂ) (zs : ArmVars ds)
    (i : Fin ds.length) : armVarsCons z₀ zs i.succ = zs i := rfl

/-- Sequential residue operator folding `seqChainResidue dᵢ 0` across all arms in `dims`. -/
def seqArmsResidue : ∀ (dims : List ℕ), (ArmVars dims → ℂ) → ℂ
  | [], F => F armVarsNil
  | d :: ds, F =>
      seqArmsResidue ds (fun zs ↦ seqChainResidue d 0 (fun z₀ ↦ F (armVarsCons z₀ zs)))

@[simp, grind =]
theorem seqArmsResidue_nil (F : ArmVars [] → ℂ) : seqArmsResidue [] F = F armVarsNil := rfl

@[simp, grind =]
theorem seqArmsResidue_cons (d : ℕ) (ds : List ℕ) (F : ArmVars (d :: ds) → ℂ) :
    seqArmsResidue (d :: ds) F =
      seqArmsResidue ds (fun zs ↦ seqChainResidue d 0 (fun z₀ ↦ F (armVarsCons z₀ zs))) := rfl

@[simp]
theorem seqArmsResidue_const_mul : ∀ (dims : List ℕ) (c : ℂ) (F : ArmVars dims → ℂ),
    seqArmsResidue dims (fun z ↦ c * F z) = c * seqArmsResidue dims F
  | [], _, _ => rfl
  | d :: ds, c, F => by
      simp only [seqArmsResidue_cons, seqChainResidue_const_mul, seqArmsResidue_const_mul ds]

/-- Recursive step of the cyclic loop sequential residue operator on `rem + 1` remaining
variables. -/
def seqLoopStep : ∀ (rem : ℕ), ℕ → Bool → ℕ → ((Fin (rem + 1) → ℂ) → ℂ) → ℂ
  | 0, _, _, _, F => TauCeti.Contour.residue (fun z ↦ F (fun _ ↦ z)) 0
  | m + 1, step, hasZero, r, F =>
      seqLoopStep m (step + 1) true 0
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) +
      match hasZero with
      | false =>
          seqLoopStep m (step + 1) false (r + 1)
            (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
              ((zs (Fin.last m) + ((step + 1 : ℕ) : ℂ) * zs 0) / ((step + 2 : ℕ) : ℂ)))
      | true =>
          seqLoopStep m (step + 1) true (r + 1)
            (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
              ((((r + 1 : ℕ) : ℂ) / ((r + 2 : ℕ) : ℂ)) * zs 0))

@[simp, grind =]
theorem seqLoopStep_zero (step : ℕ) (hasZero : Bool) (r : ℕ) (F : (Fin 1 → ℂ) → ℂ) :
    seqLoopStep 0 step hasZero r F = TauCeti.Contour.residue (fun z ↦ F (fun _ ↦ z)) 0 := rfl

@[simp, grind =]
theorem seqLoopStep_succ_false (m step r : ℕ) (F : (Fin (m + 2) → ℂ) → ℂ) :
    seqLoopStep (m + 1) step false r F =
      seqLoopStep m (step + 1) true 0
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) +
      seqLoopStep m (step + 1) false (r + 1)
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
          ((zs (Fin.last m) + ((step + 1 : ℕ) : ℂ) * zs 0) / ((step + 2 : ℕ) : ℂ))) := rfl

@[simp, grind =]
theorem seqLoopStep_succ_true (m step r : ℕ) (F : (Fin (m + 2) → ℂ) → ℂ) :
    seqLoopStep (m + 1) step true r F =
      seqLoopStep m (step + 1) true 0
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) +
      seqLoopStep m (step + 1) true (r + 1)
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
          ((((r + 1 : ℕ) : ℂ) / ((r + 2 : ℕ) : ℂ)) * zs 0)) := rfl

/-- Sequential residue operator $\mathrm{Res}(f_{\Gamma^{\mathrm{loop}}_d})$ for the cyclic loop
graph of degree $d$. -/
def seqLoopResidue : ∀ (d : ℕ), ((Fin d → ℂ) → ℂ) → ℂ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, F => seqLoopStep (m + 1) 0 false 0 F

@[simp, grind =] theorem seqLoopResidue_zero (F : (Fin 0 → ℂ) → ℂ) : seqLoopResidue 0 F = 0 := rfl

@[simp, grind =] theorem seqLoopResidue_one (F : (Fin 1 → ℂ) → ℂ) : seqLoopResidue 1 F = 0 := rfl

theorem seqLoopResidue_eq_zero_of_lt_two {d : ℕ} (hd : d < 2) (F : (Fin d → ℂ) → ℂ) :
    seqLoopResidue d F = 0 := by interval_cases d <;> rfl

@[simp, grind =]
theorem seqLoopResidue_add_two (m : ℕ) (F : (Fin (m + 2) → ℂ) → ℂ) :
    seqLoopResidue (m + 2) F = seqLoopStep (m + 1) 0 false 0 F := rfl

@[simp]
theorem seqLoopStep_const_mul : ∀ (rem step : ℕ) (hasZero : Bool) (r : ℕ) (c : ℂ)
    (F : (Fin (rem + 1) → ℂ) → ℂ),
    seqLoopStep rem step hasZero r (fun z ↦ c * F z) = c * seqLoopStep rem step hasZero r F
  | 0, _, _, _, c, _ => TauCeti.Contour.residue_const_mul c
  | m + 1, step, false, r, c, F => by
      simp only [seqLoopStep_succ_false, TauCeti.Contour.residue_const_mul,
        seqLoopStep_const_mul m, mul_add]
  | m + 1, step, true, r, c, F => by
      simp only [seqLoopStep_succ_true, TauCeti.Contour.residue_const_mul,
        seqLoopStep_const_mul m, mul_add]

@[simp]
theorem seqLoopResidue_const_mul (d : ℕ) (c : ℂ) (F : (Fin d → ℂ) → ℂ) :
    seqLoopResidue d (fun z ↦ c * F z) = c * seqLoopResidue d F := by
  rcases d with _ | _ | m <;> simp [seqLoopStep_const_mul]

/-- **Chain propagator elimination identity.** -/
theorem chain_propagator_elim (r : ℕ) (zCurr zNext : ℂ) :
    2 * zCurr - ((r : ℂ) / ((r : ℂ) + 1)) * zCurr - zNext =
      (((r : ℂ) + 2) / ((r : ℂ) + 1)) *
        (zCurr - (((r : ℂ) + 1) / ((r : ℂ) + 2)) * zNext) := by
  have hr1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hr2 : (r : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
  field_simp [hr1, hr2]; ring

theorem chain_propagator_eq_zero_iff (r : ℕ) (zCurr zNext : ℂ) :
    2 * zCurr - ((r : ℂ) / ((r : ℂ) + 1)) * zCurr - zNext = 0 ↔
      zCurr = (((r : ℂ) + 1) / ((r : ℂ) + 2)) * zNext := by
  have hr1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hr2 : (r : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
  rw [chain_propagator_elim, mul_eq_zero, or_iff_right (div_ne_zero hr2 hr1), sub_eq_zero]

/-- **Loop propagator elimination identity.** -/
theorem loop_propagator_elim (step : ℕ) (zLast zCurr zNext : ℂ) :
    2 * zCurr - (zLast + (step : ℂ) * zCurr) / ((step : ℂ) + 1) - zNext =
      (((step : ℂ) + 2) / ((step : ℂ) + 1)) *
        (zCurr - (zLast + ((step : ℂ) + 1) * zNext) / ((step : ℂ) + 2)) := by
  have hs1 : (step : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero step
  have hs2 : (step : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (step + 1)
  field_simp [hs1, hs2]; ring

theorem loop_propagator_eq_zero_iff (step : ℕ) (zLast zCurr zNext : ℂ) :
    2 * zCurr - (zLast + (step : ℂ) * zCurr) / ((step : ℂ) + 1) - zNext = 0 ↔
      zCurr = (zLast + ((step : ℂ) + 1) * zNext) / ((step : ℂ) + 2) := by
  have hs1 : (step : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero step
  have hs2 : (step : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (step + 1)
  rw [loop_propagator_elim, mul_eq_zero, or_iff_right (div_ne_zero hs2 hs1), sub_eq_zero]

/-- Degree-$2$ homogeneous-degree-$(-2)$ loop test integrand
$F(z_0, z_1) = \frac{z_0 + z_1}{z_0 z_1 (2 z_0 - z_1 - z_1)}$ exhibiting the propagator pole at
$z_0 = (z_1 + z_1) / 2 = z_1$, missed by $(z_1 - z_1) / 2 = 0$. -/
def loopTwoTestIntegrand (z : Fin 2 → ℂ) : ℂ :=
  (z 0 + z 1) / (z 0 * z 1 * (2 * z 0 - z 1 - z 1))

/-- At the true propagator pole $z_0 = (z_1 + z_1) / 2 = z_1$ ($z_1 \ne 0$),
`loopTwoTestIntegrand` has nonzero simple-pole residue $1 / z_1$. -/
theorem residue_loopTwoTestIntegrand_truePole {z₁ : ℂ} (hz₁ : z₁ ≠ 0) :
    TauCeti.Contour.residue (fun z₀ ↦ loopTwoTestIntegrand (Fin.cons z₀ (fun _ ↦ z₁)))
      ((z₁ + z₁) / 2) = 1 / z₁ := by
  have hpole : (z₁ + z₁) / 2 = z₁ := by ring
  rw [hpole]
  have heq : (fun z₀ ↦ loopTwoTestIntegrand (Fin.cons z₀ (fun _ ↦ z₁))) =
      fun z₀ ↦ ((z₀ + z₁) / (2 * z₀ * z₁)) / (z₀ - z₁) := by
    funext z₀
    simp only [loopTwoTestIntegrand, Fin.cons_zero, Fin.cons_one]
    rw [div_div]; congr 1; ring
  have hg : AnalyticAt ℂ (fun z₀ ↦ (z₀ + z₁) / (2 * z₀ * z₁)) z₁ :=
    (analyticAt_id.add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
      (mul_ne_zero (mul_ne_zero two_ne_zero hz₁) hz₁)
  have hh : AnalyticAt ℂ (fun z₀ : ℂ ↦ z₀ - z₁) z₁ := analyticAt_id.sub analyticAt_const
  have hh' : deriv (fun z₀ : ℂ ↦ z₀ - z₁) z₁ = 1 := by simp
  rw [heq, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh (sub_self z₁)
    (by rw [hh']; exact one_ne_zero), hh', div_one]
  field_simp [hz₁]; ring

theorem residue_loopTwoTestIntegrand_truePole_ne_zero {z₁ : ℂ} (hz₁ : z₁ ≠ 0) :
    (z₁ - z₁) / 2 ≠ (z₁ + z₁) / 2 ∧
      TauCeti.Contour.residue (fun z₀ ↦ loopTwoTestIntegrand (Fin.cons z₀ (fun _ ↦ z₁)))
        ((z₁ + z₁) / 2) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro heq
    apply hz₁
    linear_combination -heq
  · rw [residue_loopTwoTestIntegrand_truePole hz₁]
    exact one_div_ne_zero hz₁

/-- Full sequential loop residue evaluation of `loopTwoTestIntegrand` ($-1/2 + 1 = 1/2$). -/
theorem seqLoopResidue_loopTwoTestIntegrand :
    seqLoopResidue 2 loopTwoTestIntegrand = 1 / 2 := by
  simp only [seqLoopResidue_add_two, seqLoopStep_succ_false, seqLoopStep_zero,
    Nat.zero_add, Nat.cast_one, one_mul]
  have hzero : (fun z₁ : ℂ ↦ TauCeti.Contour.residue
      (fun z₀ ↦ loopTwoTestIntegrand (Fin.cons z₀ (fun _ ↦ z₁))) 0) =ᶠ[𝓝[≠] 0]
      fun z₁ ↦ (-1 / 2 : ℂ) * (z₁ - 0)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
    have hz₁' : z₁ ≠ 0 := hz₁
    have heq : (fun z₀ ↦ loopTwoTestIntegrand (Fin.cons z₀ (fun _ ↦ z₁))) =
        fun z₀ ↦ ((z₀ + z₁) / (z₁ * (2 * z₀ - z₁ - z₁))) / z₀ := by
      funext z₀
      simp only [loopTwoTestIntegrand, Fin.cons_zero, Fin.cons_one]
      rw [div_div]; congr 1; ring
    have hsub : 2 * (0 : ℂ) - z₁ - z₁ = -2 * z₁ := by ring
    have hden0 : z₁ * (2 * (0 : ℂ) - z₁ - z₁) ≠ 0 := by
      rw [hsub]; exact mul_ne_zero hz₁' (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hz₁')
    have hg : AnalyticAt ℂ (fun z₀ ↦ (z₀ + z₁) / (z₁ * (2 * z₀ - z₁ - z₁))) 0 :=
      (analyticAt_id.add analyticAt_const).div (by fun_prop) hden0
    have h0res := TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg
      (h := fun z₀ : ℂ ↦ z₀) analyticAt_id rfl (by simp)
    rw [heq, h0res, hsub]
    simp only [deriv_id'', div_one, zero_add, sub_zero, inv_eq_one_div]
    field_simp [hz₁']
  have hprop : (fun z₁ : ℂ ↦ TauCeti.Contour.residue
      (fun z₀ ↦ loopTwoTestIntegrand (Fin.cons z₀ (fun _ ↦ z₁)))
        ((z₁ + z₁) / ((0 + 2 : ℕ) : ℂ))) =ᶠ[𝓝[≠] 0]
      fun z₁ ↦ (1 : ℂ) * (z₁ - 0)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
    have h2 : ((0 + 2 : ℕ) : ℂ) = 2 := by norm_num
    rw [h2, residue_loopTwoTestIntegrand_truePole hz₁]; simp [one_div]
  rw [TauCeti.Contour.residue_congr_nhdsNE hzero, TauCeti.Contour.residue_congr_nhdsNE hprop,
    TauCeti.Contour.residue_const_mul_sub_inv, TauCeti.Contour.residue_const_mul_sub_inv]
  norm_num

/-- Degree-$3$ chain step-$2$ reduced propagator $2 z_2 - z_2 / 2 - z_3$ after $z_1 = z_2 / 2$. -/
def chainStepTwoPropagator (z₂ z₃ : ℂ) : ℂ := 2 * z₂ - z₂ / 2 - z₃

theorem chainStepTwoPropagator_def (z₂ z₃ : ℂ) :
    chainStepTwoPropagator z₂ z₃ = 2 * z₂ - z₂ / 2 - z₃ := rfl

/-- At $z_2 = \frac{2}{3} z_3$ (solving $z_2 = (z_3 + z_2 / 2) / 2$), `chainStepTwoPropagator`
vanishes, whereas at $z_2 = \frac{2}{5} z_3$ (solving $z_2 = (z_3 - z_2 / 2) / 2$) it equals
$-\frac{2}{5} z_3 \ne 0$ for $z_3 \ne 0$. -/
theorem chainStepTwoPropagator_printed_ne_zero {z₃ : ℂ} (hz₃ : z₃ ≠ 0) :
    chainStepTwoPropagator ((2 / 3 : ℂ) * z₃) z₃ = 0 ∧
      chainStepTwoPropagator ((2 / 5 : ℂ) * z₃) z₃ ≠ 0 := by
  refine ⟨by rw [chainStepTwoPropagator]; ring, ?_⟩
  have hval : chainStepTwoPropagator ((2 / 5 : ℂ) * z₃) z₃ = -(2 / 5 : ℂ) * z₃ := by
    rw [chainStepTwoPropagator]; ring
  rw [hval]
  exact mul_ne_zero (by norm_num) hz₃

end SequentialResidues

/-! ### 4. Complex Scaling Homogeneity and Vanishing Theorems -/

section Homogeneity

/-- Complex scaling homogeneity of integer degree $\Delta \in \mathbb{Z}$ on
$(\mathbb{C}^\times)$-orbits: $F(c z) = c^\Delta F(z)$ for all $c \ne 0$. -/
def IsComplexHomogeneous {n : ℕ} (Δ : ℤ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ c : ℂ, c ≠ 0 → ∀ z : Fin n → ℂ, F (fun i ↦ c * z i) = c ^ Δ * F z

theorem isComplexHomogeneous_def {n : ℕ} (Δ : ℤ) (F : (Fin n → ℂ) → ℂ) :
    IsComplexHomogeneous Δ F ↔
      ∀ c : ℂ, c ≠ 0 → ∀ z : Fin n → ℂ, F (fun i ↦ c * z i) = c ^ Δ * F z := Iff.rfl

/-- Parameterized complex scaling homogeneity of joint degree $\Delta \in \mathbb{Z}$ with respect
to `scale : ℂ → α → α`. -/
def IsParamComplexHomogeneous {α : Type*} (scale : ℂ → α → α) {L : ℕ} (Δ : ℤ)
    (F : α → (Fin L → ℂ) → ℂ) : Prop :=
  ∀ c : ℂ, c ≠ 0 → ∀ (u : α) (z : Fin L → ℂ),
    F (scale c u) (fun i ↦ c * z i) = c ^ Δ * F u z

theorem isParamComplexHomogeneous_def {α : Type*} (scale : ℂ → α → α) {L : ℕ} (Δ : ℤ)
    (F : α → (Fin L → ℂ) → ℂ) :
    IsParamComplexHomogeneous scale Δ F ↔
      ∀ c : ℂ, c ≠ 0 → ∀ (u : α) (z : Fin L → ℂ),
        F (scale c u) (fun i ↦ c * z i) = c ^ Δ * F u z := Iff.rfl

theorem IsComplexHomogeneous.const {n : ℕ} (a : ℂ) :
    IsComplexHomogeneous (n := n) 0 (fun _ ↦ a) := fun _ _ _ ↦ by simp

theorem IsComplexHomogeneous.coord {n : ℕ} (i : Fin n) :
    IsComplexHomogeneous 1 (fun z : Fin n → ℂ ↦ z i) := fun _ _ _ ↦ by simp

theorem IsComplexHomogeneous.const_mul {n : ℕ} {Δ : ℤ} {F : (Fin n → ℂ) → ℂ} (a : ℂ)
    (hF : IsComplexHomogeneous Δ F) : IsComplexHomogeneous Δ (fun z ↦ a * F z) := by
  intro c hc z; dsimp only; rw [hF c hc z]; ring

theorem IsComplexHomogeneous.add {n : ℕ} {Δ : ℤ} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsComplexHomogeneous Δ F) (hG : IsComplexHomogeneous Δ G) :
    IsComplexHomogeneous Δ (fun z ↦ F z + G z) := by
  intro c hc z; dsimp only; rw [hF c hc z, hG c hc z, mul_add]

theorem IsComplexHomogeneous.sub {n : ℕ} {Δ : ℤ} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsComplexHomogeneous Δ F) (hG : IsComplexHomogeneous Δ G) :
    IsComplexHomogeneous Δ (fun z ↦ F z - G z) := by
  intro c hc z; dsimp only; rw [hF c hc z, hG c hc z, mul_sub]

theorem IsComplexHomogeneous.sum {ι : Type*} (s : Finset ι) {n : ℕ} {Δ : ℤ}
    {F : ι → (Fin n → ℂ) → ℂ} (hF : ∀ i ∈ s, IsComplexHomogeneous Δ (F i)) :
    IsComplexHomogeneous Δ (fun z ↦ ∑ i ∈ s, F i z) := fun c hc z ↦ by
  dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hF i hi c hc z

theorem IsComplexHomogeneous.mul {n : ℕ} {Δ₁ Δ₂ : ℤ} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsComplexHomogeneous Δ₁ F) (hG : IsComplexHomogeneous Δ₂ G) :
    IsComplexHomogeneous (Δ₁ + Δ₂) (fun z ↦ F z * G z) := by
  intro c hc z; dsimp only; rw [hF c hc z, hG c hc z, zpow_add₀ hc]; ring

theorem IsComplexHomogeneous.div {n : ℕ} {Δ₁ Δ₂ : ℤ} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsComplexHomogeneous Δ₁ F) (hG : IsComplexHomogeneous Δ₂ G) :
    IsComplexHomogeneous (Δ₁ - Δ₂) (fun z ↦ F z / G z) := by
  intro c hc z; dsimp only; rw [hF c hc z, hG c hc z, zpow_sub₀ hc]
  field_simp [zpow_ne_zero _ hc]

theorem IsComplexHomogeneous.pow {n : ℕ} {Δ : ℤ} {F : (Fin n → ℂ) → ℂ}
    (hF : IsComplexHomogeneous Δ F) (k : ℕ) :
    IsComplexHomogeneous ((k : ℤ) * Δ) (fun z ↦ F z ^ k) := by
  intro c hc z; dsimp only; rw [hF c hc z, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm Δ (k : ℤ)]

theorem IsComplexHomogeneous.prod {ι : Type*} (s : Finset ι) {n : ℕ} {Δ : ι → ℤ}
    {F : ι → (Fin n → ℂ) → ℂ} (hF : ∀ i ∈ s, IsComplexHomogeneous (Δ i) (F i)) :
    IsComplexHomogeneous (∑ i ∈ s, Δ i) (fun z ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsComplexHomogeneous.const (n := n) 1
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem IsComplexHomogeneous.polyE {n : ℕ} (k : ℕ) {f g : (Fin n → ℂ) → ℂ}
    (hf : IsComplexHomogeneous 1 f) (hg : IsComplexHomogeneous 1 g) :
    IsComplexHomogeneous ((k : ℤ) + 1) (fun z ↦ Papers.arxiv_2504_14273.polyE k (f z) (g z)) := by
  intro c hc z; dsimp only; rw [hf c hc z, hg c hc z]; simp only [zpow_one]
  rw [polyE_smul, ← zpow_natCast]; push_cast; rfl

theorem IsComplexHomogeneous.polyW {n : ℕ} (p : ℕ) {f g : (Fin n → ℂ) → ℂ}
    (hf : IsComplexHomogeneous 1 f) (hg : IsComplexHomogeneous 1 g) :
    IsComplexHomogeneous ((p : ℤ) - 1) (fun z ↦ Papers.arxiv_2504_14273.polyW p (f z) (g z)) := by
  intro c hc z; dsimp only; rw [hf c hc z, hg c hc z]; simp only [zpow_one]
  exact polyW_smul_zpow p c (f z) (g z)

theorem IsComplexHomogeneous.polyQ {n N : ℕ} (a : Fin N → ℕ) {f g : (Fin n → ℂ) → ℂ}
    (hf : IsComplexHomogeneous 1 f) (hg : IsComplexHomogeneous 1 g) :
    IsComplexHomogeneous (∑ i : Fin N, ((a i - 1 : ℕ) : ℤ))
      (fun z ↦ Papers.arxiv_2504_14273.polyQ a (f z) (g z)) := by
  intro c hc z; dsimp only; rw [hf c hc z, hg c hc z]; simp only [zpow_one]
  rw [polyQ_smul, ← zpow_natCast]; push_cast; rfl

private lemma residue_scale_at_mul (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (p : ℂ) :
    TauCeti.Contour.residue f (c * p) =
      c * TauCeti.Contour.residue (fun z ↦ f (c * z)) p := by
  rw [TauCeti.Contour.residue_comp_const_mul, mul_inv_cancel_left₀ hc]

/-- **Parameterized residue degree-shift rule along a linear pole.** -/
theorem IsParamComplexHomogeneous.residue_linearPole {α : Type*} {scale : ℂ → α → α}
    {n : ℕ} {Δ : ℤ} {G : α → (Fin (n + 1) → ℂ) → ℂ}
    (hG : IsParamComplexHomogeneous scale Δ G)
    {L : α → (Fin n → ℂ) → ℂ}
    (hL : ∀ c : ℂ, c ≠ 0 → ∀ (u : α) (zs : Fin n → ℂ),
      L (scale c u) (fun i ↦ c * zs i) = c * L u zs) :
    IsParamComplexHomogeneous scale (Δ + 1)
      (fun u zs ↦ TauCeti.Contour.residue (fun z₀ ↦ G u (Fin.cons z₀ zs)) (L u zs)) := by
  intro c hc u zs
  dsimp only
  rw [hL c hc u zs, residue_scale_at_mul _ hc]
  have hfun : (fun z₀ : ℂ ↦ G (scale c u) (Fin.cons (c * z₀) (fun i ↦ c * zs i))) =
      fun z₀ ↦ c ^ Δ * G u (Fin.cons z₀ zs) := by
    funext z₀
    have hcons : (Fin.cons (c * z₀) (fun i ↦ c * zs i) : Fin (n + 1) → ℂ) =
        fun j : Fin (n + 1) ↦ c * (Fin.cons z₀ zs : Fin (n + 1) → ℂ) j := by
      funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [hcons, hG c hc u (Fin.cons z₀ zs)]
  rw [hfun, TauCeti.Contour.residue_const_mul, ← mul_assoc, mul_comm c (c ^ Δ), ← zpow_add_one₀ hc]

/-- **Residue degree-shift rule along a linear pole.** -/
theorem IsComplexHomogeneous.residue_linearPole {n : ℕ} {Δ : ℤ}
    {G : (Fin (n + 1) → ℂ) → ℂ} (hG : IsComplexHomogeneous Δ G)
    {L : (Fin n → ℂ) → ℂ} (hL : ∀ (c : ℂ) (zs : Fin n → ℂ), L (fun i ↦ c * zs i) = c * L zs) :
    IsComplexHomogeneous (Δ + 1)
      (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ G (Fin.cons z₀ zs)) (L zs)) := by
  have hparam : IsParamComplexHomogeneous (fun _ (_ : Unit) ↦ ()) Δ (fun _ ↦ G) :=
    fun c hc _ z ↦ hG c hc z
  have hres := hparam.residue_linearPole (L := fun _ ↦ L) (fun c _ _ zs ↦ hL c zs)
  exact fun c hc zs ↦ hres c hc () zs

private lemma two_zpow_ne_one_of_ne_zero {K : ℤ} (hK : K ≠ 0) : (2 : ℂ) ^ K ≠ 1 := by
  intro h1
  have hnorm : ‖(2 : ℂ) ^ K‖ = 1 := by rw [h1, norm_one]
  rw [norm_zpow, Complex.norm_ofNat] at hnorm
  rcases lt_trichotomy K 0 with hlt | rfl | hgt
  · linarith [zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hlt]
  · exact hK rfl
  · linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 2) hgt]

private lemma eq_zero_of_smul_zpow_self {K : ℤ} {v : ℂ} (hK : K ≠ 0)
    (hv : v = (2 : ℂ) ^ K * v) : v = 0 := by
  have hsub : ((2 : ℂ) ^ K - 1) * v = 0 := by linear_combination -hv
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (two_zpow_ne_one_of_ne_zero hK))

/-- On $0$ variables (`Fin 0 → ℂ`), any function homogeneous of nonzero degree $K \ne 0$
vanishes. -/
theorem eq_zero_of_isComplexHomogeneous_fin0 {K : ℤ} {F : (Fin 0 → ℂ) → ℂ}
    (hF : IsComplexHomogeneous K F) (hK : K ≠ 0) : F Fin.elim0 = 0 := by
  have hscale : (fun i : Fin 0 ↦ (2 : ℂ) * Fin.elim0 i) = Fin.elim0 := funext fun i ↦ i.elim0
  have hv := hF 2 two_ne_zero Fin.elim0
  rw [hscale] at hv
  exact eq_zero_of_smul_zpow_self hK hv

/-- **Parameterized degree shift of `seqChainResidue`.** -/
theorem IsParamComplexHomogeneous.seqChainResidue {α : Type*} {scale : ℂ → α → α} :
    ∀ (L r : ℕ) {Δ : ℤ} {F : α → (Fin L → ℂ) → ℂ},
      IsParamComplexHomogeneous scale Δ F →
      ∀ (c : ℂ), c ≠ 0 → ∀ u : α,
        Papers.arxiv_2504_14273.seqChainResidue L r (F (scale c u)) =
          c ^ (Δ + (L : ℤ)) * Papers.arxiv_2504_14273.seqChainResidue L r (F u)
  | 0, _, _, F, hF, c, hc, u => by
      simp only [seqChainResidue_zero, Nat.cast_zero, add_zero]
      have hscale : (fun i : Fin 0 ↦ c * Fin.elim0 i) = Fin.elim0 := funext fun i ↦ i.elim0
      have h := hF c hc u Fin.elim0
      rwa [hscale] at h
  | 1, _, Δ, F, hF, c, hc, u => by
      simp only [seqChainResidue_one, Nat.cast_one]
      have h0 : (0 : ℂ) = c * 0 := by ring
      conv_lhs => rw [h0, residue_scale_at_mul _ hc]
      have hfun : (fun z : ℂ ↦ F (scale c u) (fun _ ↦ c * z)) =
          fun z ↦ c ^ Δ * F u (fun _ ↦ z) := funext fun z ↦ hF c hc u (fun _ ↦ z)
      rw [hfun, TauCeti.Contour.residue_const_mul, ← mul_assoc,
        mul_comm c (c ^ Δ), ← zpow_add_one₀ hc]
  | m + 2, r, Δ, F, hF, c, hc, u => by
      simp only [seqChainResidue_add_two]
      have hG₁ : IsParamComplexHomogeneous scale (Δ + 1)
          (fun u zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F u (Fin.cons z₀ zs)) 0) :=
        hF.residue_linearPole fun _ _ _ _ ↦ by ring
      have hG₂ : IsParamComplexHomogeneous scale (Δ + 1)
          (fun u zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F u (Fin.cons z₀ zs))
            ((((r : ℂ) + 1) / ((r : ℂ) + 2)) * zs 0)) :=
        hF.residue_linearPole fun _ _ _ _ ↦ by ring
      rw [hG₁.seqChainResidue (m + 1) 0 c hc u, hG₂.seqChainResidue (m + 1) (r + 1) c hc u,
        ← mul_add]
      congr 2; push_cast; ring

/-- **Chain sequential residue vanishing theorem.** -/
theorem IsComplexHomogeneous.seqChainResidue_eq_zero {L : ℕ} (r : ℕ) {Δ : ℤ}
    {F : (Fin L → ℂ) → ℂ} (hF : IsComplexHomogeneous Δ F) (hΔ : Δ + (L : ℤ) ≠ 0) :
    seqChainResidue L r F = 0 := by
  have hparam : IsParamComplexHomogeneous (fun _ (_ : Unit) ↦ ()) Δ (fun _ ↦ F) :=
    fun c hc _ z ↦ hF c hc z
  exact eq_zero_of_smul_zpow_self hΔ (hparam.seqChainResidue L r 2 two_ne_zero ())

/-- **Parameterized degree shift of `seqArmsResidue` by `dims.sum`.** -/
theorem seqArmsResidue_smul_param {α : Type*} (scale : ℂ → α → α) :
    ∀ (dims : List ℕ) {Δ : ℤ} (F : α → ArmVars dims → ℂ),
      (∀ c : ℂ, c ≠ 0 → ∀ (u : α) (zs : ArmVars dims),
        F (scale c u) (fun i j ↦ c * zs i j) = c ^ Δ * F u zs) →
      ∀ (c : ℂ), c ≠ 0 → ∀ u : α,
        seqArmsResidue dims (F (scale c u)) =
          c ^ (Δ + (dims.sum : ℤ)) * seqArmsResidue dims (F u)
  | [], _, F, hF, c, hc, u => by
      simp only [seqArmsResidue_nil, List.sum_nil, Nat.cast_zero, add_zero]
      have hnil : (fun i j ↦ c * armVarsNil i j) = armVarsNil := funext fun i ↦ i.elim0
      have h := hF c hc u armVarsNil
      rwa [hnil] at h
  | d :: ds, Δ, F, hF, c, hc, u => by
      simp only [seqArmsResidue_cons, List.sum_cons]
      let scalePair : ℂ → α × ArmVars ds → α × ArmVars ds :=
        fun c p ↦ (scale c p.1, fun i j ↦ c * p.2 i j)
      have hHead : IsParamComplexHomogeneous scalePair Δ
          (fun p z₀ ↦ F p.1 (armVarsCons z₀ p.2)) := by
        intro c' hc' p z₀
        dsimp only
        have hcons : armVarsCons (fun j ↦ c' * z₀ j) (fun i j ↦ c' * p.2 i j) =
            fun i j ↦ c' * armVarsCons z₀ p.2 i j := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcons, hF c' hc' p.1 (armVarsCons z₀ p.2)]
      let G : α → ArmVars ds → ℂ :=
        fun u' zs ↦ seqChainResidue d 0 (fun z₀ ↦ F u' (armVarsCons z₀ zs))
      have hTail : ∀ c' : ℂ, c' ≠ 0 → ∀ (u' : α) (zs : ArmVars ds),
          G (scale c' u') (fun i j ↦ c' * zs i j) = c' ^ (Δ + (d : ℤ)) * G u' zs :=
        fun c' hc' u' zs ↦ hHead.seqChainResidue d 0 c' hc' (u', zs)
      change seqArmsResidue ds (G (scale c u)) =
        c ^ (Δ + ↑(d + ds.sum)) * seqArmsResidue ds (G u)
      rw [seqArmsResidue_smul_param scale ds G hTail c hc u]
      congr 2; push_cast; ring

/-- **Stepwise loop residue vanishing theorem.** -/
theorem IsComplexHomogeneous.seqLoopStep_eq_zero :
    ∀ {rem : ℕ} (step : ℕ) (hasZero : Bool) (r : ℕ) {Δ : ℤ} {F : (Fin (rem + 1) → ℂ) → ℂ},
      IsComplexHomogeneous Δ F → Δ + ((rem + 1 : ℕ) : ℤ) ≠ 0 →
      seqLoopStep rem step hasZero r F = 0
  | 0, _, _, _, _, _, hF, hΔ => by
      rw [seqLoopStep_zero]
      exact hF.seqChainResidue_eq_zero (L := 1) 0 (by simpa using hΔ)
  | m + 1, step, false, r, Δ, F, hF, hΔ => by
      rw [seqLoopStep_succ_false]
      have hG₁ := hF.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
      have hG₂ := hF.residue_linearPole
        (L := fun zs ↦ (zs (Fin.last m) + ((step + 1 : ℕ) : ℂ) * zs 0) / ((step + 2 : ℕ) : ℂ))
        fun _ _ ↦ by ring
      have hΔ' : (Δ + 1) + ((m + 1 : ℕ) : ℤ) ≠ 0 := by
        intro h0; apply hΔ; push_cast at h0 ⊢; omega
      rw [hG₁.seqLoopStep_eq_zero (step + 1) true 0 hΔ',
        hG₂.seqLoopStep_eq_zero (step + 1) false (r + 1) hΔ', add_zero]
  | m + 1, step, true, r, Δ, F, hF, hΔ => by
      rw [seqLoopStep_succ_true]
      have hG₁ := hF.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
      have hG₂ := hF.residue_linearPole
        (L := fun zs ↦ (((r + 1 : ℕ) : ℂ) / ((r + 2 : ℕ) : ℂ)) * zs 0) fun _ _ ↦ by ring
      have hΔ' : (Δ + 1) + ((m + 1 : ℕ) : ℤ) ≠ 0 := by
        intro h0; apply hΔ; push_cast at h0 ⊢; omega
      rw [hG₁.seqLoopStep_eq_zero (step + 1) true 0 hΔ',
        hG₂.seqLoopStep_eq_zero (step + 1) true (r + 1) hΔ', add_zero]

/-- **Loop sequential residue vanishing theorem.** -/
theorem IsComplexHomogeneous.seqLoopResidue_eq_zero {d : ℕ} {Δ : ℤ}
    {F : (Fin d → ℂ) → ℂ} (hF : IsComplexHomogeneous Δ F) (hΔ : Δ + (d : ℤ) ≠ 0) :
    seqLoopResidue d F = 0 := by
  rcases d with _ | _ | m
  · rfl
  · rfl
  · exact hF.seqLoopStep_eq_zero 0 false 0 hΔ

/-- **Residue at $0$ of a degree-$(-1)$ homogeneous function**: if $g(c) = c^{-1} g(1)$ for all
$c \ne 0$, then $\mathrm{Res}_{z = 0}\,g(z) = g(1)$. -/
theorem residue_zero_of_homog_neg_one {g : ℂ → ℂ}
    (hg : ∀ c : ℂ, c ≠ 0 → g c = c⁻¹ * g 1) :
    TauCeti.Contour.residue g 0 = g 1 := by
  have heq : g =ᶠ[𝓝[≠] 0] fun z ↦ g 1 * (z - 0)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hg z hz, sub_zero, mul_comm]
  rw [TauCeti.Contour.residue_congr_nhdsNE heq, TauCeti.Contour.residue_const_mul_sub_inv]

end Homogeneity

end

end Papers.arxiv_2504_14273
