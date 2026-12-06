module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha Jarali, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Some more constructions of $n-$cycle permutation polynomials",
   arXiv:2506.21936v1, https://arxiv.org/abs/2506.21936. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21936.Preliminary
public import Papers.arxiv_2506_21936.LinearizedCycles
public import Papers.arxiv_2506_21936.MonomialAndTraceCycles
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Papers.arxiv_2506_21936.BooleanAndBinomialCycles
import Papers.arxiv_2506_21936.LinearBinomialCycles
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2506.21936v1`)

This module provides explicit, self-contained finite-field counterexamples on `GaloisField` and
`ZMod` for the source discrepancies documented in `README.md#formalization-notes`, together
with concrete non-degenerate witnesses establishing joint satisfiability of the repaired main
theorems:

1. **Dickson determinant cofactor expansion (`dicksonDet_erratum_doubleCount_gf9`,
   `dicksonDet_erratum_baseTwo_gf9`)**: counterexamples over $\mathbb{F}_9$ (`GaloisField 3 2`)
   refuting the lower summation limit $i = 0$ (which double-counts $a_0 \bar{a}_0$) and base $2$
   instead of $q$ in Eq. (2).
2. **Linearized $n$-cycle summation index (`linearizedCycle_erratum_sum_gf8`)**: counterexample over
   $\mathbb{F}_8$ (`GaloisField 2 3`) refuting the bound-variable sum
   $\det(D_L) \sum_{j=0}^{m-1} c^{(n-1)}_j$ in Eq. (13) (complementing the wrap-around index and
   two-term counterexamples in `LinearizedCycles.lean`).
3. **Zero-degree monomial edge case (`monomialCycle_erratum_zero_deg_gf2`)**: counterexample over
   $\mathbb{F}_2$ (`ZMod 2`) showing that $0^n \equiv 1 \pmod{2 - 1}$ holds while $X^0 = 1$ is
   not a permutation polynomial.
4. **Trace-perturbed linearized upper summation bound (`traceCycle_erratum_upperBound_gf9`)**:
   counterexample over $\mathbb{F}_9 / \mathbb{F}_3$ with $n = 3$ and $m = 2$ showing that the
   upper limit $m - 1$ instead of $n - 1$ in Eq. (27) fails to characterize $3$-cycles.
5. **Non-trivial Boolean and trace-kernel witnesses (`exists_boolCycle_nontrivial_gf16`,
   `exists_traceKernelInvolution_nontrivial_gf16`)**: concrete non-constant Boolean $4$-cycles and
   trace-kernel involutions over $\mathbb{F}_{16}$.
6. **Quadruple and quintuple Boolean binomials (`exists_quadruple_bool_nontrivial_gf16`,
   `exists_quintuple_bool_nontrivial_gf32`)**: non-constant Boolean quadruple ($d = 4$ over
   $\mathbb{F}_{16}$) and quintuple ($d = 4$ over $\mathbb{F}_{32}$) permutation polynomials
   exhibiting the missing binomial coefficients, summation-bound / negative-exponent issues, and
   unquantified constant sums.
7. **Triple-cycle linear binomials (`linearBinomial_erratum_eq524_gf8`,
   `linearBinomial_part2_i0_nontrivial_gf64`, `linearBinomial_part2_twoThirds_gf64`,
   `linearBinomial_part3_jPos_gf64`, `linearBinomial_half_nontrivial_gf16`)**: concrete witnesses
   over $\mathbb{F}_8$, $\mathbb{F}_{16}$, and $\mathbb{F}_{64}$ refuting Eq. (56), the
   $a^2 b = 0$ equation at $i = 0$, the omission of $j - i = 2 m / 3$, the $i = j + k$ and
   $j = 0$ restrictions for $m = 2 k$, and the inverted subfield condition $a, b \in F_{2^k}$.

## Main declarations

- `Papers.arxiv_2506_21936.dicksonDet_erratum_doubleCount_gf9`,
  `Papers.arxiv_2506_21936.dicksonDet_erratum_baseTwo_gf9`
- `Papers.arxiv_2506_21936.linearizedCycle_erratum_sum_gf8`
- `Papers.arxiv_2506_21936.monomialCycle_erratum_zero_deg_gf2`
- `Papers.arxiv_2506_21936.traceCycle_erratum_upperBound_gf9`
- `Papers.arxiv_2506_21936.exists_boolCycle_nontrivial_gf16`,
  `Papers.arxiv_2506_21936.exists_traceKernelInvolution_nontrivial_gf16`
- `Papers.arxiv_2506_21936.exists_quadruple_bool_nontrivial_gf16`,
  `Papers.arxiv_2506_21936.exists_quintuple_bool_nontrivial_gf32`
- `Papers.arxiv_2506_21936.linearBinomial_erratum_eq524_gf8`,
  `Papers.arxiv_2506_21936.linearBinomial_part2_i0_nontrivial_gf64`,
  `Papers.arxiv_2506_21936.linearBinomial_part2_twoThirds_gf64`,
  `Papers.arxiv_2506_21936.linearBinomial_part3_jPos_gf64`,
  `Papers.arxiv_2506_21936.linearBinomial_half_nontrivial_gf16`

## Source correspondence

- `archive_format.tex` (`arXiv:2506.21936v1`):
  - Theorem 2.1 Eq. (2): `dicksonDet_erratum_doubleCount_gf9`,
    `dicksonDet_erratum_baseTwo_gf9`.
  - Theorem 3.1 Eq. (13): `linearizedCycle_erratum_sum_gf8`.
  - Lemma 3.1: `monomialCycle_erratum_zero_deg_gf2`.
  - Corollary 3.1 Eq. (27): `traceCycle_erratum_upperBound_gf9`.
  - Theorem 3.2 & Proposition 4.1: `exists_boolCycle_nontrivial_gf16`,
    `exists_traceKernelInvolution_nontrivial_gf16`.
  - Propositions 4.2 & 4.3: `exists_quadruple_bool_nontrivial_gf16`,
    `exists_quintuple_bool_nontrivial_gf32`.
  - Theorem 4.1 & Corollary 4.1: `linearBinomial_erratum_eq524_gf8`,
    `linearBinomial_part2_i0_nontrivial_gf64`, `linearBinomial_part2_twoThirds_gf64`,
    `linearBinomial_part3_jPos_gf64`, `linearBinomial_half_nontrivial_gf16`.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2506_21936

/-! ### 1. Dickson Determinant and Linearized Cycle Counterexamples -/

section DicksonAndLinearized

/-- Counterexample over $\mathbb{F}_9$ (`GaloisField 3 2`, $q = 3, m = 2$) showing that starting
the cofactor sum at $i = 0$ in the Dickson determinant formula double-counts $a_0 \bar{a}_0$:
for $a_0 = 1, a_1 = 0$, $\det(D_L) = 1$, whereas
$a_0 \bar{a}_0 + \sum_{i=0}^{1} a_{(2 - i) \bmod 2}^{2^i} \bar{a}_i = 2 \neq 1$. -/
theorem dicksonDet_erratum_doubleCount_gf9 :
    let a : Fin 2 → GaloisField 3 2 := fun i ↦ if i.1 = 0 then 1 else 0
    (dicksonMatrix 3 a).det ≠
      a 0 * dicksonCofactor 3 a 0 +
        ∑ i : Fin 2, a ⟨(2 - i.1) % 2, by omega⟩ ^ 2 ^ i.1 * dicksonCofactor 3 a i := by
  intro a
  have hdet : (dicksonMatrix 3 a).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [a]
  have hcof0 : dicksonCofactor 3 a 0 = 1 := by
    rw [dicksonCofactor_eq_det_updateRow, Matrix.det_fin_two]
    simp [a]
  have hcof1 : dicksonCofactor 3 a 1 = 0 := by
    rw [dicksonCofactor_eq_det_updateRow, Matrix.det_fin_two]
    simp [a]
  rw [hdet, Fin.sum_univ_two, hcof0, hcof1]
  simp only [a, Fin.val_zero, ↓reduceIte, Nat.sub_zero, Nat.mod_self, pow_zero, pow_one, mul_one,
    Fin.val_one, one_ne_zero, Nat.reduceSub, Nat.mod_succ, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]
  have h12 : (1 : GaloisField 3 2) ≠ 1 + 1 := fun h ↦ by
    have h0 : (1 : GaloisField 3 2) = 0 := by
      have hsub := congrArg (· - (1 : GaloisField 3 2)) h
      simpa using hsub.symm
    exact one_ne_zero h0
  exact h12

/-- Counterexample over $\mathbb{F}_9$ (`GaloisField 3 2`, $q = 3, m = 2$) showing that the
Dickson determinant cofactor expansion requires base $q = 3$ rather than base $2$: for
$a_0 = 0$ and $a_1 = \alpha \in \mathbb{F}_9^\times$ of order $8$, $\det(D_L) = -\alpha^4$,
whereas $a_0 \bar{a}_0 + \sum_{i=1}^{1} a_{2 - i}^{2^i} \bar{a}_i = -\alpha^3 \neq -\alpha^4$. -/
theorem dicksonDet_erratum_baseTwo_gf9 :
    ∃ a : Fin 2 → GaloisField 3 2,
      (dicksonMatrix 3 a).det ≠
        a 0 * dicksonCofactor 3 a 0 +
          a 1 ^ 2 ^ 1 * dicksonCofactor 3 a 1 := by
  let _ := Fintype.ofFinite (GaloisField 3 2)ˣ
  have hcard : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  have hcard_u : Nat.card (GaloisField 3 2)ˣ = 8 := by
    rw [Nat.card_units, hcard]
    decide
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  have hord : orderOf u = 8 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  let α : GaloisField 3 2 := (u : (GaloisField 3 2)ˣ)
  have hα_ne : α ≠ 0 := Units.ne_zero u
  have hα_ne1 : α ≠ 1 := fun h1 ↦ by
    have hdvd : 8 ∣ 1 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [α] using h1))
    revert hdvd; decide
  refine ⟨fun i ↦ if i.1 = 0 then 0 else α, ?_⟩
  have hdet : (dicksonMatrix 3 (fun i : Fin 2 ↦ if i.1 = 0 then 0 else α)).det = - α ^ 4 := by
    rw [Matrix.det_fin_two]
    simp only [dicksonMatrix_apply, Fin.val_zero, Nat.sub_zero, Nat.mod_self,
      ↓reduceIte, pow_zero, pow_one, Fin.val_one, one_ne_zero, Nat.reduceSub,
      Nat.mod_succ, Nat.reduceAdd, Nat.reduceMod]
    ring
  have hcof1 : dicksonCofactor 3 (fun i : Fin 2 ↦ if i.1 = 0 then 0 else α) 1 = - α := by
    rw [dicksonCofactor_eq_det_updateRow, Matrix.det_fin_two]
    simp
  rw [hdet, hcof1]
  simp only [Fin.val_zero, ↓reduceIte, zero_mul, Fin.val_one, one_ne_zero, pow_one, zero_add]
  intro heq
  have heq' : α ^ 4 = α ^ 3 := by
    calc α ^ 4 = -(-α ^ 4) := (neg_neg _).symm
      _ = -(α ^ 2 * -α) := by rw [heq]
      _ = α ^ 3 := by ring
  have h1 : α = 1 := by
    calc α = (α * α ^ 3) * (α ^ 3)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hα_ne), mul_one]
      _ = α ^ 4 * (α ^ 3)⁻¹ := by ring
      _ = α ^ 3 * (α ^ 3)⁻¹ := by rw [heq']
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hα_ne)
  exact hα_ne1 h1

/-- Counterexample over $\mathbb{F}_8$ (`GaloisField 2 3`, $m = 3, n = 3$) showing that
`dicksonCofactor 2 a k` cannot be equated to
`(dicksonMatrix 2 a).det * ∑ j : Fin 3, iterLinearizedCoeff hm a 2 j`: for $L(x) = x^2$,
$\bar{a}_0 = 0$ whereas $\det(D_L) \sum_{j=0}^{2} c^{(2)}_j = \det(D_L) \neq 0$. -/
theorem linearizedCycle_erratum_sum_gf8 :
    let hm : 0 < 3 := by decide
    let a : Fin 3 → GaloisField 2 3 := twoTermCoeff (le_refl 3) 0 1
    IsCyclePermPoly (linearizedPoly 2 a) 3 ∧
      (dicksonMatrix 2 a).det ≠ 0 ∧
      dicksonCofactor 2 a 0 ≠
        (dicksonMatrix 2 a).det * ∑ j : Fin 3, iterLinearizedCoeff hm a 2 j := by
  intro hm a
  have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  obtain ⟨hcycle, hdet⟩ := frobenius_gf8_isCyclePermPoly_three
  have hcof := ((wuLiu_isCyclePermPoly_iff hm (by decide) hcard a).mp hcycle).2
  have hcof0 : dicksonCofactor 2 a 0 = 0 := by
    have h0 := hcof 0
    rw [iterLinearizedCoeff_two, Fin.sum_univ_three] at h0
    simpa [a] using h0
  have hsum : (∑ j : Fin 3, iterLinearizedCoeff hm a 2 j) = 1 := by
    rw [Fin.sum_univ_three]
    have h0 : iterLinearizedCoeff hm a 2 0 = 0 := by
      rw [iterLinearizedCoeff_two, Fin.sum_univ_three]
      simp [a]
    have h1 : iterLinearizedCoeff hm a 2 1 = 0 := by
      rw [iterLinearizedCoeff_two, Fin.sum_univ_three]
      simp [a]
    have h2 : iterLinearizedCoeff hm a 2 2 = 1 := by
      rw [iterLinearizedCoeff_two, Fin.sum_univ_three]
      simp [a]
    rw [h0, h1, h2, zero_add, zero_add]
  refine ⟨hcycle, hdet, ?_⟩
  rw [hcof0, hsum, mul_one]
  exact hdet.symm

end DicksonAndLinearized

/-! ### 2. Monomial and Trace-Perturbed Linearized Counterexamples -/

section MonomialAndTrace

/-- Counterexample over $\mathbb{F}_2$ (`ZMod 2`) showing that for $d = 0$ and $n = 2$, the
congruence $0^2 \equiv 1 \pmod{2^1 - 1}$ holds while $X^0 = 1$ is not a $2$-cycle permutation
polynomial. -/
theorem monomialCycle_erratum_zero_deg_gf2 :
    0 ^ 2 ≡ 1 [MOD 2 ^ 1 - 1] ∧ ¬ IsCyclePermPoly (X ^ 0 : (ZMod 2)[X]) 2 := by
  refine ⟨by decide, fun hcyc ↦ ?_⟩
  have hinj := hcyc.isPermutation.1
  have h01 : (0 : ZMod 2) = 1 := hinj (by simp)
  exact zero_ne_one h01

/-- Counterexample over $\mathbb{F}_9 / \mathbb{F}_3$ ($q = 3, m = 2, n = 3$) showing that
truncating the $n$-term trace-perturbation sum at $m - 1 = 1$ instead of $n - 1 = 2$ fails to
characterize $3$-cycle permutation polynomials: for $L(X) = X$, $h(X) = X$, and
$\gamma = 1 \in \mathbb{F}_3^\times$, $\sum_{i=0}^{1} L^i(h(\bar{F}^{(2 - i)}(y))) = 0$ for all
$y \in \mathrm{Tr}_{\mathbb{F}_9/\mathbb{F}_3}(\mathbb{F}_9)$, yet $F(X) = X + \mathrm{Tr}(X)$ is
not a $3$-cycle permutation polynomial. -/
theorem traceCycle_erratum_upperBound_gf9 :
    let K := ZMod 3
    let E := GaloisField 3 2
    let L : E[X] := X
    let h : K[X] := X
    let γ : K := 1
    let F : E[X] := L + C (algebraMap K E γ) * (h.map (algebraMap K E)).comp (tracePoly K E)
    let Fbar : E → E := fun y ↦
      L.eval y +
        algebraMap K E (Algebra.trace K E (algebraMap K E γ)) *
          (h.map (algebraMap K E)).eval y
    L.IsQLinearized (Nat.card K) ∧
      IsCyclePermPoly L 3 ∧
      γ ≠ 0 ∧
      (∀ x : E, algebraMap K E (Algebra.trace K E (F.eval x)) =
        Fbar (algebraMap K E (Algebra.trace K E x))) ∧
      (∀ y ∈ Set.range (Algebra.trace K E),
        (∑ i ∈ Finset.range 2,
          (fun z : E ↦ L.eval z)^[i]
            ((h.map (algebraMap K E)).eval (Fbar^[3 - 1 - i] (algebraMap K E y)))) = 0) ∧
      ¬ IsCyclePermPoly F 3 := by
  intro K E L h γ F Fbar
  have hfinrank : Module.finrank K E = 2 := GaloisField.finrank 3 (by decide : 2 ≠ 0)
  have hcardE : Nat.card E = 9 := GaloisField.card 3 2 (by decide)
  have htr_eq : ∀ z : E, algebraMap K E (Algebra.trace K E z) = z + z ^ 3 := by
    intro z
    rw [FiniteField.algebraMap_trace_eq_sum_pow K E z, hfinrank, Nat.card_zmod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have htr1 : algebraMap K E (Algebra.trace K E (1 : E)) = (2 : E) := by
    rw [htr_eq 1, one_pow]
    ring
  have h3zero : (3 : E) = 0 := by
    have h0 : ((3 : ℕ) : E) = 0 := by
      rw [← map_natCast (algebraMap K E) 3, (by decide : ((3 : ℕ) : K) = 0), map_zero]
    simpa using h0
  have hFbar_zero : ∀ z : E, Fbar z = 0 := by
    intro z
    dsimp only [Fbar, L, h, γ]
    rw [map_one, htr1, Polynomial.map_X, eval_X]
    calc z + 2 * z = 3 * z := by ring
      _ = 0 := by rw [h3zero, zero_mul]
  have hLlin : L.IsQLinearized (Nat.card K) := IsQLinearized.X (Nat.card K)
  have hLcyc : IsCyclePermPoly L 3 :=
    ⟨by decide, fun x ↦ by simp [L, Function.iterate_succ_apply']⟩
  have hcomm : ∀ x : E, algebraMap K E (Algebra.trace K E (F.eval x)) =
      Fbar (algebraMap K E (Algebra.trace K E x)) := by
    intro x
    rw [hFbar_zero]
    have hFeval : F.eval x = x + (x + x ^ 3) := by
      dsimp only [F, L, h, γ]
      rw [eval_add, eval_mul, eval_C, map_one, one_mul, eval_comp, Polynomial.map_X, eval_X,
        eval_tracePoly, htr_eq x, eval_X]
    have hpow9 : x ^ 9 = x := by
      let _ := Fintype.ofFinite E
      simpa [← Nat.card_eq_fintype_card, hcardE] using FiniteField.pow_card x
    have hpow3_add : ∀ u v : E, (u + v) ^ 3 = u ^ 3 + v ^ 3 := by
      intro u v
      have hmul : (u + v) ^ 3 = u ^ 3 + 3 * (u ^ 2 * v + u * v ^ 2) + v ^ 3 := by ring
      rw [hmul, h3zero, zero_mul, add_zero]
    rw [htr_eq (F.eval x), hFeval, hpow3_add, hpow3_add, show (x ^ 3) ^ 3 = x ^ 9 by ring, hpow9]
    calc (x + (x + x ^ 3)) + (x ^ 3 + (x ^ 3 + x))
        = 3 * x + 3 * x ^ 3 := by ring
      _ = 0 * x + 0 * x ^ 3 := by rw [h3zero]
      _ = 0 := by ring
  refine ⟨hLlin, hLcyc, one_ne_zero, hcomm, fun y _ ↦ ?_, fun hFcyc ↦ ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Function.iterate_zero_apply, Nat.reduceSub, Function.iterate_succ_apply',
      hFbar_zero, h, Polynomial.map_X, eval_X, L, add_zero]
  · have hiff := (linearized_add_trace_isCyclePermPoly_iff (by decide : 0 < 3) L hLlin hLcyc
      h one_ne_zero hcomm).mp hFcyc
    obtain ⟨α, hα⟩ := FiniteField.trace_surjective (K := K) (L := E) 1
    have hsum := hiff α
    have hFbar_fn :
        (fun y : E ↦
          L.eval y +
            algebraMap K E (Algebra.trace K E (algebraMap K E γ)) *
              (h.map (algebraMap K E)).eval y) = fun _ ↦ 0 :=
      funext hFbar_zero
    rw [hFbar_fn] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.reduceSub, Nat.sub_self, Function.iterate_zero_apply, Function.iterate_succ_apply',
      L, h, Polynomial.map_X, eval_X, zero_add, hα, map_one] at hsum
    exact one_ne_zero hsum

end MonomialAndTrace

/-! ### 3. Non-Trivial Boolean and Trace-Kernel Witnesses -/

section BoolAndTraceWitnesses

private lemma gf16_pow_sixteen (x : GaloisField 2 4) : x ^ 16 = x := by
  let _ := Fintype.ofFinite (GaloisField 2 4)
  simpa [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)] using
    FiniteField.pow_card x

private lemma gf16_trace_eq (x : GaloisField 2 4) :
    algebraMap (ZMod 2) (GaloisField 2 4) (Algebra.trace (ZMod 2) (GaloisField 2 4) x) =
      x + x ^ 2 + x ^ 4 + x ^ 8 := by
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by decide : 4 ≠ 0)
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (GaloisField 2 4) x, hfinrank,
    Nat.card_zmod]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

private lemma gf16_trace_sq (x : GaloisField 2 4) :
    (algebraMap (ZMod 2) (GaloisField 2 4)
      (Algebra.trace (ZMod 2) (GaloisField 2 4) x)) ^ 2 =
      algebraMap (ZMod 2) (GaloisField 2 4) (Algebra.trace (ZMod 2) (GaloisField 2 4) x) := by
  have hsq : ∀ u : ZMod 2, u ^ 2 = u := by decide
  rw [← map_pow, hsq]

private lemma gf16_trace_pow_four (x : GaloisField 2 4) :
    algebraMap (ZMod 2) (GaloisField 2 4) (Algebra.trace (ZMod 2) (GaloisField 2 4) (x ^ 4)) =
      algebraMap (ZMod 2) (GaloisField 2 4) (Algebra.trace (ZMod 2) (GaloisField 2 4) x) := by
  rw [gf16_trace_eq, gf16_trace_eq]
  have h16 : x ^ 16 = x := gf16_pow_sixteen x
  have h32 : x ^ 32 = x ^ 2 := by rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]
  calc x ^ 4 + (x ^ 4) ^ 2 + (x ^ 4) ^ 4 + (x ^ 4) ^ 8
      = x ^ 4 + x ^ 8 + x ^ 16 + x ^ 32 := by ring
    _ = x + x ^ 2 + x ^ 4 + x ^ 8 := by rw [h16, h32]; ring

/-- Non-vacuity witness over $\mathbb{F}_{16}$ (`GaloisField 2 4`) for Boolean $n$-cycle
perturbations: with $G(X) = X^2$, $f(X) = \mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(X)$ (a
non-constant Boolean polynomial), and $\gamma = 1$,
$F(X) = X^2 + \mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(X)$ is a $4$-cycle permutation polynomial
over $\mathbb{F}_{16}$. -/
theorem exists_boolCycle_nontrivial_gf16 :
    let F := GaloisField 2 4
    let G : F[X] := X ^ 2
    let f : F[X] := tracePoly (ZMod 2) F
    let γ : F := 1
    IsCyclePermPoly G 4 ∧
      (∀ x : F, f.eval x ^ 2 = f.eval x) ∧
      (∃ x₀ : F, f.eval x₀ = 0) ∧
      (∃ x₁ : F, f.eval x₁ = 1) ∧
      (∀ x : F, f.eval (G.eval x) = f.eval x) ∧
      IsBoolLinearStructure (fun x ↦ f.eval x) γ 0 ∧
      IsCyclePermPoly (G + C γ * f) 4 := by
  intro F G f γ
  have hG : IsCyclePermPoly G 4 := by
    refine ⟨by decide, fun x ↦ ?_⟩
    simp only [G, Function.iterate_succ_apply', Function.iterate_zero_apply, eval_pow, eval_X]
    rw [show (((x ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 16 by ring, gf16_pow_sixteen]
  have hf : ∀ x : F, f.eval x ^ 2 = f.eval x := fun x ↦ by
    rw [eval_tracePoly]
    exact gf16_trace_sq x
  have hx0 : ∃ x₀ : F, f.eval x₀ = 0 := ⟨0, by simp [f]⟩
  obtain ⟨α, hα⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := F) 1
  have hx1 : ∃ x₁ : F, f.eval x₁ = 1 := ⟨α, by rw [eval_tracePoly, hα, map_one]⟩
  have hinv : ∀ x : F, f.eval (G.eval x) = f.eval x := by
    intro x
    simp only [G, f, eval_tracePoly, eval_pow, eval_X]
    rw [gf16_trace_eq, gf16_trace_eq]
    have h16 : x ^ 16 = x := gf16_pow_sixteen x
    calc x ^ 2 + (x ^ 2) ^ 2 + (x ^ 2) ^ 4 + (x ^ 2) ^ 8
        = x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 := by ring
      _ = x + x ^ 2 + x ^ 4 + x ^ 8 := by rw [h16]; ring
  have htr1 : Algebra.trace (ZMod 2) F (1 : F) = 0 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [map_zero, gf16_trace_eq]
    simp only [one_pow]
    calc (1 : F) + 1 + 1 + 1 = ((1 : F) + 1) + ((1 : F) + 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  have hlin : IsBoolLinearStructure (fun x ↦ f.eval x) γ 0 := by
    refine ⟨one_ne_zero, fun x ↦ ?_⟩
    simp only [f, γ, eval_tracePoly]
    rw [map_add, map_add, htr1, map_zero, add_zero]
    exact CharTwo.add_self_eq_zero _
  have hcyc : IsCyclePermPoly (G + C γ * f) 4 := by
    rw [isCyclePermPoly_add_mul_bool_iff (by decide : 0 < 4) hG hf hinv one_ne_zero]
    refine ⟨hlin, fun x _ ↦ ?_⟩
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hsq : ∀ u : F, (u + 1) ^ 2 = u ^ 2 + 1 := fun u ↦ by
      rw [CharTwo.add_sq, one_pow]
    have hG_fn : (fun y : F ↦ G.eval y) = fun y : F ↦ y ^ 2 := by
      ext y; simp [G]
    have hG1_fn : (fun y : F ↦ G.eval y + γ) = fun y : F ↦ y ^ 2 + 1 := by
      ext y; simp [G, γ]
    rw [hG_fn, hG1_fn]
    simp only [Nat.reduceSub, Function.iterate_succ_apply', Function.iterate_zero_apply,
      hsq, show ((x ^ 2) ^ 2) ^ 2 = x ^ 8 by ring]
    calc x ^ 8 + 1 = (x ^ 8 + 1) + 2 * 1 := by rw [h2, zero_mul, add_zero]
      _ = x ^ 8 + 1 + 1 + 1 := by ring
  exact ⟨hG, hf, hx0, hx1, hinv, hlin, hcyc⟩

/-- Non-vacuity witness over $\mathbb{F}_{16} / \mathbb{F}_2$ for trace-kernel involutions: with
$L(X) = X^4$, $h(X) = X^2 + X \neq 0$ vanishing on $\mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(F)$,
and $\gamma = 1$, $F(X) = X^4 + (\mathrm{Tr}(X)^2 + \mathrm{Tr}(X))$ is an involution. -/
theorem exists_traceKernelInvolution_nontrivial_gf16 :
    let K := ZMod 2
    let E := GaloisField 2 4
    let L : E[X] := X ^ 4
    let h : K[X] := X ^ 2 + X
    let γ : Kˣ := 1
    L.IsQLinearized (Nat.card K) ∧
      IsCyclePermPoly L 2 ∧
      h ≠ 0 ∧
      (∀ x : E, h.eval (Algebra.trace K E x) = 0) ∧
      IsCyclePermPoly
        (L + C (algebraMap K E (γ : K)) * (h.map (algebraMap K E)).comp (tracePoly K E)) 2 := by
  intro K E L h γ
  have hLlin : L.IsQLinearized (Nat.card K) := by
    rw [Nat.card_zmod]
    exact IsQLinearized.X_pow 2 2
  have hLinv : IsCyclePermPoly L 2 := by
    refine ⟨by decide, fun x ↦ ?_⟩
    simp only [L, Function.iterate_succ_apply', Function.iterate_zero_apply, eval_pow, eval_X]
    rw [show (x ^ 4) ^ 4 = x ^ 16 by ring, gf16_pow_sixteen]
  have hhdeg : h.natDegree = 2 := by
    dsimp only [h]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hhne : h ≠ 0 := fun h0 ↦ by simp [h0] at hhdeg
  have hker : ∀ x : E, h.eval (Algebra.trace K E x) = 0 := by
    intro x
    have hz : Algebra.trace K E x = 0 ∨ Algebra.trace K E x = 1 := by
      have hsq : ∀ u : K, u ^ 2 = u := by decide
      exact (sq_eq_self_iff_zero_or_one (Algebra.trace K E x)).mp (hsq _)
    rcases hz with h0 | h1
    · simp [h, h0]
    · simp only [h, h1, eval_add, eval_pow, eval_X, one_pow]
      decide
  exact ⟨hLlin, hLinv, hhne, hker,
    linearized_add_trace_involution L hLlin hLinv h γ hker⟩

end BoolAndTraceWitnesses

/-! ### 4. Quadruple and Quintuple Boolean Binomial Witnesses and Counterexamples -/

section QuadrupleAndQuintuple

private lemma gf16_exists_primitive_root :
    ∃ γ : GaloisField 2 4, γ ≠ 0 ∧ γ ^ 4 = γ + 1 ∧ γ ^ 4 ≠ γ ^ 3 := by
  let F := GaloisField 2 4
  let _ := Fintype.ofFinite Fˣ
  have hcard : Nat.card F = 2 ^ 4 := GaloisField.card 2 4 (by decide)
  have hcard_u : Nat.card Fˣ = 15 := by
    rw [Nat.card_units, hcard]
    decide
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = 15 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hpoly : ∀ v : Fˣ, orderOf v = 15 →
      (v : F) ^ 4 + (v : F) + 1 = 0 ∨ (v : F) ^ 4 + (v : F) ^ 3 + 1 = 0 := by
    intro v hv_ord
    let x : F := v
    have hx15 : x ^ 15 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hv_ord, pow_orderOf_eq_one, Units.val_one]
    have hx5 : x ^ 5 ≠ 1 := fun h5 ↦ by
      have hdvd : 15 ∣ 5 := hv_ord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [x] using h5))
      revert hdvd; decide
    have hx3 : x ^ 3 ≠ 1 := fun h3 ↦ by
      have hdvd : 15 ∣ 3 := hv_ord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [x] using h3))
      revert hdvd; decide
    have h10 : x ^ 10 + x ^ 5 + 1 = 0 := by
      have hfac : (x ^ 5 + 1) * (x ^ 10 + x ^ 5 + 1) = x ^ 15 + 1 := by
        calc (x ^ 5 + 1) * (x ^ 10 + x ^ 5 + 1)
            = (x ^ 15 + 1) + 2 * (x ^ 10 + x ^ 5) := by ring
          _ = x ^ 15 + 1 := by rw [h2, zero_mul, add_zero]
      rw [hx15, CharTwo.add_self_eq_zero, mul_eq_zero] at hfac
      exact hfac.resolve_left fun h5 ↦ hx5 (CharTwo.add_eq_zero.mp h5)
    have h8 : x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x + 1 = 0 := by
      have hfac : (x ^ 2 + x + 1) * (x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x + 1) =
          x ^ 10 + x ^ 5 + 1 := by
        calc (x ^ 2 + x + 1) * (x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x + 1)
            = (x ^ 10 + x ^ 5 + 1) +
                2 * (x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x) := by
                ring
          _ = x ^ 10 + x ^ 5 + 1 := by rw [h2, zero_mul, add_zero]
      rw [h10, mul_eq_zero] at hfac
      rcases hfac with h2x | h8
      · exfalso
        apply hx3
        have h3fac : (x + 1) * (x ^ 2 + x + 1) = x ^ 3 + 1 := by
          calc (x + 1) * (x ^ 2 + x + 1) = (x ^ 3 + 1) + 2 * (x ^ 2 + x) := by ring
            _ = x ^ 3 + 1 := by rw [h2, zero_mul, add_zero]
        rw [h2x, mul_zero] at h3fac
        exact CharTwo.add_eq_zero.mp h3fac.symm
      · exact h8
    have h4fac : (x ^ 4 + x + 1) * (x ^ 4 + x ^ 3 + 1) =
        x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x + 1 := by
      calc (x ^ 4 + x + 1) * (x ^ 4 + x ^ 3 + 1)
          = (x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x + 1) + 2 * x ^ 4 := by ring
        _ = x ^ 8 + x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + x + 1 := by rw [h2, zero_mul, add_zero]
    have hprod : (x ^ 4 + x + 1) * (x ^ 4 + x ^ 3 + 1) = 0 := by rw [h4fac, h8]
    exact mul_eq_zero.mp hprod
  have hroot : ∃ γ : F, γ ≠ 0 ∧ γ ^ 4 + γ + 1 = 0 := by
    rcases hpoly u hord with hu1 | hu2
    · exact ⟨u, Units.ne_zero u, hu1⟩
    · let γ : F := (u⁻¹ : Fˣ)
      have hγ_ne : γ ≠ 0 := Units.ne_zero _
      have hmul : (u : F) * γ = 1 := by
        dsimp only [γ]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hγ_inv : γ = γ ^ 4 * (u : F) ^ 3 := by
        calc γ = γ * ((u : F) * γ) ^ 3 := by rw [hmul, one_pow, mul_one]
          _ = γ ^ 4 * (u : F) ^ 3 := by ring
      have hγ_one : (1 : F) = γ ^ 4 * (u : F) ^ 4 := by
        calc (1 : F) = ((u : F) * γ) ^ 4 := by rw [hmul, one_pow]
          _ = γ ^ 4 * (u : F) ^ 4 := by ring
      have hsum : γ ^ 4 + γ + 1 = γ ^ 4 * ((u : F) ^ 4 + (u : F) ^ 3 + 1) := by
        calc γ ^ 4 + γ + 1
            = γ ^ 4 + γ ^ 4 * (u : F) ^ 3 + γ ^ 4 * (u : F) ^ 4 := by
                rw [← hγ_inv, ← hγ_one]
          _ = γ ^ 4 * ((u : F) ^ 4 + (u : F) ^ 3 + 1) := by ring
      rw [hu2, mul_zero] at hsum
      exact ⟨γ, hγ_ne, hsum⟩
  obtain ⟨γ, hγ_ne, hγ4⟩ := hroot
  have hγ4_eq : γ ^ 4 = γ + 1 := by
    calc γ ^ 4 = γ ^ 4 + 2 * (γ + 1) := by rw [h2, zero_mul, add_zero]
      _ = (γ ^ 4 + γ + 1) + (γ + 1) := by ring
      _ = γ + 1 := by rw [hγ4, zero_add]
  have hγ43 : γ ^ 4 ≠ γ ^ 3 := by
    intro heq
    have hpow4 : γ ^ 4 = γ ^ 3 * γ := by ring
    have h1 : γ = 1 := by
      calc γ = (γ ^ 3 * γ) * (γ ^ 3)⁻¹ := by
            rw [mul_comm (γ ^ 3) γ, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hγ_ne), mul_one]
        _ = γ ^ 4 * (γ ^ 3)⁻¹ := by rw [← hpow4]
        _ = γ ^ 3 * (γ ^ 3)⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hγ_ne)
    rw [h1, one_pow, CharTwo.add_self_eq_zero] at hγ4_eq
    exact one_ne_zero hγ4_eq
  exact ⟨γ, hγ_ne, hγ4_eq, hγ43⟩

private lemma charTwo_add_pow_four {F : Type*} [CommRing F] [CharP F 2] (u v : F) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  calc (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
    _ = (u ^ 2 + v ^ 2) ^ 2 := by rw [CharTwo.add_sq]
    _ = (u ^ 2) ^ 2 + (v ^ 2) ^ 2 := by rw [CharTwo.add_sq]
    _ = u ^ 4 + v ^ 4 := by ring

private lemma charTwo_pow4_add_iter4 {F : Type*} [CommRing F] [CharP F 2] (x γ : F) :
    ((((x ^ 4 + γ) ^ 4 + γ) ^ 4 + γ) ^ 4 + γ) =
      x ^ 256 + γ ^ 64 + γ ^ 16 + γ ^ 4 + γ := by
  simp only [charTwo_add_pow_four]
  ring

private lemma charTwo_pow4_add_iter5 {F : Type*} [CommRing F] [CharP F 2] (x γ : F) :
    (((((x ^ 4 + γ) ^ 4 + γ) ^ 4 + γ) ^ 4 + γ) ^ 4 + γ) =
      x ^ 1024 + γ ^ 256 + γ ^ 64 + γ ^ 16 + γ ^ 4 + γ := by
  simp only [charTwo_add_pow_four]
  ring

/-- Non-vacuity witness and erratum demonstration over $\mathbb{F}_{16}$ (`GaloisField 2 4`) for
quadruple Boolean power perturbations ($d = 4$, $4^4 \equiv 1 \pmod{15}$): with
$f = \mathrm{Tr}$ (non-constant Boolean) and $\gamma \in \mathbb{F}_{16}^\times$ satisfying
$\gamma^4 = \gamma + 1$, $F(X) = X^4 + \gamma f(X)$ is a $4$-cycle permutation polynomial,
while $\gamma^{4 \cdot 1} = \gamma^4 \neq \gamma^3 = \gamma^{4 - 1}$ and the index pair
$(j, k) = (1, 8)$ satisfies $0 < j < 4$, $0 < k < 16$, and $4 - 1 + 4 \cdot 1 < 8$. -/
theorem exists_quadruple_bool_nontrivial_gf16 :
    ∃ (γ : GaloisField 2 4),
      let f : (GaloisField 2 4)[X] := tracePoly (ZMod 2) (GaloisField 2 4)
      γ ≠ 0 ∧
      (∀ x, f.eval x ^ 2 = f.eval x) ∧
      (∃ x₀, f.eval x₀ = 0) ∧
      (∃ x₁, f.eval x₁ = 1) ∧
      (∀ x, f.eval (x ^ 4) = f.eval x) ∧
      IsCyclePermPoly (X ^ 4 + C γ * f) 4 ∧
      γ ^ (4 * 1) ≠ γ ^ (4 - 1) ∧
      (1 < 4 ∧ 8 < 4 ^ 2 ∧ 4 - 1 + 4 * 1 < 8) := by
  obtain ⟨γ, hγ_ne, hγ4, hγ43⟩ := gf16_exists_primitive_root
  let F := GaloisField 2 4
  let f : F[X] := tracePoly (ZMod 2) F
  have htrγ : Algebra.trace (ZMod 2) F γ = 0 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [map_zero, gf16_trace_eq]
    have hγ8 : γ ^ 8 = γ ^ 2 + 1 := by
      calc γ ^ 8 = (γ ^ 4) ^ 2 := by ring
        _ = (γ + 1) ^ 2 := by rw [hγ4]
        _ = γ ^ 2 + 1 := by rw [CharTwo.add_sq, one_pow]
    rw [hγ4, hγ8]
    calc γ + γ ^ 2 + (γ + 1) + (γ ^ 2 + 1)
        = (γ + γ) + (γ ^ 2 + γ ^ 2) + (1 + 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  have hf : ∀ x : F, f.eval x ^ 2 = f.eval x := fun x ↦ by
    rw [eval_tracePoly]
    exact gf16_trace_sq x
  have hinv : ∀ x : F, f.eval (x ^ 4) = f.eval x := fun x ↦ by
    rw [eval_tracePoly, eval_tracePoly]
    exact gf16_trace_pow_four x
  have hcyc : IsCyclePermPoly (X ^ 4 + C γ * f) 4 := by
    refine ⟨by decide, fun x ↦ ?_⟩
    let P : F → F := fun z ↦ z ^ 4 + γ * f.eval z
    have hFeval : (fun z : F ↦ (X ^ 4 + C γ * f).eval z) = P := by
      ext z
      simp [P, f]
    have hF_tr : ∀ z : F, f.eval (P z) = f.eval z := by
      intro z
      dsimp only [P]
      rw [eval_tracePoly, map_add, map_add, gf16_trace_pow_four, ← eval_tracePoly]
      rcases (sq_eq_self_iff_zero_or_one (f.eval z)).mp (hf z) with h0 | h1
      · rw [h0, mul_zero, map_zero, map_zero, add_zero]
      · rw [h1, mul_one, htrγ, map_zero, add_zero]
    have hstep0 : ∀ z : F, f.eval z = 0 → P z = z ^ 4 ∧ f.eval (P z) = 0 := fun z hz ↦
      ⟨by simp [P, hz], (hF_tr z).trans hz⟩
    have hstep1 : ∀ z : F, f.eval z = 1 → P z = z ^ 4 + γ ∧ f.eval (P z) = 1 := fun z hz ↦
      ⟨by simp [P, hz], (hF_tr z).trans hz⟩
    rw [hFeval, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one]
    rcases (sq_eq_self_iff_zero_or_one (f.eval x)).mp (hf x) with h0 | h1
    · obtain ⟨e1, hf1⟩ := hstep0 x h0
      obtain ⟨e2, hf2⟩ := hstep0 (P x) hf1
      obtain ⟨e3, hf3⟩ := hstep0 (P (P x)) hf2
      obtain ⟨e4, _⟩ := hstep0 (P (P (P x))) hf3
      rw [e4, e3, e2, e1]
      rw [show (((x ^ 4) ^ 4) ^ 4) ^ 4 = (x ^ 16) ^ 16 by ring, gf16_pow_sixteen,
        gf16_pow_sixteen]
    · obtain ⟨e1, hf1⟩ := hstep1 x h1
      obtain ⟨e2, hf2⟩ := hstep1 (P x) hf1
      obtain ⟨e3, hf3⟩ := hstep1 (P (P x)) hf2
      obtain ⟨e4, _⟩ := hstep1 (P (P (P x))) hf3
      rw [e4, e3, e2, e1, charTwo_pow4_add_iter4]
      have hx256 : x ^ 256 = x := by
        calc x ^ 256 = (x ^ 16) ^ 16 := by ring
          _ = x ^ 16 := by rw [gf16_pow_sixteen]
          _ = x := gf16_pow_sixteen x
      have hγ64 : γ ^ 64 = γ ^ 4 := by
        calc γ ^ 64 = (γ ^ 16) ^ 4 := by ring
          _ = γ ^ 4 := by rw [gf16_pow_sixteen]
      rw [hx256, hγ64, gf16_pow_sixteen, hγ4]
      calc x + (γ + 1) + γ + (γ + 1) + γ
          = x + ((γ + γ) + (γ + γ) + (1 + 1)) := by ring
        _ = x := by simp [CharTwo.add_self_eq_zero]
  obtain ⟨α, hα⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := F) 1
  exact ⟨γ, hγ_ne, hf, ⟨0, by simp⟩, ⟨α, by rw [eval_tracePoly, hα, map_one]⟩,
    hinv, hcyc, hγ43, by decide⟩

/-- Non-vacuity witness and erratum demonstration over $\mathbb{F}_{32}$ (`GaloisField 2 5`) for
quintuple Boolean power perturbations ($d = 4$, $4^5 \equiv 1 \pmod{31}$): with
$f = \mathrm{Tr}$ (non-constant Boolean) and $\gamma \in \ker(\mathrm{Tr}) \setminus \{0\}$,
$F(X) = X^4 + \gamma f(X)$ is a $5$-cycle permutation polynomial, while the index triple
$(j, k, l) = (1, 1, 20)$ satisfies $0 < j < 4$, $0 < k < 16$, $0 < l < 64$, and
$4 - 1 + 4 \cdot 1 - 1 + 4 \cdot 1 < 20$. -/
theorem exists_quintuple_bool_nontrivial_gf32 :
    ∃ (γ : GaloisField 2 5),
      let f : (GaloisField 2 5)[X] := tracePoly (ZMod 2) (GaloisField 2 5)
      γ ≠ 0 ∧
      (∀ x, f.eval x ^ 2 = f.eval x) ∧
      (∃ x₀, f.eval x₀ = 0) ∧
      (∃ x₁, f.eval x₁ = 1) ∧
      (∀ x, f.eval (x ^ 4) = f.eval x) ∧
      IsCyclePermPoly (X ^ 4 + C γ * f) 5 ∧
      (1 < 4 ∧ 1 < 4 ^ 2 ∧ 20 < 4 ^ 3 ∧ 4 - 1 + 4 * 1 - 1 + 4 * 1 < 20) := by
  let F := GaloisField 2 5
  let f : F[X] := tracePoly (ZMod 2) F
  let _ := Fintype.ofFinite Fˣ
  have hfinrank : Module.finrank (ZMod 2) F = 5 := GaloisField.finrank 2 (by decide : 5 ≠ 0)
  have hcard : Nat.card F = 32 := GaloisField.card 2 5 (by decide)
  have hcard_u : Nat.card Fˣ = 31 := by
    rw [Nat.card_units, hcard]
  have hpow32 : ∀ z : F, z ^ 32 = z := fun z ↦ by
    let _ := Fintype.ofFinite F
    simpa [← Nat.card_eq_fintype_card, hcard] using FiniteField.pow_card z
  have htr_eq : ∀ z : F, algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F z) =
      z + z ^ 2 + z ^ 4 + z ^ 8 + z ^ 16 := by
    intro z
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F z, hfinrank, Nat.card_zmod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    abel
  have htr_sq : ∀ z : F, (algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F z)) ^ 2 =
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F z) := fun z ↦ by
    have hsq : ∀ u : ZMod 2, u ^ 2 = u := by decide
    rw [← map_pow, hsq]
  have htr_pow4 : ∀ z : F, algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (z ^ 4)) =
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F z) := fun z ↦ by
    rw [htr_eq, htr_eq]
    have h64 : z ^ 64 = z ^ 2 := by rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, hpow32]
    calc z ^ 4 + (z ^ 4) ^ 2 + (z ^ 4) ^ 4 + (z ^ 4) ^ 8 + (z ^ 4) ^ 16
        = z ^ 4 + z ^ 8 + z ^ 16 + z ^ 32 + z ^ 64 := by ring
      _ = z + z ^ 2 + z ^ 4 + z ^ 8 + z ^ 16 := by rw [hpow32, h64]; abel
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = 31 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  let α : F := (u : Fˣ)
  have hα_ne : α ≠ 0 := Units.ne_zero u
  have hα_ne1 : α ≠ 1 := fun h1 ↦ by
    have hdvd : 31 ∣ 1 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [α] using h1))
    revert hdvd; decide
  let γ : F := α + α ^ 2
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hsq : α ^ 2 = α := (CharTwo.add_eq_zero.mp h0).symm
    have h1 : α = 1 := by
      calc α = α ^ 2 * α⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ hα_ne, mul_one]
        _ = α * α⁻¹ := by rw [hsq]
        _ = 1 := mul_inv_cancel₀ hα_ne
    exact hα_ne1 h1
  have htrγ : Algebra.trace (ZMod 2) F γ = 0 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [map_zero, htr_eq γ]
    have h2 : γ ^ 2 = α ^ 2 + α ^ 4 := by
      dsimp only [γ]; rw [CharTwo.add_sq, show (α ^ 2) ^ 2 = α ^ 4 by ring]
    have h4 : γ ^ 4 = α ^ 4 + α ^ 8 := by
      rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, h2, CharTwo.add_sq,
        show (α ^ 2) ^ 2 = α ^ 4 by ring, show (α ^ 4) ^ 2 = α ^ 8 by ring]
    have h8 : γ ^ 8 = α ^ 8 + α ^ 16 := by
      rw [show γ ^ 8 = (γ ^ 4) ^ 2 by ring, h4, CharTwo.add_sq,
        show (α ^ 4) ^ 2 = α ^ 8 by ring, show (α ^ 8) ^ 2 = α ^ 16 by ring]
    have h16 : γ ^ 16 = α ^ 16 + α := by
      rw [show γ ^ 16 = (γ ^ 8) ^ 2 by ring, h8, CharTwo.add_sq,
        show (α ^ 8) ^ 2 = α ^ 16 by ring, show (α ^ 16) ^ 2 = α ^ 32 by ring, hpow32]
    calc γ + γ ^ 2 + γ ^ 4 + γ ^ 8 + γ ^ 16
        = (α + α ^ 2) + (α ^ 2 + α ^ 4) + (α ^ 4 + α ^ 8) +
            (α ^ 8 + α ^ 16) + (α ^ 16 + α) := by
            rw [h2, h4, h8, h16]
      _ = (α + α) + (α ^ 2 + α ^ 2) + (α ^ 4 + α ^ 4) +
            (α ^ 8 + α ^ 8) + (α ^ 16 + α ^ 16) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  have hf : ∀ x : F, f.eval x ^ 2 = f.eval x := fun x ↦ by
    rw [eval_tracePoly]
    exact htr_sq x
  have hinv : ∀ x : F, f.eval (x ^ 4) = f.eval x := fun x ↦ by
    rw [eval_tracePoly, eval_tracePoly]
    exact htr_pow4 x
  have htr1 : f.eval 1 = 1 := by
    rw [eval_tracePoly, htr_eq 1]
    simp only [one_pow]
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    calc (1 : F) + 1 + 1 + 1 + 1 = 1 + 2 * (1 + 1 : F) := by ring
      _ = 1 := by rw [h2, zero_mul, add_zero]
  have hcyc : IsCyclePermPoly (X ^ 4 + C γ * f) 5 := by
    refine ⟨by decide, fun x ↦ ?_⟩
    let P : F → F := fun z ↦ z ^ 4 + γ * f.eval z
    have hFeval : (fun z : F ↦ (X ^ 4 + C γ * f).eval z) = P := by
      ext z
      simp [P, f]
    have hF_tr : ∀ z : F, f.eval (P z) = f.eval z := fun z ↦ by
      dsimp only [P]
      rw [eval_tracePoly, map_add, map_add, htr_pow4, ← eval_tracePoly]
      rcases (sq_eq_self_iff_zero_or_one (f.eval z)).mp (hf z) with h0 | h1
      · rw [h0, mul_zero, map_zero, map_zero, add_zero]
      · rw [h1, mul_one, htrγ, map_zero, add_zero]
    have hstep0 : ∀ z : F, f.eval z = 0 → P z = z ^ 4 ∧ f.eval (P z) = 0 := fun z hz ↦
      ⟨by simp [P, hz], (hF_tr z).trans hz⟩
    have hstep1 : ∀ z : F, f.eval z = 1 → P z = z ^ 4 + γ ∧ f.eval (P z) = 1 := fun z hz ↦
      ⟨by simp [P, hz], (hF_tr z).trans hz⟩
    rw [hFeval, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    rcases (sq_eq_self_iff_zero_or_one (f.eval x)).mp (hf x) with h0 | h1
    · obtain ⟨e1, hf1⟩ := hstep0 x h0
      obtain ⟨e2, hf2⟩ := hstep0 (P x) hf1
      obtain ⟨e3, hf3⟩ := hstep0 (P (P x)) hf2
      obtain ⟨e4, hf4⟩ := hstep0 (P (P (P x))) hf3
      obtain ⟨e5, _⟩ := hstep0 (P (P (P (P x)))) hf4
      rw [e5, e4, e3, e2, e1]
      rw [show ((((x ^ 4) ^ 4) ^ 4) ^ 4) ^ 4 = (x ^ 32) ^ 32 by ring, hpow32, hpow32]
    · obtain ⟨e1, hf1⟩ := hstep1 x h1
      obtain ⟨e2, hf2⟩ := hstep1 (P x) hf1
      obtain ⟨e3, hf3⟩ := hstep1 (P (P x)) hf2
      obtain ⟨e4, hf4⟩ := hstep1 (P (P (P x))) hf3
      obtain ⟨e5, _⟩ := hstep1 (P (P (P (P x)))) hf4
      have hγ_tr_sum : γ ^ 256 + γ ^ 64 + γ ^ 16 + γ ^ 4 + γ = 0 := by
        have htr0 : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F γ) = 0 := by
          rw [htrγ, map_zero]
        rw [htr_eq] at htr0
        have hγ256 : γ ^ 256 = γ ^ 8 := by
          calc γ ^ 256 = (γ ^ 32) ^ 8 := by ring
            _ = γ ^ 8 := by rw [hpow32]
        have hγ64 : γ ^ 64 = γ ^ 2 := by
          calc γ ^ 64 = (γ ^ 32) ^ 2 := by ring
            _ = γ ^ 2 := by rw [hpow32]
        rw [hγ256, hγ64]
        calc γ ^ 8 + γ ^ 2 + γ ^ 16 + γ ^ 4 + γ
            = γ + γ ^ 2 + γ ^ 4 + γ ^ 8 + γ ^ 16 := by abel
          _ = 0 := htr0
      have hx1024 : x ^ 1024 = x := by
        calc x ^ 1024 = (x ^ 32) ^ 32 := by ring
          _ = x ^ 32 := by rw [hpow32]
          _ = x := hpow32 x
      rw [e5, e4, e3, e2, e1, charTwo_pow4_add_iter5, hx1024]
      calc x + γ ^ 256 + γ ^ 64 + γ ^ 16 + γ ^ 4 + γ
          = x + (γ ^ 256 + γ ^ 64 + γ ^ 16 + γ ^ 4 + γ) := by abel
        _ = x := by rw [hγ_tr_sum, add_zero]
  exact ⟨γ, hγ_ne, hf, ⟨0, by simp⟩, ⟨1, htr1⟩, hinv, hcyc, by decide⟩

end QuadrupleAndQuintuple

/-! ### 5. Triple-Cycle Linear Binomial Counterexamples and Witnesses -/

section LinearBinomialWitnesses

/-- Counterexample over $\mathbb{F}_8$ (`GaloisField 2 3`, $m = 3, i = 1$) showing that the
leading coefficient of $x^{2^{3 i}}$ in the three-fold iterate of $a X^{2^i} + b X^{2^j}$ is
$a^{2^{2 i} + 2^i + 1} = a^7$ rather than $a^{2^{3 i} + 1} = a^9$. -/
theorem linearBinomial_erratum_eq524_gf8 :
    ∃ a : GaloisField 2 3, a ≠ 0 ∧ a ^ (2 ^ (3 * 1) + 1) ≠ a ^ (2 ^ (2 * 1) + 2 ^ 1 + 1) := by
  let F := GaloisField 2 3
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite Fˣ
  have hcard : Nat.card F = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  have hcard_u : Nat.card Fˣ = 7 := by
    rw [Nat.card_units, hcard]
    decide
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = 7 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  let a : F := u
  have ha_ne : a ≠ 0 := Units.ne_zero u
  have ha_ne1 : a ≠ 1 := fun h1 ↦ by
    have hdvd : 7 ∣ 1 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [a] using h1))
    revert hdvd; decide
  have ha7 : a ^ 7 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  refine ⟨a, ha_ne, fun heq ↦ ?_⟩
  have ha9 : a ^ 9 = a ^ 7 := by simpa using heq
  have ha9_split : a ^ 9 = a ^ 7 * a ^ 2 := by ring
  rw [ha9_split, ha7, one_mul] at ha9
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have ha1_sq : (a + 1) ^ 2 = 0 := by
    calc (a + 1) ^ 2 = (a ^ 2 + 1) + 2 * a := by ring
      _ = (1 + 1) + 0 := by rw [ha9, h2, zero_mul]
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  exact ha_ne1 (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp ha1_sq))

private lemma gf64_exists_order9_and_order7 :
    (∃ a b : GaloisField 2 6, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 9 = 1 ∧ a ^ 6 + a ^ 3 + 1 = 0 ∧
      b ^ 21 = 1 + a ^ 3) ∧
    (∃ c : GaloisField 2 6, c ≠ 0 ∧ c ^ 7 = 1 ∧ c ^ 3 + c + 1 = 0) := by
  let F := GaloisField 2 6
  let _ := Fintype.ofFinite Fˣ
  have hcard : Nat.card F = 2 ^ 6 := GaloisField.card 2 6 (by decide)
  have hcard_u : Nat.card Fˣ = 63 := by
    rw [Nat.card_units, hcard]
    decide
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = 63 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hpart1 : ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 9 = 1 ∧ a ^ 6 + a ^ 3 + 1 = 0 ∧
      b ^ 21 = 1 + a ^ 3 := by
    let a : F := (u ^ 7 : Fˣ)
    let b : F := (u ^ 2 : Fˣ)
    have ha_ne : a ≠ 0 := Units.ne_zero _
    have hb_ne : b ≠ 0 := Units.ne_zero _
    have ha9 : a ^ 9 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 7 * 9 = 63 by rfl, ← hord,
        pow_orderOf_eq_one, Units.val_one]
    have ha3_ne1 : a ^ 3 ≠ 1 := fun h1 ↦ by
      have h21 : u ^ 21 = 1 := Units.ext (by simpa [a, ← pow_mul] using h1)
      have hdvd : 63 ∣ 21 := hord ▸ orderOf_dvd_of_pow_eq_one h21
      revert hdvd; decide
    have ha6 : a ^ 6 + a ^ 3 + 1 = 0 := by
      have hfac : (a ^ 3 + 1) * (a ^ 6 + a ^ 3 + 1) = a ^ 9 + 1 := by
        calc (a ^ 3 + 1) * (a ^ 6 + a ^ 3 + 1)
            = (a ^ 9 + 1) + 2 * (a ^ 6 + a ^ 3) := by ring
          _ = a ^ 9 + 1 := by rw [h2, zero_mul, add_zero]
      rw [ha9, CharTwo.add_self_eq_zero, mul_eq_zero] at hfac
      exact hfac.resolve_left fun h1 ↦ ha3_ne1 (CharTwo.add_eq_zero.mp h1)
    have hb21 : b ^ 21 = 1 + a ^ 3 := by
      have hb21_eq : b ^ 21 = (a ^ 3) ^ 2 := by
        dsimp only [a, b]
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
          ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [hb21_eq]
      calc (a ^ 3) ^ 2 = a ^ 6 + 2 * (a ^ 3 + 1) := by rw [h2, zero_mul, add_zero]; ring
        _ = (a ^ 6 + a ^ 3 + 1) + (1 + a ^ 3) := by ring
        _ = 1 + a ^ 3 := by rw [ha6, zero_add]
    exact ⟨a, b, ha_ne, hb_ne, ha9, ha6, hb21⟩
  have hpart2 : ∃ c : F, c ≠ 0 ∧ c ^ 7 = 1 ∧ c ^ 3 + c + 1 = 0 := by
    let v : F := (u ^ 9 : Fˣ)
    have hv7 : v ^ 7 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 9 * 7 = 63 by rfl, ← hord,
        pow_orderOf_eq_one, Units.val_one]
    have hv_ne1 : v ≠ 1 := fun h1 ↦ by
      have hdvd : 63 ∣ 9 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [v] using h1))
      revert hdvd; decide
    have hv6 : v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1 = 0 := by
      have hfac : (v + 1) * (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1) = v ^ 7 + 1 := by
        calc (v + 1) * (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1)
            = (v ^ 7 + 1) + 2 * (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v) := by ring
          _ = v ^ 7 + 1 := by rw [h2, zero_mul, add_zero]
      rw [hv7, CharTwo.add_self_eq_zero, mul_eq_zero] at hfac
      exact hfac.resolve_left fun h1 ↦ hv_ne1 (CharTwo.add_eq_zero.mp h1)
    have hv3fac : (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1) =
        v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1 := by
      calc (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1)
          = (v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1) + 2 * v ^ 3 := by ring
        _ = v ^ 6 + v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v + 1 := by rw [h2, zero_mul, add_zero]
    have hprod : (v ^ 3 + v + 1) * (v ^ 3 + v ^ 2 + 1) = 0 := by rw [hv3fac, hv6]
    rcases mul_eq_zero.mp hprod with hv1 | hv2
    · exact ⟨v, Units.ne_zero _, hv7, hv1⟩
    · let c : F := ((u ^ 9)⁻¹ : Fˣ)
      have hc_ne : c ≠ 0 := Units.ne_zero _
      have hmul : v * c = 1 := by
        dsimp only [v, c]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hc7 : c ^ 7 = 1 := by
        calc c ^ 7 = 1 * c ^ 7 := (one_mul _).symm
          _ = v ^ 7 * c ^ 7 := by rw [hv7]
          _ = (v * c) ^ 7 := (mul_pow v c 7).symm
          _ = 1 := by rw [hmul, one_pow]
      have hc_inv : c = c ^ 3 * v ^ 2 := by
        calc c = c * (v * c) ^ 2 := by rw [hmul, one_pow, mul_one]
          _ = c ^ 3 * v ^ 2 := by ring
      have hc_one : (1 : F) = c ^ 3 * v ^ 3 := by
        calc (1 : F) = (v * c) ^ 3 := by rw [hmul, one_pow]
          _ = c ^ 3 * v ^ 3 := by ring
      have hc3 : c ^ 3 + c + 1 = c ^ 3 * (v ^ 3 + v ^ 2 + 1) := by
        calc c ^ 3 + c + 1
            = c ^ 3 + c ^ 3 * v ^ 2 + c ^ 3 * v ^ 3 := by rw [← hc_inv, ← hc_one]
          _ = c ^ 3 * (v ^ 3 + v ^ 2 + 1) := by ring
      rw [hv2, mul_zero] at hc3
      exact ⟨c, hc_ne, hc7, hc3⟩
  exact ⟨hpart1, hpart2⟩

/-- Non-vacuity witness and erratum counterexample over $\mathbb{F}_{64}$ (`GaloisField 2 6`,
$m = 6 = 3 \cdot 2, k = 2, i = 0, j = 2$): there exist nonzero $a, b \in \mathbb{F}_{64}^\times$
with $a^2 b \neq 0$ such that $a X + b X^{2^2}$ is a $3$-cycle permutation polynomial. -/
theorem linearBinomial_part2_i0_nontrivial_gf64 :
    ∃ a b : GaloisField 2 6, a ≠ 0 ∧ b ≠ 0 ∧
      IsCyclePermPoly (C a * X ^ 2 ^ 0 + C b * X ^ 2 ^ (0 + 2)) 3 ∧
      a ^ 2 * b ≠ 0 := by
  have hcard : Nat.card (GaloisField 2 6) = 2 ^ (3 * 2) := GaloisField.card 2 6 (by decide)
  obtain ⟨⟨a, b, ha, hb, ha9, ha6, hb21⟩, _⟩ := gf64_exists_order9_and_order7
  have ha16 : a ^ 16 = a ^ 7 := by
    calc a ^ 16 = a ^ 9 * a ^ 7 := by ring
      _ = a ^ 7 := by rw [ha9, one_mul]
  refine ⟨a, b, ha, hb, ?_, mul_ne_zero (pow_ne_zero 2 ha) hb⟩
  rw [linearBinomial_isCyclePermPoly_three_of_three_mul_iff (by decide : 0 < 2) (by decide) hcard
    ha hb]
  refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
  · have hb_exp : b ^ (2 ^ (2 * (0 + 2)) + 2 ^ (0 + 2) + 1) = b ^ 21 := by ring
    rw [show 2 ^ (2 * 0) + 2 ^ 0 + 1 = 3 by rfl, hb_exp, hb21]
    calc a ^ 3 + (1 + a ^ 3) = (a ^ 3 + a ^ 3) + 1 := by ring
      _ = 1 := by simp [CharTwo.add_self_eq_zero]
  · simp only [pow_zero, pow_one, mul_zero, zero_add]
    rw [show (1 + 1 : ℕ) = 2 by rfl]
    calc a ^ 2 * b + a ^ (2 ^ 2 + 1) * b + a ^ (2 ^ 2 + 2 ^ 2) * b
        = a ^ 2 * b * (a ^ 6 + a ^ 3 + 1) := by ring
      _ = 0 := by rw [ha6, mul_zero]
  · simp only [pow_zero, mul_zero, zero_add]
    rw [show a ^ 2 ^ (2 * 2) = a ^ 16 by ring, ha16]
    calc a * b ^ (2 ^ 2 + 1) + a ^ 2 ^ 2 * b ^ (2 ^ 2 + 1) + a ^ 7 * b ^ (2 ^ 2 + 1)
        = a * b ^ 5 * (a ^ 6 + a ^ 3 + 1) := by ring
      _ = 0 := by rw [ha6, mul_zero]

/-- Non-vacuity witness and erratum counterexample over $\mathbb{F}_{64}$ (`GaloisField 2 6`,
$m = 6 = 3 \cdot 2, k = 2, i = 0, j = 4 = 2 m / 3$): there exist nonzero
$a, b \in \mathbb{F}_{64}^\times$ such that $a X + b X^{2^4}$ is a $3$-cycle permutation
polynomial, showing that the $j - i = 2 m / 3$ branch is inhabited alongside $j - i = m / 3$. -/
theorem linearBinomial_part2_twoThirds_gf64 :
    ∃ a b : GaloisField 2 6, a ≠ 0 ∧ b ≠ 0 ∧
      IsCyclePermPoly (C a * X ^ 2 ^ 0 + C b * X ^ 2 ^ (0 + 2 * 2)) 3 := by
  have hcard : Nat.card (GaloisField 2 6) = 2 ^ (3 * 2) := GaloisField.card 2 6 (by decide)
  obtain ⟨⟨a, b, ha, hb, ha9, ha6, hb21⟩, _⟩ := gf64_exists_order9_and_order7
  have h2 : (2 : GaloisField 2 6) = 0 := CharTwo.two_eq_zero
  have ha16 : a ^ 16 = a ^ 7 := by
    calc a ^ 16 = a ^ 9 * a ^ 7 := by ring
      _ = a ^ 7 := by rw [ha9, one_mul]
  have ha17 : a ^ 17 = a ^ 8 := by
    calc a ^ 17 = a ^ 9 * a ^ 8 := by ring
      _ = a ^ 8 := by rw [ha9, one_mul]
  have ha32 : a ^ 32 = a ^ 5 := by
    calc a ^ 32 = (a ^ 9) ^ 3 * a ^ 5 := by ring
      _ = a ^ 5 := by rw [ha9, one_pow, one_mul]
  have ha256 : a ^ 256 = a ^ 4 := by
    calc a ^ 256 = (a ^ 9) ^ 28 * a ^ 4 := by ring
      _ = a ^ 4 := by rw [ha9, one_pow, one_mul]
  have hb273 : b ^ 273 = 1 + a ^ 3 := by
    have h1a3 : 1 + a ^ 3 = a ^ 6 := by
      calc 1 + a ^ 3 = (1 + a ^ 3) + 2 * a ^ 6 := by rw [h2, zero_mul, add_zero]
        _ = (a ^ 6 + a ^ 3 + 1) + a ^ 6 := by ring
        _ = a ^ 6 := by rw [ha6, zero_add]
    calc b ^ 273 = (b ^ 21) ^ 13 := by ring
      _ = (1 + a ^ 3) ^ 13 := by rw [hb21]
      _ = (a ^ 6) ^ 13 := by rw [h1a3]
      _ = (a ^ 9) ^ 8 * a ^ 6 := by ring
      _ = a ^ 6 := by rw [ha9, one_pow, one_mul]
      _ = 1 + a ^ 3 := h1a3.symm
  refine ⟨a, b, ha, hb, ?_⟩
  rw [linearBinomial_isCyclePermPoly_three_of_three_mul_two_iff (by decide : 0 < 2) (by decide)
    hcard ha hb]
  refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
  · have hb_exp : b ^ (2 ^ (2 * (0 + 2 * 2)) + 2 ^ (0 + 2 * 2) + 1) = b ^ 273 := by ring
    rw [show 2 ^ (2 * 0) + 2 ^ 0 + 1 = 3 by rfl, hb_exp, hb273]
    calc a ^ 3 + (1 + a ^ 3) = (a ^ 3 + a ^ 3) + 1 := by ring
      _ = 1 := by simp [CharTwo.add_self_eq_zero]
  · simp only [pow_zero, pow_one, mul_zero, zero_add]
    rw [show (1 + 1 : ℕ) = 2 by rfl,
      show a ^ (2 ^ (2 * 2) + 1) = a ^ 17 by ring,
      show a ^ (2 ^ (2 * 2) + 2 ^ (2 * 2)) = a ^ 32 by ring, ha17, ha32]
    calc a ^ 2 * b + a ^ 8 * b + a ^ 5 * b
        = a ^ 2 * b * (a ^ 6 + a ^ 3 + 1) := by ring
      _ = 0 := by rw [ha6, mul_zero]
  · simp only [pow_zero, mul_zero, zero_add]
    rw [show a ^ 2 ^ (2 * 2) = a ^ 16 by ring,
      show a ^ 2 ^ (2 * (2 * 2)) = a ^ 256 by ring, ha16, ha256]
    calc a * b ^ (2 ^ (2 * 2) + 1) + a ^ 7 * b ^ (2 ^ (2 * 2) + 1) +
          a ^ 4 * b ^ (2 ^ (2 * 2) + 1)
        = a * b ^ 17 * (a ^ 6 + a ^ 3 + 1) := by ring
      _ = 0 := by rw [ha6, mul_zero]

/-- Non-vacuity witness and erratum counterexample over $\mathbb{F}_{64}$ (`GaloisField 2 6`,
$m = 6 = 2 \cdot 3, k = 3, i = 1, j = 4$): there exist nonzero $a, b \in \mathbb{F}_{64}^\times$
such that $a X^{2^1} + b X^{2^4}$ is a $3$-cycle permutation polynomial, showing that
solutions exist with $i < j$ and $j > 0$. -/
theorem linearBinomial_part3_jPos_gf64 :
    ∃ a b : GaloisField 2 6, a ≠ 0 ∧ b ≠ 0 ∧
      IsCyclePermPoly (C a * X ^ 2 ^ 1 + C b * X ^ 2 ^ (1 + 3)) 3 := by
  have hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3) := GaloisField.card 2 6 (by decide)
  obtain ⟨_, ⟨b, hb, hb7, hb3⟩⟩ := gf64_exists_order9_and_order7
  have h2 : (2 : GaloisField 2 6) = 0 := CharTwo.two_eq_zero
  have hb3' : b ^ 3 = b + 1 := by
    calc b ^ 3 = b ^ 3 + 2 * (b + 1) := by rw [h2, zero_mul, add_zero]
      _ = (b ^ 3 + b + 1) + (b + 1) := by ring
      _ = b + 1 := by rw [hb3, zero_add]
  have hb4' : b ^ 4 = b ^ 2 + b := by
    calc b ^ 4 = b * b ^ 3 := by ring
      _ = b * (b + 1) := by rw [hb3']
      _ = b ^ 2 + b := by ring
  have hb5' : b ^ 5 = b ^ 2 + b + 1 := by
    calc b ^ 5 = b * b ^ 4 := by ring
      _ = b * (b ^ 2 + b) := by rw [hb4']
      _ = b ^ 3 + b ^ 2 := by ring
      _ = (b + 1) + b ^ 2 := by rw [hb3']
      _ = b ^ 2 + b + 1 := by ring
  have hb6' : b ^ 6 = b ^ 2 + 1 := by
    calc b ^ 6 = b * b ^ 5 := by ring
      _ = b * (b ^ 2 + b + 1) := by rw [hb5']
      _ = b ^ 3 + b ^ 2 + b := by ring
      _ = (b + 1) + b ^ 2 + b := by rw [hb3']
      _ = (b ^ 2 + 1) + 2 * b := by ring
      _ = b ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
  have hb17 : b ^ 17 = b ^ 3 := by
    calc b ^ 17 = (b ^ 7) ^ 2 * b ^ 3 := by ring
      _ = b ^ 3 := by rw [hb7, one_pow, one_mul]
  have hb33 : b ^ 33 = b ^ 5 := by
    calc b ^ 33 = (b ^ 7) ^ 4 * b ^ 5 := by ring
      _ = b ^ 5 := by rw [hb7, one_pow, one_mul]
  have hb34 : b ^ 34 = b ^ 6 := by
    calc b ^ 34 = (b ^ 7) ^ 4 * b ^ 6 := by ring
      _ = b ^ 6 := by rw [hb7, one_pow, one_mul]
  have hb273 : b ^ 273 = 1 := by
    calc b ^ 273 = (b ^ 7) ^ 39 := by ring
      _ = 1 := by rw [hb7, one_pow]
  refine ⟨1, b, one_ne_zero, hb, ?_⟩
  rw [linearBinomial_isCyclePermPoly_three_of_two_mul_iff (by decide : 0 < 3) (by decide) hcard
    one_ne_zero hb]
  refine Or.inr ⟨rfl, ?_, ?_⟩
  · simp only [one_pow, one_mul]
    rw [show b ^ (2 ^ (2 * 1 + 3) + 2 ^ 1) = b ^ 34 by ring,
      show b ^ (2 ^ (2 * 1 + 3) + 1) = b ^ 33 by ring,
      show b ^ (2 ^ (1 + 3) + 1) = b ^ 17 by ring, hb34, hb33, hb17, hb6', hb5', hb3']
    calc 1 + ((b ^ 2 + 1) + (b ^ 2 + b + 1) + (b + 1))
        = 2 * (b ^ 2 + b + 2) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · simp only [one_pow, one_mul]
    have hb273_exp : b ^ (2 ^ (2 * (1 + 3)) + 2 ^ (1 + 3) + 1) = b ^ 273 := by ring
    rw [hb273_exp, hb273]
    have hb4 : b ^ 4 + b ^ 2 + b = 0 := by
      rw [hb4']
      calc (b ^ 2 + b) + b ^ 2 + b = 2 * (b ^ 2 + b) := by ring
        _ = 0 := by rw [h2, zero_mul]
    rw [show b ^ 2 ^ (2 * 1) = b ^ 4 by ring, show b ^ 2 ^ 1 = b ^ 2 by ring, hb4, add_zero]

/-- Non-vacuity witness and erratum counterexample over $\mathbb{F}_{16}$ (`GaloisField 2 4`,
$m = 4 = 2 \cdot 2, k = 2$): there exist nonzero $a, b \in \mathbb{F}_{16}^\times$ (necessarily
outside $\mathbb{F}_4$) such that $a X^{2^2} + b X$ is a $3$-cycle permutation polynomial over
$\mathbb{F}_{16}$. -/
theorem linearBinomial_half_nontrivial_gf16 :
    ∃ a b : GaloisField 2 4, a ≠ 0 ∧ b ≠ 0 ∧
      a ^ 2 ^ 2 ≠ a ∧ b ^ 2 ^ 2 ≠ b ∧
      IsCyclePermPoly (C a * X ^ 2 ^ 2 + C b * X) 3 := by
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ (2 * 2) := GaloisField.card 2 4 (by decide)
  obtain ⟨b, hb, hb4, _⟩ := gf16_exists_primitive_root
  let a : GaloisField 2 4 := b ^ 2
  have ha : a ≠ 0 := pow_ne_zero 2 hb
  have h2 : (2 : GaloisField 2 4) = 0 := CharTwo.two_eq_zero
  have hb4_ne : b ^ 2 ^ 2 ≠ b := fun heq ↦ by
    have h4 : b ^ 4 = b := by simpa using heq
    rw [hb4] at h4
    have h1 : (1 : GaloisField 2 4) = 0 := by
      calc (1 : GaloisField 2 4) = 1 + 2 * b := by rw [h2, zero_mul, add_zero]
        _ = (b + 1) + b := by ring
        _ = b + b := by rw [h4]
        _ = 0 := CharTwo.add_self_eq_zero b
    exact one_ne_zero h1
  have ha4_ne : a ^ 2 ^ 2 ≠ a := fun heq ↦ by
    have h8 : b ^ 8 = b ^ 2 := by
      dsimp only [a] at heq
      calc b ^ 8 = (b ^ 2) ^ 2 ^ 2 := by ring
        _ = b ^ 2 := heq
    have h8' : b ^ 8 = b ^ 2 + 1 := by
      rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hb4, CharTwo.add_sq, one_pow]
    rw [h8'] at h8
    have h1 : (1 : GaloisField 2 4) = 0 := by
      calc (1 : GaloisField 2 4) = 1 + 2 * b ^ 2 := by rw [h2, zero_mul, add_zero]
        _ = (b ^ 2 + 1) + b ^ 2 := by ring
        _ = b ^ 2 + b ^ 2 := by rw [h8]
        _ = 0 := CharTwo.add_self_eq_zero (b ^ 2)
    exact one_ne_zero h1
  refine ⟨a, b, ha, hb, ha4_ne, hb4_ne, ?_⟩
  rw [linearBinomial_half_isCyclePermPoly_three_iff (by decide : 0 < 2) hcard ha hb]
  have ha5 : a ^ (2 ^ 2 + 1) = b ^ 2 + b + 1 := by
    calc a ^ (2 ^ 2 + 1) = (b ^ 4) ^ 2 * b ^ 2 := by dsimp only [a]; ring
      _ = (b + 1) ^ 2 * b ^ 2 := by rw [hb4]
      _ = b ^ 4 + b ^ 2 + 2 * b ^ 3 := by ring
      _ = (b + 1) + b ^ 2 + 0 := by rw [hb4, h2, zero_mul]
      _ = b ^ 2 + b + 1 := by ring
  have hb5 : b ^ (2 ^ 2 + 1) = b ^ 2 + b := by
    calc b ^ (2 ^ 2 + 1) = b ^ 4 * b := by ring
      _ = (b + 1) * b := by rw [hb4]
      _ = b ^ 2 + b := by ring
  have hb8 : b ^ 2 ^ (2 + 1) = b ^ 2 + 1 := by
    calc b ^ 2 ^ (2 + 1) = (b ^ 4) ^ 2 := by ring
      _ = (b + 1) ^ 2 := by rw [hb4]
      _ = b ^ 2 + 1 := by rw [CharTwo.add_sq, one_pow]
  refine ⟨?_, ?_⟩
  · rw [ha5, show (b ^ 2 ^ 2 : GaloisField 2 4) = b + 1 by simpa using hb4]
    calc b ^ 3 + (b ^ 2 + b + 1) * (b + 1)
        = (b ^ 3 + b ^ 3) + (b ^ 2 + b ^ 2) + (b + b) + 1 := by ring
      _ = 1 := by simp [CharTwo.add_self_eq_zero]
  · rw [ha5, hb5, hb8]
    calc (b ^ 2 + b + 1) + b ^ 2 + (b ^ 2 + b) + (b ^ 2 + 1)
        = (b ^ 2 + b ^ 2) + (b ^ 2 + b ^ 2) + (b + b) + (1 + 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]

end LinearBinomialWitnesses

end Papers.arxiv_2506_21936
